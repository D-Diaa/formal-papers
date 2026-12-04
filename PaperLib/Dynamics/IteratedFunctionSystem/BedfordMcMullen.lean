module

public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Mathlib.Data.Stream.Defs

/-!
# Bedford–McMullen Carpets, Approximate Squares, and Kenyon–Peres Lemma

Foundational deterministic and geometric measure theory of Bedford–McMullen carpets on $[0, 1]^2$:
Kenyon–Peres's limsup lemma (with sharpness counterexample), base-$b$ radix expansions and
off-grid uniqueness, Bedford–McMullen affine contractions and approximate squares, the guarded
approximate-square Billingsley lemma (lower and upper Hausdorff dimension bounds), bi-Lipschitz
equivalence with `EuclideanSpace ℝ (Fin 2)`, and full-square and singleton carpet witnesses.

## Main declarations

- Kenyon–Peres: `PaperLib.Dynamics.abs_scaled_sub_floor_div_le`,
  `PaperLib.Dynamics.isBoundedUnder_scaled_sub_floor`,
  `PaperLib.Dynamics.isCoboundedUnder_scaled_sub_floor`,
  `PaperLib.Dynamics.limsup_scaled_sub_floor_nonneg`,
  `PaperLib.Dynamics.scaled_sub_floor_neg_two_pow_le_neg_one`.
- Radix expansions: `PaperLib.Dynamics.radixSum`, `PaperLib.Dynamics.summable_radixTerm`,
  `PaperLib.Dynamics.radixSum_mem_Icc`, `PaperLib.Dynamics.continuous_radixSum_fin`,
  `PaperLib.Dynamics.radixSum_cons`, `PaperLib.Dynamics.radixPrefix`,
  `PaperLib.Dynamics.radixPrefix_lt_pow`, `PaperLib.Dynamics.radixPrefix_injective`,
  `PaperLib.Dynamics.radixSum_mem_Icc_prefix`,
  `PaperLib.Dynamics.eventually_const_zero_or_pred_of_radixSum_eq_div_pow`,
  `PaperLib.Dynamics.eq_of_radixSum_eq_of_not_grid`.
- Carpets & approximate squares: `PaperLib.Dynamics.carpetMap`, `PaperLib.Dynamics.carpetCodingMap`,
  `PaperLib.Dynamics.continuous_carpetCodingMap`, `PaperLib.Dynamics.measurable_carpetCodingMap`,
  `PaperLib.Dynamics.carpetCodingMap_mem_unitSquare`, `PaperLib.Dynamics.carpetCodingMap_cons`,
  `PaperLib.Dynamics.carpetSet`, `PaperLib.Dynamics.isCompact_carpetSet`,
  `PaperLib.Dynamics.carpetSet_eq_biUnion_carpetMap`, `PaperLib.Dynamics.carpetExponent`,
  `PaperLib.Dynamics.approxSquareDepth`, `PaperLib.Dynamics.surjective_approxSquareDepth`,
  `PaperLib.Dynamics.approxSquareSymbol`, `PaperLib.Dynamics.approxSquare`,
  `PaperLib.Dynamics.carpetGridBoundary`, `PaperLib.Dynamics.measurableSet_carpetGridBoundary`,
  `PaperLib.Dynamics.approxSquare_subset_closedBall`,
  `PaperLib.Dynamics.preimage_approxSquare_diff_grid_subset`.
- Billingsley & witnesses: `PaperLib.Dynamics.approxSquareLogRatio`,
  `PaperLib.Dynamics.ofReal_le_dimH_of_approxSquare_liminf`,
  `PaperLib.Dynamics.dimH_le_ofReal_of_approxSquare_liminf`,
  `PaperLib.Dynamics.dimH_image_toEuclidean_eq`, `PaperLib.Dynamics.carpetSet_univ`,
  `PaperLib.Dynamics.dimH_carpetSet_univ_two_three`, `PaperLib.Dynamics.carpetSet_singleton`,
  `PaperLib.Dynamics.dimH_carpetSet_singleton`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.Dynamics

section KenyonPeres

private lemma abs_sub_add_le {f : ℕ → ℝ} {C : ℝ} (hC : ∀ k : ℕ, |f (k + 1) - f k| ≤ C)
    (m d : ℕ) : |f (m + d) - f m| ≤ C * (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := abs_add_le (f (m + d + 1) - f (m + d)) (f (m + d) - f m)
    have hid : (f (m + d + 1) - f (m + d)) + (f (m + d) - f m) = f (m + (d + 1)) - f m := by ring_nf
    rw [hid] at h; push_cast; linarith [hC (m + d)]

/-- Quantitative bound on the Kenyon–Peres quotient: if $f : \mathbb{N} \to \mathbb{R}$ has
uniformly bounded increments $|f(k + 1) - f(k)| \le C$ and $\alpha > 0$, then for every
$k \ge 1$, $|(\alpha f(k) - f(\lfloor \alpha k \rfloor)) / k| \le (\alpha + 1) |f(0)| +
2 \alpha C$. -/
theorem abs_scaled_sub_floor_div_le {f : ℕ → ℝ} {C α : ℝ}
    (hC : ∀ k : ℕ, |f (k + 1) - f k| ≤ C) (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    |(α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)| ≤ (α + 1) * |f 0| + 2 * α * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
  have htri : |α * f k - f ⌊α * (k : ℝ)⌋₊| ≤
      α * |f k - f 0| + |f ⌊α * (k : ℝ)⌋₊ - f 0| + (α + 1) * |f 0| := by
    have ha := abs_add_le (α * (f k - f 0) - (f ⌊α * (k : ℝ)⌋₊ - f 0)) ((α - 1) * f 0)
    have hb := abs_sub (α * (f k - f 0)) (f ⌊α * (k : ℝ)⌋₊ - f 0)
    rw [show (α * (f k - f 0) - (f ⌊α * (k : ℝ)⌋₊ - f 0)) + (α - 1) * f 0 =
        α * f k - f ⌊α * (k : ℝ)⌋₊ by ring, abs_mul] at ha
    rw [abs_mul, abs_of_pos hα] at hb
    have hc : |α - 1| ≤ α + 1 := (abs_sub α 1).trans (by rw [abs_of_pos hα, abs_one])
    nlinarith [abs_nonneg (f 0)]
  have h1 : |f k - f 0| ≤ C * (k : ℝ) := by simpa using abs_sub_add_le hC 0 k
  have h20 : |f ⌊α * (k : ℝ)⌋₊ - f 0| ≤ C * (⌊α * (k : ℝ)⌋₊ : ℝ) := by
    simpa using abs_sub_add_le hC 0 ⌊α * (k : ℝ)⌋₊
  have h2 := h20.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hC0)
  nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ (α + 1) * |f 0|) hk_ge]

/-- The Kenyon–Peres sequence $k \mapsto (\alpha f(k) - f(\lfloor \alpha k \rfloor)) / k$ is
eventually bounded above when $f$ has bounded increments and $\alpha > 0$. -/
theorem isBoundedUnder_scaled_sub_floor {f : ℕ → ℝ} {C α : ℝ}
    (hC : ∀ k : ℕ, |f (k + 1) - f k| ≤ C) (hα : 0 < α) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)) :=
  ⟨(α + 1) * |f 0| + 2 * α * C, eventually_map.mpr <| eventually_atTop.mpr
    ⟨1, fun _ hk ↦ (le_abs_self _).trans (abs_scaled_sub_floor_div_le hC hα hk)⟩⟩

/-- The Kenyon–Peres sequence $k \mapsto (\alpha f(k) - f(\lfloor \alpha k \rfloor)) / k$ is
eventually bounded below when $f$ has bounded increments and $\alpha > 0$. -/
theorem isCoboundedUnder_scaled_sub_floor {f : ℕ → ℝ} {C α : ℝ}
    (hC : ∀ k : ℕ, |f (k + 1) - f k| ≤ C) (hα : 0 < α) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)) :=
  IsBoundedUnder.isCoboundedUnder_le ⟨-((α + 1) * |f 0| + 2 * α * C),
    eventually_map.mpr <| eventually_atTop.mpr
      ⟨1, fun _ hk ↦ neg_le_of_abs_le (abs_scaled_sub_floor_div_le hC hα hk)⟩⟩

private lemma limsup_scaled_sub_floor_nonneg_of_lt_one {f : ℕ → ℝ} {C α : ℝ}
    (hC : ∀ k : ℕ, |f (k + 1) - f k| ≤ C) (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ limsup (fun k : ℕ ↦ (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)) atTop := by
  by_contra hlt; push Not at hlt
  set L : ℝ := limsup (fun k : ℕ ↦ (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)) atTop
  set δ : ℝ := -L / 2
  have hδ : 0 < δ := by linarith [show δ = -L / 2 from rfl]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <| eventually_lt_of_limsup_lt
    (by linarith [show δ = -L / 2 from rfl] : L < -δ) (isBoundedUnder_scaled_sub_floor hC hα0)
  let step : ℕ → ℕ := fun m ↦ ⌊α * (m : ℝ)⌋₊
  have hf_lin : ∀ n : ℕ, |f n| ≤ |f 0| + C * (n : ℝ) := fun n ↦ by
    linarith [show |f n - f 0| ≤ C * (n : ℝ) by simpa using abs_sub_add_le hC 0 n,
      abs_sub_abs_le_abs_sub (f n) (f 0)]
  set B : ℝ := |f 0| + C + 1
  have hB_pos : 0 < B := by have : 0 ≤ C := (abs_nonneg _).trans (hC 0); positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (2 * B / δ) (2 / α))
  let M : ℕ := max (max K₀ 1) (max M₀ 2)
  have hdrop : ∀ m ≥ M, f m / (m : ℝ) ≤ f (step m) / (step m : ℝ) - δ / (2 * α) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmM₀ : (M₀ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_left M₀ 2).trans ((le_max_right _ _).trans hm)
    have hm_gt_α : 2 / α < (m : ℝ) := (le_max_right _ _).trans_lt (hM₀.trans_le hmM₀)
    have hm_gt_δ : 2 * B / δ < (m : ℝ) := (le_max_left _ _).trans_lt (hM₀.trans_le hmM₀)
    have hsm1 : 1 ≤ step m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have h1 := Nat.lt_floor_add_one (α * (m : ℝ))
      have h0' : ⌊α * (m : ℝ)⌋₊ = 0 := h0
      rw [h0'] at h1; norm_num at h1; linarith [(div_lt_iff₀ hα0).mp hm_gt_α]
    have hsm_pos : (0 : ℝ) < (step m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_m : f m / (m : ℝ) ≤ f (step m) / (α * (m : ℝ)) - δ / α := by
      have hmK₀ : K₀ ≤ m := (le_max_left K₀ 1).trans ((le_max_left _ _).trans hm)
      have hk_lt := (div_lt_iff₀ hm_pos).mp (hK₀ m hmK₀)
      have hdiv := div_le_div_of_nonneg_right hk_lt.le (mul_pos hα0 hm_pos).le
      linarith [show (α * f m - f (step m)) / (α * (m : ℝ)) =
          f m / (m : ℝ) - f (step m) / (α * (m : ℝ)) by field_simp [hα0.ne', hm_pos.ne'],
        show (-δ * (m : ℝ)) / (α * (m : ℝ)) = -(δ / α) by field_simp [hα0.ne', hm_pos.ne']]
    have herr : f (step m) / (α * (m : ℝ)) - f (step m) / (step m : ℝ) ≤ δ / (2 * α) := by
      have hden_pos : 0 < α * (m : ℝ) * (step m : ℝ) := by positivity
      have habs_fl : |(step m : ℝ) - α * (m : ℝ)| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
        linarith [Nat.lt_floor_add_one (α * (m : ℝ))]
      have hfB : |f (step m)| ≤ B * (step m : ℝ) := by
        have hge1 : (1 : ℝ) ≤ (step m : ℝ) := by exact_mod_cast hsm1
        dsimp [B]; nlinarith [hf_lin (step m), abs_nonneg (f 0)]
      have hle1 : f (step m) / (α * (m : ℝ)) - f (step m) / (step m : ℝ) ≤
          B / (α * (m : ℝ)) := by
        have heq : f (step m) / (α * (m : ℝ)) - f (step m) / (step m : ℝ) =
            f (step m) * ((step m : ℝ) - α * (m : ℝ)) / (α * (m : ℝ) * (step m : ℝ)) := by
          field_simp [hα0.ne', hm_pos.ne', hsm_pos.ne']
        refine (le_abs_self _).trans ?_
        rw [heq, abs_div, abs_mul, abs_of_pos hden_pos]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul hfB habs_fl (abs_nonneg _) (by positivity)) hden_pos.le).trans_eq
          (by field_simp [hsm_pos.ne'])
      exact hle1.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [(div_lt_iff₀ hδ).mp hm_gt_δ]))
    linarith [show -(δ / α) + δ / (2 * α) = -(δ / (2 * α)) by field_simp [hα0.ne']; ring]
  obtain ⟨J, hJ⟩ := exists_nat_gt ((2 * B + 1) / (δ / (2 * α)))
  have hexN : ∀ j : ℕ, ∃ N : ℕ, ∀ i ≤ j, M ≤ step^[i] N := fun j ↦ by
    induction j with
    | zero => exact ⟨M, fun i hi ↦ by simp [Nat.le_zero.mp hi]⟩
    | succ j ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', hN'⟩ := exists_nat_gt (((N : ℝ) + (M : ℝ) + 1) / α)
      refine ⟨max N' M, fun i hi ↦ ?_⟩
      cases i with
      | zero => exact le_max_right N' M
      | succ i =>
        have hstep_ge : N ≤ step (max N' M) := Nat.le_floor <| by
          have h2 : (N' : ℝ) ≤ ((max N' M : ℕ) : ℝ) := by exact_mod_cast le_max_left N' M
          nlinarith [(div_lt_iff₀ hα0).mp hN']
        have hmono : Monotone step := fun a b hab ↦
          Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hα0.le)
        rw [Function.iterate_succ_apply]
        exact (hN i (Nat.le_of_succ_le_succ hi)).trans (hmono.iterate i hstep_ge)
  obtain ⟨N, hN⟩ := hexN J
  have htel : ∀ j ≤ J, f N / (N : ℝ) ≤
      f (step^[j] N) / ((step^[j] N : ℕ) : ℝ) - (j : ℝ) * (δ / (2 * α)) := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjJ := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply']; push_cast; linarith [ih hjJ, hdrop _ (hN j hjJ)]
  have hbnd : ∀ n ≥ 1, |f n / (n : ℝ)| ≤ B := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    dsimp [B]; nlinarith [hf_lin n, abs_nonneg (f 0)]
  have hM1 : 1 ≤ M := (le_max_right K₀ 1).trans (le_max_left _ _)
  have hNb := abs_le.mp (hbnd N (hM1.trans (by simpa using hN 0 (Nat.zero_le J))))
  have hNJb := abs_le.mp (hbnd (step^[J] N) (hM1.trans (hN J le_rfl)))
  linarith [htel J le_rfl, (div_lt_iff₀ (by positivity : 0 < δ / (2 * α))).mp hJ]

/-- **Kenyon–Peres limsup lemma** (Kenyon–Peres 1996, Lemma 4.1): if
$f : \mathbb{N} \to \mathbb{R}$ has uniformly bounded increments $|f(k + 1) - f(k)| \le C$ and
$\alpha > 0$, then
$\limsup_{k \to \infty} (\alpha f(k) - f(\lfloor \alpha k \rfloor)) / k \ge 0$. -/
theorem limsup_scaled_sub_floor_nonneg {f : ℕ → ℝ} {C α : ℝ}
    (hC : ∀ k : ℕ, |f (k + 1) - f k| ≤ C) (hα : 0 < α) :
    0 ≤ limsup (fun k : ℕ ↦ (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)) atTop := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact limsup_scaled_sub_floor_nonneg_of_lt_one hC hα hlt
  · have hz : (fun k : ℕ ↦ ((1 : ℝ) * f k - f ⌊(1 : ℝ) * (k : ℝ)⌋₊) / (k : ℝ)) =
        fun _ ↦ 0 := by ext; simp
    rw [hz, limsup_const]
  · set β : ℝ := α⁻¹
    have hβ0 : 0 < β := inv_pos.mpr hα
    have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ hgt
    let g : ℕ → ℝ := fun k ↦ -f k
    have hCg : ∀ k : ℕ, |g (k + 1) - g k| ≤ C := fun k ↦ by
      dsimp [g]; rw [show -f (k + 1) - -f k = -(f (k + 1) - f k) by ring, abs_neg]; exact hC k
    have hβ_lim := limsup_scaled_sub_floor_nonneg_of_lt_one hCg hβ0 hβ1
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    by_contra hneg; push Not at hneg
    set L : ℝ := limsup (fun k : ℕ ↦ (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ)) atTop
    set ε : ℝ := -L / 2
    have hε : 0 < ε := by linarith [show ε = -L / 2 from rfl]
    have hev_f := eventually_lt_of_limsup_lt (by linarith [show ε = -L / 2 from rfl] : L < -ε)
      (isBoundedUnder_scaled_sub_floor hC hα)
    have htend_fl : Tendsto (fun n : ℕ ↦ ⌊β * (n : ℝ)⌋₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / β)
        refine ⟨N, fun n hn ↦ Nat.le_floor ?_⟩
        have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [(div_lt_iff₀ hβ0).mp hN]
    have hev_n : ∀ᶠ n : ℕ in atTop,
        (β * g n - g ⌊β * (n : ℝ)⌋₊) / (n : ℝ) ≤ -(β * β * ε) / 2 := by
      have ht : Tendsto (fun n : ℕ ↦ (C * (α + 1) + β * ε) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [htend_fl.eventually hev_f, htend_fl.eventually (eventually_ge_atTop 1),
        ht.eventually (gt_mem_nhds (by positivity : 0 < (β * β * ε) / 2)),
        eventually_ge_atTop 1] with n hfn hfl1 hsmall hn1
      set k := ⌊β * (n : ℝ)⌋₊
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hαβ : α * β = 1 := mul_inv_cancel₀ hα.ne'
      have hk_le : (k : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
      have hk_gt : β * (n : ℝ) - 1 < (k : ℝ) := by
        linarith [Nat.lt_floor_add_one (β * (n : ℝ))]
      have hfl2_le : ⌊α * (k : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le <|
        (mul_le_mul_of_nonneg_left hk_le hα.le).trans_eq (by rw [← mul_assoc, hαβ, one_mul])
      have hdiff_nat : ((n - ⌊α * (k : ℝ)⌋₊ : ℕ) : ℝ) ≤ α + 1 := by
        rw [Nat.cast_sub hfl2_le]
        have : α * (β * (n : ℝ) - 1) = (n : ℝ) - α := by
          rw [mul_sub, ← mul_assoc, hαβ, one_mul, mul_one]
        nlinarith [Nat.lt_floor_add_one (α * (k : ℝ))]
      have hfn_diff : f ⌊α * (k : ℝ)⌋₊ - f n ≤ C * (α + 1) := by
        have habs := (abs_sub_add_le hC ⌊α * (k : ℝ)⌋₊ (n - ⌊α * (k : ℝ)⌋₊)).trans
          (mul_le_mul_of_nonneg_left hdiff_nat hC0)
        rw [Nat.add_sub_of_le hfl2_le, abs_sub_comm] at habs; exact (le_abs_self _).trans habs
      have hfk := ((div_lt_iff₀ hk_pos).mp hfn).le
      have hnum : β * g n - g k ≤ -(β * β * ε) * (n : ℝ) + (C * (α + 1) + β * ε) := by
        dsimp [g]
        have hstep1 : f k - β * f ⌊α * (k : ℝ)⌋₊ ≤ -β * ε * (k : ℝ) := by
          have hid : f k - β * f ⌊α * (k : ℝ)⌋₊ =
              β * (α * f k - f ⌊α * (k : ℝ)⌋₊) := by
            rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
          rw [hid]; exact (mul_le_mul_of_nonneg_left hfk hβ0.le).trans_eq (by ring)
        have hstep2 : β * (f ⌊α * (k : ℝ)⌋₊ - f n) ≤ C * (α + 1) := by
          by_cases hpos : 0 ≤ f ⌊α * (k : ℝ)⌋₊ - f n
          · exact (mul_le_mul hβ1.le hfn_diff hpos (by positivity)).trans_eq (one_mul _)
          · exact (mul_nonpos_of_nonneg_of_nonpos hβ0.le
              (le_of_not_ge hpos)).trans (by positivity)
        linarith [mul_lt_mul_of_pos_left hk_gt (by positivity : 0 < β * ε)]
      rw [div_le_iff₀ hn_pos]; linarith [((div_lt_iff₀ hn_pos).mp hsmall).le]
    have hsup_le := limsup_le_of_le (isCoboundedUnder_scaled_sub_floor hCg hβ0) hev_n
    linarith [show 0 < (β * β * ε) / 2 by positivity]

/-- Sharpness witness for the Kenyon–Peres lemma: without bounded increments, taking
$f(k) = -2^k$ and $\alpha = 1/2$ makes $(\alpha f(k) - f(\lfloor \alpha k \rfloor)) / k \le -1$
for all $k \ge 4$. -/
theorem not_nonneg_limsup_scaled_sub_floor_neg_two_pow :
    let f : ℕ → ℝ := fun k ↦ -((2 : ℝ) ^ k)
    let α : ℝ := 1 / 2
    ∀ k : ℕ, 4 ≤ k → (α * f k - f ⌊α * (k : ℝ)⌋₊) / (k : ℝ) ≤ -1 := by
  intro f α k hk
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]; dsimp [f, α]
  have hfl_le : ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ ≤ k - 2 := Nat.floor_le_of_le <| by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  have hpow_le : (2 : ℝ) ^ ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ ≤ (2 : ℝ) ^ (k - 2) :=
    pow_le_pow_right₀ (by norm_num) hfl_le
  have hpow_split : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    ring
  have hpow_ge : (k : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by
    have haux : ∀ m : ℕ, 2 ≤ m → m + 2 ≤ 2 ^ m := fun m hm ↦ by
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm1 : m = 1
        · subst hm1; norm_num
        · have := ih (by omega); rw [pow_succ]; omega
    have h1 := haux (k - 2) (by omega)
    rw [show (k - 2) + 2 = k by omega] at h1; exact_mod_cast h1
  linarith

end KenyonPeres

section RadixExpansions

/-- The base-$b$ radix expansion $\sum_{k=0}^\infty d_k / b^{k+1} \in \mathbb{R}$. -/
noncomputable def radixSum (b : ℕ) (d : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (d k : ℝ) / (b : ℝ) ^ (k + 1)

/-- Definitional unfolding of `PaperLib.Dynamics.radixSum`. -/
lemma radixSum_def (b : ℕ) (d : ℕ → ℕ) :
    radixSum b d = ∑' k : ℕ, (d k : ℝ) / (b : ℝ) ^ (k + 1) := (rfl)

/-- The terms $d_k / b^{k+1}$ of a base-$b$ radix expansion are summable when $b \ge 2$ and
$d_k < b$ for all $k$. -/
theorem summable_radixTerm {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ} (hd : ∀ k, d k < b) :
    Summable (fun k : ℕ ↦ (d k : ℝ) / (b : ℝ) ^ (k + 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) hinv_lt)
  have hdk : (d k : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hd k).le
  rw [pow_succ', ← div_div]
  exact (div_le_div_of_nonneg_right ((div_le_one hb_pos).mpr hdk) (by positivity)).trans_eq
    (by rw [one_div, inv_pow])

/-- Every base-$b$ radix sum is nonnegative. -/
theorem radixSum_nonneg (b : ℕ) (d : ℕ → ℕ) : 0 ≤ radixSum b d :=
  tsum_nonneg fun _ ↦ by positivity

/-- If $b \ge 2$ and $d_k < b$ for all $k$, then $\pi_b(d) \le 1$. -/
theorem radixSum_le_one {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ} (hd : ∀ k, d k < b) :
    radixSum b d ≤ 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt1
  have hgeom := (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left
    (((b : ℝ) - 1) / (b : ℝ))
  have hle : ∀ k : ℕ, (d k : ℝ) / (b : ℝ) ^ (k + 1) ≤
      (((b : ℝ) - 1) / (b : ℝ)) * ((b : ℝ)⁻¹) ^ k := fun k ↦ by
    have hdk : (d k : ℝ) ≤ (b : ℝ) - 1 := by
      linarith [show (d k : ℝ) + 1 ≤ (b : ℝ) by exact_mod_cast (hd k)]
    rw [pow_succ', ← div_div, div_eq_mul_inv _ ((b : ℝ) ^ k), inv_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdk hb_pos.le) (by positivity)
  have hsum_one : (∑' k : ℕ, (((b : ℝ) - 1) / (b : ℝ)) * ((b : ℝ)⁻¹) ^ k) = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
    have hne : (b : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hb_pos.ne', hne]
  rw [radixSum_def, ← hsum_one]; exact (summable_radixTerm hb hd).tsum_le_tsum hle hgeom

/-- If $b \ge 2$ and $d_k < b$ for all $k$, then $\pi_b(d) \in [0, 1]$. -/
theorem radixSum_mem_Icc {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ} (hd : ∀ k, d k < b) :
    radixSum b d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨radixSum_nonneg b d, radixSum_le_one hb hd⟩

/-- For $b \ge 2$, the radix expansion map $d \mapsto \pi_b(d)$ is continuous on the Cantor space
$\mathbb{N} \to \mathrm{Fin}\,b$. -/
theorem continuous_radixSum_fin {b : ℕ} (hb : 2 ≤ b) :
    Continuous (fun d : ℕ → Fin b ↦ radixSum b (fun k ↦ (d k).1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_lt : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  refine continuous_tsum (fun k ↦ ?_) (summable_geometric_of_lt_one (by positivity) hinv_lt)
    fun k d ↦ ?_
  · exact ((continuous_of_discreteTopology : Continuous fun a : Fin b ↦ ((a.1 : ℕ) : ℝ)).comp
      (continuous_apply k)).div_const _
  · rw [Real.norm_of_nonneg (by positivity), pow_succ', ← div_div]
    have hdk : ((d k).1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (d k).2.le
    exact (div_le_div_of_nonneg_right ((div_le_one hb_pos).mpr hdk) (by positivity)).trans_eq
      (by rw [one_div, inv_pow])

/-- Prepending a leading digit $a$ scales and shifts the radix sum:
$\pi_b(\mathrm{cons}(a, d)) = (a + \pi_b(d)) / b$. -/
theorem radixSum_cons {b : ℕ} (hb : 2 ≤ b) {a : ℕ} (ha : a < b) {d : ℕ → ℕ}
    (hd : ∀ k, d k < b) :
    radixSum b (Stream'.cons a d) = ((a : ℝ) + radixSum b d) / (b : ℝ) := by
  let s : ℕ → ℕ := Stream'.cons a d
  have hs : ∀ k, s k < b := fun k ↦ by cases k with | zero => exact ha | succ k => exact hd k
  have h0 : s 0 = a := rfl
  have hsucc : ∀ k, s (k + 1) = d k := fun _ ↦ rfl
  change radixSum b s = ((a : ℝ) + radixSum b d) / (b : ℝ)
  rw [radixSum_def, (summable_radixTerm hb hs).tsum_eq_zero_add]
  simp only [h0, hsucc, zero_add, pow_one]
  have htail : (∑' k : ℕ, (d k : ℝ) / (b : ℝ) ^ (k + 1 + 1)) =
      radixSum b d / (b : ℝ) := by
    rw [radixSum_def, ← tsum_div_const]; congr 1; ext k; rw [pow_succ, div_div]
  rw [htail, add_div]

/-- The base-$b$ prefix integer $\sum_{r=0}^{k-1} d_r b^{k-1-r}$ formed by the first $k$ digits
of $d$. -/
def radixPrefix (b k : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ r : Fin k, d r * b ^ (k - 1 - r.1)

/-- Definitional unfolding of `PaperLib.Dynamics.radixPrefix`. -/
lemma radixPrefix_def (b k : ℕ) (d : ℕ → ℕ) :
    radixPrefix b k d = ∑ r : Fin k, d r * b ^ (k - 1 - r.1) := (rfl)

/-- At length $0$, `PaperLib.Dynamics.radixPrefix` evaluates to $0$. -/
@[simp, grind =]
lemma radixPrefix_zero (b : ℕ) (d : ℕ → ℕ) : radixPrefix b 0 d = 0 := by
  simp [radixPrefix_def]

/-- Step recurrence for `PaperLib.Dynamics.radixPrefix`: appending the $k$-th digit multiplies the
length-$k$ prefix by $b$ and adds $d_k$. -/
lemma radixPrefix_succ (b k : ℕ) (d : ℕ → ℕ) :
    radixPrefix b (k + 1) d = b * radixPrefix b k d + d k := by
  rw [radixPrefix_def, radixPrefix_def, Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show k - r.1 = (k - 1 - r.1) + 1 by omega, pow_succ]; ring

/-- The length-$k$ base-$b$ prefix integer is strictly less than $b^k$ whenever the first $k$
digits satisfy $d_r < b$. -/
theorem radixPrefix_lt_pow {b k : ℕ} {d : ℕ → ℕ} (hd : ∀ r < k, d r < b) :
    radixPrefix b k d < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [radixPrefix_succ, pow_succ']
    have h1 := ih fun r hr ↦ hd r (Nat.lt_succ_of_lt hr)
    have h2 := hd k (Nat.lt_succ_self k)
    have h3 : b * radixPrefix b k d + b ≤ b * b ^ k := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left b h1
    omega

/-- Two digit sequences with digits $< b$ and equal length-$k$ base-$b$ prefixes agree on the
first $k$ positions. -/
theorem radixPrefix_injective {b k : ℕ} {d₁ d₂ : ℕ → ℕ}
    (hd₁ : ∀ r < k, d₁ r < b) (hd₂ : ∀ r < k, d₂ r < b)
    (heq : radixPrefix b k d₁ = radixPrefix b k d₂) :
    ∀ r < k, d₁ r = d₂ r := by
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    rw [radixPrefix_succ, radixPrefix_succ] at heq
    have hk₁ := hd₁ k (Nat.lt_succ_self k)
    have hk₂ := hd₂ k (Nat.lt_succ_self k)
    have hmod : d₁ k = d₂ k := by
      have h1 := congrArg (· % b) heq
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at h1
    have hdiv : radixPrefix b k d₁ = radixPrefix b k d₂ :=
      Nat.eq_of_mul_eq_mul_left (lt_of_le_of_lt (Nat.zero_le _) hk₁) (by omega)
    intro r hr; rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih (fun i hi ↦ hd₁ i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hd₂ i (Nat.lt_succ_of_lt hi)) hdiv r hlt
    · exact hmod

/-- Decomposition of a base-$b$ radix sum into its length-$k$ prefix and its shifted tail. -/
lemma radixSum_eq_prefix_add_tail {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {d : ℕ → ℕ}
    (hd : ∀ r, d r < b) :
    radixSum b d =
      ((radixPrefix b k d : ℝ) + radixSum b (fun r ↦ d (k + r))) / (b : ℝ) ^ k := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have hcons : (fun r ↦ d (k + r)) = Stream'.cons (d k) (fun r ↦ d (k + 1 + r)) := by
      ext r; cases r with
      | zero => rfl
      | succ r => change d (k + (r + 1)) = d (k + 1 + r); congr 1; omega
    rw [ih, hcons, radixSum_cons hb (hd k) (fun r ↦ hd (k + 1 + r)), radixPrefix_succ]
    push_cast; rw [pow_succ]; field_simp [hb_pos.ne']; ring

/-- Every base-$b$ radix sum lies in the closed $b$-adic interval determined by its length-$k$
prefix. -/
theorem radixSum_mem_Icc_prefix {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {d : ℕ → ℕ}
    (hd : ∀ r, d r < b) :
    radixSum b d ∈ Set.Icc ((radixPrefix b k d : ℝ) / (b : ℝ) ^ k)
      (((radixPrefix b k d : ℝ) + 1) / (b : ℝ) ^ k) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [radixSum_eq_prefix_add_tail hb k hd]
  have htail := radixSum_mem_Icc hb (d := fun r ↦ d (k + r)) (fun r ↦ hd (k + r))
  exact ⟨div_le_div_of_nonneg_right (by linarith [htail.1]) hb_pos.le,
    div_le_div_of_nonneg_right (by linarith [htail.2]) hb_pos.le⟩

private lemma radixSum_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ}
    (hd : ∀ r, d r < b) : radixSum b d = 0 ↔ ∀ r, d r = 0 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun h0 r ↦ ?_, fun h ↦ by simp [radixSum_def, h]⟩
  have hnonneg : ∀ k, 0 ≤ (d k : ℝ) / (b : ℝ) ^ (k + 1) := fun _ ↦ by positivity
  have hle := (summable_radixTerm hb hd).le_tsum r (fun j _ ↦ hnonneg j)
  rw [← radixSum_def, h0] at hle
  exact_mod_cast (div_eq_zero_iff.mp (le_antisymm hle (hnonneg r))).resolve_right
    (pow_pos hb_pos _).ne'

private lemma radixSum_eq_one_iff {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ}
    (hd : ∀ r, d r < b) : radixSum b d = 1 ↔ ∀ r, d r = b - 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  let d' : ℕ → ℕ := fun r ↦ (b - 1) - d r
  have hd' : ∀ r, d' r < b := fun r ↦ by dsimp [d']; omega
  have hsum_add : radixSum b d + radixSum b d' = 1 := by
    rw [radixSum_def, radixSum_def,
      ← (summable_radixTerm hb hd).tsum_add (summable_radixTerm hb hd')]
    have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt1
    have hterm : ∀ k : ℕ,
        (d k : ℝ) / (b : ℝ) ^ (k + 1) + (d' k : ℝ) / (b : ℝ) ^ (k + 1) =
          (((b : ℝ) - 1) / (b : ℝ)) * ((b : ℝ)⁻¹) ^ k := fun k ↦ by
      have hdk : d k + d' k = b - 1 := by dsimp [d']; have := hd k; omega
      have hdkR : (d k : ℝ) + (d' k : ℝ) = (b : ℝ) - 1 := by
        have h1 : ((d k + d' k : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hdk
        rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h1
      rw [← add_div, hdkR, pow_succ', ← div_div, div_eq_mul_inv _ ((b : ℝ) ^ k), inv_pow]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
    have hne : (b : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hb_pos.ne', hne]
  refine ⟨fun h1 r ↦ ?_, fun h ↦ ?_⟩
  · have hdr := (radixSum_eq_zero_iff hb hd').mp (by linarith) r
    dsimp [d'] at hdr; have := hd r; omega
  · linarith [(radixSum_eq_zero_iff hb hd').mpr fun r ↦ by dsimp [d']; rw [h r, Nat.sub_self]]

/-- Boundary characterization of $b$-adic rationals: if $\pi_b(d) = p / b^k$, then the tail digits
from index $k$ onward are either all $0$ or all $b - 1$. -/
theorem eventually_const_zero_or_pred_of_radixSum_eq_div_pow {b : ℕ} (hb : 2 ≤ b)
    {d : ℕ → ℕ} (hd : ∀ r, d r < b) {k p : ℕ}
    (heq : radixSum b d = (p : ℝ) / (b : ℝ) ^ k) :
    (∀ r ≥ k, d r = 0) ∨ (∀ r ≥ k, d r = b - 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [radixSum_eq_prefix_add_tail hb k hd] at heq
  have hmul := (div_left_inj₀ hb_pos.ne').mp heq
  have htail := radixSum_mem_Icc hb (d := fun r ↦ d (k + r)) (fun r ↦ hd (k + r))
  have hdiff : radixSum b (fun r ↦ d (k + r)) = (p : ℝ) - (radixPrefix b k d : ℝ) := by
    linarith
  have hle_p : radixPrefix b k d ≤ p := by
    exact_mod_cast (by linarith [htail.1] : (radixPrefix b k d : ℝ) ≤ (p : ℝ))
  have hp_le : p ≤ radixPrefix b k d + 1 := by
    exact_mod_cast (by linarith [htail.2] : (p : ℝ) ≤ (radixPrefix b k d : ℝ) + 1)
  rcases Nat.le_succ_iff_eq_or_le.mp hp_le with hp_eq | hp_le'
  · right; intro r hr
    have h1 : radixSum b (fun r ↦ d (k + r)) = 1 := by rw [hdiff, hp_eq]; push_cast; ring
    simpa [Nat.add_sub_of_le hr] using (radixSum_eq_one_iff hb (fun j ↦ hd (k + j))).mp h1 (r - k)
  · left; intro r hr
    have h0 : radixSum b (fun r ↦ d (k + r)) = 0 := by
      rw [hdiff, le_antisymm hp_le' hle_p, sub_self]
    simpa [Nat.add_sub_of_le hr] using
      (radixSum_eq_zero_iff hb (fun j ↦ hd (k + j))).mp h0 (r - k)

/-- Uniqueness of base-$b$ expansions outside $b$-adic rationals: if two digit sequences in
$\{0, \dots, b - 1\}^{\mathbb{N}}$ have the same base-$b$ radix sum and that value is not of the
form $p / b^k$ with $k \ge 1$ and $p \le b^k$, then the sequences coincide. -/
theorem eq_of_radixSum_eq_of_not_grid {b : ℕ} (hb : 2 ≤ b) {d₁ d₂ : ℕ → ℕ}
    (hd₁ : ∀ r, d₁ r < b) (hd₂ : ∀ r, d₂ r < b)
    (heq : radixSum b d₁ = radixSum b d₂)
    (hgrid : ∀ k ≥ 1, ∀ p ≤ b ^ k, radixSum b d₁ ≠ (p : ℝ) / (b : ℝ) ^ k) :
    d₁ = d₂ := by
  ext r
  have hpref : ∀ k ≥ 1, radixPrefix b k d₁ = radixPrefix b k d₂ := fun k hk ↦ by
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
    have h1 := radixSum_mem_Icc_prefix hb k hd₁
    have h2 := heq ▸ radixSum_mem_Icc_prefix hb k hd₂
    have hlt1 := lt_of_le_of_ne h1.2
      (by simpa [Nat.cast_add] using hgrid k hk _ (radixPrefix_lt_pow fun i _ ↦ hd₁ i))
    have hlt2 := lt_of_le_of_ne h2.2
      (by simpa [Nat.cast_add] using hgrid k hk _ (radixPrefix_lt_pow fun i _ ↦ hd₂ i))
    have h12 : radixPrefix b k d₁ < radixPrefix b k d₂ + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hb_pos).mp (h1.1.trans_lt hlt2)
    have h21 : radixPrefix b k d₂ < radixPrefix b k d₁ + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hb_pos).mp (h2.1.trans_lt hlt1)
    omega
  exact radixPrefix_injective (fun i _ ↦ hd₁ i) (fun i _ ↦ hd₂ i)
    (hpref (r + 1) (Nat.succ_pos r)) r (Nat.lt_succ_self r)

end RadixExpansions

section CarpetAndApproxSquares

/-- The Bedford–McMullen diagonal affine contraction $f_a(x, y) = ((x + a_1) / m, (y + a_2) / n)$
for a digit $a \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
noncomputable def carpetMap (m n : ℕ) (a : Fin m × Fin n) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + (a.1 : ℝ)) / (m : ℝ), (p.2 + (a.2 : ℝ)) / (n : ℝ))

/-- Definitional unfolding of `PaperLib.Dynamics.carpetMap`. -/
lemma carpetMap_def (m n : ℕ) (a : Fin m × Fin n) (p : ℝ × ℝ) :
    carpetMap m n a p = ((p.1 + (a.1 : ℝ)) / (m : ℝ), (p.2 + (a.2 : ℝ)) / (n : ℝ)) := (rfl)

/-- First coordinate of `PaperLib.Dynamics.carpetMap`. -/
@[simp, grind =]
lemma carpetMap_fst (m n : ℕ) (a : Fin m × Fin n) (p : ℝ × ℝ) :
    (carpetMap m n a p).1 = (p.1 + (a.1 : ℝ)) / (m : ℝ) := (rfl)

/-- Second coordinate of `PaperLib.Dynamics.carpetMap`. -/
@[simp, grind =]
lemma carpetMap_snd (m n : ℕ) (a : Fin m × Fin n) (p : ℝ × ℝ) :
    (carpetMap m n a p).2 = (p.2 + (a.2 : ℝ)) / (n : ℝ) := (rfl)

/-- The symbolic coding map $\Pi_{m, n} : (\mathbb{N} \to \mathrm{Fin}\,m \times \mathrm{Fin}\,n)
\to \mathbb{R}^2$ sending a digit sequence to its pair of base-$m$ and base-$n$ radix sums. -/
noncomputable def carpetCodingMap (m n : ℕ) (d : ℕ → Fin m × Fin n) : ℝ × ℝ :=
  (radixSum m (fun k ↦ (d k).1), radixSum n (fun k ↦ (d k).2))

/-- Definitional unfolding of `PaperLib.Dynamics.carpetCodingMap`. -/
lemma carpetCodingMap_def (m n : ℕ) (d : ℕ → Fin m × Fin n) :
    carpetCodingMap m n d = (radixSum m (fun k ↦ (d k).1), radixSum n (fun k ↦ (d k).2)) := (rfl)

/-- First coordinate of `PaperLib.Dynamics.carpetCodingMap`. -/
@[simp, grind =]
lemma carpetCodingMap_fst (m n : ℕ) (d : ℕ → Fin m × Fin n) :
    (carpetCodingMap m n d).1 = radixSum m (fun k ↦ (d k).1) := (rfl)

/-- Second coordinate of `PaperLib.Dynamics.carpetCodingMap`. -/
@[simp, grind =]
lemma carpetCodingMap_snd (m n : ℕ) (d : ℕ → Fin m × Fin n) :
    (carpetCodingMap m n d).2 = radixSum n (fun k ↦ (d k).2) := (rfl)

/-- Continuity of `PaperLib.Dynamics.carpetCodingMap` for $m, n \ge 2$. -/
theorem continuous_carpetCodingMap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Continuous (carpetCodingMap m n) :=
  ((continuous_radixSum_fin hm).comp
    (continuous_pi fun k ↦ continuous_fst.comp (continuous_apply k))).prodMk
  ((continuous_radixSum_fin hn).comp
    (continuous_pi fun k ↦ continuous_snd.comp (continuous_apply k)))

/-- Borel measurability of `PaperLib.Dynamics.carpetCodingMap` for $m, n \ge 2$. -/
theorem measurable_carpetCodingMap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Measurable (carpetCodingMap m n) :=
  (continuous_carpetCodingMap hm hn).measurable

/-- The image of `PaperLib.Dynamics.carpetCodingMap` lies in the unit square
$[0, 1] \times [0, 1]$. -/
theorem carpetCodingMap_mem_unitSquare {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (d : ℕ → Fin m × Fin n) :
    carpetCodingMap m n d ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
  ⟨radixSum_mem_Icc hm fun k ↦ (d k).1.2, radixSum_mem_Icc hn fun k ↦ (d k).2.2⟩

/-- Shift-equivariance of `PaperLib.Dynamics.carpetCodingMap` with respect to
`PaperLib.Dynamics.carpetMap`: $\Pi_{m, n}(\mathrm{cons}(a, d)) = f_a(\Pi_{m, n}(d))$. -/
theorem carpetCodingMap_cons {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (a : Fin m × Fin n) (d : ℕ → Fin m × Fin n) :
    carpetCodingMap m n (Stream'.cons a d) = carpetMap m n a (carpetCodingMap m n d) := by
  have h1 : (fun k ↦ (Stream'.cons a d k).1.1) = Stream'.cons a.1.1 (fun k ↦ (d k).1.1) := by
    ext k; cases k <;> rfl
  have h2 : (fun k ↦ (Stream'.cons a d k).2.1) = Stream'.cons a.2.1 (fun k ↦ (d k).2.1) := by
    ext k; cases k <;> rfl
  refine Prod.ext ?_ ?_
  · change radixSum m (fun k ↦ (Stream'.cons a d k).1.1) =
      (radixSum m (fun k ↦ (d k).1.1) + (a.1 : ℝ)) / (m : ℝ)
    rw [h1, radixSum_cons hm a.1.2 (fun k ↦ (d k).1.2), add_comm]
  · change radixSum n (fun k ↦ (Stream'.cons a d k).2.1) =
      (radixSum n (fun k ↦ (d k).2.1) + (a.2 : ℝ)) / (n : ℝ)
    rw [h2, radixSum_cons hn a.2.2 (fun k ↦ (d k).2.2), add_comm]

/-- The Bedford–McMullen carpet associated to a digit subset $A \subseteq \mathrm{Fin}\,m \times
\mathrm{Fin}\,n$, defined as the image of $A^{\mathbb{N}}$ under
`PaperLib.Dynamics.carpetCodingMap`. -/
noncomputable def carpetSet (m n : ℕ) (A : Finset (Fin m × Fin n)) : Set (ℝ × ℝ) :=
  carpetCodingMap m n '' {d : ℕ → Fin m × Fin n | ∀ k, d k ∈ A}

/-- Definitional unfolding of `PaperLib.Dynamics.carpetSet`. -/
lemma carpetSet_def (m n : ℕ) (A : Finset (Fin m × Fin n)) :
    carpetSet m n A = carpetCodingMap m n '' {d : ℕ → Fin m × Fin n | ∀ k, d k ∈ A} := (rfl)

/-- Every Bedford–McMullen carpet is compact (for $m, n \ge 2$). -/
theorem isCompact_carpetSet {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (A : Finset (Fin m × Fin n)) : IsCompact (carpetSet m n A) := by
  have hclosed : IsClosed {d : ℕ → Fin m × Fin n | ∀ k, d k ∈ A} := by
    have heq : {d : ℕ → Fin m × Fin n | ∀ k, d k ∈ A} =
        ⋂ k : ℕ, (fun d ↦ d k) ⁻¹' (A : Set (Fin m × Fin n)) := by ext; simp
    rw [heq]; exact isClosed_iInter fun k ↦ (isClosed_discrete _).preimage (continuous_apply k)
  exact hclosed.isCompact.image (continuous_carpetCodingMap hm hn)

/-- Hutchinson self-affinity of `PaperLib.Dynamics.carpetSet`:
$K(A) = \bigcup_{a \in A} f_a(K(A))$. -/
theorem carpetSet_eq_biUnion_carpetMap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (A : Finset (Fin m × Fin n)) :
    carpetSet m n A = ⋃ a ∈ A, carpetMap m n a '' carpetSet m n A := by
  ext p; simp only [carpetSet_def, mem_image, Set.mem_ofPred_eq, mem_iUnion]
  refine ⟨fun ⟨d, hd, hp⟩ ↦ ?_, fun ⟨a, ha, _, ⟨d, hd, rfl⟩, hp⟩ ↦
    ⟨Stream'.cons a d, fun k ↦ by cases k with | zero => exact ha | succ k => exact hd k,
      (carpetCodingMap_cons hm hn a d).trans hp⟩⟩
  refine ⟨d 0, hd 0, _, ⟨fun k ↦ d (k + 1), fun k ↦ hd (k + 1), rfl⟩, ?_⟩
  rw [← hp, ← carpetCodingMap_cons hm hn]; congr 1; exact funext fun k ↦ by cases k <;> rfl

/-- The Bedford–McMullen anisotropy exponent $\theta = \log m / \log n$. -/
noncomputable def carpetExponent (m n : ℕ) : ℝ :=
  Real.log (m : ℝ) / Real.log (n : ℝ)

/-- Definitional unfolding of `PaperLib.Dynamics.carpetExponent`. -/
lemma carpetExponent_def (m n : ℕ) :
    carpetExponent m n = Real.log (m : ℝ) / Real.log (n : ℝ) := (rfl)

/-- Positivity of `PaperLib.Dynamics.carpetExponent` when $m, n \ge 2$. -/
theorem carpetExponent_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : 0 < carpetExponent m n :=
  div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))

/-- Strict bound $\log m / \log n < 1$ when $2 \le m < n$. -/
theorem carpetExponent_lt_one {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    carpetExponent m n < 1 := by
  rw [carpetExponent_def, div_lt_one (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))]
  exact Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmn)

/-- The approximate-square vertical depth $L(k) = \lfloor k \log m / \log n \rfloor$. -/
noncomputable def approxSquareDepth (m n k : ℕ) : ℕ :=
  ⌊carpetExponent m n * (k : ℝ)⌋₊

/-- Definitional unfolding of `PaperLib.Dynamics.approxSquareDepth`. -/
lemma approxSquareDepth_def (m n k : ℕ) :
    approxSquareDepth m n k = ⌊carpetExponent m n * (k : ℝ)⌋₊ := (rfl)

/-- At generation $0$, `PaperLib.Dynamics.approxSquareDepth` evaluates to $0$. -/
@[simp, grind =]
lemma approxSquareDepth_zero (m n : ℕ) : approxSquareDepth m n 0 = 0 := by
  simp [approxSquareDepth_def]

/-- For $2 \le m < n$, the vertical depth satisfies $\lfloor k \log m / \log n \rfloor \le k$. -/
theorem approxSquareDepth_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (k : ℕ) :
    approxSquareDepth m n k ≤ k :=
  Nat.floor_le_of_le (by
    nlinarith [(carpetExponent_lt_one hm hmn).le, Nat.cast_nonneg (α := ℝ) k])

/-- Lower comparison for approximate-square side lengths: $m^{-k} \le n^{-L(k)}$. -/
theorem pow_neg_le_pow_neg_approxSquareDepth {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (m : ℝ) ^ (-(k : ℤ)) ≤ (n : ℝ) ^ (-(approxSquareDepth m n k : ℤ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul := mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg (carpetExponent_pos hm hn).le (Nat.cast_nonneg k))) hlogn.le
  rw [← approxSquareDepth_def, carpetExponent_def] at hmul
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hn_pos _) ?_
  rw [← Real.log_le_log_iff (pow_pos hn_pos _) (pow_pos hm_pos _), Real.log_pow, Real.log_pow]
  linarith [show Real.log (m : ℝ) / Real.log (n : ℝ) * (k : ℝ) * Real.log (n : ℝ) =
    (k : ℝ) * Real.log (m : ℝ) by field_simp [hlogn.ne']]

/-- Upper comparison for approximate-square side lengths: $n^{-L(k)} < n \cdot m^{-k}$. -/
theorem pow_neg_approxSquareDepth_lt {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (n : ℝ) ^ (-(approxSquareDepth m n k : ℤ)) < (n : ℝ) * (m : ℝ) ^ (-(k : ℤ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul := mul_lt_mul_of_pos_right
    (Nat.lt_floor_add_one (carpetExponent m n * (k : ℝ))) hlogn
  rw [← approxSquareDepth_def, carpetExponent_def] at hmul
  have hlhs : Real.log (m : ℝ) / Real.log (n : ℝ) * (k : ℝ) * Real.log (n : ℝ) =
      (k : ℝ) * Real.log (m : ℝ) := by field_simp [hlogn.ne']
  have hpow_lt : (m : ℝ) ^ k < (n : ℝ) ^ (approxSquareDepth m n k + 1) := by
    rw [← Real.log_lt_log_iff (pow_pos hm_pos _) (pow_pos hn_pos _), Real.log_pow, Real.log_pow]
    push_cast; linarith
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hdiv : ((n : ℝ) ^ approxSquareDepth m n k)⁻¹ * (m : ℝ) ^ k < (n : ℝ) := by
    rw [inv_mul_lt_iff₀ (pow_pos hn_pos _)]; rwa [pow_succ] at hpow_lt
  exact (show ((n : ℝ) ^ approxSquareDepth m n k)⁻¹ =
      (((n : ℝ) ^ approxSquareDepth m n k)⁻¹ * (m : ℝ) ^ k) * ((m : ℝ) ^ k)⁻¹ by
    field_simp [(pow_pos hm_pos k).ne']).trans_lt
    (mul_lt_mul_of_pos_right hdiv (inv_pos.mpr (pow_pos hm_pos k)))

/-- Asymptotic slope of the approximate-square depth: $L(k) / k \to \log m / \log n$. -/
theorem tendsto_approxSquareDepth_div {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ ↦ (approxSquareDepth m n k : ℝ) / (k : ℝ)) atTop
      (𝓝 (carpetExponent m n)) := by
  have hpos := carpetExponent_pos hm hn
  have hlo : Tendsto (fun k : ℕ ↦ carpetExponent m n - (1 : ℝ) / (k : ℝ)) atTop
      (𝓝 (carpetExponent m n)) := by
    simpa using (tendsto_const_nhds (x := carpetExponent m n)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hk_pos, approxSquareDepth_def]
    have hmul : (carpetExponent m n - (1 : ℝ) / (k : ℝ)) * (k : ℝ) =
        carpetExponent m n * (k : ℝ) - 1 := by field_simp [hk_pos.ne']
    linarith [Nat.lt_floor_add_one (carpetExponent m n * (k : ℝ))]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
      (Nat.floor_le (mul_nonneg hpos.le (Nat.cast_nonneg k)))

/-- For $2 \le m < n$, the step size $\log m / \log n \in (0, 1)$, so
`PaperLib.Dynamics.approxSquareDepth` takes every natural number value. -/
theorem surjective_approxSquareDepth {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    Function.Surjective (approxSquareDepth m n) := by
  have hθ0 : 0 < carpetExponent m n := carpetExponent_pos hm (by omega)
  have hθ1 := carpetExponent_lt_one hm hmn
  intro l; refine ⟨⌈(l : ℝ) / carpetExponent m n⌉₊, ?_⟩
  rw [approxSquareDepth_def, Nat.floor_eq_iff (mul_nonneg hθ0.le (Nat.cast_nonneg _))]
  have hlt := mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg l) hθ0.le)) hθ0
  rw [mul_add, mul_div_cancel₀ _ hθ0.ne', mul_one] at hlt
  exact ⟨by linarith [(div_le_iff₀ hθ0).mp (Nat.le_ceil ((l : ℝ) / carpetExponent m n))],
    by linarith⟩

/-- The symbolic approximate square $B_k(d)$ of generation $k$: sequences agreeing with $d$ in
both coordinates up to depth $L(k)$ and in the first coordinate up to depth $k$. -/
def approxSquareSymbol (m n k : ℕ) (d : ℕ → Fin m × Fin n) : Set (ℕ → Fin m × Fin n) :=
  {z | (∀ r < approxSquareDepth m n k, z r = d r) ∧ (∀ r < k, (z r).1 = (d r).1)}

/-- Definitional unfolding of `PaperLib.Dynamics.approxSquareSymbol`. -/
lemma approxSquareSymbol_def (m n k : ℕ) (d : ℕ → Fin m × Fin n) :
    approxSquareSymbol m n k d =
      {z | (∀ r < approxSquareDepth m n k, z r = d r) ∧ (∀ r < k, (z r).1 = (d r).1)} := (rfl)

/-- Membership characterization for `PaperLib.Dynamics.approxSquareSymbol`. -/
@[grind =]
lemma mem_approxSquareSymbol_iff {m n k : ℕ} {d z : ℕ → Fin m × Fin n} :
    z ∈ approxSquareSymbol m n k d ↔
      (∀ r < approxSquareDepth m n k, z r = d r) ∧ (∀ r < k, (z r).1 = (d r).1) := Iff.rfl

/-- Every sequence belongs to its own symbolic approximate square. -/
lemma self_mem_approxSquareSymbol (m n k : ℕ) (d : ℕ → Fin m × Fin n) :
    d ∈ approxSquareSymbol m n k d :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The geometric approximate square $Q_k(A, d) \subseteq \mathbb{R}^2$ of generation $k$,
defined as the coded image of $A^{\mathbb{N}} \cap B_k(d)$. -/
noncomputable def approxSquare (m n k : ℕ) (A : Set (Fin m × Fin n))
    (d : ℕ → Fin m × Fin n) : Set (ℝ × ℝ) :=
  carpetCodingMap m n '' ({z | ∀ r, z r ∈ A} ∩ approxSquareSymbol m n k d)

/-- Definitional unfolding of `PaperLib.Dynamics.approxSquare`. -/
lemma approxSquare_def (m n k : ℕ) (A : Set (Fin m × Fin n)) (d : ℕ → Fin m × Fin n) :
    approxSquare m n k A d =
      carpetCodingMap m n '' ({z | ∀ r, z r ∈ A} ∩ approxSquareSymbol m n k d) := (rfl)

/-- The union of all vertical $m$-adic and horizontal $n$-adic grid boundary lines in
$[0, 1]^2$ at approximate-square scales. -/
noncomputable def carpetGridBoundary (m n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k ≥ 1, (⋃ p ≤ m ^ k, {(p : ℝ) / (m : ℝ) ^ k} ×ˢ Set.Icc (0 : ℝ) 1) ∪
    (⋃ q ≤ n ^ approxSquareDepth m n k,
      Set.Icc (0 : ℝ) 1 ×ˢ {(q : ℝ) / (n : ℝ) ^ approxSquareDepth m n k})

/-- Definitional unfolding of `PaperLib.Dynamics.carpetGridBoundary`. -/
lemma carpetGridBoundary_def (m n : ℕ) :
    carpetGridBoundary m n =
      ⋃ k ≥ 1, (⋃ p ≤ m ^ k, {(p : ℝ) / (m : ℝ) ^ k} ×ˢ Set.Icc (0 : ℝ) 1) ∪
        (⋃ q ≤ n ^ approxSquareDepth m n k,
          Set.Icc (0 : ℝ) 1 ×ˢ {(q : ℝ) / (n : ℝ) ^ approxSquareDepth m n k}) := (rfl)

/-- `PaperLib.Dynamics.carpetGridBoundary` is a Borel measurable set in $\mathbb{R}^2$. -/
theorem measurableSet_carpetGridBoundary (m n : ℕ) : MeasurableSet (carpetGridBoundary m n) := by
  rw [carpetGridBoundary_def]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (measurableSet_singleton _).prod measurableSet_Icc).union
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_Icc.prod (measurableSet_singleton _))

/-- Every approximate square of generation $k$ around $d$ is contained in the closed ball of
radius $n \cdot m^{-k}$ around $\Pi_{m, n}(d)$ (in the product $\ell^\infty$ metric). -/
theorem approxSquare_subset_closedBall {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ)
    (A : Set (Fin m × Fin n)) (d : ℕ → Fin m × Fin n) :
    approxSquare m n k A d ⊆
      Metric.closedBall (carpetCodingMap m n d) ((n : ℝ) * (m : ℝ) ^ (-(k : ℤ))) := by
  rintro x ⟨z, ⟨_, hz_sym⟩, rfl⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  have hpref1 : radixPrefix m k (fun r ↦ (z r).1.1) = radixPrefix m k (fun r ↦ (d r).1.1) :=
    Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) (congrArg Fin.val (hz_sym.2 r.1 r.2))
  have hpref2 : radixPrefix n (approxSquareDepth m n k) (fun r ↦ (z r).2.1) =
      radixPrefix n (approxSquareDepth m n k) (fun r ↦ (d r).2.1) :=
    Finset.sum_congr rfl fun r _ ↦
      congrArg (· * _) (congrArg (fun p ↦ p.2.1) (hz_sym.1 r.1 r.2))
  have hz1 := hpref1 ▸ radixSum_mem_Icc_prefix hm k
    (d := fun r ↦ (z r).1.1) (fun r ↦ (z r).1.2)
  have hd1 := radixSum_mem_Icc_prefix hm k (d := fun r ↦ (d r).1.1) (fun r ↦ (d r).1.2)
  have hz2 := hpref2 ▸ radixSum_mem_Icc_prefix hn (approxSquareDepth m n k)
    (d := fun r ↦ (z r).2.1) (fun r ↦ (z r).2.2)
  have hd2 := radixSum_mem_Icc_prefix hn (approxSquareDepth m n k)
    (d := fun r ↦ (d r).2.1) (fun r ↦ (d r).2.2)
  have h1 : dist (radixSum m (fun r ↦ (z r).1.1)) (radixSum m (fun r ↦ (d r).1.1)) ≤
      (m : ℝ) ^ (-(k : ℤ)) := by
    rw [Real.dist_eq, abs_le, zpow_neg, zpow_natCast, ← one_div]
    have hdiff : ((radixPrefix m k (fun r ↦ (d r).1.1) : ℝ) + 1) / (m : ℝ) ^ k -
        (radixPrefix m k (fun r ↦ (d r).1.1) : ℝ) / (m : ℝ) ^ k = 1 / (m : ℝ) ^ k := by
      rw [← sub_div]; ring
    exact ⟨by linarith [hz1.1, hd1.2], by linarith [hz1.2, hd1.1]⟩
  have h2 : dist (radixSum n (fun r ↦ (z r).2.1)) (radixSum n (fun r ↦ (d r).2.1)) ≤
      (n : ℝ) ^ (-(approxSquareDepth m n k : ℤ)) := by
    rw [Real.dist_eq, abs_le, zpow_neg, zpow_natCast, ← one_div]
    have hdiff : ((radixPrefix n (approxSquareDepth m n k) (fun r ↦ (d r).2.1) : ℝ) + 1) /
        (n : ℝ) ^ approxSquareDepth m n k -
        (radixPrefix n (approxSquareDepth m n k) (fun r ↦ (d r).2.1) : ℝ) /
        (n : ℝ) ^ approxSquareDepth m n k = 1 / (n : ℝ) ^ approxSquareDepth m n k := by
      rw [← sub_div]; ring
    exact ⟨by linarith [hz2.1, hd2.2], by linarith [hz2.2, hd2.1]⟩
  exact ⟨h1.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (by omega : 1 ≤ n))),
    h2.trans (pow_neg_approxSquareDepth_lt hm hn k).le⟩

/-- Off the grid boundary, every symbolic preimage of an approximate square $Q_k(A, d)$ in
$A^{\mathbb{N}}$ belongs to the symbolic approximate square $B_k(d)$ (for $2 \le m < n$). -/
theorem preimage_approxSquare_diff_grid_subset {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (k : ℕ)
    (A : Set (Fin m × Fin n)) (d : ℕ → Fin m × Fin n) :
    {z | ∀ r, z r ∈ A} ∩
      carpetCodingMap m n ⁻¹' (approxSquare m n k A d \ carpetGridBoundary m n) ⊆
      {z | ∀ r, z r ∈ A} ∩ approxSquareSymbol m n k d := by
  have hn : 2 ≤ n := by omega
  rintro z ⟨hzA, ⟨w, ⟨_, hw_sym⟩, hw_eq⟩, hz_not_grid⟩
  have h1eq : radixSum m (fun r ↦ (w r).1.1) = radixSum m (fun r ↦ (z r).1.1) :=
    congrArg Prod.fst hw_eq
  have h2eq : radixSum n (fun r ↦ (w r).2.1) = radixSum n (fun r ↦ (z r).2.1) :=
    congrArg Prod.snd hw_eq
  have hz_sq := carpetCodingMap_mem_unitSquare hm hn z
  have hnot1 : ∀ j ≥ 1, ∀ p ≤ m ^ j,
      radixSum m (fun r ↦ (z r).1.1) ≠ (p : ℝ) / (m : ℝ) ^ j := fun j hj p hp hbad ↦
    hz_not_grid <| mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, Or.inl <|
      mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, ⟨hbad, hz_sq.2⟩⟩⟩⟩⟩
  have hnot2 : ∀ l ≥ 1, ∀ q ≤ n ^ l,
      radixSum n (fun r ↦ (z r).2.1) ≠ (q : ℝ) / (n : ℝ) ^ l := fun l hl q hq hbad ↦ by
    obtain ⟨j, hj_eq⟩ := surjective_approxSquareDepth hm hmn l
    have hj_ge : 1 ≤ j := by
      by_contra h0; rw [show j = 0 by omega, approxSquareDepth_zero] at hj_eq; omega
    exact hz_not_grid <| mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj_ge, Or.inr <| by
      rw [hj_eq]; exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, ⟨hz_sq.1, hbad⟩⟩⟩⟩⟩
  have hfun1 := eq_of_radixSum_eq_of_not_grid hm (fun r ↦ (w r).1.2) (fun r ↦ (z r).1.2) h1eq
    (fun j hj p hp ↦ h1eq.symm ▸ hnot1 j hj p hp)
  have hfun2 := eq_of_radixSum_eq_of_not_grid hn (fun r ↦ (w r).2.2) (fun r ↦ (z r).2.2) h2eq
    (fun l hl q hq ↦ h2eq.symm ▸ hnot2 l hl q hq)
  exact ⟨hzA, (funext fun r ↦ Prod.ext (Fin.ext (congrFun hfun1 r))
    (Fin.ext (congrFun hfun2 r))) ▸ hw_sym⟩

end CarpetAndApproxSquares

section ApproxSquareBillingsley

/-- Guarded extended-real logarithmic ratio $\log \nu(S) / (-k \log m)$ at generation $k$.
Explicitly returns `0` at $k = 0$, `⊤` when $\nu(S) = 0$, and `⊥` when $\nu(S) = \infty$,
avoiding Mathlib's totalized defaults `Real.log 0 = 0` and `ENNReal.toReal ⊤ = 0`. -/
noncomputable def approxSquareLogRatio {n : ℕ} (m : ℕ) (ν : Measure (ℕ → Fin m × Fin n))
    (k : ℕ) (S : Set (ℕ → Fin m × Fin n)) : EReal :=
  if k = 0 then 0
  else if ν S = 0 then ⊤
  else if ν S = ⊤ then ⊥
  else ((Real.log (ν S).toReal / (-(k : ℝ) * Real.log (m : ℝ)) : ℝ) : EReal)

/-- Definitional unfolding of `PaperLib.Dynamics.approxSquareLogRatio`. -/
lemma approxSquareLogRatio_def {n : ℕ} (m : ℕ) (ν : Measure (ℕ → Fin m × Fin n))
    (k : ℕ) (S : Set (ℕ → Fin m × Fin n)) :
    approxSquareLogRatio m ν k S =
      if k = 0 then 0
      else if ν S = 0 then ⊤
      else if ν S = ⊤ then ⊥
      else ((Real.log (ν S).toReal / (-(k : ℝ) * Real.log (m : ℝ)) : ℝ) : EReal) := (rfl)

/-- At $k = 0$, `PaperLib.Dynamics.approxSquareLogRatio` evaluates to `0`. -/
@[simp, grind =]
lemma approxSquareLogRatio_zero {n : ℕ} (m : ℕ) (ν : Measure (ℕ → Fin m × Fin n))
    (S : Set (ℕ → Fin m × Fin n)) : approxSquareLogRatio m ν 0 S = 0 := by
  simp [approxSquareLogRatio_def]

/-- For $k > 0$, a null set $S$ has `approxSquareLogRatio m ν k S = ⊤`. -/
lemma approxSquareLogRatio_eq_top_of_measure_eq_zero {n : ℕ} (m : ℕ)
    {ν : Measure (ℕ → Fin m × Fin n)} {k : ℕ} (hk : 0 < k)
    {S : Set (ℕ → Fin m × Fin n)} (h0 : ν S = 0) : approxSquareLogRatio m ν k S = ⊤ := by
  simp [approxSquareLogRatio_def, hk.ne', h0]

/-- For $k > 0$ and $0 < \nu(S) < \infty$, `PaperLib.Dynamics.approxSquareLogRatio` equals the
genuine real logarithmic quotient coerced to `EReal`. -/
lemma approxSquareLogRatio_eq_coe {n : ℕ} (m : ℕ)
    {ν : Measure (ℕ → Fin m × Fin n)} {k : ℕ} (hk : 0 < k)
    {S : Set (ℕ → Fin m × Fin n)} (hpos : 0 < ν S) (htop : ν S ≠ ⊤) :
    approxSquareLogRatio m ν k S =
      ((Real.log (ν S).toReal / (-(k : ℝ) * Real.log (m : ℝ)) : ℝ) : EReal) := by
  simp [approxSquareLogRatio_def, hk.ne', hpos.ne', htop]

private lemma coe_lt_approxSquareLogRatio_imp_le_rpow {m n : ℕ} (hm : 2 ≤ m)
    {ν : Measure (ℕ → Fin m × Fin n)} {k : ℕ} (hk : 0 < k)
    {S : Set (ℕ → Fin m × Fin n)} {t : ℝ}
    (h : (t : EReal) < approxSquareLogRatio m ν k S) :
    ν S ≤ ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases h0 : ν S = 0
  · simp [h0]
  by_cases htop : ν S = ⊤
  · simp [approxSquareLogRatio_def, hk.ne', htop] at h
  rw [approxSquareLogRatio_eq_coe m hk (pos_iff_ne_zero.mpr h0) htop, EReal.coe_lt_coe_iff] at h
  have hlog_lt := (lt_div_iff_of_neg (by nlinarith : -(k : ℝ) * Real.log (m : ℝ) < 0)).mp h
  rw [show t * (-(k : ℝ) * Real.log (m : ℝ)) = Real.log ((m : ℝ) ^ (-(k : ℝ) * t)) by
    rw [Real.log_rpow hm_pos]; ring,
    Real.log_lt_log_iff (ENNReal.toReal_pos h0 htop) (Real.rpow_pos_of_pos hm_pos _)] at hlog_lt
  rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hlog_lt.le

private lemma approxSquareLogRatio_lt_coe_imp_rpow_le {m n : ℕ} (hm : 2 ≤ m)
    {ν : Measure (ℕ → Fin m × Fin n)} {k : ℕ} (hk : 0 < k)
    {S : Set (ℕ → Fin m × Fin n)} {t : ℝ}
    (h : approxSquareLogRatio m ν k S < (t : EReal)) :
    ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t)) ≤ ν S := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases h0 : ν S = 0
  · rw [approxSquareLogRatio_eq_top_of_measure_eq_zero m hk h0] at h
    exact False.elim (not_top_lt h)
  by_cases htop : ν S = ⊤
  · rw [htop]; exact le_top
  rw [approxSquareLogRatio_eq_coe m hk (pos_iff_ne_zero.mpr h0) htop, EReal.coe_lt_coe_iff] at h
  have hlog_gt := (div_lt_iff_of_neg (by nlinarith : -(k : ℝ) * Real.log (m : ℝ) < 0)).mp h
  rw [show t * (-(k : ℝ) * Real.log (m : ℝ)) = Real.log ((m : ℝ) ^ (-(k : ℝ) * t)) by
    rw [Real.log_rpow hm_pos]; ring,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos hm_pos _) (ENNReal.toReal_pos h0 htop)] at hlog_gt
  rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hlog_gt.le

private lemma exists_finset_grid_indices_intersecting_interval {x r s : ℝ}
    (hs : 0 < s) (hr : r ≤ s) :
    ∃ G : Finset ℕ, G.card ≤ 4 ∧
      {p : ℕ | ∃ y : ℝ, |y - x| < r ∧ (p : ℝ) * s ≤ y ∧ y ≤ ((p : ℝ) + 1) * s} ⊆
        (G : Set ℕ) := by
  let lo : ℕ := ⌊x / s - 2⌋₊
  refine ⟨Finset.Icc lo (lo + 3), by rw [Nat.card_Icc]; omega,
    fun p ⟨y, hyr, hlo, hhi⟩ ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hxy : x - s < y ∧ y < x + s := by rw [abs_lt] at hyr; exact ⟨by linarith, by linarith⟩
  have hp_lo : x / s - 2 < (p : ℝ) := by
    linarith [(div_lt_iff₀ hs).mpr (by linarith : x - 2 * s < (p : ℝ) * s),
      show (x - 2 * s) / s = x / s - 2 by field_simp [hs.ne']]
  have hp_hi : (p : ℝ) < x / s + 1 := by
    linarith [(lt_div_iff₀ hs).mpr (by linarith : (p : ℝ) * s < x + s),
      show (x + s) / s = x / s + 1 by field_simp [hs.ne']]
  refine ⟨?_, ?_⟩
  · by_cases hneg : x / s - 2 < 0
    · dsimp [lo]; rw [Nat.floor_eq_zero.mpr (by linarith : x / s - 2 < 1)]; omega
    · have h2 : lo < p := by exact_mod_cast (Nat.floor_le (not_lt.mp hneg)).trans_lt hp_lo
      omega
  · have hfl := Nat.lt_floor_add_one (x / s - 2)
    have hnat : p < lo + 4 := by exact_mod_cast (by linarith : (p : ℝ) < (lo : ℝ) + 4)
    omega

private lemma exists_scale_between_neg_zpow {m K : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr0 : 0 < r) (hrK : r < (m : ℝ) ^ (-(K : ℤ))) :
    ∃ k ≥ K, (m : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ r ∧ r < (m : ℝ) ^ (-(k : ℤ)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hex_k : ∃ j : ℕ, (m : ℝ) ^ (-(j : ℤ)) ≤ r := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (m : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hm_gt1)
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hr0)).exists
    exact ⟨j, by simpa [zpow_neg, zpow_natCast, inv_pow] using hj.le⟩
  have hj_ne0 : Nat.find hex_k ≠ 0 := fun hj0 ↦ by
    have hle := Nat.find_spec hex_k; rw [hj0] at hle
    simp only [Nat.cast_zero, neg_zero, zpow_zero] at hle
    have hK_le1 : (m : ℝ) ^ (-(K : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hm_gt1.le)
    linarith
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne0
  have hr_lo : (m : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ r := by
    have hle := Nat.find_spec hex_k; rwa [hk_eq] at hle
  have hr_hi : r < (m : ℝ) ^ (-(k : ℤ)) := lt_of_not_ge (Nat.find_min hex_k (by omega))
  refine ⟨k, ?_, hr_lo, hr_hi⟩
  by_contra hlt
  have hmono : (m : ℝ) ^ (-(K : ℤ)) ≤ (m : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hm_pos _) (pow_le_pow_right₀ hm_gt1.le (by omega))
  linarith

/-- **Approximate-square Billingsley lemma (lower bound)**: if $\nu$ is a Borel measure on
$\mathbb{N} \to \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ with $2 \le m < n$, $E \subseteq
A^{\mathbb{N}}$ has positive $\nu$-measure, and for $\nu$-almost every $d \in E$,
$\liminf_{k \to \infty} \rho_{m, \nu}(k, \Pi_{m, n}^{-1}(Q_k(A, d))) \ge s$ (with $s \ge 0$), then
$\mathrm{ofReal}(s) \le \dim_{\mathrm{H}}(\Pi_{m, n}(E))$. -/
theorem ofReal_le_dimH_of_approxSquare_liminf {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {A : Set (Fin m × Fin n)} {E : Set (ℕ → Fin m × Fin n)}
    (hEA : E ⊆ {z | ∀ r, z r ∈ A})
    {ν : Measure (ℕ → Fin m × Fin n)} (hνE : 0 < ν E)
    {s : ℝ} (hs : 0 ≤ s)
    (hlim : ∀ᵐ d ∂ν, d ∈ E →
      (s : EReal) ≤ liminf (fun k : ℕ ↦
        approxSquareLogRatio m ν k (carpetCodingMap m n ⁻¹' approxSquare m n k A d)) atTop) :
    ENNReal.ofReal s ≤ dimH (carpetCodingMap m n '' E) := by
  have hn : 2 ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmeas := measurable_carpetCodingMap hm hn
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  set t := a.toReal
  have ht0 : 0 < t := ENNReal.toReal_pos ha0 hatop
  have hts : t < s := by
    simpa [ENNReal.toReal_ofReal hs_pos.le] using
      (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
  rw [← ENNReal.ofReal_toReal hatop]
  let EK : ℕ → Set (ℕ → Fin m × Fin n) := fun K ↦
    {d ∈ E | ∀ k ≥ K, 1 ≤ k → ν (carpetCodingMap m n ⁻¹' approxSquare m n k A d) ≤
      ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t))}
  have hae_union : ∀ᵐ d ∂ν, d ∈ E → d ∈ ⋃ K : ℕ, EK K := by
    filter_upwards [hlim] with d hd hdE
    obtain ⟨K, hK⟩ := eventually_atTop.mp <| eventually_lt_of_lt_liminf <|
      (EReal.coe_lt_coe_iff.mpr hts).trans_le (hd hdE)
    exact mem_iUnion.mpr ⟨K, hdE, fun k hk hk1 ↦
      coe_lt_approxSquareLogRatio_imp_le_rpow hm (Nat.pos_of_ne_zero (by omega)) (hK k hk)⟩
  have hnull_diff : ν (E \ ⋃ K : ℕ, EK K) = 0 := by
    have hsub : E \ ⋃ K : ℕ, EK K ⊆ {d | ¬ (d ∈ E → d ∈ ⋃ K : ℕ, EK K)} :=
      fun d ⟨hdE, hdU⟩ h ↦ hdU (h hdE)
    exact measure_mono_null hsub (ae_iff.mp hae_union)
  have hexK : ∃ K : ℕ, 0 < ν (EK K) := by
    classical
    by_contra! hzero
    have hU0 := measure_iUnion_null fun K ↦ nonpos_iff_eq_zero.mp (hzero K)
    have hsub : E ⊆ (E \ ⋃ K : ℕ, EK K) ∪ ⋃ K : ℕ, EK K := fun d hd ↦
      if hU : d ∈ ⋃ K : ℕ, EK K then Or.inr hU else Or.inl ⟨hd, hU⟩
    exact hνE.ne' (measure_mono_null hsub (measure_union_null hnull_diff hU0))
  obtain ⟨K₀, hK₀_pos⟩ := hexK
  let K : ℕ := max K₀ 1
  have hEK_pos : 0 < ν (EK K) := hK₀_pos.trans_le <|
    measure_mono fun d ⟨hdE, hdk⟩ ↦
      ⟨hdE, fun k hk hk1 ↦ hdk k ((le_max_left _ _).trans hk) hk1⟩
  let μ : Measure (ℝ × ℝ) := (ν.restrict (EK K)).map (carpetCodingMap m n)
  have hμ_pos : μ (carpetCodingMap m n '' E) ≠ 0 := by
    have hle := Measure.le_map_apply (μ := ν.restrict (EK K)) hmeas.aemeasurable
      (carpetCodingMap m n '' E)
    have h1 : ν (EK K) ≤ μ (carpetCodingMap m n '' E) := by
      calc ν (EK K) = (ν.restrict (EK K)) (EK K) := (Measure.restrict_apply_self ν (EK K)).symm
        _ ≤ (ν.restrict (EK K)) (carpetCodingMap m n ⁻¹' (carpetCodingMap m n '' E)) :=
            measure_mono fun d hd ↦ ⟨d, hd.1, rfl⟩
        _ ≤ μ (carpetCodingMap m n '' E) := hle
    exact (hEK_pos.trans_le h1).ne'
  have hball : ∀ x : ℝ × ℝ, ∀ r : ℝ, 0 < r → r < (m : ℝ) ^ (-(K : ℤ)) →
      μ (Metric.ball x r) ≤ ENNReal.ofReal ((16 * (m : ℝ) ^ t) * r ^ t) := by
    intro x r hr0 hrK
    obtain ⟨k, hk_ge, hr_lo, hr_hi⟩ := exists_scale_between_neg_zpow hm hr0 hrK
    have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk_ge
    obtain ⟨G₁, hG₁_card, hG₁_sub⟩ := exists_finset_grid_indices_intersecting_interval
      (x := x.1) (r := r) (s := (m : ℝ) ^ (-(k : ℤ))) (by positivity) hr_hi.le
    obtain ⟨G₂, hG₂_card, hG₂_sub⟩ := exists_finset_grid_indices_intersecting_interval
      (x := x.2) (r := r) (s := (n : ℝ) ^ (-(approxSquareDepth m n k : ℤ))) (by positivity)
      (hr_hi.le.trans (pow_neg_le_pow_neg_approxSquareDepth hm hn k))
    let F : Finset (ℕ × ℕ) := G₁ ×ˢ G₂
    have hF_card : F.card ≤ 16 :=
      (Finset.card_product G₁ G₂).trans_le (Nat.mul_le_mul hG₁_card hG₂_card)
    let cell : ℕ × ℕ → Set (ℕ → Fin m × Fin n) := fun pq ↦
      {e ∈ EK K | radixPrefix m k (fun i ↦ (e i).1.1) = pq.1 ∧
        radixPrefix n (approxSquareDepth m n k) (fun i ↦ (e i).2.1) = pq.2}
    have hcov : carpetCodingMap m n ⁻¹' Metric.ball x r ∩ EK K ⊆ ⋃ pq ∈ F, cell pq := by
      intro e ⟨he_ball, heK⟩
      rw [mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at he_ball
      have hI₁ := radixSum_mem_Icc_prefix hm k (d := fun i ↦ (e i).1.1) (fun i ↦ (e i).1.2)
      have hI₂ := radixSum_mem_Icc_prefix hn (approxSquareDepth m n k)
        (d := fun i ↦ (e i).2.1) (fun i ↦ (e i).2.2)
      have hp_mem : radixPrefix m k (fun i ↦ (e i).1.1) ∈ G₁ := hG₁_sub ⟨_,
        by simpa [carpetCodingMap_def, Real.dist_eq] using he_ball.1,
        by simpa [div_eq_mul_inv, zpow_neg, zpow_natCast] using hI₁.1,
        by simpa [div_eq_mul_inv, zpow_neg, zpow_natCast] using hI₁.2⟩
      have hq_mem : radixPrefix n (approxSquareDepth m n k) (fun i ↦ (e i).2.1) ∈ G₂ :=
        hG₂_sub ⟨_,
          by simpa [carpetCodingMap_def, Real.dist_eq] using he_ball.2,
          by simpa [div_eq_mul_inv, zpow_neg, zpow_natCast] using hI₂.1,
          by simpa [div_eq_mul_inv, zpow_neg, zpow_natCast] using hI₂.2⟩
      exact mem_iUnion.mpr ⟨(radixPrefix m k (fun i ↦ (e i).1.1),
        radixPrefix n (approxSquareDepth m n k) (fun i ↦ (e i).2.1)),
        mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hp_mem, hq_mem⟩, ⟨heK, rfl, rfl⟩⟩⟩
    have hcell_bound : ∀ pq : ℕ × ℕ,
        ν (cell pq) ≤ ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t)) := fun pq ↦ by
      rcases (cell pq).eq_empty_or_nonempty with hemp | ⟨e₀, he₀K, he₀p, he₀q⟩
      · simp [hemp]
      have hsub : cell pq ⊆ carpetCodingMap m n ⁻¹' approxSquare m n k A e₀ := by
        rintro e ⟨heK, hep, heq⟩
        refine ⟨e, ⟨hEA heK.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, rfl⟩
        · have h1 := radixPrefix_injective (fun j _ ↦ (e j).1.2) (fun j _ ↦ (e₀ j).1.2)
            (hep.trans he₀p.symm) i (hi.trans_le (approxSquareDepth_le hm hmn k))
          have h2 := radixPrefix_injective (fun j _ ↦ (e j).2.2) (fun j _ ↦ (e₀ j).2.2)
            (heq.trans he₀q.symm) i hi
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · exact Fin.ext (radixPrefix_injective (fun j _ ↦ (e j).1.2) (fun j _ ↦ (e₀ j).1.2)
            (hep.trans he₀p.symm) i hi)
      exact (measure_mono hsub).trans (he₀K.2 k hk_ge hk1)
    have hμ_le : μ (Metric.ball x r) ≤
        ENNReal.ofReal (16 : ℝ) * ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t)) := by
      rw [Measure.map_apply hmeas Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply (hmeas Metric.isOpen_ball.measurableSet)]
      calc ν (carpetCodingMap m n ⁻¹' Metric.ball x r ∩ EK K)
          ≤ ∑ pq ∈ F, ν (cell pq) :=
            (measure_mono hcov).trans (measure_biUnion_finset_le F cell)
        _ ≤ ∑ _pq ∈ F, ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t)) :=
            Finset.sum_le_sum fun pq _ ↦ hcell_bound pq
        _ ≤ ENNReal.ofReal (16 : ℝ) * ENNReal.ofReal ((m : ℝ) ^ (-(k : ℝ) * t)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
            exact_mod_cast hF_card
    refine hμ_le.trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr_pow : (m : ℝ) ^ (-((k : ℝ) + 1)) ≤ r := by
      simpa [← Real.rpow_intCast] using hr_lo
    have hr_t := Real.rpow_le_rpow (Real.rpow_pos_of_pos hm_pos _).le hr_pow ht0.le
    rw [← Real.rpow_mul hm_pos.le] at hr_t
    have hm_rpow : (m : ℝ) ^ (-(k : ℝ) * t) ≤ (m : ℝ) ^ t * r ^ t := by
      calc (m : ℝ) ^ (-(k : ℝ) * t)
          = (m : ℝ) ^ t * (m : ℝ) ^ (-((k : ℝ) + 1) * t) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
        _ ≤ (m : ℝ) ^ t * r ^ t :=
            mul_le_mul_of_nonneg_left hr_t (Real.rpow_pos_of_pos hm_pos t).le
    nlinarith
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμ_pos fun x _ ↦
    ⟨16 * (m : ℝ) ^ t, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (m : ℝ) ^ (-(K : ℤ)))] with r hr
  exact hball x r hr.1 hr.2

/-- **Approximate-square Billingsley lemma (upper bound)**: if $\nu$ is a probability measure on
$\mathbb{N} \to \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ with $2 \le m < n$, $E \subseteq
\Sigma^{\mathbb{N}}$, $s \ge 0$, and every $d \in E$ satisfies
$\liminf_{k \to \infty} \rho_{m, \nu}(k, \Pi_{m, n}^{-1}(Q_k(A, d))) \le s$, then
$\dim_{\mathrm{H}}(\Pi_{m, n}(E)) \le \mathrm{ofReal}(s)$. -/
theorem dimH_le_ofReal_of_approxSquare_liminf {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {A : Set (Fin m × Fin n)} {E : Set (ℕ → Fin m × Fin n)}
    {ν : Measure (ℕ → Fin m × Fin n)} [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s)
    (hlim : ∀ d ∈ E,
      liminf (fun k : ℕ ↦
        approxSquareLogRatio m ν k (carpetCodingMap m n ⁻¹' approxSquare m n k A d)) atTop ≤
        (s : EReal)) :
    dimH (carpetCodingMap m n '' E) ≤ ENNReal.ofReal s := by
  have hn : 2 ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hmeas := measurable_carpetCodingMap hm hn
  let μ : Measure (ℝ × ℝ) := ν.map (carpetCodingMap m n)
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν (carpetCodingMap m n)
  refine MeasureTheory.dimH_le_of_forall_lowerPointwiseDim_le (μ := μ) hs ?_
  rintro _ ⟨d, hdE, rfl⟩
  rw [MeasureTheory.lowerPointwiseDim_le_ofReal_iff hs]; intro t hst
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault)
    ((hlim d hdE).trans_lt (EReal.coe_lt_coe_iff.mpr hsu))
  let rad : ℕ → ℝ := fun k ↦ 2 * (n : ℝ) * (m : ℝ) ^ (-(k : ℤ))
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ by dsimp [rad]; positivity
  have hrad_zero : Tendsto rad atTop (𝓝 0) := by
    simpa [rad, zpow_neg, zpow_natCast, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (m : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ hm_gt1)).const_mul (2 * (n : ℝ))
  have hrpow_dom : ∀ᶠ k : ℕ in atTop, (rad k) ^ t ≤ (m : ℝ) ^ (-(k : ℝ) * u) := by
    have htend : Tendsto (fun k : ℕ ↦ (m : ℝ) ^ (-(k : ℝ) * (t - u))) atTop (𝓝 0) := by
      have hbase : 0 < (m : ℝ) ^ (-(t - u)) ∧ (m : ℝ) ^ (-(t - u)) < 1 :=
        ⟨Real.rpow_pos_of_pos hm_pos _, Real.rpow_lt_one_of_one_lt_of_neg hm_gt1 (by linarith)⟩
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one hbase.1.le hbase.2).congr fun k ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 1; ring
    have hc_pos : 0 < (2 * (n : ℝ)) ^ t := Real.rpow_pos_of_pos (by positivity) t
    filter_upwards [htend.eventually (gt_mem_nhds (inv_pos.mpr hc_pos))] with k hk
    have hmul : (2 * (n : ℝ)) ^ t * (m : ℝ) ^ (-(k : ℝ) * (t - u)) ≤ 1 := by
      simpa [mul_inv_cancel₀ hc_pos.ne'] using mul_le_mul_of_nonneg_left hk.le hc_pos.le
    calc (rad k) ^ t
        = (2 * (n : ℝ)) ^ t * (m : ℝ) ^ (-(k : ℝ) * t) := by
          dsimp [rad]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast,
            ← Real.rpow_mul hm_pos.le]; push_cast; rfl
      _ = ((2 * (n : ℝ)) ^ t * (m : ℝ) ^ (-(k : ℝ) * (t - u))) *
            (m : ℝ) ^ (-(k : ℝ) * u) := by
          rw [mul_assoc, ← Real.rpow_add hm_pos]; congr 2; ring
      _ ≤ (m : ℝ) ^ (-(k : ℝ) * u) :=
          (mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hm_pos _).le).trans_eq (one_mul _)
  have hfreq_ball : ∃ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((rad k) ^ t) ≤ μ (Metric.ball (carpetCodingMap m n d) (rad k)) :=
    (hfreq.and_eventually (hrpow_dom.and (eventually_ge_atTop 1))).mono
      fun k ⟨hk_lt, hk_dom, hk1⟩ ↦
        have hsub : approxSquare m n k A d ⊆ Metric.ball (carpetCodingMap m n d) (rad k) :=
          (approxSquare_subset_closedBall hm hn k A d).trans
            (Metric.closedBall_subset_ball (by
              have : 0 < (n : ℝ) * (m : ℝ) ^ (-(k : ℤ)) := by positivity
              dsimp [rad]; linarith))
        (ENNReal.ofReal_le_ofReal hk_dom).trans <|
          (approxSquareLogRatio_lt_coe_imp_rpow_le hm
            (Nat.pos_of_ne_zero (by omega)) hk_lt).trans <|
            (measure_mono (preimage_mono hsub)).trans_eq
              (Measure.map_apply hmeas Metric.isOpen_ball.measurableSet).symm
  rw [Filter.frequently_iff]; intro U hU
  have hrad_within : Tendsto rad atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrad_zero
      (Eventually.of_forall hrad_pos)
  obtain ⟨k, hkm, hkU⟩ := (hfreq_ball.and_eventually (hrad_within.eventually hU)).exists
  exact ⟨rad k, hkU, hkm⟩

/-- Bi-Lipschitz Hausdorff dimension bridge between the product metric on $\mathbb{R} \times
\mathbb{R}$ and the Euclidean $L^2$ metric on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dimH_image_toEuclidean_eq (S : Set (ℝ × ℝ)) :
    dimH ((fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) '' S) = dimH S := by
  let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have hdist_sq : ∀ p q : ℝ × ℝ,
      dist (f p) (f q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := fun p q ↦ by
    rw [EuclideanSpace.dist_sq_eq]; simp [f, Fin.sum_univ_two, Real.dist_eq]
  let C : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
  have hlip : LipschitzWith C f := LipschitzWith.of_dist_le_mul fun p q ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)
    have hC : (C : ℝ) = Real.sqrt 2 := rfl
    rw [hdist_sq, hC, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hs1 : (p.1 - q.1) ^ 2 ≤ dist p q ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (by simp [Prod.dist_eq, Real.dist_eq] : |p.1 - q.1| ≤ dist p q) 2
    have hs2 : (p.2 - q.2) ^ 2 ≤ dist p q ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (by simp [Prod.dist_eq, Real.dist_eq] : |p.2 - q.2| ≤ dist p q) 2
    linarith
  have hanti : AntilipschitzWith 1 f := AntilipschitzWith.of_le_mul_dist fun p q ↦ by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩ <;> rw [Real.dist_eq]
    · have hsq : (p.1 - q.1) ^ 2 ≤ dist (f p) (f q) ^ 2 := by
        rw [hdist_sq]; linarith [sq_nonneg (p.2 - q.2)]
      exact (abs_le_of_sq_le_sq' (by nlinarith [sq_abs (p.1 - q.1)]) dist_nonneg).2
    · have hsq : (p.2 - q.2) ^ 2 ≤ dist (f p) (f q) ^ 2 := by
        rw [hdist_sq]; linarith [sq_nonneg (p.1 - q.1)]
      exact (abs_le_of_sq_le_sq' (by nlinarith [sq_abs (p.2 - q.2)]) dist_nonneg).2
  exact le_antisymm (hlip.dimH_image_le S)
    (by simpa [hanti.injective.preimage_image] using hanti.dimH_preimage_le (f '' S))

end ApproxSquareBillingsley

section Witnesses

private lemma exists_radixSum_eq_of_mem_Icc {b : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d : ℕ → Fin b, radixSum b (fun k ↦ (d k).1) = x := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  by_cases hx1 : x = 1
  · exact ⟨fun _ ↦ ⟨b - 1, by omega⟩,
      hx1 ▸ (radixSum_eq_one_iff hb fun _ ↦ by omega).mpr fun _ ↦ rfl⟩
  have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
  let T : ℝ → ℝ := fun y ↦ (b : ℝ) * y - (⌊(b : ℝ) * y⌋₊ : ℝ)
  have hiter : ∀ k : ℕ, 0 ≤ T^[k] x ∧ T^[k] x < 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨hx.1, hx_lt1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hb_pos.le ih.1)),
        sub_lt_iff_lt_add'.mpr (by linarith [Nat.lt_floor_add_one ((b : ℝ) * T^[k] x)])⟩
  let d : ℕ → Fin b := fun k ↦ ⟨⌊(b : ℝ) * T^[k] x⌋₊,
    (Nat.floor_lt (mul_nonneg hb_pos.le (hiter k).1)).mpr
      ((mul_lt_iff_lt_one_right hb_pos).mpr (hiter k).2)⟩
  refine ⟨d, ?_⟩
  have hstep : ∀ k : ℕ,
      ((radixPrefix b k (fun r ↦ (d r).1) : ℝ) + T^[k] x) / (b : ℝ) ^ k = x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hTk : T^[k + 1] x = (b : ℝ) * T^[k] x - ((d k).1 : ℝ) :=
        Function.iterate_succ_apply' T k x
      rw [radixPrefix_succ, hTk, pow_succ]; push_cast
      rw [show ((b : ℝ) * (radixPrefix b k (fun r ↦ (d r).1) : ℝ) + ((d k).1 : ℝ) +
          ((b : ℝ) * T^[k] x - ((d k).1 : ℝ))) / ((b : ℝ) ^ k * (b : ℝ)) =
          ((radixPrefix b k (fun r ↦ (d r).1) : ℝ) + T^[k] x) / (b : ℝ) ^ k by
        field_simp [hb_pos.ne']; ring, ih]
  have hdist : ∀ k : ℕ, |radixSum b (fun r ↦ (d r).1) - x| ≤ 1 / (b : ℝ) ^ k := by
    intro k
    have hI := radixSum_mem_Icc_prefix hb k (d := fun r ↦ (d r).1) (fun r ↦ (d r).2)
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hb_pos k
    have hxI : x ∈ Set.Icc ((radixPrefix b k (fun r ↦ (d r).1) : ℝ) / (b : ℝ) ^ k)
        (((radixPrefix b k (fun r ↦ (d r).1) : ℝ) + 1) / (b : ℝ) ^ k) := by
      rw [← hstep k]
      exact ⟨div_le_div_of_nonneg_right (by linarith [(hiter k).1]) hbk_pos.le,
        div_le_div_of_nonneg_right (by linarith [(hiter k).2]) hbk_pos.le⟩
    rw [abs_le]
    have hdiff : ((radixPrefix b k (fun r ↦ (d r).1) : ℝ) + 1) / (b : ℝ) ^ k -
        (radixPrefix b k (fun r ↦ (d r).1) : ℝ) / (b : ℝ) ^ k = 1 / (b : ℝ) ^ k := by
      rw [← sub_div]; ring
    exact ⟨by linarith [hI.1, hxI.2], by linarith [hI.2, hxI.1]⟩
  have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ k) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb_gt1)
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hdist)) (abs_nonneg _)))

/-- The full-digit Bedford–McMullen carpet equals the unit square $[0, 1] \times [0, 1]$ for all
$m, n \ge 2$. -/
theorem carpetSet_univ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    carpetSet m n Finset.univ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext p
  refine ⟨fun ⟨d, _, hp⟩ ↦ hp ▸ carpetCodingMap_mem_unitSquare hm hn d, fun hp ↦ ?_⟩
  obtain ⟨d₁, hd₁⟩ := exists_radixSum_eq_of_mem_Icc hm hp.1
  obtain ⟨d₂, hd₂⟩ := exists_radixSum_eq_of_mem_Icc hn hp.2
  exact ⟨fun k ↦ (d₁ k, d₂ k), fun _ ↦ Finset.mem_univ _, Prod.ext hd₁ hd₂⟩

/-- Concrete positive-dimension witness: the full $(2, 3)$-carpet equals $[0, 1]^2$ and has
Hausdorff dimension $2$. -/
theorem dimH_carpetSet_univ_two_three : dimH (carpetSet 2 3 Finset.univ) = 2 := by
  rw [carpetSet_univ (by norm_num) (by norm_num)]
  have hne : (interior (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_prod, Module.finrank_self]; norm_num

/-- A singleton-digit Bedford–McMullen carpet is a singleton in $\mathbb{R}^2$. -/
theorem carpetSet_singleton (m n : ℕ) (a : Fin m × Fin n) :
    carpetSet m n {a} = {carpetCodingMap m n (fun _ ↦ a)} := by
  ext p
  simp only [carpetSet_def, Finset.mem_singleton, mem_image, Set.mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun ⟨d, hd, hp⟩ ↦ hp ▸ congrArg _ (funext hd),
    fun h ↦ h ▸ ⟨fun _ ↦ a, fun _ ↦ rfl, rfl⟩⟩

/-- Concrete zero-dimension witness: every singleton-digit Bedford–McMullen carpet has Hausdorff
dimension $0$. -/
theorem dimH_carpetSet_singleton (m n : ℕ) (a : Fin m × Fin n) :
    dimH (carpetSet m n {a}) = 0 := by
  rw [carpetSet_singleton, dimH_singleton]

end Witnesses

end PaperLib.Dynamics
