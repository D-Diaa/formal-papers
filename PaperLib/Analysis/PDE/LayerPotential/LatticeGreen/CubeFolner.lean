module

public import PaperLib.Analysis.ToeplitzDistribution.BlockSzego

/-!
# Integer Cube Følner Exhaustions and Unit-Torus Fourier Helpers

Symmetric integer cube Følner exhaustions `LayerPotential.latticeCubeFinset` on $\mathbb{Z}^d$,
continuous Fourier uniqueness on `UnitAddTorus (Fin d)`, and reflection invariance of Haar
integrals on `UnitAddTorus (Fin d)`.

## Main declarations

* `LayerPotential.latticeCubeFinset`, `LayerPotential.latticeCubeFinset_def`,
  `LayerPotential.mem_latticeCubeFinset_iff`, `LayerPotential.card_latticeCubeFinset`,
  `LayerPotential.isFolnerFamily_latticeCubeFinset`.
* `LayerPotential.eq_of_mFourierCoeff_eq_of_continuous`,
  `LayerPotential.integral_mFourier_unitAddTorus`,
  `LayerPotential.norm_integral_unitAddTorus_le`,
  `LayerPotential.integral_comp_neg_unitAddTorus`.
-/

@[expose] public section

noncomputable section

namespace LayerPotential

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Pointwise Topology

/-! ### 1. Integer Cube Følner Exhaustions on $\mathbb{Z}^d$ -/

/-- Symmetric integer cube $[-M, M]^d \subset \mathbb{Z}^d$ of side $2M + 1$. -/
def latticeCubeFinset (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Definitional unfolding of `LayerPotential.latticeCubeFinset`. -/
theorem latticeCubeFinset_def (d M : ℕ) :
    latticeCubeFinset d M =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  rfl

/-- Coordinatewise characterization of membership in `LayerPotential.latticeCubeFinset`. -/
theorem mem_latticeCubeFinset_iff {d M : ℕ} {m : Fin d → ℤ} :
    m ∈ latticeCubeFinset d M ↔ ∀ j : Fin d, -(M : ℤ) ≤ m j ∧ m j ≤ (M : ℤ) := by
  simp [latticeCubeFinset]

/-- Exact cardinality $(2M + 1)^d$ of `LayerPotential.latticeCubeFinset d M`. -/
theorem card_latticeCubeFinset (d M : ℕ) :
    (latticeCubeFinset d M).card = (2 * M + 1) ^ d := by
  rw [latticeCubeFinset, Fintype.card_piFinset]
  have hc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hc]

private lemma card_symmDiff_vadd_local {d : ℕ} (m : Fin d → ℤ) (s : Finset (Fin d → ℤ)) :
    (symmDiff (m +ᵥ s) s).card = 2 * (s \ (m +ᵥ s)).card := by
  classical
  have hcard : (m +ᵥ s).card = s.card :=
    (Finset.card_bij (fun x _ ↦ m +ᵥ x)
      (fun x hx ↦ Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      fun y hy ↦ by
        rcases Finset.mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩).symm
  have hunion : (symmDiff (m +ᵥ s) s).card = ((m +ᵥ s) \ s).card + (s \ (m +ᵥ s)).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter (m +ᵥ s) s
  have h2 := Finset.card_sdiff_add_card_inter s (m +ᵥ s)
  rw [Finset.inter_comm] at h1
  omega

/-- For $d > 0$, the integer cubes `latticeCubeFinset d M` form a Følner family on $\mathbb{Z}^d$
as $M \to \infty$. -/
theorem isFolnerFamily_latticeCubeFinset {d : ℕ} (_hd : 0 < d) :
    Matrix.IsFolnerFamily atTop (latticeCubeFinset d) := by
  rw [Matrix.isFolnerFamily_iff]
  refine ⟨Eventually.of_forall fun M ↦
      ⟨0, mem_latticeCubeFinset_iff.mpr fun _ ↦ by simp⟩,
    fun m ↦ ?_⟩
  let K : ℕ := Finset.univ.sup fun j : Fin d ↦ (m j).natAbs
  have hm_bd (j : Fin d) : -(K : ℤ) ≤ m j ∧ m j ≤ (K : ℤ) := by
    have hle : (m j).natAbs ≤ K :=
      Finset.le_sup (f := fun i : Fin d ↦ (m i).natAbs) (Finset.mem_univ j)
    omega
  have hupper_ev : ∀ᶠ M : ℕ in atTop,
      ((symmDiff (m +ᵥ latticeCubeFinset d M) (latticeCubeFinset d M)).card : ℝ) /
        (latticeCubeFinset d M).card ≤
      2 * (1 - ((2 * (M : ℝ) + 1 - 2 * (K : ℝ)) / (2 * (M : ℝ) + 1)) ^ d) := by
    filter_upwards [eventually_ge_atTop K] with M hMK
    have hsub : latticeCubeFinset d (M - K) ⊆ latticeCubeFinset d M := fun n hn ↦ by
      rw [mem_latticeCubeFinset_iff] at hn ⊢
      intro j
      have hnj := hn j
      omega
    have hsdiff : latticeCubeFinset d M \ (m +ᵥ latticeCubeFinset d M) ⊆
        latticeCubeFinset d M \ latticeCubeFinset d (M - K) := fun n hn ↦ by
      rw [Finset.mem_sdiff] at hn ⊢
      refine ⟨hn.1, fun hn_in ↦ hn.2 ?_⟩
      refine Finset.mem_vadd_finset.mpr ⟨n - m, ?_, add_sub_cancel m n⟩
      rw [mem_latticeCubeFinset_iff] at hn_in ⊢
      intro j
      have hnj := hn_in j
      have hmj := hm_bd j
      dsimp only [Pi.sub_apply]
      omega
    have hcard_pos : (0 : ℝ) < (latticeCubeFinset d M).card := by
      rw [card_latticeCubeFinset]
      positivity
    have hle_nat :
        (latticeCubeFinset d M \ (m +ᵥ latticeCubeFinset d M)).card ≤
          (latticeCubeFinset d M).card - (latticeCubeFinset d (M - K)).card :=
      (Finset.card_le_card hsdiff).trans_eq (Finset.card_sdiff_of_subset hsub)
    have hle_real :
        ((latticeCubeFinset d M \ (m +ᵥ latticeCubeFinset d M)).card : ℝ) ≤
          (latticeCubeFinset d M).card - (latticeCubeFinset d (M - K)).card := by
      rw [← Nat.cast_sub (Finset.card_le_card hsub)]
      exact_mod_cast hle_nat
    rw [card_symmDiff_vadd_local, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    have hdiv :
        ((latticeCubeFinset d M \ (m +ᵥ latticeCubeFinset d M)).card : ℝ) /
          (latticeCubeFinset d M).card ≤
        1 - ((latticeCubeFinset d (M - K)).card : ℝ) / (latticeCubeFinset d M).card := by
      refine (div_le_div_of_nonneg_right hle_real hcard_pos.le).trans_eq ?_
      rw [sub_div, div_self hcard_pos.ne']
    have hpow_eq :
        ((latticeCubeFinset d (M - K)).card : ℝ) / (latticeCubeFinset d M).card =
          ((2 * (M : ℝ) + 1 - 2 * (K : ℝ)) / (2 * (M : ℝ) + 1)) ^ d := by
      rw [card_latticeCubeFinset, card_latticeCubeFinset, Nat.cast_pow, Nat.cast_pow, ← div_pow]
      congr 1
      have hnum : ((2 * (M - K) + 1 : ℕ) : ℝ) = 2 * (M : ℝ) + 1 - 2 * (K : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hMK]
        ring
      have hden : ((2 * M + 1 : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
        push_cast
        ring
      rw [hnum, hden]
    rw [← hpow_eq]
    linarith
  have hrew :
      (fun M : ℕ ↦ 1 - (2 * (K : ℝ)) / (2 * (M : ℝ) + 1)) =
        fun M : ℕ ↦ (2 * (M : ℝ) + 1 - 2 * (K : ℝ)) / (2 * (M : ℝ) + 1) := by
    ext M
    have hpos : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  have hden : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  have hquot : Tendsto (fun M : ℕ ↦ (2 * (M : ℝ) + 1 - 2 * (K : ℝ)) / (2 * (M : ℝ) + 1))
      atTop (𝓝 1) := by
    rw [← hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hden)
  have hrhs : Tendsto
      (fun M : ℕ ↦ 2 * (1 - ((2 * (M : ℝ) + 1 - 2 * (K : ℝ)) / (2 * (M : ℝ) + 1)) ^ d))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hquot.pow d))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ by positivity) hupper_ev

/-! ### 2. Torus Fourier Uniqueness and Reflection Invariance -/

private lemma volume_haarAddCircle_pi_local {d : ℕ} :
    Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    symm
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  change Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
  rw [h1]

private lemma mFourierCoeff_eq_integral_volume_local {d : ℕ}
    (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k =
      ∫ theta : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) theta * f theta := by
  simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul]
  change (∫ t, UnitAddTorus.mFourier (-k) t * f t
      ∂Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    ∫ theta : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) theta * f theta
  rw [volume_haarAddCircle_pi_local]

/-- Two continuous complex-valued functions on `UnitAddTorus (Fin d)` with identical multivariate
Fourier coefficients are equal. -/
theorem eq_of_mFourierCoeff_eq_of_continuous {d : ℕ}
    {f g : C(UnitAddTorus (Fin d), ℂ)}
    (hfg : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k) :
    f = g := by
  have hsub_zero : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (f - g) k = 0 := fun k ↦ by
    rw [mFourierCoeff_eq_integral_volume_local, ContinuousMap.coe_sub]
    simp_rw [Pi.sub_apply, mul_sub]
    have hf_int : Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t * f t) :=
      ((UnitAddTorus.mFourier (-k)).continuous.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t * g t) :=
      ((UnitAddTorus.mFourier (-k)).continuous.mul g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hf_int hg_int, ← mFourierCoeff_eq_integral_volume_local,
      ← mFourierCoeff_eq_integral_volume_local, hfg k, sub_self]
  have hfn : UnitAddTorus.mFourierCoeff (⇑(f - g)) = 0 := funext hsub_zero
  have hsum := UnitAddTorus.hasSum_mFourier_series_of_summable (f := f - g) (hfn ▸ summable_zero)
  simp only [hfn, Pi.zero_apply, zero_smul] at hsum
  exact sub_eq_zero.mp (hsum.unique hasSum_zero)

private lemma mFourier_arg_neg_local {d : ℕ} (k : Fin d → ℤ) (theta : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (-theta) = UnitAddTorus.mFourier (-k) theta := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    simp [fourier_apply, neg_smul]

/-- Haar integral of a multivariate Fourier character on `UnitAddTorus (Fin d)`. -/
theorem integral_mFourier_unitAddTorus {d : ℕ} (m : Fin d → ℤ) :
    (∫ t : UnitAddTorus (Fin d), UnitAddTorus.mFourier m t) = if m = 0 then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) 0 m
  simp only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, map_one, mul_one] at horth
  change (∫ x, UnitAddTorus.mFourier m x
      ∂Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    if 0 = m then 1 else 0 at horth
  rw [volume_haarAddCircle_pi_local] at horth
  rw [horth]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm, Ne.symm hm]

/-- Uniform pointwise norm bound on `UnitAddTorus (Fin d)` bounds the torus integral norm. -/
theorem norm_integral_unitAddTorus_le {d : ℕ} (h : UnitAddTorus (Fin d) → ℂ)
    (hh : Continuous h) {B : ℝ} (hB : ∀ t, ‖h t‖ ≤ B) :
    ‖∫ t : UnitAddTorus (Fin d), h t‖ ≤ B := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [← volume_haarAddCircle_pi_local]
    infer_instance
  have hint : Integrable (fun t ↦ ‖h t‖) :=
    hh.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ t : UnitAddTorus (Fin d), h t‖
      ≤ ∫ t : UnitAddTorus (Fin d), ‖h t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddTorus (Fin d), B := integral_mono hint (integrable_const B) hB
    _ = B := by simp [integral_const]

/-- Reflection invariance $\int_{\mathbb{T}^d} g(-t)\,dt = \int_{\mathbb{T}^d} g(t)\,dt$ for
continuous functions on `UnitAddTorus (Fin d)`. -/
theorem integral_comp_neg_unitAddTorus {d : ℕ} (g : C(UnitAddTorus (Fin d), ℂ)) :
    (∫ t : UnitAddTorus (Fin d), g (-t)) = ∫ t : UnitAddTorus (Fin d), g t := by
  have hint_pos (f : C(UnitAddTorus (Fin d), ℂ)) : Integrable (fun t ↦ f t) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_neg (f : C(UnitAddTorus (Fin d), ℂ)) : Integrable (fun t ↦ f (-t)) :=
    (by fun_prop : Continuous fun t ↦ f (-t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))),
      (∫ t : UnitAddTorus (Fin d), p (-t)) = ∫ t : UnitAddTorus (Fin d), p t := fun p hp ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp) (fun x y _ _ ihx ihy ↦ ?_)
      (fun c x _ ihx ↦ ?_) hp
    · rcases hx with ⟨m, rfl⟩
      simp_rw [mFourier_arg_neg_local, integral_mFourier_unitAddTorus, neg_eq_zero]
    · simp only [ContinuousMap.add_apply]
      rw [integral_add (hint_neg x) (hint_neg y), integral_add (hint_pos x) (hint_pos y), ihx, ihy]
    · simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, ihx]
  by_contra hne
  let ε : ℝ := ‖(∫ t : UnitAddTorus (Fin d), g (-t)) - ∫ t : UnitAddTorus (Fin d), g t‖
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmem : g ∈ ((Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure :
        Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨p, hp, hdist⟩ := hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  have h1 : ‖∫ t : UnitAddTorus (Fin d), (g (-t) - p (-t))‖ ≤ ‖g - p‖ :=
    norm_integral_unitAddTorus_le _ (by fun_prop) fun t ↦ (g - p).norm_coe_le_norm (-t)
  have h2 : ‖∫ t : UnitAddTorus (Fin d), (p t - g t)‖ ≤ ‖g - p‖ :=
    norm_integral_unitAddTorus_le _ (by fun_prop) fun t ↦ by
      simpa [norm_sub_rev] using (g - p).norm_coe_le_norm t
  have hsplit : (∫ t : UnitAddTorus (Fin d), g (-t)) - ∫ t : UnitAddTorus (Fin d), g t =
      (∫ t : UnitAddTorus (Fin d), (g (-t) - p (-t))) +
        ∫ t : UnitAddTorus (Fin d), (p t - g t) := by
    rw [integral_sub (hint_neg g) (hint_neg p), integral_sub (hint_pos p) (hint_pos g),
      hspan p hp]
    ring
  have htri : ε ≤ ‖∫ t : UnitAddTorus (Fin d), (g (-t) - p (-t))‖ +
      ‖∫ t : UnitAddTorus (Fin d), (p t - g t)‖ := by
    dsimp [ε]
    rw [hsplit]
    exact norm_add_le _ _
  linarith

end LayerPotential

end
