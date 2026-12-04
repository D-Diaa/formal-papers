module

public import PaperLib.Probability.ParabolicSPDE.PathFunctionals
public import PaperLib.Probability.ParabolicSPDE.PathMeasure

/-!
# Past-Cylinder Martingale Criterion, Joint Measurability, and Path-Space Domination

This module provides the three structural bridges needed to establish the Mytnik–Xiong
martingale problem for `pathMeasure` on `(PathSpace d, pathFiltration d, P)`:
1. `martingale_of_forall_pastCylinder_integral_eq_zero`: upgrading bounded continuous
   past-cylinder orthogonality (`PastCylinder`) to a full `MeasureTheory.Martingale` via
   π–λ induction on `pathFiltration d s`.
2. Joint measurability of `(s, ω) ↦ pathMeasure (min s t) ω` with respect to
   `Borel(ℝ≥0) ⊗ pathFiltration d t`, yielding everywhere `StronglyAdapted` regularity of
   `superprocessTestMartingale` and `superprocessQuadVar` (via the covariance mode expansion
   `tendsto_cov_mode_sum_measurePairing`).
3. Uniform `P`-integrable dominating function `pathMassDom t` controlling both
   `(superprocessTestMartingale pathMeasure f t)^2` and `|superprocessQuadVar g pathMeasure f t|`
   with explicit constants depending only on `t`, `C_g`, and the uniform bounds on `f` and `Δ f`,
   giving `MemLp 2` and `Integrable` for every `IsBoundedC2 f`.
-/

@[expose] public section

open MeasureTheory Filter Topology Laplacian TauCeti CompactlySupportedContinuousMap
open scoped NNReal ENNReal CompactlySupported

namespace ProbabilityTheory

/-! ### 1. Past-Cylinder Orthogonality to Full Martingale -/

section PastCylinderToMartingale

/-- Generating π-system for `pathFiltration d s` consisting of finite intersections of open
upper-bounded coordinate events `{ω | evalTest (c i) (r i) ω < a i}` with `r i ≤ s`. -/
private def pastIioPiSystem (d : ℕ) (s : ℝ≥0) : Set (Set (PathSpace d)) :=
  {A | ∃ (m : ℕ) (c : Fin m → TestFnCode d) (r : Fin m → ℝ≥0) (_ : ∀ i, r i ≤ s)
    (a : Fin m → ℝ), A = ⋂ i : Fin m, {ω : PathSpace d | evalTest (c i) (r i) ω < a i}}

private lemma univ_mem_pastIioPiSystem (d : ℕ) (s : ℝ≥0) :
    Set.univ ∈ pastIioPiSystem d s := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, Fin.elim0, ?_⟩
  simp

private lemma isPiSystem_pastIioPiSystem (d : ℕ) (s : ℝ≥0) :
    IsPiSystem (pastIioPiSystem d s) := by
  rintro A ⟨m₁, c₁, r₁, hr₁, a₁, rfl⟩ B ⟨m₂, c₂, r₂, hr₂, a₂, rfl⟩ _
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append r₁ r₂, fun k ↦ ?_, Fin.append a₁ a₂, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left] using hr₁ i
    · simpa [Fin.append_right] using hr₂ j
  · ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa [Fin.append_left] using h1 i
      · simpa [Fin.append_right] using h2 j
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa [Fin.append_left] using h (Fin.castAdd m₂ i)
      · simpa [Fin.append_right] using h (Fin.natAdd m₁ j)

private lemma pathFiltration_eq_generateFrom_pastIio (d : ℕ) (s : ℝ≥0) :
    pathFiltration d s = MeasurableSpace.generateFrom (pastIioPiSystem d s) := by
  refine le_antisymm ?_ ?_
  · rw [pathFiltration_apply]
    refine iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun c ↦ ?_
    rw [← measurable_iff_comap_le]
    let _ : MeasurableSpace (PathSpace d) :=
      MeasurableSpace.generateFrom (pastIioPiSystem d s)
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio ℝ]
    refine @measurable_generateFrom (PathSpace d) ℝ
      (MeasurableSpace.generateFrom (pastIioPiSystem d s)) _ _ ?_
    rintro _ ⟨a, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨1, fun _ ↦ c, fun _ ↦ r, fun _ ↦ hr, fun _ ↦ a, ?_⟩
    ext ω
    simp [Set.mem_Iio]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨m, c, r, hr, a, rfl⟩
    refine @MeasurableSet.iInter (PathSpace d) (Fin m) (pathFiltration d s) _ _ fun i ↦ ?_
    exact measurable_evalTest_pathFiltration (c i) (hr i) measurableSet_Iio

private lemma setIntegral_sub_eq_zero_of_mem_pastIio {d : ℕ}
    {P : Measure (PathSpace d)}
    {Z : ℝ≥0 → PathSpace d → ℝ}
    (hZ_int : ∀ u : ℝ≥0, Integrable (Z u) P)
    {s t : ℝ≥0}
    (hZ_cyl : ∀ Φ : PastCylinder d s, ∫ ω, Φ.eval ω * (Z t ω - Z s ω) ∂P = 0)
    {A : Set (PathSpace d)} (hA : A ∈ pastIioPiSystem d s) :
    ∫ ω in A, (Z t ω - Z s ω) ∂P = 0 := by
  rcases hA with ⟨m, c, r, hr, a, rfl⟩
  set S : Set (PathSpace d) := ⋂ i : Fin m, {ω : PathSpace d | evalTest (c i) (r i) ω < a i}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun i ↦ (continuous_evalTest (c i) (r i)).measurable measurableSet_Iio
  let ψ_fun : ℕ → (Fin m → ℝ) → ℝ := fun k v ↦
    ∏ i : Fin m, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - v i)))
  have hψ_cont : ∀ k, Continuous (ψ_fun k) := fun k ↦ by
    have hgen : ∀ F : Finset (Fin m), Continuous (fun v : Fin m → ℝ ↦
        ∏ i ∈ F, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - v i)))) := fun F ↦ by
      refine Finset.induction_on F (by simpa using continuous_const) fun i s hi ih ↦ ?_
      simp_rw [Finset.prod_insert hi]
      exact (continuous_const.max (continuous_const.min
        (continuous_const.mul (continuous_const.sub (continuous_apply i))))).mul ih
    exact hgen Finset.univ
  have hψ_nn : ∀ k v, 0 ≤ ψ_fun k v := fun k v ↦
    Finset.prod_nonneg fun i _ ↦ le_max_left _ _
  have hψ_le1 : ∀ k v, ψ_fun k v ≤ 1 := fun k v ↦ by
    have hgen : ∀ F : Finset (Fin m),
        (∏ i ∈ F, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - v i)))) ≤ 1 := fun F ↦ by
      refine Finset.induction_on F (by simp) fun i s hi ih ↦ ?_
      rw [Finset.prod_insert hi]
      have hfac_le : max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - v i))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have hs_nn : 0 ≤ ∏ j ∈ s, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a j - v j))) :=
        Finset.prod_nonneg fun j _ ↦ le_max_left _ _
      exact (mul_le_mul hfac_le ih hs_nn zero_le_one).trans_eq (one_mul 1)
    exact hgen Finset.univ
  let Φ : ℕ → PastCylinder d s := fun k ↦
    ⟨m, c, r, hr, BoundedContinuousFunction.mkOfBound ⟨ψ_fun k, hψ_cont k⟩ 1 fun v₁ v₂ ↦ by
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      have h1 := hψ_nn k v₁; have h2 := hψ_le1 k v₁
      have h3 := hψ_nn k v₂; have h4 := hψ_le1 k v₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hΦ_eval : ∀ k ω, (Φ k).eval ω =
      ∏ i : Fin m, max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - evalTest (c i) (r i) ω))) :=
    fun _ _ ↦ rfl
  have hΦ_abs : ∀ k ω, |(Φ k).eval ω| ≤ 1 := fun k ω ↦ by
    change |ψ_fun k (fun i ↦ evalTest (c i) (r i) ω)| ≤ 1
    rw [abs_of_nonneg (hψ_nn k _)]
    exact hψ_le1 k _
  have hD_int : Integrable (fun ω ↦ Z t ω - Z s ω) P := (hZ_int t).sub (hZ_int s)
  have hlim_pw : ∀ ω : PathSpace d,
      Tendsto (fun k ↦ (Φ k).eval ω * (Z t ω - Z s ω)) atTop
        (𝓝 (S.indicator (fun _ ↦ (1 : ℝ)) ω * (Z t ω - Z s ω))) := fun ω ↦ by
    refine Tendsto.mul_const (Z t ω - Z s ω) ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hlt : ∀ i : Fin m, evalTest (c i) (r i) ω < a i := by
        simpa [S] using hω
      have hfac : ∀ i : Fin m, ∀ᶠ k : ℕ in atTop,
          max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - evalTest (c i) (r i) ω))) = 1 := fun i ↦ by
        have hpos : 0 < a i - evalTest (c i) (r i) ω := sub_pos.mpr (hlt i)
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / (a i - evalTest (c i) (r i) ω)))]
          with k hk
        have hge : 1 ≤ ((k : ℝ) + 1) * (a i - evalTest (c i) (r i) ω) := by
          have hk1 : 1 / (a i - evalTest (c i) (r i) ω) ≤ (k : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hk)
          have hmul := (div_le_iff₀ hpos).mp hk1
          nlinarith
        rw [min_eq_left hge, max_eq_right zero_le_one]
      have hall : ∀ᶠ k : ℕ in atTop, (Φ k).eval ω = 1 := by
        have hfin : ∀ᶠ k : ℕ in atTop, ∀ i : Fin m,
            max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (a i - evalTest (c i) (r i) ω))) = 1 :=
          Filter.eventually_all.mpr hfac
        filter_upwards [hfin] with k hk
        rw [hΦ_eval]
        exact Finset.prod_eq_one fun i _ ↦ hk i
      exact tendsto_const_nhds.congr' (hall.mono fun _ hk ↦ hk.symm)
    · rw [Set.indicator_of_notMem hω]
      have hnot : ∃ i : Fin m, a i ≤ evalTest (c i) (r i) ω := by
        simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] at hω
        exact hω
      obtain ⟨i₀, hi₀⟩ := hnot
      have hzero : ∀ k : ℕ, (Φ k).eval ω = 0 := fun k ↦ by
        rw [hΦ_eval]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hle0 : ((k : ℝ) + 1) * (a i₀ - evalTest (c i₀) (r i₀) ω) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hi₀)
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      simp_rw [hzero]
      exact tendsto_const_nhds
  have htend : Tendsto (fun k ↦ ∫ ω, (Φ k).eval ω * (Z t ω - Z s ω) ∂P) atTop
      (𝓝 (∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * (Z t ω - Z s ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |Z t ω - Z s ω|)
      (fun k ↦ (Φ k).continuous.aestronglyMeasurable.mul hD_int.aestronglyMeasurable)
      hD_int.abs (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ hlim_pw)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hΦ_abs k ω) (abs_nonneg _)).trans_eq (one_mul _)
  have hzero_seq : (fun k ↦ ∫ ω, (Φ k).eval ω * (Z t ω - Z s ω) ∂P) = fun _ ↦ (0 : ℝ) := by
    ext k; exact hZ_cyl (Φ k)
  rw [hzero_seq] at htend
  have heq0 : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * (Z t ω - Z s ω) ∂P = 0 :=
    tendsto_nhds_unique htend tendsto_const_nhds
  have hind : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω * (Z t ω - Z s ω)) =
      S.indicator (fun ω ↦ Z t ω - Z s ω) := by
    ext ω
    by_cases hω : ω ∈ S
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  rw [← integral_indicator hS_meas, ← hind]
  exact heq0

/-- If `Z` is strongly adapted to `pathFiltration d`, integrable at every time, and orthogonal to
every bounded continuous `PastCylinder d s`, then `Z` is a `Martingale` with respect to
`(pathFiltration d, P)`. -/
theorem martingale_of_forall_pastCylinder_integral_eq_zero {d : ℕ}
    {P : Measure (PathSpace d)} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → PathSpace d → ℝ}
    (hZ_adapt : StronglyAdapted (pathFiltration d) Z)
    (hZ_int : ∀ t : ℝ≥0, Integrable (Z t) P)
    (hZ_cyl : ∀ {s t : ℝ≥0}, s ≤ t → ∀ Φ : PastCylinder d s,
      ∫ ω, Φ.eval ω * (Z t ω - Z s ω) ∂P = 0) :
    Martingale Z (pathFiltration d) P := by
  refine ⟨hZ_adapt, fun s t hst ↦ ?_⟩
  have hD_int : Integrable (fun ω ↦ Z t ω - Z s ω) P := (hZ_int t).sub (hZ_int s)
  have hset_zero : ∀ A : Set (PathSpace d), MeasurableSet[pathFiltration d s] A →
      ∫ ω in A, (Z t ω - Z s ω) ∂P = 0 := by
    refine MeasurableSpace.induction_on_inter
      (pathFiltration_eq_generateFrom_pastIio d s) (isPiSystem_pastIioPiSystem d s)
      (by simp)
      (fun A hA ↦ setIntegral_sub_eq_zero_of_mem_pastIio hZ_int (hZ_cyl hst) hA)
      (fun A hA ih ↦ ?_) (fun f hdisj hf ih ↦ ?_)
    · have hA0 : MeasurableSet A := (pathFiltration d).le s A hA
      have huniv : ∫ ω, (Z t ω - Z s ω) ∂P = 0 := by
        simpa [Measure.restrict_univ] using
          setIntegral_sub_eq_zero_of_mem_pastIio hZ_int (hZ_cyl hst)
            (univ_mem_pastIioPiSystem d s)
      have hadd := integral_add_compl hA0 hD_int
      linarith
    · have hf0 : ∀ n, MeasurableSet (f n) := fun n ↦ (pathFiltration d).le s (f n) (hf n)
      rw [integral_iUnion hf0 hdisj hD_int.integrableOn]
      simp [ih]
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration d).le s) (hZ_int t)
    (fun A _ _ ↦ (hZ_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hZ_adapt s).aestronglyMeasurable).symm
  have hsub := hset_zero A hA
  rw [integral_sub (hZ_int t).integrableOn (hZ_int s).integrableOn] at hsub
  linarith

end PastCylinderToMartingale

/-! ### 2. Joint Measurability on `ℝ≥0 × PathSpace d` and Covariance Mode Expansion -/

section JointMeasurability

/-- Product σ-algebra `Borel(ℝ≥0) ⊗ pathFiltration d t` on `ℝ≥0 × PathSpace d`. -/
noncomputable abbrev mProd (d : ℕ) (t : ℝ≥0) : MeasurableSpace (ℝ≥0 × PathSpace d) :=
  @Prod.instMeasurableSpace ℝ≥0 (PathSpace d) inferInstance (pathFiltration d t)

/-- Right-dyadic approximation of `min s t` on `[0, t]`. -/
private noncomputable def dyadicRight (t : ℝ≥0) (k : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  min t ⟨((Nat.floor ((2 : ℝ) ^ k * (s : ℝ)) : ℝ) + 1) / (2 : ℝ) ^ k, by positivity⟩

private lemma measurable_evalTest_dyadicRight {d : ℕ} (c : TestFnCode d) (t : ℝ≥0) (k : ℕ) :
    @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
      (fun p ↦ evalTest c (dyadicRight t k p.1) p.2) := by
  intro B hB
  let q : ℕ → ℝ≥0 := fun n ↦ min t ⟨((n : ℝ) + 1) / (2 : ℝ) ^ k, by positivity⟩
  have hpre : (fun p : ℝ≥0 × PathSpace d ↦ evalTest c (dyadicRight t k p.1) p.2) ⁻¹' B =
      ⋃ n : ℕ, ({s : ℝ≥0 | Nat.floor ((2 : ℝ) ^ k * (s : ℝ)) = n} ×ˢ
        {ω : PathSpace d | evalTest c (q n) ω ∈ B}) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨Nat.floor ((2 : ℝ) ^ k * (s : ℝ)), rfl, h⟩
    · rintro ⟨n, rfl, h⟩
      exact h
  rw [hpre]
  refine @MeasurableSet.iUnion (ℝ≥0 × PathSpace d) ℕ (mProd d t) _ _ fun n ↦ ?_
  have hS : MeasurableSet {s : ℝ≥0 | Nat.floor ((2 : ℝ) ^ k * (s : ℝ)) = n} :=
    (Nat.measurable_floor.comp (measurable_const.mul NNReal.continuous_coe.measurable))
      (MeasurableSet.singleton n)
  have hW : MeasurableSet[pathFiltration d t] {ω : PathSpace d | evalTest c (q n) ω ∈ B} :=
    measurable_evalTest_pathFiltration c (min_le_left _ _) hB
  exact @MeasurableSet.prod ℝ≥0 (PathSpace d) inferInstance (pathFiltration d t) _ _ hS hW

private lemma tendsto_evalTest_dyadicRight {d : ℕ} (c : TestFnCode d) (t s : ℝ≥0)
    (ω : PathSpace d) :
    Tendsto (fun k ↦ evalTest c (dyadicRight t k s) ω) atTop (𝓝 (evalTest c (min s t) ω)) := by
  by_cases hst : t ≤ s
  · have hconst : ∀ k : ℕ, dyadicRight t k s = min s t := fun k ↦ by
      rw [min_eq_right hst]
      refine min_eq_left (Subtype.mk_le_mk.mpr ?_)
      change (t : ℝ) ≤ ((Nat.floor ((2 : ℝ) ^ k * (s : ℝ)) : ℝ) + 1) / (2 : ℝ) ^ k
      have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ k * (s : ℝ))
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hsle : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hst
      rw [le_div_iff₀ hpow]
      nlinarith
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hlt : s < t := not_le.mp hst
    rw [min_eq_left hlt.le]
    set T : ℕ := Nat.floor (s : ℝ)
    have hTs : (T : ℝ) ≤ (s : ℝ) := Nat.floor_le s.2
    have hsT : (s : ℝ) < (T : ℝ) + 1 := Nat.lt_floor_add_one (s : ℝ)
    set δ : ℝ := min ((t : ℝ) - (s : ℝ)) (((T : ℝ) + 1) - (s : ℝ))
    have hδ : 0 < δ := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)) (sub_pos.mpr hsT)
    let r : ℕ → ℝ := fun k ↦ ((Nat.floor ((2 : ℝ) ^ k * (s : ℝ)) : ℝ) + 1) / (2 : ℝ) ^ k
    have hr_ge : ∀ k, (s : ℝ) < r k := fun k ↦ by
      dsimp only [r]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [lt_div_iff₀ hpow]
      simpa [mul_comm] using Nat.lt_floor_add_one ((2 : ℝ) ^ k * (s : ℝ))
    have hr_le : ∀ k, r k ≤ (s : ℝ) + (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [r]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hfl := Nat.floor_le (show (0 : ℝ) ≤ (2 : ℝ) ^ k * (s : ℝ) by positivity)
      rw [one_div, inv_pow, ← one_div, add_div]
      have hdiv : ((Nat.floor ((2 : ℝ) ^ k * (s : ℝ)) : ℝ)) / (2 : ℝ) ^ k ≤ (s : ℝ) :=
        (div_le_iff₀ hpow).mpr (by linarith)
      linarith
    have hr_tend : Tendsto r atTop (𝓝 (s : ℝ)) := by
      have hupper : Tendsto (fun k : ℕ ↦ (s : ℝ) + (1 / 2 : ℝ) ^ k) atTop (𝓝 (s : ℝ)) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun k ↦ (hr_ge k).le) hr_le
    have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∀ᶠ k : ℕ in atTop,
        evalTest c (dyadicRight t k s) ω = ω (c, T) (clampIcc T (r k)) := by
      filter_upwards [(tendsto_order.mp hhalf).2 δ hδ] with k hk
      have hδ1 : δ ≤ (t : ℝ) - (s : ℝ) := min_le_left _ _
      have hδ2 : δ ≤ ((T : ℝ) + 1) - (s : ℝ) := min_le_right _ _
      have hr_lt_t : r k < (t : ℝ) := by linarith [hr_le k]
      have hr_lt_T1 : r k < (T : ℝ) + 1 := by linarith [hr_le k]
      have hdy : dyadicRight t k s = ⟨r k, by positivity⟩ :=
        min_eq_right (Subtype.mk_le_mk.mpr hr_lt_t.le)
      have hfl_eq : Nat.floor (r k) = T :=
        (Nat.floor_eq_iff (by positivity)).mpr ⟨hTs.trans (hr_ge k).le, hr_lt_T1⟩
      have hcl : clampIcc T (r k) = ⟨r k, ⟨by positivity, hr_lt_T1.le⟩⟩ :=
        clampIcc_of_mem ⟨by positivity, hr_lt_T1.le⟩
      rw [hdy, hcl]
      change ω (c, Nat.floor (r k)) ⟨r k, ⟨by positivity, (Nat.lt_floor_add_one (r k)).le⟩⟩ =
        ω (c, T) ⟨r k, ⟨by positivity, hr_lt_T1.le⟩⟩
      generalize_proofs hp1 hp2
      revert hp1
      rw [hfl_eq]
      intro hp1
      rfl
    have hcont_t : Tendsto (fun k ↦ ω (c, T) (clampIcc T (r k))) atTop
        (𝓝 (ω (c, T) (clampIcc T (s : ℝ)))) :=
      ((ω (c, T)).continuous.comp (continuous_clampIcc T)).continuousAt.tendsto.comp hr_tend
    have htarget : ω (c, T) (clampIcc T (s : ℝ)) = evalTest c s ω := by
      change ω (c, T) (clampIcc T (s : ℝ)) = ω (c, T) _
      congr 1
      exact clampIcc_of_mem ⟨s.2, hsT.le⟩
    rw [← htarget]
    exact hcont_t.congr' (hev.mono fun _ hk ↦ hk.symm)

/-- Joint measurability of `(s, ω) ↦ evalTest c (min s t) ω` with respect to `mProd d t`. -/
lemma measurable_evalTest_min_prod {d : ℕ} (c : TestFnCode d) (t : ℝ≥0) :
    @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
      (fun p ↦ evalTest c (min p.1 t) p.2) :=
  @measurable_of_tendsto_metrizable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _ _ _ _
    (fun k p ↦ evalTest c (dyadicRight t k p.1) p.2) _
    (fun k ↦ measurable_evalTest_dyadicRight c t k)
    (tendsto_pi_nhds.mpr fun p ↦ tendsto_evalTest_dyadicRight c t p.1 p.2)

private lemma measurableSet_isGoodAt_prod {d : ℕ} (t : ℝ≥0) :
    @MeasurableSet (ℝ≥0 × PathSpace d) (mProd d t)
      {p : ℝ≥0 × PathSpace d | IsGoodAt (min p.1 t) p.2} := by
  let _ : MeasurableSpace (ℝ≥0 × PathSpace d) := mProd d t
  have h1 : @MeasurableSet (ℝ≥0 × PathSpace d) (mProd d t)
      {p : ℝ≥0 × PathSpace d | ∀ (c₁ c₂ c₃ : TestFnCode d) (q₁ q₂ q₃ : ℚ),
        (∀ x, (q₁ : ℝ) * testFnEval c₁ x + (q₂ : ℝ) * testFnEval c₂ x ≤
          (q₃ : ℝ) * testFnEval c₃ x) →
        (q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 + (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2 ≤
          (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2} := by
    simp only [Set.ofPred_forall]
    refine @MeasurableSet.iInter _ _ (mProd d t) _ _ fun c₁ ↦
      @MeasurableSet.iInter _ _ (mProd d t) _ _ fun c₂ ↦
      @MeasurableSet.iInter _ _ (mProd d t) _ _ fun c₃ ↦
      @MeasurableSet.iInter _ _ (mProd d t) _ _ fun q₁ ↦
      @MeasurableSet.iInter _ _ (mProd d t) _ _ fun q₂ ↦
      @MeasurableSet.iInter _ _ (mProd d t) _ _ fun q₃ ↦ ?_
    by_cases hdom : ∀ x, (q₁ : ℝ) * testFnEval c₁ x + (q₂ : ℝ) * testFnEval c₂ x ≤
        (q₃ : ℝ) * testFnEval c₃ x
    · have heq : (⋂ (_ : ∀ x, (q₁ : ℝ) * testFnEval c₁ x + (q₂ : ℝ) * testFnEval c₂ x ≤
          (q₃ : ℝ) * testFnEval c₃ x),
          {p : ℝ≥0 × PathSpace d | (q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 +
            (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2 ≤
            (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2}) =
          {p : ℝ≥0 × PathSpace d | (q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 +
            (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2 ≤
            (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2} := by
        ext p; simp [hdom]
      rw [heq]
      have hmL : @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
          (fun p ↦ (q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 +
            (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2) :=
        ((measurable_evalTest_min_prod c₁ t).const_mul (q₁ : ℝ)).add
          ((measurable_evalTest_min_prod c₂ t).const_mul (q₂ : ℝ))
      have hmR : @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
          (fun p ↦ (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2) :=
        (measurable_evalTest_min_prod c₃ t).const_mul (q₃ : ℝ)
      have hpre : {p : ℝ≥0 × PathSpace d | (q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 +
            (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2 ≤
            (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2} =
          (fun p ↦ (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2 -
            ((q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 +
              (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2)) ⁻¹' Set.Ici 0 := by
        ext p; simp [sub_nonneg]
      rw [hpre]
      exact (hmR.sub hmL) measurableSet_Ici
    · have heq : (⋂ (_ : ∀ x, (q₁ : ℝ) * testFnEval c₁ x + (q₂ : ℝ) * testFnEval c₂ x ≤
          (q₃ : ℝ) * testFnEval c₃ x),
          {p : ℝ≥0 × PathSpace d | (q₁ : ℝ) * evalTest c₁ (min p.1 t) p.2 +
            (q₂ : ℝ) * evalTest c₂ (min p.1 t) p.2 ≤
            (q₃ : ℝ) * evalTest c₃ (min p.1 t) p.2}) = Set.univ := by
        ext p; simp [hdom]
      rw [heq]
      exact @MeasurableSet.univ _ (mProd d t)
  have h2 : @MeasurableSet (ℝ≥0 × PathSpace d) (mProd d t)
      {p : ℝ≥0 × PathSpace d | ∀ k : ℕ, ∃ R : ℕ,
        evalTest (.cutoff R) (min p.1 t) p.2 ≤ 1 / ((k : ℝ) + 1)} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine @MeasurableSet.iInter _ _ (mProd d t) _ _ fun k ↦
      @MeasurableSet.iUnion _ _ (mProd d t) _ _ fun R ↦ ?_
    exact (measurable_evalTest_min_prod (.cutoff R) t) measurableSet_Iic
  exact @MeasurableSet.inter _ (mProd d t) _ _ h1 h2

private lemma measurable_integral_cc_pathMeasure_prod {d : ℕ} (t : ℝ≥0)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
      (fun p ↦ ∫ x, f x ∂(pathMeasure (min p.1 t) p.2)) := by
  let S : Set (ℝ≥0 × PathSpace d) := {p | IsGoodAt (min p.1 t) p.2}
  have hS : @MeasurableSet (ℝ≥0 × PathSpace d) (mProd d t) S := measurableSet_isGoodAt_prod t
  let g : ℕ → ℝ≥0 × PathSpace d → ℝ := fun k ↦
    S.indicator (fun p ↦ evalTest (.gauss (ccApproxSeq f k)) (min p.1 t) p.2)
  have hg_meas : ∀ k, @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _ (g k) := fun k ↦
    (measurable_evalTest_min_prod (.gauss (ccApproxSeq f k)) t).indicator hS
  refine @measurable_of_tendsto_metrizable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _ _ _ _ g _
    hg_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : IsGoodAt (min p.1 t) p.2
  · have hmem : p ∈ S := hp
    rw [hp.integral_cc_pathMeasure f]
    simpa only [g, Set.indicator_of_mem hmem] using hp.tendsto_pathFunVal f
  · have hmem : p ∉ S := hp
    rw [pathMeasure_of_not_isGoodAt hp, integral_zero_measure]
    simpa only [g, Set.indicator_of_notMem hmem] using tendsto_const_nhds

/-- Every open set `U ⊆ ℝ^d` admits an increasing sequence `φ : ℕ → C_c(ℝ^d, ℝ)` whose integrals
converge monotonically up to `ν U` for every finite Borel measure `ν`. -/
private lemma exists_cc_seq_measure_open_eq_iSup {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    ∃ φ : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ),
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))), IsFiniteMeasure ν →
        ν U = ⨆ n : ℕ, ENNReal.ofReal (∫ x, φ n x ∂ν) := by
  by_cases hUc : Uᶜ = ∅
  · have hUuniv : U = Set.univ := Set.compl_empty_iff.mp hUc
    let φ : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ) := fun n ↦
      oneSubRadialCutoffCc (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    refine ⟨φ, fun ν _ ↦ ?_⟩
    rw [hUuniv]
    have hmon : Monotone (fun n x ↦ ENNReal.ofReal (φ n x)) := fun n₁ n₂ hle x ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [φ, oneSubRadialCutoffCc_apply]
      linarith [covRadialCutoff_anti (show (0 : ℝ) < (n₁ : ℝ) + 1 by positivity)
        (show (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hle 1) x]
    have hsup : ∀ x : EuclideanSpace ℝ (Fin d), (⨆ n : ℕ, ENNReal.ofReal (φ n x)) = 1 := fun x ↦ by
      refine le_antisymm (iSup_le fun n ↦ (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one)
        ?_
      · simp only [φ, oneSubRadialCutoffCc_apply]
        linarith [covRadialCutoff_nonneg ((n : ℝ) + 1) x]
      · set n := Nat.ceil (2 * ‖x‖)
        refine le_iSup_of_le n ?_
        have hzero : covRadialCutoff ((n : ℝ) + 1) x = 0 :=
          covRadialCutoff_eq_zero_of_norm_le (by positivity) (by linarith [Nat.le_ceil (2 * ‖x‖)])
        simp [φ, oneSubRadialCutoffCc_apply, hzero]
    have h1 : ν Set.univ = ∫⁻ x, (1 : ℝ≥0∞) ∂ν := by simp
    have h2 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) =
        fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (φ n x) := by ext x; exact (hsup x).symm
    rw [h1, h2, lintegral_iSup (f := fun n x ↦ ENNReal.ofReal (φ n x))
      (fun n ↦ ENNReal.continuous_ofReal.measurable.comp (φ n).continuous.measurable) hmon]
    refine iSup_congr fun n ↦ ?_
    have hint : Integrable (fun x ↦ φ n x) ν :=
      (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
    have hnn : ∀ x, 0 ≤ φ n x := fun x ↦ by
      simp only [φ, oneSubRadialCutoffCc_apply]; linarith [covRadialCutoff_le_one ((n : ℝ) + 1) x]
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    let φ : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ) := fun n ↦
      ⟨⟨fun x ↦ min (1 : ℝ) (((n : ℝ) + 1) * Metric.infDist x Uᶜ) *
          (1 - covRadialCutoff ((n : ℝ) + 1) x),
        (continuous_const.min (continuous_const.mul
          (Metric.continuous_infDist_pt Uᶜ))).mul
          (continuous_const.sub (contDiff_radialCutoff (n := 0) ((n : ℝ) + 1)).continuous)⟩,
        (hasCompactSupport_one_sub_radialCutoff (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
          ).mul_left⟩
    refine ⟨φ, fun ν _ ↦ ?_⟩
    have hφ_nn : ∀ n x, 0 ≤ φ n x := fun n x ↦
      mul_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))
        (sub_nonneg.mpr (covRadialCutoff_le_one ((n : ℝ) + 1) x))
    have hφ_le1 : ∀ n x, φ n x ≤ 1 := fun n x ↦
      (mul_le_mul (min_le_left _ _) (by linarith [covRadialCutoff_nonneg ((n : ℝ) + 1) x])
        (sub_nonneg.mpr (covRadialCutoff_le_one _ x)) zero_le_one).trans_eq (mul_one _)
    have hmon : Monotone (fun n x ↦ ENNReal.ofReal (φ n x)) := fun n₁ n₂ hle x ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hcast : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
      have h1 : min (1 : ℝ) (((n₁ : ℝ) + 1) * Metric.infDist x Uᶜ) ≤
          min (1 : ℝ) (((n₂ : ℝ) + 1) * Metric.infDist x Uᶜ) :=
        min_le_min le_rfl (mul_le_mul_of_nonneg_right hcast Metric.infDist_nonneg)
      have h2 : 1 - covRadialCutoff ((n₁ : ℝ) + 1) x ≤ 1 - covRadialCutoff ((n₂ : ℝ) + 1) x := by
        linarith [covRadialCutoff_anti (show (0 : ℝ) < (n₁ : ℝ) + 1 by positivity) hcast x]
      exact mul_le_mul h1 h2 (sub_nonneg.mpr (covRadialCutoff_le_one _ x))
        (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))
    have hsup : ∀ x : EuclideanSpace ℝ (Fin d),
        (⨆ n : ℕ, ENNReal.ofReal (φ n x)) = U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        refine le_antisymm (iSup_le fun n ↦
          (ENNReal.ofReal_le_ofReal (hφ_le1 n x)).trans_eq ENNReal.ofReal_one) ?_
        have hdist_pos : 0 < Metric.infDist x Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hx)
        set n := max (Nat.ceil (1 / Metric.infDist x Uᶜ)) (Nat.ceil (2 * ‖x‖))
        refine le_iSup_of_le n ?_
        have h1 : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x Uᶜ := by
          have hn1 : 1 / Metric.infDist x Uᶜ ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
          have hle := (div_le_iff₀ hdist_pos).mp hn1
          nlinarith
        have hn2 : 2 * ‖x‖ ≤ (n : ℝ) :=
          (Nat.le_ceil (2 * ‖x‖)).trans
            (by exact_mod_cast le_max_right (Nat.ceil (1 / Metric.infDist x Uᶜ)) _)
        have h2 : covRadialCutoff ((n : ℝ) + 1) x = 0 :=
          covRadialCutoff_eq_zero_of_norm_le (by positivity) (by linarith)
        have hval : φ n x = 1 := by
          simp only [φ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
            min_eq_left h1, h2, sub_zero, mul_one]
        rw [hval, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hx]
        refine le_antisymm (iSup_le fun n ↦ ?_) zero_le
        have hd0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
        have hval : φ n x = 0 := by
          simp only [φ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hd0,
            mul_zero, min_eq_right zero_le_one, zero_mul]
        rw [hval, ENNReal.ofReal_zero]
    have h1 : ν U = ∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ν := by
      rw [lintegral_indicator hU.measurableSet, lintegral_const, one_mul,
        Measure.restrict_apply_univ]
    have h2 : U.indicator (fun _ ↦ (1 : ℝ≥0∞)) = fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (φ n x) := by
      ext x; exact (hsup x).symm
    rw [h1, h2, lintegral_iSup (f := fun n x ↦ ENNReal.ofReal (φ n x))
      (fun n ↦ ENNReal.continuous_ofReal.measurable.comp (φ n).continuous.measurable) hmon]
    refine iSup_congr fun n ↦ ?_
    have hint : Integrable (fun x ↦ φ n x) ν :=
      (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hφ_nn n))).symm

/-- Joint measurability of `(s, ω) ↦ pathMeasure (min s t) ω` with respect to `mProd d t`. -/
lemma measurable_pathMeasure_min_prod {d : ℕ} (t : ℝ≥0) :
    @Measurable (ℝ≥0 × PathSpace d) (Measure (EuclideanSpace ℝ (Fin d))) (mProd d t) _
      (fun p ↦ pathMeasure (min p.1 t) p.2) := by
  have hopen : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U →
      @Measurable (ℝ≥0 × PathSpace d) ℝ≥0∞ (mProd d t) _
        (fun p ↦ pathMeasure (min p.1 t) p.2 U) := fun U hU ↦ by
    obtain ⟨φ, hφ⟩ := exists_cc_seq_measure_open_eq_iSup hU
    have heq : (fun p : ℝ≥0 × PathSpace d ↦ pathMeasure (min p.1 t) p.2 U) =
        fun p ↦ ⨆ n : ℕ, ENNReal.ofReal (∫ x, φ n x ∂(pathMeasure (min p.1 t) p.2)) := by
      ext p; exact hφ _ (isFiniteMeasure_pathMeasure (min p.1 t) p.2)
    rw [heq]
    let _ : MeasurableSpace (ℝ≥0 × PathSpace d) := mProd d t
    exact Measurable.iSup fun n ↦
      ENNReal.continuous_ofReal.measurable.comp (measurable_integral_cc_pathMeasure_prod t (φ n))
  let _ : MeasurableSpace (ℝ≥0 × PathSpace d) := mProd d t
  exact Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen hopen
    (hopen Set.univ isOpen_univ)

/-- Joint kernel packaging `(s, ω) ↦ pathMeasure (min s t) ω` on `ℝ≥0 × PathSpace d`. -/
private noncomputable def pathKernelProd {d : ℕ} (t : ℝ≥0) :
    @Kernel (ℝ≥0 × PathSpace d) (EuclideanSpace ℝ (Fin d)) (mProd d t) _ :=
  @Kernel.mk (ℝ≥0 × PathSpace d) (EuclideanSpace ℝ (Fin d)) (mProd d t) _
    (fun p ↦ pathMeasure (min p.1 t) p.2) (measurable_pathMeasure_min_prod t)

/-- Joint strong measurability of `(s, ω) ↦ measurePairing f (pathMeasure (min s t) ω)` with
respect to `mProd d t` for every Borel measurable `f : ℝ^d → ℝ`. -/
lemma stronglyMeasurable_measurePairing_min_prod {d : ℕ} (t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    @StronglyMeasurable (ℝ≥0 × PathSpace d) ℝ _ (mProd d t)
      (fun p ↦ measurePairing f (pathMeasure (min p.1 t) p.2)) :=
  @StronglyMeasurable.integral_kernel (ℝ≥0 × PathSpace d) (EuclideanSpace ℝ (Fin d))
    (mProd d t) _ (pathKernelProd t) ℝ _ _ f hf.stronglyMeasurable

/-- Finite covariance-mode sum identity for a finite Borel measure `ν` and bounded measurable
`f`. -/
theorem cov_mode_sum_eq_double_integral {d : ℕ}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ m, Continuous (h m))
    (htrunc : ∀ N x y, |∑ m ∈ Finset.range N, h m x * h m y| ≤ C_g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M_f : ℝ} (hMf : ∀ x, |f x| ≤ M_f) (N : ℕ) :
    ∑ m ∈ Finset.range N, (measurePairing (fun x ↦ h m x * f x) ν) ^ 2 =
      ∫ x, (∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν) ∂ν := by
  have hm_bdd : ∀ m x, |h m x| ≤ Real.sqrt C_g := fun m x ↦ by
    have hsq : (h m x) ^ 2 ≤ C_g := by
      have h1 : (h m x) ^ 2 ≤ ∑ k ∈ Finset.range (m + 1), h k x * h k x := by
        have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
        simpa [sq] using Finset.single_le_sum (f := fun k ↦ h k x * h k x)
          (fun k _ ↦ mul_self_nonneg (h k x)) hmem
      have h2 := le_trans (le_abs_self _) (htrunc (m + 1) x x)
      exact h1.trans h2
    calc |h m x| = Real.sqrt ((h m x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt C_g := Real.sqrt_le_sqrt hsq
  have hint_mf : ∀ m, Integrable (fun x ↦ h m x * f x) ν := fun m ↦
    Integrable.of_bound ((hh_cont m).measurable.mul hf_meas).aestronglyMeasurable
      (Real.sqrt C_g * M_f) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hm_bdd m x) (hMf x) (abs_nonneg _) (Real.sqrt_nonneg _))
  have hterm : ∀ m : ℕ, (measurePairing (fun x ↦ h m x * f x) ν) ^ 2 =
      ∫ x, (∫ y, (h m x * h m y) * f x * f y ∂ν) ∂ν := fun m ↦ by
    rw [sq, measurePairing_apply]
    calc (∫ x, h m x * f x ∂ν) * (∫ y, h m y * f y ∂ν)
        = ∫ x, (h m x * f x) * (∫ y, h m y * f y ∂ν) ∂ν := (integral_mul_const _ _).symm
      _ = ∫ x, (∫ y, (h m x * f x) * (h m y * f y) ∂ν) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ (integral_const_mul _ _).symm)
      _ = ∫ x, (∫ y, (h m x * h m y) * f x * f y ∂ν) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun x ↦
            integral_congr_ae (ae_of_all _ fun y ↦ ?_))
          ring
  simp_rw [hterm]
  have hint_outer : ∀ m ∈ Finset.range N,
      Integrable (fun x ↦ ∫ y, (h m x * h m y) * f x * f y ∂ν) ν := fun m _ ↦ by
    have hrew : (fun x ↦ ∫ y, (h m x * h m y) * f x * f y ∂ν) =
        fun x ↦ (h m x * f x) * (∫ y, h m y * f y ∂ν) := by
      ext x
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [hrew]
    exact (hint_mf m).mul_const _
  rw [← integral_finsetSum _ hint_outer]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hint_inner : ∀ m ∈ Finset.range N,
      Integrable (fun y ↦ (h m x * h m y) * f x * f y) ν := fun m _ ↦ by
    have hrew : (fun y ↦ (h m x * h m y) * f x * f y) =
        fun y ↦ (h m x * f x) * (h m y * f y) := by ext y; ring
    rw [hrew]
    exact (hint_mf m).const_mul _
  rw [← integral_finsetSum _ hint_inner]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Finset.sum_mul, Finset.sum_mul]

/-- Covariance mode expansion of the bilinear pairing `∫∫ g(x, y) f(x) f(y) dν(y) dν(x)` for any
finite Borel measure `ν` and bounded Borel measurable `f`. -/
theorem tendsto_cov_mode_sum_measurePairing {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hCg_nn : 0 ≤ C_g)
    (hh_cont : ∀ m, Continuous (h m))
    (htrunc : ∀ N x y, |∑ m ∈ Finset.range N, h m x * h m y| ≤ C_g)
    (hlim_g : ∀ x y, Tendsto (fun N ↦ ∑ m ∈ Finset.range N, h m x * h m y) atTop (𝓝 (g (x, y))))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M_f : ℝ} (hMf_nn : 0 ≤ M_f) (hMf : ∀ x, |f x| ≤ M_f) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, (measurePairing (fun x ↦ h m x * f x) ν) ^ 2)
      atTop (𝓝 (∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν)) := by
  have hm_bdd : ∀ m x, |h m x| ≤ Real.sqrt C_g := fun m x ↦ by
    have hsq : (h m x) ^ 2 ≤ C_g := by
      have h1 : (h m x) ^ 2 ≤ ∑ k ∈ Finset.range (m + 1), h k x * h k x := by
        have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
        simpa [sq] using Finset.single_le_sum (f := fun k ↦ h k x * h k x)
          (fun k _ ↦ mul_self_nonneg (h k x)) hmem
      have h2 := le_trans (le_abs_self _) (htrunc (m + 1) x x)
      exact h1.trans h2
    calc |h m x| = Real.sqrt ((h m x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt C_g := Real.sqrt_le_sqrt hsq
  have hint_mf : ∀ m, Integrable (fun x ↦ h m x * f x) ν := fun m ↦
    Integrable.of_bound ((hh_cont m).measurable.mul hf_meas).aestronglyMeasurable
      (Real.sqrt C_g * M_f) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hm_bdd m x) (hMf x) (abs_nonneg _) (Real.sqrt_nonneg _))
  have hsum_eq : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (measurePairing (fun x ↦ h m x * f x) ν) ^ 2 =
        ∫ x, (∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν) ∂ν :=
    cov_mode_sum_eq_double_integral hh_cont htrunc ν hf_meas hMf
  simp_rw [hsum_eq]
  have hinner_meas : ∀ N,
      Measurable (fun x ↦ ∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν) := fun N ↦ by
    have hrew : (fun x ↦ ∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν) =
        fun x ↦ ∑ m ∈ Finset.range N, (h m x * f x) * (∫ y, h m y * f y ∂ν) := by
      ext x
      have hint_in : ∀ m ∈ Finset.range N,
          Integrable (fun y ↦ (h m x * f x) * (h m y * f y)) ν := fun m _ ↦
        (hint_mf m).const_mul _
      have hsum_y : (fun y ↦ (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y) =
          fun y ↦ ∑ m ∈ Finset.range N, (h m x * f x) * (h m y * f y) := by
        ext y
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum_y, integral_finsetSum _ hint_in]
      exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    rw [hrew]
    exact Finset.measurable_sum _ fun m _ ↦
      ((hh_cont m).measurable.mul hf_meas).mul measurable_const
  have hinner_tend : ∀ x,
      Tendsto (fun N ↦ ∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν)
        atTop (𝓝 (∫ y, g (x, y) * f x * f y ∂ν)) := fun x ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M_f ^ 2)
      (fun N ↦ ?_) (integrable_const _) (fun N ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ ((hlim_g x y).mul_const (f x)).mul_const (f y))
    · have hmeas_y : Measurable (fun y ↦ (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y) :=
        ((Finset.measurable_sum _ fun m _ ↦
          measurable_const.mul (hh_cont m).measurable).mul measurable_const).mul hf_meas
      exact hmeas_y.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
      calc |∑ m ∈ Finset.range N, h m x * h m y| * |f x| * |f y|
          ≤ (C_g * M_f) * M_f :=
            mul_le_mul (mul_le_mul (htrunc N x y) (hMf x) (abs_nonneg _) hCg_nn) (hMf y)
              (abs_nonneg _) (mul_nonneg hCg_nn hMf_nn)
        _ = C_g * (M_f * M_f) := by ring
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_g * M_f ^ 2 * ν.real Set.univ)
    (fun N ↦ (hinner_meas N).aestronglyMeasurable) (integrable_const _)
    (fun N ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hinner_tend)
  rw [Real.norm_eq_abs]
  have hint_y : Integrable (fun y ↦ (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y) ν :=
    Integrable.of_bound
      ((((Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul (hh_cont m).measurable).mul measurable_const).mul hf_meas)
        ).aestronglyMeasurable
      (C_g * M_f ^ 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
        exact (mul_le_mul (mul_le_mul (htrunc N x y) (hMf x) (abs_nonneg _) hCg_nn) (hMf y)
          (abs_nonneg _) (mul_nonneg hCg_nn hMf_nn)).trans_eq (by ring))
  calc |∫ y, (∑ m ∈ Finset.range N, h m x * h m y) * f x * f y ∂ν|
      ≤ ∫ y, |(∑ m ∈ Finset.range N, h m x * h m y) * f x * f y| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _y, C_g * M_f ^ 2 ∂ν := integral_mono hint_y.abs (integrable_const _) fun y ↦ by
        rw [abs_mul, abs_mul, sq]
        exact (mul_le_mul (mul_le_mul (htrunc N x y) (hMf x) (abs_nonneg _) hCg_nn) (hMf y)
          (abs_nonneg _) (mul_nonneg hCg_nn hMf_nn)).trans_eq (by ring)
    _ = C_g * M_f ^ 2 * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- `superprocessTestMartingale pathMeasure f` is strongly adapted to `pathFiltration d` for
every `IsBoundedC2 f`. -/
theorem stronglyAdapted_superprocessTestMartingale {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) :
    StronglyAdapted (pathFiltration d) (superprocessTestMartingale pathMeasure f) := fun t ↦ by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hm_t : StronglyMeasurable[pathFiltration d t]
      (fun ω ↦ measurePairing f (pathMeasure t ω)) :=
    (adapted_measurePairing_pathMeasure hf.continuous.measurable t).stronglyMeasurable
  have hm_0 : StronglyMeasurable[pathFiltration d t]
      (fun ω ↦ measurePairing f (pathMeasure 0 ω)) :=
    ((adapted_measurePairing_pathMeasure hf.continuous.measurable 0).mono
      ((pathFiltration d).mono bot_le) le_rfl).stronglyMeasurable
  have hprod : @StronglyMeasurable (ℝ≥0 × PathSpace d) ℝ _ (mProd d t)
      (fun p ↦ measurePairing (Δ f) (pathMeasure (min p.1 t) p.2)) :=
    stronglyMeasurable_measurePairing_min_prod t hf.1.continuous_laplacian.measurable
  have hint_m : StronglyMeasurable[pathFiltration d t]
      (fun ω ↦ ∫ s, measurePairing (Δ f) (pathMeasure (min s t) ω)
        ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))) :=
    @StronglyMeasurable.integral_prod_left' ℝ≥0 (PathSpace d) ℝ inferInstance
      (pathFiltration d t) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) _ _ _ _ hprod
  have hdef : superprocessTestMartingale pathMeasure f t =
      fun ω ↦ (measurePairing f (pathMeasure t ω) - measurePairing f (pathMeasure 0 ω)) -
        ∫ s, measurePairing (Δ f) (pathMeasure (min s t) ω)
          ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
    ext ω
    rw [superprocessTestMartingale_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
  rw [hdef]
  exact (hm_t.sub hm_0).sub hint_m

/-- `superprocessQuadVar g pathMeasure f` is strongly adapted to `pathFiltration d` for every
admissible covariance kernel `g` and `IsBoundedC2 f`. -/
theorem stronglyAdapted_superprocessQuadVar {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) :
    StronglyAdapted (pathFiltration d) (superprocessQuadVar g pathMeasure f) := fun t ↦ by
  obtain ⟨C_g, h, hCg_nn, _, hh_cont, _, htrunc, hlim_g, _, _⟩ := exists_covariance_modes hg
  obtain ⟨M_f, hMf⟩ := hf.2.1
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hsq_prod : @StronglyMeasurable (ℝ≥0 × PathSpace d) ℝ _ (mProd d t)
      (fun p ↦ measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure (min p.1 t) p.2)) :=
    stronglyMeasurable_measurePairing_min_prod t (hf.continuous.pow 2).measurable
  have hcov_prod : @StronglyMeasurable (ℝ≥0 × PathSpace d) ℝ _ (mProd d t)
      (fun p ↦ ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min p.1 t) p.2))
        ∂(pathMeasure (min p.1 t) p.2)) := by
    have hm_sum : ∀ N : ℕ, @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
        (fun p ↦ ∑ m ∈ Finset.range N,
          (measurePairing (fun x ↦ h m x * f x) (pathMeasure (min p.1 t) p.2)) ^ 2) := fun N ↦ by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact @measurable_const _ _ _ (mProd d t) _
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (((stronglyMeasurable_measurePairing_min_prod t
          ((hh_cont n).measurable.mul hf.continuous.measurable)).measurable).pow_const 2)
    have hmeas_cov : @Measurable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _
        (fun p ↦ ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min p.1 t) p.2))
          ∂(pathMeasure (min p.1 t) p.2)) :=
      @measurable_of_tendsto_metrizable (ℝ≥0 × PathSpace d) ℝ (mProd d t) _ _ _ _
        (fun N p ↦ ∑ m ∈ Finset.range N,
          (measurePairing (fun x ↦ h m x * f x) (pathMeasure (min p.1 t) p.2)) ^ 2) _
        hm_sum
        (tendsto_pi_nhds.mpr fun p ↦ by
          have : IsFiniteMeasure (pathMeasure (min p.1 t) p.2) :=
            isFiniteMeasure_pathMeasure (min p.1 t) p.2
          exact tendsto_cov_mode_sum_measurePairing hCg_nn hh_cont htrunc hlim_g
            (pathMeasure (min p.1 t) p.2) hf.continuous.measurable hMf_nn hMf)
    exact hmeas_cov.stronglyMeasurable
  have hint_m : StronglyMeasurable[pathFiltration d t]
      (fun ω ↦ ∫ s, (measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure (min s t) ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min s t) ω))
          ∂(pathMeasure (min s t) ω))
        ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))) :=
    @StronglyMeasurable.integral_prod_left' ℝ≥0 (PathSpace d) ℝ inferInstance
      (pathFiltration d t) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) _ _ _ _
      (hsq_prod.add hcov_prod)
  have hcongr : superprocessQuadVar g pathMeasure f t =
      fun ω ↦ ∫ s, (measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure (min s t) ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min s t) ω))
          ∂(pathMeasure (min s t) ω))
        ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
    ext ω
    rw [superprocessQuadVar_def]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
  rw [hcongr]
  exact hint_m

end JointMeasurability

/-! ### 3. Path-Space Dominating Function, `MemLp 2`, and `Integrable` -/

section PathDomination

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- Uniform `P`-integrable dominating observable at horizon `t : ℝ≥0` controlling squared
martingales and quadratic variations for any uniformly bounded `C^2_b` test family. -/
noncomputable def pathMassDom {d : ℕ} (t : ℝ≥0) (ω : PathSpace d) : ℝ :=
  1 + (evalTest .constOne t ω) ^ 4 + (evalTest .constOne 0 ω) ^ 4 +
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume

lemma pathMassDom_nonneg {d : ℕ} (t : ℝ≥0) (ω : PathSpace d) : 0 ≤ pathMassDom t ω := by
  unfold pathMassDom
  have h1 : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume :=
    integral_nonneg fun _ ↦ by positivity
  positivity

/-- `pathMassDom t` is `P`-integrable for every `t : ℝ≥0`. -/
theorem integrable_pathMassDom {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ) (t : ℝ≥0) :
    Integrable (pathMassDom t) P := by
  have : IsProbabilityMeasure P := hlim.1
  set T : ℕ := Nat.floor (t : ℝ)
  have htT : (t : ℝ) ≤ (T : ℝ) + 1 := (Nat.lt_floor_add_one (t : ℝ)).le
  obtain ⟨B, hB_nn, hB⟩ := exists_integral_evalTest_pow_four_le hsum htrunc hlim .constOne T
  have h1 : Integrable (fun _ : PathSpace d ↦ (1 : ℝ)) P := integrable_const 1
  have ht4 : Integrable (fun ω ↦ (evalTest .constOne t ω) ^ 4) P := (hB t htT).1
  have h04 : Integrable (fun ω ↦ (evalTest .constOne 0 ω) ^ 4) P := (hB 0 (by positivity)).1
  have hfin_t : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let F : ℝ≥0 × PathSpace d → ℝ := fun p ↦ (evalTest .constOne (min p.1 t) p.2) ^ 4
  have hF_meas : Measurable F := by
    have hprod_le : mProd d t ≤ (inferInstance : MeasurableSpace (ℝ≥0 × PathSpace d)) :=
      sup_le_sup (MeasurableSpace.comap_mono le_rfl)
        (MeasurableSpace.comap_mono ((pathFiltration d).le t))
    exact ((measurable_evalTest_min_prod .constOne t).pow_const 4).mono hprod_le le_rfl
  have hF_int : Integrable F ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod P) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    calc ∫⁻ s, (∫⁻ ω, ‖F (s, ω)‖ₑ ∂P) ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))
        ≤ ∫⁻ _s, ENNReal.ofReal B ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
          refine lintegral_mono fun s ↦ ?_
          have hsT : ((min s t : ℝ≥0) : ℝ) ≤ (T : ℝ) + 1 :=
            (NNReal.coe_le_coe.mpr (min_le_right s t)).trans htT
          have hint_s := (hB (min s t) hsT).1
          have hbd_s := (hB (min s t) hsT).2
          have hnn_s : ∀ ω, 0 ≤ F (s, ω) := fun ω ↦ by dsimp only [F]; positivity
          have hl_eq : ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P = ENNReal.ofReal (∫ ω, F (s, ω) ∂P) := by
            have heq : (fun ω ↦ ‖F (s, ω)‖ₑ) = fun ω ↦ ENNReal.ofReal (F (s, ω)) := by
              ext ω; exact Real.eNorm_eq_ofReal (hnn_s ω)
            rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ hnn_s)]
          rw [hl_eq]
          exact ENNReal.ofReal_le_ofReal hbd_s
      _ = ENNReal.ofReal B * (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) Set.univ :=
          lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint_time : Integrable
      (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume) P := by
    have hcongr : (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume) =
        fun ω ↦ ∫ s, F (s, ω) ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
      ext ω
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [F]; rw [min_eq_left hs.2]
    rw [hcongr]
    exact hF_int.integral_prod_right
  exact ((h1.add ht4).add h04).add hint_time

/-- Pointwise bound for `∫∫ g(x, y) f(x) f(y) dν dν` in terms of `C_g`, `M_f`, and total mass. -/
lemma abs_double_integral_cov_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M_f : ℝ} (hMf_nn : 0 ≤ M_f) (hMf : ∀ x, |f x| ≤ M_f) :
    |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν| ≤ C_g * M_f ^ 2 * (ν.real Set.univ) ^ 2 := by
  have hinner_bd : ∀ x, |∫ y, g (x, y) * f x * f y ∂ν| ≤ C_g * M_f ^ 2 * ν.real Set.univ :=
    fun x ↦ by
      have hm_y : Measurable (fun y ↦ g (x, y) * f x * f y) :=
        ((hg_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
          measurable_const).mul hf_meas
      have hint_y : Integrable (fun y ↦ g (x, y) * f x * f y) ν :=
        Integrable.of_bound hm_y.aestronglyMeasurable (C_g * M_f ^ 2) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
          exact (mul_le_mul (mul_le_mul (hg_bdd (x, y)) (hMf x) (abs_nonneg _) hCg_nn) (hMf y)
            (abs_nonneg _) (mul_nonneg hCg_nn hMf_nn)).trans_eq (by ring))
      calc |∫ y, g (x, y) * f x * f y ∂ν|
          ≤ ∫ y, |g (x, y) * f x * f y| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _y, C_g * M_f ^ 2 ∂ν := integral_mono hint_y.abs (integrable_const _) fun y ↦ by
            rw [abs_mul, abs_mul, sq]
            exact (mul_le_mul (mul_le_mul (hg_bdd (x, y)) (hMf x) (abs_nonneg _) hCg_nn) (hMf y)
              (abs_nonneg _) (mul_nonneg hCg_nn hMf_nn)).trans_eq (by ring)
        _ = C_g * M_f ^ 2 * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hint_outer : Integrable (fun x ↦ ∫ y, g (x, y) * f x * f y ∂ν) ν := by
    have hprod_m : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ g (p.1, p.2) * f p.1 * f p.2) :=
      ((hg_cont.measurable.mul (hf_meas.comp measurable_fst)).mul
        (hf_meas.comp measurable_snd)).stronglyMeasurable
    exact Integrable.of_bound hprod_m.integral_prod_right'.aestronglyMeasurable
      (C_g * M_f ^ 2 * ν.real Set.univ) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hinner_bd x)
  calc |∫ x, (∫ y, g (x, y) * f x * f y ∂ν) ∂ν|
      ≤ ∫ x, |∫ y, g (x, y) * f x * f y ∂ν| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _x, C_g * M_f ^ 2 * ν.real Set.univ ∂ν :=
        integral_mono hint_outer.abs (integrable_const _) hinner_bd
    _ = C_g * M_f ^ 2 * (ν.real Set.univ) ^ 2 := by
        rw [integral_const, smul_eq_mul]; ring

/-- On any path `ω` where `s ↦ evalTest .constOne s ω` is continuous, the squared martingale
functional `(superprocessTestMartingale pathMeasure f t ω)^2` is bounded by an explicit multiple
of `pathMassDom t ω` depending only on `t`, `M_f`, and `M_Δ`. -/
lemma superprocessTestMartingale_sq_le_pathMassDom {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M_f M_Δ : ℝ} (hMf_nn : 0 ≤ M_f) (hMΔ_nn : 0 ≤ M_Δ)
    (hMf : ∀ x, |f x| ≤ M_f) (hMΔ : ∀ x, |Δ f x| ≤ M_Δ)
    (t : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun s : ℝ≥0 ↦ evalTest .constOne s ω)) :
    (superprocessTestMartingale pathMeasure f t ω) ^ 2 ≤
      3 * (2 * M_f ^ 2 + M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ))) * pathMassDom t ω := by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have h1 : |measurePairing f (pathMeasure t ω)| ≤ M_f * |evalTest .constOne t ω| :=
    measurePairing_pathMeasure_abs_le t ω hMf_nn hMf
  have h2 : |measurePairing f (pathMeasure 0 ω)| ≤ M_f * |evalTest .constOne 0 ω| :=
    measurePairing_pathMeasure_abs_le 0 ω hMf_nn hMf
  have h1_sq : (measurePairing f (pathMeasure t ω)) ^ 2 ≤
      M_f ^ 2 * (1 + (evalTest .constOne t ω) ^ 4) := by
    rw [← sq_abs]
    calc |measurePairing f (pathMeasure t ω)| ^ 2
        ≤ (M_f * |evalTest .constOne t ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M_f ^ 2 * (evalTest .constOne t ω) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ M_f ^ 2 * (1 + (evalTest .constOne t ω) ^ 4) :=
          mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four _) (sq_nonneg M_f)
  have h2_sq : (measurePairing f (pathMeasure 0 ω)) ^ 2 ≤
      M_f ^ 2 * (1 + (evalTest .constOne 0 ω) ^ 4) := by
    rw [← sq_abs]
    calc |measurePairing f (pathMeasure 0 ω)| ^ 2
        ≤ (M_f * |evalTest .constOne 0 ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = M_f ^ 2 * (evalTest .constOne 0 ω) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ M_f ^ 2 * (1 + (evalTest .constOne 0 ω) ^ 4) :=
          mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four _) (sq_nonneg M_f)
  have hcont_abs : IntegrableOn (fun s : ℝ≥0 ↦ |evalTest .constOne s ω|)
      (Set.Ioc 0 t) nnvolume :=
    (hcont.abs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcont_sq : IntegrableOn (fun s : ℝ≥0 ↦ (evalTest .constOne s ω) ^ 2)
      (Set.Ioc 0 t) nnvolume :=
    ((hcont.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcont_4 : IntegrableOn (fun s : ℝ≥0 ↦ (evalTest .constOne s ω) ^ 4)
      (Set.Ioc 0 t) nnvolume :=
    ((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hΔ_meas : Measurable (fun s : ℝ≥0 ↦ measurePairing (Δ f) (pathMeasure (min s t) ω)) := by
    have hm_prod := (stronglyMeasurable_measurePairing_min_prod t
      hf.1.continuous_laplacian.measurable).measurable
    have hm_mk : @Measurable ℝ≥0 (ℝ≥0 × PathSpace d) inferInstance (mProd d t)
        (fun s ↦ (s, ω)) :=
      @Measurable.prodMk ℝ≥0 inferInstance ℝ≥0 (PathSpace d) inferInstance (pathFiltration d t)
        _ _ measurable_id (@measurable_const _ _ _ inferInstance _)
    exact hm_prod.comp hm_mk
  have hΔ_int : IntegrableOn (fun s : ℝ≥0 ↦ measurePairing (Δ f) (pathMeasure s ω))
      (Set.Ioc 0 t) nnvolume := by
    have hcongr : Set.EqOn (fun s : ℝ≥0 ↦ measurePairing (Δ f) (pathMeasure (min s t) ω))
        (fun s : ℝ≥0 ↦ measurePairing (Δ f) (pathMeasure s ω)) (Set.Ioc 0 t) :=
      fun s hs ↦ by dsimp only; rw [min_eq_left hs.2]
    refine ((hcont_abs.const_mul M_Δ).mono'
      (hΔ_meas.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc hcongr))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_))
    rw [Real.norm_eq_abs]
    exact measurePairing_pathMeasure_abs_le s ω hMΔ_nn hMΔ
  have h3_abs : |∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume| ≤
      M_Δ * ∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume := by
    calc |∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume|
        ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, |measurePairing (Δ f) (pathMeasure s ω)| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, M_Δ * |evalTest .constOne s ω| ∂nnvolume :=
          integral_mono hΔ_int.abs (hcont_abs.const_mul M_Δ) fun s ↦
            measurePairing_pathMeasure_abs_le s ω hMΔ_nn hMΔ
      _ = M_Δ * ∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume :=
          integral_const_mul _ _
  have hcs := (abs_integral_mul_le_sqrt (ν := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t))
    (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ |evalTest .constOne s ω|)
    aestronglyMeasurable_const hcont.abs.aestronglyMeasurable
    (integrable_const _) (by simpa only [sq_abs] using hcont_sq.integrable)).2
  have hvol : ∫ _s in Set.Ioc (0 : ℝ≥0) t, (1 : ℝ) ^ 2 ∂nnvolume = (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
      ENNReal.coe_toReal, tsub_zero]
    ring
  have hI_sq : (∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 2 ∂nnvolume := by
    have hnn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hle : ∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume ≤
        Real.sqrt (t : ℝ) *
          Real.sqrt (∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 2 ∂nnvolume) := by
      simpa only [one_mul, abs_of_nonneg hnn, sq_abs, hvol] using hcs
    calc (∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume) ^ 2
        ≤ (Real.sqrt (t : ℝ) *
            Real.sqrt (∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 2 ∂nnvolume)) ^ 2 :=
          pow_le_pow_left₀ hnn hle 2
      _ = (t : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 2 ∂nnvolume := by
          rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg t),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hsq_to_4 : ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 2 ∂nnvolume ≤
      (t : ℝ) + ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume := by
    have h1_int : Integrable (fun _ : ℝ≥0 ↦ (1 : ℝ)) (nnvolume.restrict (Set.Ioc 0 t)) :=
      integrable_const 1
    calc ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 2 ∂nnvolume
        ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, (1 + (evalTest .constOne s ω) ^ 4) ∂nnvolume :=
          integral_mono hcont_sq.integrable (h1_int.add hcont_4.integrable)
            fun s ↦ sq_le_one_add_pow_four _
      _ = (t : ℝ) + ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume := by
          rw [integral_add h1_int hcont_4.integrable, setIntegral_const, smul_eq_mul,
            Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, mul_one, tsub_zero]
  have h3_sq : (∫ s in Set.Ioc (0 : ℝ≥0) t,
      measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume) ^ 2 ≤
      M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ) *
        ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume) := by
    rw [← sq_abs]
    calc |∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume| ^ 2
        ≤ (M_Δ * ∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h3_abs 2
      _ = M_Δ ^ 2 * (∫ s in Set.Ioc (0 : ℝ≥0) t, |evalTest .constOne s ω| ∂nnvolume) ^ 2 :=
          mul_pow _ _ 2
      _ ≤ M_Δ ^ 2 * ((t : ℝ) * ((t : ℝ) +
            ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume)) :=
          mul_le_mul_of_nonneg_left (hI_sq.trans (mul_le_mul_of_nonneg_left hsq_to_4 t.2))
            (sq_nonneg M_Δ)
      _ = M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ) *
            ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume) := by ring
  have htri3 : ∀ a b c : ℝ, (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
  have hI4_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume :=
    integral_nonneg fun _ ↦ by positivity
  have ht4_nn : 0 ≤ (evalTest .constOne t ω) ^ 4 := by positivity
  have h04_nn : 0 ≤ (evalTest .constOne 0 ω) ^ 4 := by positivity
  have hstep := htri3 (measurePairing f (pathMeasure t ω)) (measurePairing f (pathMeasure 0 ω))
    (∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume)
  have hcomb : (measurePairing f (pathMeasure t ω)) ^ 2 +
      (measurePairing f (pathMeasure 0 ω)) ^ 2 +
      (∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume) ^ 2 ≤
      (2 * M_f ^ 2 + M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ))) * pathMassDom t ω := by
    have hdom_ge1 : 1 ≤ pathMassDom t ω := by unfold pathMassDom; linarith
    have hdom_get : 1 + (evalTest .constOne t ω) ^ 4 ≤ pathMassDom t ω := by
      unfold pathMassDom; linarith
    have hdom_ge0 : 1 + (evalTest .constOne 0 ω) ^ 4 ≤ pathMassDom t ω := by
      unfold pathMassDom; linarith
    have hdom_geI : ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume ≤
        pathMassDom t ω := by unfold pathMassDom; linarith
    have hA : M_f ^ 2 * (1 + (evalTest .constOne t ω) ^ 4) ≤ M_f ^ 2 * pathMassDom t ω :=
      mul_le_mul_of_nonneg_left hdom_get (sq_nonneg M_f)
    have hB : M_f ^ 2 * (1 + (evalTest .constOne 0 ω) ^ 4) ≤ M_f ^ 2 * pathMassDom t ω :=
      mul_le_mul_of_nonneg_left hdom_ge0 (sq_nonneg M_f)
    have hC : M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ) *
        ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume) ≤
        M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ)) * pathMassDom t ω := by
      have hinner : (t : ℝ) ^ 2 + (t : ℝ) *
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume ≤
          ((t : ℝ) ^ 2 + (t : ℝ)) * pathMassDom t ω := by
        have ht2 := mul_le_mul_of_nonneg_left hdom_ge1 (sq_nonneg (t : ℝ))
        have htI := mul_le_mul_of_nonneg_left hdom_geI (NNReal.coe_nonneg t)
        linarith
      calc M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ) *
            ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume)
          ≤ M_Δ ^ 2 * (((t : ℝ) ^ 2 + (t : ℝ)) * pathMassDom t ω) :=
            mul_le_mul_of_nonneg_left hinner (sq_nonneg M_Δ)
        _ = M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ)) * pathMassDom t ω := by ring
    linarith
  change (measurePairing f (pathMeasure t ω) - measurePairing f (pathMeasure 0 ω) -
    ∫ s in Set.Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (pathMeasure s ω) ∂nnvolume) ^ 2 ≤ _
  linarith

/-- On any path `ω` where `s ↦ evalTest .constOne s ω` is continuous, the quadratic variation
`|superprocessQuadVar g pathMeasure f t ω|` is bounded by an explicit multiple of `pathMassDom t ω`
depending only on `t`, `C_g`, and `M_f`. -/
lemma abs_superprocessQuadVar_le_pathMassDom {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hg_bdd : ∀ p, |g p| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {M_f : ℝ} (hMf_nn : 0 ≤ M_f) (hMf : ∀ x, |f x| ≤ M_f)
    (t : ℝ≥0) {ω : PathSpace d}
    (hcont : Continuous (fun s : ℝ≥0 ↦ evalTest .constOne s ω)) :
    |superprocessQuadVar g pathMeasure f t ω| ≤
      2 * (1 + C_g) * M_f ^ 2 * ((t : ℝ) + 1) * pathMassDom t ω := by
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C_g', h, hCg'_nn, _, hh_cont, _, htrunc, hlim_g, _, _⟩ := exists_covariance_modes hg
  have hcont_4 : IntegrableOn (fun s : ℝ≥0 ↦ (evalTest .constOne s ω) ^ 4)
      (Set.Ioc 0 t) nnvolume :=
    ((hcont.pow 4).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdom_int : IntegrableOn
      (fun s : ℝ≥0 ↦ 2 * (1 + C_g) * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4))
      (Set.Ioc 0 t) nnvolume :=
    ((integrable_const (1 : ℝ)).add hcont_4).const_mul _
  have hpw : ∀ s : ℝ≥0,
      |measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω)| ≤
        2 * (1 + C_g) * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) := fun s ↦ by
    have : IsFiniteMeasure (pathMeasure s ω) := isFiniteMeasure_pathMeasure s ω
    have hsq_bd : |measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω)| ≤
        M_f ^ 2 * |evalTest .constOne s ω| :=
      measurePairing_pathMeasure_abs_le s ω (sq_nonneg M_f) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMf x) 2
    have hmass_bd : (pathMeasure s ω).real Set.univ ≤ |evalTest .constOne s ω| := by
      have h1 := measurePairing_pathMeasure_abs_le (f := fun _ ↦ (1 : ℝ)) s ω zero_le_one
        (fun _ ↦ by norm_num)
      have heq : measurePairing (fun _ ↦ (1 : ℝ)) (pathMeasure s ω) =
          (pathMeasure s ω).real Set.univ := by
        rw [measurePairing_apply, integral_const, smul_eq_mul, mul_one]
      rw [heq, one_mul, abs_of_nonneg measureReal_nonneg] at h1
      exact h1
    have hcov_bd : |∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω)| ≤
        C_g * M_f ^ 2 * (evalTest .constOne s ω) ^ 2 := by
      refine (abs_double_integral_cov_le hg.1 hCg_nn hg_bdd (pathMeasure s ω)
        hf.continuous.measurable hMf_nn hMf).trans ?_
      rw [← sq_abs (evalTest .constOne s ω)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ measureReal_nonneg hmass_bd 2) (by positivity)
    have ha1 : |evalTest .constOne s ω| ≤ 1 + (evalTest .constOne s ω) ^ 4 := by
      have h1 : |evalTest .constOne s ω| ≤ 1 + (evalTest .constOne s ω) ^ 2 := by
        nlinarith [sq_nonneg (|evalTest .constOne s ω| - 1), sq_abs (evalTest .constOne s ω)]
      have h2 := sq_le_one_add_pow_four (evalTest .constOne s ω)
      nlinarith [sq_nonneg (|evalTest .constOne s ω| - 1), sq_abs (evalTest .constOne s ω),
        sq_nonneg ((evalTest .constOne s ω) ^ 2 - 1)]
    have ha2 : (evalTest .constOne s ω) ^ 2 ≤ 1 + (evalTest .constOne s ω) ^ 4 :=
      sq_le_one_add_pow_four _
    calc |measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω)|
        ≤ |measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω)| +
          |∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω)| :=
          abs_add_le _ _
      _ ≤ M_f ^ 2 * |evalTest .constOne s ω| +
          C_g * M_f ^ 2 * (evalTest .constOne s ω) ^ 2 := add_le_add hsq_bd hcov_bd
      _ ≤ M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) +
          C_g * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) :=
          add_le_add (mul_le_mul_of_nonneg_left ha1 (sq_nonneg M_f))
            (mul_le_mul_of_nonneg_left ha2 (by positivity))
      _ ≤ 2 * (1 + C_g) * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) := by
          have hrew : M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) +
              C_g * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) =
              (1 + C_g) * (M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4)) := by ring
          have hrew2 : 2 * (1 + C_g) * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) =
              (2 * (1 + C_g)) * (M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4)) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm_mk : @Measurable ℝ≥0 (ℝ≥0 × PathSpace d) inferInstance (mProd d t)
      (fun s ↦ (s, ω)) :=
    @Measurable.prodMk ℝ≥0 inferInstance ℝ≥0 (PathSpace d) inferInstance (pathFiltration d t)
      _ _ measurable_id (@measurable_const _ _ _ inferInstance _)
  have hsq_m : Measurable
      (fun s : ℝ≥0 ↦ measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure (min s t) ω)) :=
    ((stronglyMeasurable_measurePairing_min_prod t
      (hf.continuous.pow 2).measurable).measurable).comp hm_mk
  have hcov_m : Measurable (fun s : ℝ≥0 ↦
      ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min s t) ω)) ∂(pathMeasure (min s t) ω)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N s ↦ ∑ m ∈ Finset.range N,
        (measurePairing (fun x ↦ h m x * f x) (pathMeasure (min s t) ω)) ^ 2)
      (fun N ↦ Finset.measurable_sum _ fun m _ ↦
        (((stronglyMeasurable_measurePairing_min_prod t
          ((hh_cont m).measurable.mul hf.continuous.measurable)).measurable).comp
          hm_mk).pow_const 2)
      (tendsto_pi_nhds.mpr fun s ↦ by
        have : IsFiniteMeasure (pathMeasure (min s t) ω) :=
          isFiniteMeasure_pathMeasure (min s t) ω
        exact tendsto_cov_mode_sum_measurePairing hCg'_nn hh_cont htrunc hlim_g
          (pathMeasure (min s t) ω) hf.continuous.measurable hMf_nn hMf)
  have hint_qv : IntegrableOn (fun s : ℝ≥0 ↦
      measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω))
      (Set.Ioc 0 t) nnvolume := by
    have hcongr : Set.EqOn (fun s : ℝ≥0 ↦
          measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure (min s t) ω) +
            ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure (min s t) ω))
              ∂(pathMeasure (min s t) ω))
        (fun s : ℝ≥0 ↦
          measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω) +
            ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω))
        (Set.Ioc 0 t) := fun s hs ↦ by dsimp only; rw [min_eq_left hs.2]
    exact hdom_int.mono'
      ((hsq_m.add hcov_m).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc hcongr))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact hpw s)
  rw [superprocessQuadVar_def]
  calc |∫ s in Set.Ioc (0 : ℝ≥0) t,
        (measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω)) ∂nnvolume|
      ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t,
        |measurePairing (fun x ↦ (f x) ^ 2) (pathMeasure s ω) +
          ∫ x, (∫ y, g (x, y) * f x * f y ∂(pathMeasure s ω)) ∂(pathMeasure s ω)| ∂nnvolume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t,
        2 * (1 + C_g) * M_f ^ 2 * (1 + (evalTest .constOne s ω) ^ 4) ∂nnvolume :=
        integral_mono hint_qv.abs hdom_int.integrable hpw
    _ = 2 * (1 + C_g) * M_f ^ 2 * ((t : ℝ) +
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hcont_4.integrable,
          setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
          ENNReal.coe_toReal, mul_one, tsub_zero]
    _ ≤ 2 * (1 + C_g) * M_f ^ 2 * ((t : ℝ) + 1) * pathMassDom t ω := by
        have hI4_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume :=
          integral_nonneg fun _ ↦ by positivity
        have hdom_ge1 : 1 ≤ pathMassDom t ω := by unfold pathMassDom; linarith [
          show 0 ≤ (evalTest .constOne t ω) ^ 4 by positivity,
          show 0 ≤ (evalTest .constOne 0 ω) ^ 4 by positivity]
        have hdom_geI : ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume ≤
            pathMassDom t ω := by
          unfold pathMassDom; linarith [
            show 0 ≤ (evalTest .constOne t ω) ^ 4 by positivity,
            show 0 ≤ (evalTest .constOne 0 ω) ^ 4 by positivity]
        have hinner : (t : ℝ) +
            ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume ≤
            ((t : ℝ) + 1) * pathMassDom t ω := by
          have ht1 := mul_le_mul_of_nonneg_left hdom_ge1 (NNReal.coe_nonneg t)
          linarith
        calc 2 * (1 + C_g) * M_f ^ 2 * ((t : ℝ) +
              ∫ s in Set.Ioc (0 : ℝ≥0) t, (evalTest .constOne s ω) ^ 4 ∂nnvolume)
            ≤ 2 * (1 + C_g) * M_f ^ 2 * (((t : ℝ) + 1) * pathMassDom t ω) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = 2 * (1 + C_g) * M_f ^ 2 * ((t : ℝ) + 1) * pathMassDom t ω := by ring

/-- Square-integrability of `superprocessTestMartingale pathMeasure f t` under `P`. -/
theorem memLp_superprocessTestMartingale {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (t : ℝ≥0) :
    MemLp (superprocessTestMartingale pathMeasure f t) 2 P := by
  obtain ⟨M_f, hMf⟩ := hf.2.1
  obtain ⟨M_Δ, hMΔ⟩ := hf.2.2.2
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hMΔ_nn : 0 ≤ M_Δ := (abs_nonneg _).trans (hMΔ 0)
  have hm : StronglyMeasurable (superprocessTestMartingale pathMeasure f t) :=
    (stronglyAdapted_superprocessTestMartingale hf t).mono ((pathFiltration d).le t)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((integrable_pathMassDom hsum htrunc hlim t).const_mul
    (3 * (2 * M_f ^ 2 + M_Δ ^ 2 * ((t : ℝ) ^ 2 + (t : ℝ))))).mono'
    (hm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_continuous_evalTest hlim] with ω hcont
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact superprocessTestMartingale_sq_le_pathMassDom hf hMf_nn hMΔ_nn hMf hMΔ t (hcont .constOne)

/-- `P`-integrability of `superprocessQuadVar g pathMeasure f t`. -/
theorem integrable_superprocessQuadVar {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (t : ℝ≥0) :
    Integrable (superprocessQuadVar g pathMeasure f t) P := by
  obtain ⟨C, hC⟩ := hg.2.1
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  obtain ⟨M_f, hMf⟩ := hf.2.1
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hm : StronglyMeasurable (superprocessQuadVar g pathMeasure f t) :=
    (stronglyAdapted_superprocessQuadVar hg hf t).mono ((pathFiltration d).le t)
  refine ((integrable_pathMassDom hsum htrunc hlim t).const_mul
    (2 * (1 + C) * M_f ^ 2 * ((t : ℝ) + 1))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_continuous_evalTest hlim] with ω hcont
  rw [Real.norm_eq_abs]
  exact abs_superprocessQuadVar_le_pathMassDom hg hC_nn hC hf hMf_nn hMf t (hcont .constOne)

end PathDomination

/-! ### 4. Pathwise Weak-Continuity Upgrade via Full-Measure Subtype Transfer -/

section PathwiseTransfer

private lemma martingale_comp_comap {Ω' Ω : Type*} [mΩ' : MeasurableSpace Ω']
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P' : Measure Ω'} {P : Measure Ω}
    [IsProbabilityMeasure P'] [IsProbabilityMeasure P] {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z ℱ P) :
    Martingale (fun t x ↦ Z t (π x))
      ⟨fun t ↦ (ℱ t).comap π,
        fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ.mono hst),
        fun t ↦ (MeasurableSpace.comap_mono (ℱ.le t)).trans hπ.measurable.comap_le⟩ P' := by
  let ℱ' : Filtration ℝ≥0 mΩ' :=
    ⟨fun t ↦ (ℱ t).comap π,
      fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ.mono hst),
      fun t ↦ (MeasurableSpace.comap_mono (ℱ.le t)).trans hπ.measurable.comap_le⟩
  refine ⟨fun t ↦ (hZ.stronglyAdapted t).comp_measurable (comap_measurable π), fun s t hst ↦ ?_⟩
  have hZt_int : Integrable (fun x ↦ Z t (π x)) P' :=
    hπ.integrable_comp_of_integrable (hZ.integrable t)
  have hZs_int : Integrable (fun x ↦ Z s (π x)) P' :=
    hπ.integrable_comp_of_integrable (hZ.integrable s)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ'.le s) hZt_int
    (fun _ _ _ ↦ hZs_int.integrableOn) (fun A' hA' _ ↦ ?_)
    ((hZ.stronglyAdapted s).comp_measurable (comap_measurable π)).aestronglyMeasurable).symm
  rcases hA' with ⟨A, hA, rfl⟩
  have hA0 : MeasurableSet A := ℱ.le s A hA
  have hA'0 : MeasurableSet (π ⁻¹' A) := hπ.measurable hA0
  have hcomp : ∀ u : ℝ≥0, ∫ x in π ⁻¹' A, Z u (π x) ∂P' = ∫ ω in A, Z u ω ∂P := fun u ↦ by
    rw [← integral_indicator hA'0, ← integral_indicator hA0, ← hπ.map_eq]
    have hsm : AEStronglyMeasurable (A.indicator (Z u)) (P'.map π) := by
      rw [hπ.map_eq]
      exact (hZ.integrable u).aestronglyMeasurable.indicator hA0
    rw [integral_map hπ.measurable.aemeasurable hsm]
    rfl
  rw [hcomp s, hcomp t]
  exact hZ.setIntegral_eq hst hA

/-- Upgrades a martingale-problem solution whose bounded-continuous pairings are simultaneously
continuous on a full-measure event to a genuine `IsSuperprocessMartingaleSolution` with pathwise
weak continuity for every sample point, on a nontrivial filtered probability space. -/
theorem exists_isSuperprocessMartingaleSolution_of_ae_forall_continuous {d : ℕ}
    {Ω : Type} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsProbabilityMeasure P) (hμ : IsFiniteMeasure μ)
    (hX_fin : ∀ t ω, IsFiniteMeasure (X t ω)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = μ)
    (hpair : ∀ f, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      Adapted ℱ (fun t ω ↦ measurePairing f (X t ω)) ∧
      ∀ t : ℝ≥0, MemLp (fun ω ↦ measurePairing f (X t ω)) 2 P)
    (hcont : ∀ᵐ ω ∂P, ∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Continuous (fun t : ℝ≥0 ↦ measurePairing f (X t ω)))
    (hmp : ∀ f, IsBoundedC2 f → Martingale (superprocessTestMartingale X f) ℱ P ∧
      (∀ t : ℝ≥0, MemLp (superprocessTestMartingale X f t) 2 P ∧
        Integrable (superprocessQuadVar g X f t) P) ∧
      Martingale (fun t ω ↦ (superprocessTestMartingale X f t ω) ^ 2 -
        superprocessQuadVar g X f t ω) ℱ P) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (_ : Nontrivial Ω') (ℱ' : Filtration ℝ≥0 mΩ')
      (P' : Measure Ω') (X' : ℝ≥0 → Ω' → Measure (EuclideanSpace ℝ (Fin d))),
      IsSuperprocessMartingaleSolution ℱ' P' μ g X' := by
  have : IsProbabilityMeasure P := hP
  let E : Set Ω := {ω | ∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
    Continuous (fun t : ℝ≥0 ↦ measurePairing f (X t ω))}
  let G : Set Ω := (toMeasurable P Eᶜ)ᶜ
  have hG_meas : MeasurableSet G := (measurableSet_toMeasurable P Eᶜ).compl
  have hGc_zero : P Gᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hcont
  have hG_sub : ∀ ω ∈ G, ω ∈ E := fun ω hω ↦
    by_contra fun hnot ↦ hω (subset_toMeasurable P Eᶜ hnot)
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hGc_zero
  obtain ⟨ω₀, hω₀⟩ := hG_ne
  let Ω' : Type := Bool × {ω : Ω // ω ∈ G}
  have hnt : Nontrivial Ω' :=
    ⟨⟨(true, ⟨ω₀, hω₀⟩), (false, ⟨ω₀, hω₀⟩), fun h ↦ Bool.noConfusion (congrArg Prod.fst h)⟩⟩
  let Q : Measure {ω : Ω // ω ∈ G} := P.comap Subtype.val
  have hval_emb : MeasurableEmbedding (Subtype.val : {ω : Ω // ω ∈ G} → Ω) :=
    MeasurableEmbedding.subtype_coe hG_meas
  have hval_mp : MeasurePreserving (Subtype.val : {ω : Ω // ω ∈ G} → Ω) Q P := by
    refine ⟨measurable_subtype_coe, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht ↦ hval_emb.measurableSet_image.mpr ht) _ (measurable_subtype_coe hs)]
    have himg : (Subtype.val : {ω : Ω // ω ∈ G} → Ω) '' (Subtype.val ⁻¹' s) = s ∩ G := by
      ext x; simp [and_comm]
    rw [himg, ← measure_inter_add_sdiff s hG_meas]
    have hdiff : P (s \ G) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hGc_zero
    rw [hdiff, add_zero]
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have huniv : (Subtype.val : {ω : Ω // ω ∈ G} → Ω) ⁻¹' Set.univ = Set.univ := rfl
    rw [← huniv, ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      hval_mp.map_eq, measure_univ]
  let P' : Measure Ω' := (Measure.dirac true).prod Q
  let π : Ω' → Ω := fun x ↦ x.2.1
  have hπ : MeasurePreserving π P' P := hval_mp.comp MeasureTheory.measurePreserving_snd
  let ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') :=
    ⟨fun t ↦ (ℱ t).comap π,
      fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ.mono hst),
      fun t ↦ (MeasurableSpace.comap_mono (ℱ.le t)).trans hπ.measurable.comap_le⟩
  let X' : ℝ≥0 → Ω' → Measure (EuclideanSpace ℝ (Fin d)) := fun t x ↦ X t (π x)
  refine ⟨Ω', inferInstance, hnt, ℱ', P', X', inferInstance, hμ,
    fun t x ↦ hX_fin t (π x), hπ.quasiMeasurePreserving.ae hX0,
    fun f hf_meas hf_bdd ↦ ⟨fun t ↦ ((hpair f hf_meas hf_bdd).1 t).comp (comap_measurable π),
      fun t ↦ ((hpair f hf_meas hf_bdd).2 t).comp_measurePreserving hπ⟩,
    fun f hf_cont hf_bdd x ↦ hG_sub x.2.1 x.2.2 f hf_cont hf_bdd, fun f hf ↦ ?_⟩
  obtain ⟨hM, hreg, hMQ⟩ := hmp f hf
  exact ⟨martingale_comp_comap hπ hM,
    fun t ↦ ⟨(hreg t).1.comp_measurePreserving hπ,
      hπ.integrable_comp_of_integrable (hreg t).2⟩,
    martingale_comp_comap hπ hMQ⟩

end PathwiseTransfer

end ProbabilityTheory
