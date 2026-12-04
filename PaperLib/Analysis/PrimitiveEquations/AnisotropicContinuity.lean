module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicCascade

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Strong $L^2$ Temporal Continuity from Weak $L^2$ Time Derivatives

This module establishes two general analytic tools needed for uniqueness of periodic strong
solutions of the 3D $\varepsilon$-anisotropic Navier–Stokes system:
* `ae_eq_zero_of_setIntegral_Icc_eq_zero`: Lebesgue differentiation on $[0, T]$ showing that an
  integrable function whose integrals over $[0, t]$ vanish for all $t \in [0, T]$ vanishes a.e.
* `continuousOn_l2_of_hasScalarWeakTimeDerivOn` and
  `tendsto_tsum_sq_perFourierCoeff_sub_of_hasScalarWeakTimeDerivOn`: using the Banach Closed Graph
  Theorem on $\Phi \mapsto (s \mapsto \int_\Omega \partial_t u(s) \Phi)$ together with the
  parallelogram law finite 2-variation bound and weak continuity, any scalar field with a weak
  $L^2$ time derivative on $[0, T]$ is strongly $L^2$-continuous on $[0, T]$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace

section AnisoContinuity

/-- If an integrable function `f : ℝ → E` on `Icc 0 T` has vanishing integral over `Icc 0 t` for
every `t ∈ Icc 0 T`, then `f = 0` almost everywhere on `Icc 0 T`. -/
theorem ae_eq_zero_of_setIntegral_Icc_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : IntegrableOn f (Icc 0 T) volume)
    (hzero : ∀ t ∈ Icc 0 T, (∫ s in Icc 0 t, f s) = 0) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), f s = 0 := by
  have hint : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf
  have hderiv := hint.ae_hasDerivAt_integral
  have hmem : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hne0 : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    exact h0.mono fun s hs _ ↦ hs
  have hneT : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h1 : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
    exact h1.mono fun s hs _ ↦ hs
  have hd_rest : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t) (f s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hderiv] with s hs hs_mem
    have h0_mem : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
    have hs_u : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact hs_mem
    exact hs hs_u 0 h0_mem
  filter_upwards [hmem, hne0, hneT, hd_rest] with s hs hs0 hsT hds
  have h0s : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hsT' : s < T := lt_of_le_of_ne hs.2 hsT
  have heq_nhds : (fun x ↦ ∫ t in (0 : ℝ)..x, f t) =ᶠ[𝓝 s] fun _ ↦ (0 : E) := by
    filter_upwards [Ioo_mem_nhds h0s hsT'] with x hx
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_Icc_eq_integral_Ioc]
    exact hzero x ⟨hx.1.le, hx.2.le⟩
  have h0d : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t) 0 s :=
    (hasDerivAt_const s (0 : E)).congr_of_eventuallyEq heq_nhds
  exact hds.unique h0d

/-- Extraction of a componentwise `HasScalarWeakTimeDerivOn` from `HasHorizWeakTimeDerivGlobal`. -/
theorem hasScalarWeakTimeDerivOn_of_hasHorizWeakTimeDerivGlobal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hwt : HasHorizWeakTimeDerivGlobal Ω uh dtUh) (i : Fin 2) :
    HasScalarWeakTimeDerivOn Ω T (fun t x ↦ uh t x i) (fun t x ↦ dtUh t x i) := by
  intro t ht φ hφ
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if j = i then φ x else 0)
  have hψ_lp : ∀ j : Fin 2, MemLp (fun x ↦ ψ x j) 2 (volume.restrict Ω) := fun j ↦ by
    by_cases hji : j = i
    · simpa only [ψ, hji, ↓reduceIte] using hφ
    · simp only [ψ, hji, ↓reduceIte]
      exact (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin 3) → ℝ) 2 (volume.restrict Ω))
  have hpair := hwt t ht.1 ψ hψ_lp
  have hdot : ∀ (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)),
      ⟪v, ψ x⟫_ℝ = v i * φ x := fun v x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [ψ, mul_comm]
  have hdt_eq : (fun s : ℝ ↦ ∫ x in Ω, ⟪dtUh s x, ψ x⟫_ℝ) =
      fun s : ℝ ↦ ∫ x in Ω, dtUh s x i * φ x :=
    funext fun s ↦ integral_congr_ae (ae_of_all _ fun x ↦ hdot (dtUh s x) x)
  have hu_eq : (∫ x in Ω, ⟪uh t x - uh 0 x, ψ x⟫_ℝ) =
      ∫ x in Ω, (uh t x i - uh 0 x i) * φ x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simpa only [PiLp.sub_apply] using hdot (uh t x - uh 0 x) x
  refine ⟨?_, ?_⟩
  · simpa only [hdt_eq] using hpair.1
  · simpa only [hdt_eq, hu_eq] using hpair.2

/-- Parallelogram-law sign choice: for any finite family `w : Fin N → H` in a real inner product
space `H`, there exist signs `σ k ∈ {±1}` such that `∑ k, ‖w k‖² ≤ ‖∑ k, σ k • w k‖²`. -/
private lemma parallelogram_sign_choice {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ∀ (N : ℕ) (w : Fin N → H),
      ∃ σ : Fin N → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
        (∑ k : Fin N, ‖w k‖ ^ 2) ≤ ‖∑ k : Fin N, σ k • w k‖ ^ 2
  | 0, _ => ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, by simp⟩
  | N + 1, w => by
    obtain ⟨σ', hσ', hle'⟩ := parallelogram_sign_choice N (fun k : Fin N ↦ w k.castSucc)
    set S : H := ∑ k : Fin N, σ' k • w k.castSucc
    set v : H := w (Fin.last N)
    have hpar := parallelogram_law_with_norm ℝ S v
    by_cases hpos : ‖S‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖S + v‖ ^ 2
    · let σ : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) σ' (1 : ℝ)
      refine ⟨σ, fun k ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · left; exact Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) σ'
        · dsimp only [σ]; rw [Fin.snoc_castSucc]; exact hσ' j
      · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hsum : (∑ i : Fin N, σ i.castSucc • w i.castSucc) +
            σ (Fin.last N) • w (Fin.last N) = S + v := by
          simp only [σ, Fin.snoc_castSucc, Fin.snoc_last, one_smul, S, v]
        rw [hsum]
        linarith only [hle', hpos]
    · have hneg : ‖S‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖S - v‖ ^ 2 := by linarith only [hpar, hpos]
      let σ : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) σ' (-1 : ℝ)
      refine ⟨σ, fun k ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · right; exact Fin.snoc_last (α := fun _ ↦ ℝ) (-1 : ℝ) σ'
        · dsimp only [σ]; rw [Fin.snoc_castSucc]; exact hσ' j
      · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hsum : (∑ i : Fin N, σ i.castSucc • w i.castSucc) +
            σ (Fin.last N) • w (Fin.last N) = S - v := by
          simp only [σ, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul, sub_eq_add_neg, S, v]
        rw [hsum]
        linarith only [hle', hneg]

/-- Telescoping sum of integrals over adjacent half-open intervals `Ioc (τ k) (τ (k+1))`. -/
private lemma sum_setIntegral_Ioc_eq {f : ℝ → ℝ} :
    ∀ (N : ℕ) (τ : Fin (N + 1) → ℝ),
      Monotone τ →
      IntegrableOn f (Ioc (τ 0) (τ (Fin.last N))) volume →
      (∑ k : Fin N, ∫ s in Ioc (τ k.castSucc) (τ k.succ), f s) =
        ∫ s in Ioc (τ 0) (τ (Fin.last N)), f s
  | 0, _, _, _ => by simp
  | N + 1, τ, hmono, hint => by
    rw [Fin.sum_univ_castSucc]
    have hmono' : Monotone (fun j : Fin (N + 1) ↦ τ j.castSucc) :=
      fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hI_int : IntegrableOn f (Ioc (τ 0) (τ (Fin.last N).castSucc)) volume :=
      hint.mono_set (Ioc_subset_Ioc_right (hmono (Fin.le_last _)))
    have hR_int : IntegrableOn f (Ioc (τ (Fin.last N).castSucc) (τ (Fin.last (N + 1)))) volume :=
      hint.mono_set (Ioc_subset_Ioc_left (hmono (Fin.zero_le _)))
    have ih := sum_setIntegral_Ioc_eq N (fun j : Fin (N + 1) ↦ τ j.castSucc) hmono' hI_int
    have h0_eq : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
    have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := rfl
    have hdisj : Disjoint (Ioc (τ 0) (τ (Fin.last N).castSucc))
        (Ioc (τ (Fin.last N).castSucc) (τ (Fin.last (N + 1)))) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    have hunion : Ioc (τ 0) (τ (Fin.last N).castSucc) ∪
        Ioc (τ (Fin.last N).castSucc) (τ (Fin.last (N + 1))) =
        Ioc (τ 0) (τ (Fin.last (N + 1))) :=
      Ioc_union_Ioc_eq_Ioc (hmono (Fin.zero_le _)) (hmono (Fin.le_last _))
    have hsum_cast : (∑ i : Fin N, ∫ s in Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ), f s) =
        ∫ s in Ioc (τ 0) (τ (Fin.last N).castSucc), f s := by
      simpa only [Fin.succ_castSucc, h0_eq] using ih
    rw [hsum_cast, hsucc_last, ← setIntegral_union hdisj measurableSet_Ioc hI_int hR_int, hunion]

/-- Any real Hilbert-valued curve `U : ℝ → H` on `Icc 0 T` that is weakly continuous and has
uniformly bounded 2-variation `∑ ‖U(τ_{k+1}) - U(τ_k)‖² ≤ C²` over all finite monotone partitions
is strongly continuous on `Icc 0 T`. -/
private lemma continuousOn_of_weak_cont_and_two_var {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T C : ℝ} {U : ℝ → H}
    (hweak : ∀ Φ : H, ContinuousOn (fun t ↦ ⟪U t, Φ⟫_ℝ) (Icc 0 T))
    (hvar : ∀ (N : ℕ) (τ : Fin (N + 1) → ℝ), Monotone τ → (∀ k, τ k ∈ Icc 0 T) →
      (∑ k : Fin N, ‖U (τ k.succ) - U (τ k.castSucc)‖ ^ 2) ≤ C ^ 2) :
    ContinuousOn U (Icc 0 T) := by
  intro t₀ ht₀
  by_contra hnc
  rw [Metric.continuousWithinAt_iff] at hnc
  push Not at hnc
  obtain ⟨δ, hδ_pos, hbad⟩ := hnc
  have hside : (∀ r > 0, ∃ t ∈ Ioc t₀ T, t < t₀ + r ∧ δ ≤ ‖U t - U t₀‖) ∨
      (∀ r > 0, ∃ t ∈ Ico 0 t₀, t₀ - r < t ∧ δ ≤ ‖U t - U t₀‖) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨r₁, hr₁, hnoR⟩, ⟨r₂, hr₂, hnoL⟩⟩ := hboth
    obtain ⟨t, ht, hdist, hnorm⟩ := hbad (min r₁ r₂) (lt_min hr₁ hr₂)
    rw [Real.dist_eq, abs_lt] at hdist
    rw [dist_eq_norm] at hnorm
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have h1 := hnoL t ⟨ht.1, hlt⟩ (by linarith [min_le_right r₁ r₂])
      linarith only [hnorm, h1]
    · rw [sub_self, norm_zero] at hnorm
      linarith only [hδ_pos, hnorm]
    · have h1 := hnoR t ⟨hgt, ht.2⟩ (by linarith [min_le_left r₁ r₂])
      linarith only [hnorm, h1]
  have hstep_norm : ∀ x y : H, δ ≤ ‖x‖ → δ ≤ ‖y‖ → |⟪x, y⟫_ℝ| ≤ δ ^ 2 / 4 →
      (3 / 2 : ℝ) * δ ^ 2 ≤ ‖x - y‖ ^ 2 := fun x y hx hy hip ↦ by
    rw [norm_sub_sq_real]
    have hx2 : δ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith only [hδ_pos, hx]
    have hy2 : δ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith only [hδ_pos, hy]
    have hip' := (abs_le.mp hip).2
    linarith only [hx2, hy2, hip']
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 / ((3 / 2 : ℝ) * δ ^ 2))
  have hN_mul : C ^ 2 < (N : ℝ) * ((3 / 2 : ℝ) * δ ^ 2) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * δ ^ 2)).mp hN
  rcases hside with hR | hL
  · have hnext : ∀ s : ℝ, s ∈ Ioc t₀ T → δ ≤ ‖U s - U t₀‖ →
        ∃ s' : ℝ, s' ∈ Ioc t₀ T ∧ s' < s ∧ δ ≤ ‖U s' - U t₀‖ ∧
          (3 / 2 : ℝ) * δ ^ 2 ≤ ‖U s - U s'‖ ^ 2 := by
      intro s hs hsn
      have hwc : ContinuousWithinAt (fun t ↦ ⟪U t - U t₀, U s - U t₀⟫_ℝ) (Icc 0 T) t₀ := by
        have h1 := (hweak (U s - U t₀) t₀ ht₀).sub
          (continuousWithinAt_const (b := ⟪U t₀, U s - U t₀⟫_ℝ))
        refine h1.congr (fun t _ ↦ ?_) (by simp)
        exact inner_sub_left (U t) (U t₀) (U s - U t₀)
      rw [Metric.continuousWithinAt_iff] at hwc
      obtain ⟨r, hr_pos, hr_lt⟩ := hwc (δ ^ 2 / 4) (by positivity)
      obtain ⟨s', hs'_mem, hs'_lt, hs'_norm⟩ :=
        hR (min r (s - t₀)) (lt_min hr_pos (sub_pos.mpr hs.1))
      have hs'_cc : s' ∈ Icc 0 T := ⟨ht₀.1.trans hs'_mem.1.le, hs'_mem.2⟩
      have hdist_s' : dist s' t₀ < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_mem.1)]
        linarith only [hs'_lt, min_le_left r (s - t₀)]
      have hip := hr_lt hs'_cc hdist_s'
      simp only [sub_self, inner_zero_left, dist_zero_right, Real.norm_eq_abs] at hip
      refine ⟨s', hs'_mem, by linarith only [hs'_lt, min_le_right r (s - t₀)], hs'_norm, ?_⟩
      have hdiff : U s - U s' = (U s - U t₀) - (U s' - U t₀) := by abel
      rw [hdiff]
      have hip_sym : |⟪U s - U t₀, U s' - U t₀⟫_ℝ| ≤ δ ^ 2 / 4 := by
        rw [real_inner_comm]; exact hip.le
      exact hstep_norm (U s - U t₀) (U s' - U t₀) hsn hs'_norm hip_sym
    obtain ⟨s₀, hs₀_mem, _, hs₀_norm⟩ := hR 1 zero_lt_one
    let P : Type := {s : ℝ // s ∈ Ioc t₀ T ∧ δ ≤ ‖U s - U t₀‖}
    let step : P → P := fun p ↦
      ⟨Classical.choose (hnext p.1 p.2.1 p.2.2),
        (Classical.choose_spec (hnext p.1 p.2.1 p.2.2)).1,
        (Classical.choose_spec (hnext p.1 p.2.1 p.2.2)).2.2.1⟩
    let seq : ℕ → P := fun n ↦ Nat.iterate step n ⟨s₀, hs₀_mem, hs₀_norm⟩
    have hseq_step : ∀ n : ℕ, (seq (n + 1)).1 < (seq n).1 ∧
        (3 / 2 : ℝ) * δ ^ 2 ≤ ‖U (seq n).1 - U (seq (n + 1)).1‖ ^ 2 := fun n ↦ by
      have hdef : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
      rw [hdef]
      have hspec := Classical.choose_spec (hnext (seq n).1 (seq n).2.1 (seq n).2.2)
      exact ⟨hspec.2.1, hspec.2.2.2⟩
    have hseq_anti : Antitone (fun n ↦ (seq n).1) :=
      antitone_nat_of_succ_le fun n ↦ (hseq_step n).1.le
    let τ : Fin (N + 1) → ℝ := fun k ↦ (seq (N - k.1)).1
    have hτ_mono : Monotone τ := fun a b hab ↦ hseq_anti (Nat.sub_le_sub_left hab N)
    have hτ_mem : ∀ k : Fin (N + 1), τ k ∈ Icc 0 T := fun k ↦
      ⟨ht₀.1.trans (seq (N - k.1)).2.1.1.le, (seq (N - k.1)).2.1.2⟩
    have hsum_lb : (N : ℝ) * ((3 / 2 : ℝ) * δ ^ 2) ≤
        ∑ k : Fin N, ‖U (τ k.succ) - U (τ k.castSucc)‖ ^ 2 := by
      have hconst : (N : ℝ) * ((3 / 2 : ℝ) * δ ^ 2) =
          ∑ _k : Fin N, (3 / 2 : ℝ) * δ ^ 2 := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : N - k.castSucc.1 = (N - k.succ.1) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      dsimp only [τ]
      rw [hk]
      exact (hseq_step (N - k.succ.1)).2
    linarith only [hN_mul, hsum_lb, hvar N τ hτ_mono hτ_mem]
  · have hnext : ∀ s : ℝ, s ∈ Ico 0 t₀ → δ ≤ ‖U s - U t₀‖ →
        ∃ s' : ℝ, s' ∈ Ico 0 t₀ ∧ s < s' ∧ δ ≤ ‖U s' - U t₀‖ ∧
          (3 / 2 : ℝ) * δ ^ 2 ≤ ‖U s' - U s‖ ^ 2 := by
      intro s hs hsn
      have hwc : ContinuousWithinAt (fun t ↦ ⟪U t - U t₀, U s - U t₀⟫_ℝ) (Icc 0 T) t₀ := by
        have h1 := (hweak (U s - U t₀) t₀ ht₀).sub
          (continuousWithinAt_const (b := ⟪U t₀, U s - U t₀⟫_ℝ))
        refine h1.congr (fun t _ ↦ ?_) (by simp)
        exact inner_sub_left (U t) (U t₀) (U s - U t₀)
      rw [Metric.continuousWithinAt_iff] at hwc
      obtain ⟨r, hr_pos, hr_lt⟩ := hwc (δ ^ 2 / 4) (by positivity)
      obtain ⟨s', hs'_mem, hs'_gt, hs'_norm⟩ :=
        hL (min r (t₀ - s)) (lt_min hr_pos (sub_pos.mpr hs.2))
      have hs'_cc : s' ∈ Icc 0 T := ⟨hs'_mem.1, hs'_mem.2.le.trans ht₀.2⟩
      have hdist_s' : dist s' t₀ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_mem.2)]
        linarith only [hs'_gt, min_le_left r (t₀ - s)]
      have hip := hr_lt hs'_cc hdist_s'
      simp only [sub_self, inner_zero_left, dist_zero_right, Real.norm_eq_abs] at hip
      refine ⟨s', hs'_mem, by linarith only [hs'_gt, min_le_right r (t₀ - s)], hs'_norm, ?_⟩
      have hdiff : U s' - U s = (U s' - U t₀) - (U s - U t₀) := by abel
      rw [hdiff]
      exact hstep_norm (U s' - U t₀) (U s - U t₀) hs'_norm hsn hip.le
    obtain ⟨s₀, hs₀_mem, _, hs₀_norm⟩ := hL 1 zero_lt_one
    let P : Type := {s : ℝ // s ∈ Ico 0 t₀ ∧ δ ≤ ‖U s - U t₀‖}
    let step : P → P := fun p ↦
      ⟨Classical.choose (hnext p.1 p.2.1 p.2.2),
        (Classical.choose_spec (hnext p.1 p.2.1 p.2.2)).1,
        (Classical.choose_spec (hnext p.1 p.2.1 p.2.2)).2.2.1⟩
    let seq : ℕ → P := fun n ↦ Nat.iterate step n ⟨s₀, hs₀_mem, hs₀_norm⟩
    have hseq_step : ∀ n : ℕ, (seq n).1 < (seq (n + 1)).1 ∧
        (3 / 2 : ℝ) * δ ^ 2 ≤ ‖U (seq (n + 1)).1 - U (seq n).1‖ ^ 2 := fun n ↦ by
      have hdef : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
      rw [hdef]
      have hspec := Classical.choose_spec (hnext (seq n).1 (seq n).2.1 (seq n).2.2)
      exact ⟨hspec.2.1, hspec.2.2.2⟩
    have hseq_mono : Monotone (fun n ↦ (seq n).1) :=
      monotone_nat_of_le_succ fun n ↦ (hseq_step n).1.le
    let τ : Fin (N + 1) → ℝ := fun k ↦ (seq k.1).1
    have hτ_mono : Monotone τ := fun a b hab ↦ hseq_mono hab
    have hτ_mem : ∀ k : Fin (N + 1), τ k ∈ Icc 0 T := fun k ↦
      ⟨(seq k.1).2.1.1, (seq k.1).2.1.2.le.trans ht₀.2⟩
    have hsum_lb : (N : ℝ) * ((3 / 2 : ℝ) * δ ^ 2) ≤
        ∑ k : Fin N, ‖U (τ k.succ) - U (τ k.castSucc)‖ ^ 2 := by
      have hconst : (N : ℝ) * ((3 / 2 : ℝ) * δ ^ 2) =
          ∑ _k : Fin N, (3 / 2 : ℝ) * δ ^ 2 := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact (hseq_step k.1).2
    linarith only [hN_mul, hsum_lb, hvar N τ hτ_mono hτ_mem]

/-- Strong $L^2(\Omega)$ continuity on $[0, T]$ of any scalar field with a weak $L^2(\Omega)$
time derivative on $[0, T]$ whose time derivative takes values in $L^2(\Omega)$ a.e. -/
theorem continuousOn_l2_of_hasScalarWeakTimeDerivOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ} (hT : 0 ≤ T)
    {u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hwt : HasScalarWeakTimeDerivOn Ω T u dtU)
    (hu : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict Ω))
    (hdt : ∀ᵐ s ∂volume.restrict (Icc 0 T), MemLp (dtU s) 2 (volume.restrict Ω)) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 T then (hu t ht).toLp (u t) else 0) (Icc 0 T) := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict Ω
  let μI : Measure ℝ := volume.restrict (Icc 0 T)
  let F : Lp ℝ 2 μΩ → ℝ → ℝ := fun Φ s ↦ ∫ x in Ω, dtU s x * Φ x
  have hF_int : ∀ Φ : Lp ℝ 2 μΩ, Integrable (F Φ) μI := fun Φ ↦
    (hwt T ⟨hT, le_rfl⟩ (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (Lp.memLp Φ)).1
  let Λ : Lp ℝ 2 μΩ →ₗ[ℝ] Lp ℝ 1 μI :=
    { toFun := fun Φ ↦ (hF_int Φ).toL1 (F Φ)
      map_add' := fun Φ Ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hF_int (Φ + Ψ)).coeFn_toL1, (hF_int Φ).coeFn_toL1,
          (hF_int Ψ).coeFn_toL1, Lp.coeFn_add ((hF_int Φ).toL1 (F Φ)) ((hF_int Ψ).toL1 (F Ψ)),
          hdt] with s h1 h2 h3 hadd hs
        rw [h1, hadd, Pi.add_apply, h2, h3]
        have hmul1 : Integrable (fun x ↦ dtU s x * Φ x) μΩ := hs.integrable_mul (Lp.memLp Φ)
        have hmul2 : Integrable (fun x ↦ dtU s x * Ψ x) μΩ := hs.integrable_mul (Lp.memLp Ψ)
        have hae : (fun x ↦ dtU s x * (Φ + Ψ : Lp ℝ 2 μΩ) x) =ᵐ[μΩ]
            fun x ↦ dtU s x * Φ x + dtU s x * Ψ x := by
          filter_upwards [Lp.coeFn_add Φ Ψ] with x hx
          rw [hx, Pi.add_apply, mul_add]
        dsimp only [F]
        rw [integral_congr_ae hae, integral_add hmul1 hmul2]
      map_smul' := fun c Φ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hF_int (c • Φ)).coeFn_toL1, (hF_int Φ).coeFn_toL1,
          Lp.coeFn_smul c ((hF_int Φ).toL1 (F Φ)), hdt] with s h1 h2 hsmul hs
        rw [h1, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, h2]
        have hae : (fun x ↦ dtU s x * (c • Φ : Lp ℝ 2 μΩ) x) =ᵐ[μΩ]
            fun x ↦ c * (dtU s x * Φ x) := by
          filter_upwards [Lp.coeFn_smul c Φ] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        dsimp only [F]
        rw [integral_congr_ae hae, integral_const_mul] }
  have hΛ_cont : Continuous Λ := by
    refine Λ.continuous_of_seq_closed_graph fun Φ Φ₀ g hΦ hg ↦ ?_
    have htm : TendstoInMeasure μI (fun n ↦ (Λ (Φ n) : ℝ → ℝ)) atTop (g : ℝ → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp hg
    obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
    have hcoe_all : ∀ᵐ s ∂μI, ∀ m : ℕ, (Λ (Φ (ns m))) s = F (Φ (ns m)) s :=
      ae_all_iff.mpr fun m ↦ (hF_int (Φ (ns m))).coeFn_toL1
    refine Lp.ext ?_
    filter_upwards [hns_ae, hcoe_all, (hF_int Φ₀).coeFn_toL1, hdt] with s hs_lim hs_m hs_0 hdt_s
    let Ds : Lp ℝ 2 μΩ := hdt_s.toLp (dtU s)
    have hinner_eq : ∀ Ψ : Lp ℝ 2 μΩ, F Ψ s = ⟪Ds, Ψ⟫_ℝ := fun Ψ ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdt_s.coeFn_toLp] with x hx
      dsimp only [Ds]
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have hlim2 : Tendsto (fun m ↦ F (Φ (ns m)) s) atTop (𝓝 (F Φ₀ s)) := by
      simp_rw [hinner_eq]
      exact ((continuous_const.inner continuous_id).tendsto Φ₀).comp
        (hΦ.comp hns_mono.tendsto_atTop)
    have hlim1 : Tendsto (fun m ↦ F (Φ (ns m)) s) atTop (𝓝 (g s)) := by
      simpa only [← hs_m] using hs_lim
    rw [tendsto_nhds_unique hlim1 hlim2, ← hs_0]
    rfl
  let Λc : Lp ℝ 2 μΩ →L[ℝ] Lp ℝ 1 μI := ⟨Λ, hΛ_cont⟩
  set C : ℝ := ‖Λc‖
  have hC_nn : 0 ≤ C := norm_nonneg Λc
  have hbound : ∀ Φ : Lp ℝ 2 μΩ, (∫ s in Icc 0 T, |F Φ s|) ≤ C * ‖Φ‖ := fun Φ ↦ by
    have hnorm : ‖Λc Φ‖ = ∫ s in Icc 0 T, |F Φ s| := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [(hF_int Φ).coeFn_toL1] with s hs
      rw [Real.norm_eq_abs]
      change |((hF_int Φ).toL1 (F Φ)) s| = |F Φ s|
      rw [hs]
    rw [← hnorm]
    exact Λc.le_opNorm Φ
  let U : ℝ → Lp ℝ 2 μΩ := fun t ↦ if ht : t ∈ Icc 0 T then (hu t ht).toLp (u t) else 0
  have hinner_sub : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → ∀ Φ : Lp ℝ 2 μΩ,
      ⟪U b - U a, Φ⟫_ℝ = ∫ s in Ioc a b, F Φ s := by
    intro a b ha hb hab Φ
    have h0t : ∀ t (ht : t ∈ Icc 0 T), ⟪U t - U 0, Φ⟫_ℝ = ∫ s in Icc 0 t, F Φ s := by
      intro t ht
      have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
      have heq_int : ⟪U t - U 0, Φ⟫_ℝ = ∫ x in Ω, (u t x - u 0 x) * Φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (U t) (U 0), (hu t ht).coeFn_toLp,
          (hu 0 h0).coeFn_toLp] with x hsub htx h0x
        simp only [U, ht, h0, ↓reduceDIte] at hsub ⊢
        simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, htx, h0x, mul_comm]
      rw [heq_int]
      exact (hwt t ht (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (Lp.memLp Φ)).2
    have hdiff : U b - U a = (U b - U 0) - (U a - U 0) := by abel
    rw [hdiff, inner_sub_left, h0t b hb, h0t a ha]
    have hdisj : Disjoint (Icc 0 a) (Ioc a b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    have hunion : Icc 0 a ∪ Ioc a b = Icc 0 b := Icc_union_Ioc_eq_Icc ha.1 hab
    have hia : IntegrableOn (F Φ) (Icc 0 a) volume :=
      IntegrableOn.mono_set (hF_int Φ) (Icc_subset_Icc_right ha.2)
    have hiab : IntegrableOn (F Φ) (Ioc a b) volume :=
      IntegrableOn.mono_set (hF_int Φ) (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2))
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hia hiab, add_sub_cancel_left]
  have hweak : ∀ Φ : Lp ℝ 2 μΩ, ContinuousOn (fun t ↦ ⟪U t, Φ⟫_ℝ) (Icc 0 T) := fun Φ ↦ by
    have hint : IntervalIntegrable (F Φ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hF_int Φ)
    have hprim : ContinuousOn (fun t ↦ ⟪U 0, Φ⟫_ℝ + ∫ s in (0 : ℝ)..t, F Φ s) (Icc 0 T) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
      rw [uIcc_of_le hT] at h1
      exact continuousOn_const.add h1
    refine hprim.congr fun t ht ↦ ?_
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hsub := hinner_sub h0 ht ht.1 Φ
    rw [inner_sub_left] at hsub
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1, ← hsub]
    ring
  have hvar : ∀ (N : ℕ) (τ : Fin (N + 1) → ℝ), Monotone τ → (∀ k, τ k ∈ Icc 0 T) →
      (∑ k : Fin N, ‖U (τ k.succ) - U (τ k.castSucc)‖ ^ 2) ≤ C ^ 2 := by
    intro N τ hmono hmem
    let w : Fin N → Lp ℝ 2 μΩ := fun k ↦ U (τ k.succ) - U (τ k.castSucc)
    obtain ⟨σ, hσ, hpar⟩ := parallelogram_sign_choice N w
    set Φ : Lp ℝ 2 μΩ := ∑ k : Fin N, σ k • w k
    have hnorm_sq : ‖Φ‖ ^ 2 ≤ C * ‖Φ‖ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ k : Fin N, ⟪σ k • w k, Φ⟫_ℝ ≤
          ∫ s in Ioc (τ k.castSucc) (τ k.succ), |F Φ s| := fun k ↦ by
        rw [real_inner_smul_left,
          hinner_sub (hmem k.castSucc) (hmem k.succ) (hmono k.castSucc_le_succ) Φ]
        have habs_σ : |σ k| = 1 := by
          rcases hσ k with h1 | h1 <;> simp [h1]
        have h1 : σ k * ∫ s in Ioc (τ k.castSucc) (τ k.succ), F Φ s ≤
            |σ k * ∫ s in Ioc (τ k.castSucc) (τ k.succ), F Φ s| := le_abs_self _
        rw [abs_mul, habs_σ, one_mul] at h1
        exact h1.trans (abs_integral_le_integral_abs)
      have hsum_le : (∑ k : Fin N, ⟪σ k • w k, Φ⟫_ℝ) ≤
          ∑ k : Fin N, ∫ s in Ioc (τ k.castSucc) (τ k.succ), |F Φ s| :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      have hsub_all : Ioc (τ 0) (τ (Fin.last N)) ⊆ Icc 0 T :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc (hmem 0).1 (hmem (Fin.last N)).2)
      have htele := sum_setIntegral_Ioc_eq (f := fun s ↦ |F Φ s|) N τ hmono
        (IntegrableOn.mono_set (hF_int Φ).abs hsub_all)
      have hmono_int : (∫ s in Ioc (τ 0) (τ (Fin.last N)), |F Φ s|) ≤
          ∫ s in Icc 0 T, |F Φ s| :=
        setIntegral_mono_set (hF_int Φ).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
          hsub_all.eventuallySubset
      exact hsum_le.trans (htele.le.trans (hmono_int.trans (hbound Φ)))
    have hΦ_le : ‖Φ‖ ≤ C := by
      by_cases h0 : ‖Φ‖ = 0
      · rw [h0]; exact hC_nn
      · have hpos : 0 < ‖Φ‖ := lt_of_le_of_ne (norm_nonneg Φ) (Ne.symm h0)
        nlinarith only [hnorm_sq, hpos]
    exact hpar.trans (by nlinarith only [norm_nonneg Φ, hC_nn, hΦ_le])
  exact continuousOn_of_weak_cont_and_two_var hweak hvar

/-- Strong `ℓ²(Mode3)` continuity of the Fourier coefficients of any scalar field with a weak
$L^2(\Omega)$ time derivative on $[0, T]$. -/
theorem tendsto_tsum_sq_perFourierCoeff_sub_of_hasScalarWeakTimeDerivOn
    {L₁ L₂ h T : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hwt : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T u dtU)
    (hu : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      MemLp (dtU s) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t ↦ ∑' k : Mode3,
        ‖perFourierCoeff L₁ L₂ h (u t) k - perFourierCoeff L₁ L₂ h (u t₀) k‖ ^ 2)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  let Ω := periodicBox L₁ L₂ h
  let μΩ := volume.restrict Ω
  let U : ℝ → Lp ℝ 2 μΩ := fun t ↦ if ht : t ∈ Icc 0 T then (hu t ht).toLp (u t) else 0
  have hcont := continuousOn_l2_of_hasScalarWeakTimeDerivOn hT hwt hu hdt t₀ ht₀
  have hnorm_lim : Tendsto (fun t ↦ (boxVolume L₁ L₂ h)⁻¹ * ‖U t - U t₀‖ ^ 2)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ‖U t - U t₀‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      have hsub : Tendsto (fun t ↦ U t - U t₀) (𝓝[Icc 0 T] t₀) (𝓝 (U t₀ - U t₀)) :=
        hcont.sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa only [Function.comp_apply, norm_zero, zero_pow two_ne_zero] using
        (continuous_norm.continuousAt.tendsto.comp hsub).pow 2
    simpa only [mul_zero] using h1.const_mul (boxVolume L₁ L₂ h)⁻¹
  refine hnorm_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hnorm_eq : ‖U t - U t₀‖ ^ 2 = ∫ x in Ω, (u t x - u t₀ x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U t) (U t₀), (hu t ht).coeFn_toLp,
      (hu t₀ ht₀).coeFn_toLp] with x hsub htx ht0x
    simp only [U, ht, ht₀, ↓reduceDIte] at hsub ⊢
    simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, htx, ht0x, sq]
  have hsub_lp : MemLp (u t - u t₀) 2 μΩ := (hu t ht).sub (hu t₀ ht₀)
  have hpars := (hasSum_sq_perFourierCoeff hL₁ hL₂ hh hsub_lp).tsum_eq
  have hfc_eq : (fun k : Mode3 ↦ ‖perFourierCoeff L₁ L₂ h (u t - u t₀) k‖ ^ 2) =
      fun k : Mode3 ↦ ‖perFourierCoeff L₁ L₂ h (u t) k - perFourierCoeff L₁ L₂ h (u t₀) k‖ ^ 2 := by
    ext k
    rw [perFourierCoeff_sub (hu t ht) (hu t₀ ht₀)]
  have hfn : (fun x ↦ (u t x - u t₀ x) ^ 2) = fun x ↦ (u t - u t₀) x ^ 2 := rfl
  rw [hnorm_eq, hfn]
  dsimp only [Ω]
  rw [← hpars, hfc_eq]

end AnisoContinuity

end TauCeti.PDE

end

end
