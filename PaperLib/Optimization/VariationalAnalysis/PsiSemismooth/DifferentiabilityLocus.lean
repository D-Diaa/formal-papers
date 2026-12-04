/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.PsiSemismooth.NorkinClarke

/-!
# Almost-Everywhere Differentiability Locus for $\Psi$-Semismooth Mappings

Unconditional Norkin–Mikhalevich–Gupal measure-zero theorem for $\Psi$-semismooth mappings on open
Euclidean domains, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `VariationalAnalysis.eq_singleton_of_mapConvClosure_eq_singleton`: if `Ψ x` is nonempty and
  `mapConvClosure Ψ x = {A}`, then `Ψ x = {A}`.
- `VariationalAnalysis.ae_mapConvClosure_eq_singleton_of_isPsiSemismoothOn`: for every
  $\Psi$-semismooth mapping on an open Euclidean domain `Ω`, `mapConvClosure Ψ x` is a singleton
  for Lebesgue-almost every `x ∈ Ω`.
- `VariationalAnalysis.measure_diff_singletonLocus_eq_zero`: measure-zero formulation for the
  non-singleton locus of `mapConvClosure Ψ` inside `Ω`.
- `VariationalAnalysis.ae_strictDiff_and_singleton_of_isPsiSemismoothOn_uncond`: unconditional
  vector-valued almost-everywhere strict differentiability and singletonness of `Ψ`,
  `mapConvClosure Ψ`, the Clarke Jacobian, and the Bouligand Jacobian.
- `VariationalAnalysis.ae_strictDiff_and_singleton_of_isPsiSemismoothOn_scalar_uncond`: scalar
  counterpart with the Clarke subdifferential.

## References

- V. I. Norkin, *Generalized-differentiable functions*, Cybernetics **16** (1980), 10–12,
  doi:10.1007/bf01099354.
- R. Mifflin, *Semismooth and Semiconvex Functions in Constrained Optimization*, SIAM J. Control
  Optim. **15** (1977), 959–972, doi:10.1137/0315061.
- J. Bolte and E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*, Math. Program. **188** (2020), 19–51,
  doi:10.1007/s10107-020-01501-5.
- F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990, doi:10.1137/1.9781611971309.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, 1998,
  doi:10.1007/978-3-642-02431-3, ISBN 3-540-62772-3.
-/

public section

open Filter Set Metric ContinuousLinearMap MeasureTheory
open scoped Topology

namespace VariationalAnalysis

section DifferentiabilityLocus

/-- If `Ψ x` is nonempty and `mapConvClosure Ψ x = {A}`, then `Ψ x = {A}`. -/
theorem eq_singleton_of_mapConvClosure_eq_singleton {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {Ψ : E → Set F} {x : E} {A : F}
    (hne : (Ψ x).Nonempty) (hconv : mapConvClosure Ψ x = {A}) :
    Ψ x = {A} :=
  Subset.antisymm ((subset_mapConvClosure Ψ x).trans_eq hconv)
    (singleton_subset_iff.2 <| hne.elim fun _ hB ↦
      (mem_singleton_iff.1 (hconv ▸ subset_mapConvClosure Ψ x hB)) ▸ hB)

private lemma countable_of_isolated_ball {S : Set ℝ}
    (hS : ∀ t ∈ S, ∃ δ > 0, S ∩ Metric.ball t δ ⊆ {t}) : S.Countable := by
  have : DiscreteTopology S := discreteTopology_iff_isOpen_singleton.2 fun ⟨t, ht⟩ ↦ by
    obtain ⟨δ, hδ, hsub⟩ := hS t ht
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball t δ, Metric.isOpen_ball, ?_⟩
    ext ⟨s, hs⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun h ↦ hsub ⟨hs, h⟩, fun h ↦ h ▸ Metric.mem_ball_self hδ⟩
  exact Set.countable_coe_iff.1 countable_of_Lindelof_of_discrete

private lemma insertNth_toLp_eq_add_smul {m : ℕ} (i : Fin (m + 1)) (t : ℝ)
    (y : Fin m → ℝ) :
    WithLp.toLp 2 (i.insertNth t y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) +
        t • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i := by
  ext k
  revert k
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · intro j
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Points in `Ω` where `mapConvClosure Ψ` attains coordinate values separated by `q < r` along
basis direction `i` and dual functional `ψ`. -/
private def coordGapSlice {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (Ψ : EuclideanSpace ℝ (Fin (m + 1)) → Set (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F'))
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (i : Fin (m + 1)) (ψ : F' →L[ℝ] ℝ) (q r : ℚ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x ∈ Ω |
    (∃ A ∈ mapConvClosure Ψ x, ψ (A (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) ≤ (q : ℝ)) ∧
    (∃ B ∈ mapConvClosure Ψ x, (r : ℝ) ≤ ψ (B (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)))}

private lemma measurableSet_coordGapSlice {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin (m + 1)) → F'}
    {Ψ : EuclideanSpace ℝ (Fin (m + 1)) → Set (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) (i : Fin (m + 1)) (ψ : F' →L[ℝ] ℝ) (q r : ℚ) :
    MeasurableSet (coordGapSlice Ψ Ω i ψ q r) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let E₀ := coordGapSlice Ψ Ω i ψ q r
  have hE₀_eq : E₀ = Ω ∩ closure E₀ := by
    refine Subset.antisymm (fun x hx ↦ ⟨hx.1, subset_closure hx⟩) ?_
    rintro x ⟨hxΩ, hxcl⟩
    by_contra hx_not
    have hor : (∀ A ∈ mapConvClosure Ψ x, (q : ℝ) < ψ (A (b i))) ∨
        (∀ B ∈ mapConvClosure Ψ x, ψ (B (b i)) < (r : ℝ)) := by
      dsimp only [E₀, coordGapSlice] at hx_not
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨A, hA, hAq⟩, ⟨B, hB, hrB⟩⟩
      exact hx_not ⟨hxΩ, ⟨A, hA, hAq⟩, ⟨B, hB, hrB⟩⟩
    have heval_cont : Continuous (fun M : E →L[ℝ] F' ↦ ψ (M (b i))) :=
      ψ.continuous.comp (ContinuousLinearMap.apply ℝ F' (b i)).continuous
    have hdisj : ∃ U ∈ 𝓝 x, ∀ u ∈ U, u ∉ E₀ := by
      rcases hor with hgt | hlt
      · have hV_open : IsOpen {M : E →L[ℝ] F' | (q : ℝ) < ψ (M (b i))} :=
          isOpen_lt continuous_const heval_cont
        refine ⟨_, usc_mapConvClosure (hF x hxΩ).2.2.1 hV_open hgt, fun u hu huE ↦ ?_⟩
        obtain ⟨A, hA, hAq⟩ := huE.2.1
        exact not_lt_of_ge hAq (hu hA)
      · have hV_open : IsOpen {M : E →L[ℝ] F' | ψ (M (b i)) < (r : ℝ)} :=
          isOpen_lt heval_cont continuous_const
        refine ⟨_, usc_mapConvClosure (hF x hxΩ).2.2.1 hV_open hlt, fun u hu huE ↦ ?_⟩
        obtain ⟨B, hB, hrB⟩ := huE.2.2
        exact not_lt_of_ge hrB (hu hB)
    obtain ⟨U, hU, hU_disj⟩ := hdisj
    obtain ⟨u, huU, huE⟩ := mem_closure_iff_nhds.1 hxcl U hU
    exact hU_disj u huU huE
  change MeasurableSet E₀
  rw [hE₀_eq]
  exact hΩ.measurableSet.inter isClosed_closure.measurableSet

private lemma countable_lineSlice_coordGapSlice {m : ℕ} {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin (m + 1)) → F'}
    {Ψ : EuclideanSpace ℝ (Fin (m + 1)) → Set (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) (i : Fin (m + 1)) (ψ : F' →L[ℝ] ℝ)
    {q r : ℚ} (hqr : (q : ℝ) < (r : ℝ)) (x₀ : EuclideanSpace ℝ (Fin (m + 1))) :
    {t : ℝ | x₀ + t • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i ∈
      coordGapSlice Ψ Ω i ψ q r}.Countable := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  refine countable_of_isolated_ball fun t ht ↦ ?_
  let z := x₀ + t • b i
  have hF_conv := hF.mapConvClosure hΩ z ht.1
  let ε : ℝ := ((r : ℝ) - (q : ℝ)) / (4 * (‖ψ‖ + 1))
  have hε : 0 < ε := div_pos (sub_pos.2 hqr) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hΩ.mem_nhds ht.1)
    (eventually_nhdsWithin_iff.1 (hF_conv.2.2.2 ε hε)))
  refine ⟨δ, hδ, fun s ⟨hsE, hs_ball⟩ ↦ mem_singleton_iff.2 ?_⟩
  by_contra hst
  let u := x₀ + s • b i
  have huz_eq : u - z = (s - t) • b i := by
    dsimp only [u, z]; rw [sub_smul]; abel
  have huz_norm : ‖u - z‖ = |s - t| := by
    rw [huz_eq, norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one i, mul_one]
  have hu_ball : u ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_eq_norm, huz_norm]
    simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
  have hu_ne : u ≠ z := fun hEq ↦ by
    have h0 : ‖u - z‖ = 0 := by rw [hEq, sub_self, norm_zero]
    rw [huz_norm, abs_eq_zero, sub_eq_zero] at h0
    exact hst h0
  have hrem_u := (hball hu_ball).2 ⟨(hball hu_ball).1, hu_ne⟩
  obtain ⟨A, hA, hAq⟩ := hsE.2.1
  obtain ⟨B, hB, hrB⟩ := hsE.2.2
  have hnorm_diff : ‖(B - A) (u - z)‖ ≤ 2 * ε * |s - t| := by
    have hid : (B - A) (u - z) =
        (Fmap u - Fmap z - A (u - z)) - (Fmap u - Fmap z - B (u - z)) := by
      rw [sub_apply]; abel
    rw [hid]
    calc ‖(Fmap u - Fmap z - A (u - z)) - (Fmap u - Fmap z - B (u - z))‖
        ≤ ‖Fmap u - Fmap z - A (u - z)‖ + ‖Fmap u - Fmap z - B (u - z)‖ := norm_sub_le _ _
      _ ≤ ε * ‖u - z‖ + ε * ‖u - z‖ := add_le_add (hrem_u A hA) (hrem_u B hB)
      _ = 2 * ε * |s - t| := by rw [huz_norm]; ring
  have hst_pos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
  have hnorm_bi : ‖B (b i) - A (b i)‖ ≤ 2 * ε := by
    have h1 : |s - t| * ‖B (b i) - A (b i)‖ ≤ |s - t| * (2 * ε) := by
      calc |s - t| * ‖B (b i) - A (b i)‖
          = ‖(s - t) • (B (b i) - A (b i))‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖(B - A) (u - z)‖ := by
              rw [huz_eq, sub_apply, map_smul, map_smul, ← smul_sub]
        _ ≤ 2 * ε * |s - t| := hnorm_diff
        _ = |s - t| * (2 * ε) := by ring
    exact le_of_mul_le_mul_left h1 hst_pos
  have hrq_le : (r : ℝ) - (q : ℝ) ≤ ‖ψ‖ * (2 * ε) := by
    calc (r : ℝ) - (q : ℝ) ≤ ψ (B (b i)) - ψ (A (b i)) := sub_le_sub hrB hAq
      _ = ψ (B (b i) - A (b i)) := (map_sub ψ _ _).symm
      _ ≤ ‖ψ (B (b i) - A (b i))‖ := Real.le_norm_self _
      _ ≤ ‖ψ‖ * ‖B (b i) - A (b i)‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * (2 * ε) := mul_le_mul_of_nonneg_left hnorm_bi (norm_nonneg _)
  have hlt_half : ‖ψ‖ * (2 * ε) < (r : ℝ) - (q : ℝ) := by
    dsimp only [ε]
    have hden : 0 < ‖ψ‖ + 1 := by positivity
    have hfrac : ‖ψ‖ / (‖ψ‖ + 1) < 1 := (div_lt_one hden).2 (by linarith)
    calc ‖ψ‖ * (2 * (((r : ℝ) - (q : ℝ)) / (4 * (‖ψ‖ + 1))))
        = (‖ψ‖ / (‖ψ‖ + 1)) * (((r : ℝ) - (q : ℝ)) / 2) := by
            field_simp [hden.ne']; ring
      _ < 1 * (((r : ℝ) - (q : ℝ)) / 2) :=
            mul_lt_mul_of_pos_right hfrac (half_pos (sub_pos.2 hqr))
      _ = ((r : ℝ) - (q : ℝ)) / 2 := one_mul _
      _ < (r : ℝ) - (q : ℝ) := half_lt_self (sub_pos.2 hqr)
  linarith

private lemma volume_eq_zero_of_countable_lineSlice {m : ℕ} (i : Fin (m + 1))
    {E₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hE₀_meas : MeasurableSet E₀)
    (hline_cnt : ∀ x₀ : EuclideanSpace ℝ (Fin (m + 1)),
      {t : ℝ | x₀ + t • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i ∈ E₀}.Countable) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) E₀ = 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i)
  have mp : MeasurePreserving e (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  have hpre_meas : MeasurableSet (e.symm ⁻¹' E₀) := hE₀_meas.preimage e.symm.measurable
  have hpre_eq : e ⁻¹' (e.symm ⁻¹' E₀) = E₀ := by ext x; simp [e]
  calc (volume : Measure E) E₀
      = (volume : Measure E) (e ⁻¹' (e.symm ⁻¹' E₀)) := by rw [hpre_eq]
    _ = ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) (e.symm ⁻¹' E₀) :=
        mp.measure_preimage hpre_meas.nullMeasurableSet
    _ = ∫⁻ y : Fin m → ℝ,
          (volume : Measure ℝ) ((fun t ↦ (t, y)) ⁻¹' (e.symm ⁻¹' E₀)) ∂volume :=
        Measure.prod_apply_symm hpre_meas
    _ = ∫⁻ _ : Fin m → ℝ, 0 ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        let x₀ : E := WithLp.toLp 2 (i.insertNth (0 : ℝ) y)
        have hslice_eq : (fun t ↦ (t, y)) ⁻¹' (e.symm ⁻¹' E₀) =
            {t : ℝ | x₀ + t • b i ∈ E₀} := by
          ext t
          change e.symm (t, y) ∈ E₀ ↔ x₀ + t • b i ∈ E₀
          have he_symm : e.symm (t, y) = x₀ + t • b i := insertNth_toLp_eq_add_smul i t y
          rw [he_symm]
        rw [hslice_eq]
        exact (hline_cnt x₀).measure_zero volume
    _ = 0 := by simp

/-- Unconditional Norkin–Mikhalevich–Gupal measure-zero theorem: for every $\Psi$-semismooth
mapping `Fmap : EuclideanSpace ℝ (Fin n) → F'` on an open domain `Ω`, `mapConvClosure Ψ x` is a
singleton for Lebesgue-almost every `x ∈ Ω`. -/
theorem ae_mapConvClosure_eq_singleton_of_isPsiSemismoothOn {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] F', mapConvClosure Ψ x = {A} := by
  classical
  -- Step 1: Base case `n = 0` (the space of linear maps from `ℝ⁰` is a subsingleton).
  cases n with
  | zero =>
    have hsub : ∀ A B : EuclideanSpace ℝ (Fin 0) →L[ℝ] F', A = B := fun A B ↦
      ContinuousLinearMap.ext fun v ↦ by
        rw [show v = 0 from by ext i; exact Fin.elim0 i, map_zero, map_zero]
    refine .of_forall fun x hx ↦ ?_
    obtain ⟨A, hA⟩ := (mem_of_mem_nhds (hF x hx).2.1).mono (subset_mapConvClosure Ψ x)
    exact ⟨A, Subset.antisymm (fun B _ ↦ mem_singleton_iff.2 (hsub B A))
      (singleton_subset_iff.2 hA)⟩
  | succ m =>
    -- Step 2: Cover the non-singleton locus by countably many rational coordinate-gap slices.
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    let fb := Module.finBasis ℝ F'
    let ψ : Fin (Module.finrank ℝ F') → (F' →L[ℝ] ℝ) :=
      fun j ↦ (fb.coord j).toContinuousLinearMap
    have hsep : ∀ {A B : E →L[ℝ] F'}, A ≠ B →
        ∃ (i : Fin (m + 1)) (j : Fin (Module.finrank ℝ F')), ψ j (A (b i)) ≠ ψ j (B (b i)) := by
      intro A B hAB
      by_contra hno
      push Not at hno
      apply hAB
      exact ContinuousLinearMap.coe_inj.1 (b.toBasis.ext fun i ↦ fb.ext_elem fun j ↦ hno i j)
    let P := {p : Fin (m + 1) × Fin (Module.finrank ℝ F') × ℚ × ℚ //
      (p.2.2.1 : ℝ) < (p.2.2.2 : ℝ)}
    have hbad_sub :
        {x : E | ¬ (x ∈ Ω → ∃ A : E →L[ℝ] F', mapConvClosure Ψ x = {A})} ⊆
          ⋃ p : P, coordGapSlice Ψ Ω p.1.1 (ψ p.1.2.1) p.1.2.2.1 p.1.2.2.2 := by
      intro x hx
      push Not at hx
      rcases hx with ⟨hxΩ, hnot_sing⟩
      obtain ⟨A₀, hA₀⟩ := (mem_of_mem_nhds (hF x hxΩ).2.1).mono (subset_mapConvClosure Ψ x)
      have hex_ne : ∃ B₀ ∈ mapConvClosure Ψ x, B₀ ≠ A₀ := by
        by_contra hno
        push Not at hno
        exact hnot_sing A₀ (Subset.antisymm (fun B hB ↦ mem_singleton_iff.2 (hno B hB))
          (singleton_subset_iff.2 hA₀))
      obtain ⟨B₀, hB₀, hB₀_ne⟩ := hex_ne
      obtain ⟨i, j, hij⟩ := hsep hB₀_ne
      have hlt_pair : ∃ A ∈ mapConvClosure Ψ x, ∃ B ∈ mapConvClosure Ψ x,
          ψ j (A (b i)) < ψ j (B (b i)) := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨B₀, hB₀, A₀, hA₀, hlt⟩
        · exact ⟨A₀, hA₀, B₀, hB₀, hgt⟩
      obtain ⟨A, hA, B, hB, hAB_lt⟩ := hlt_pair
      obtain ⟨q, hAq, hqB⟩ := exists_rat_btwn hAB_lt
      obtain ⟨r, hqr, hrB⟩ := exists_rat_btwn hqB
      exact mem_iUnion.2 ⟨⟨(i, j, q, r), hqr⟩, hxΩ, ⟨A, hA, hAq.le⟩, ⟨B, hB, hrB.le⟩⟩
    -- Step 3: Each slice is measurable with countable 1D line slices, hence has measure zero.
    have hslice_null :
        ∀ p : P, (volume : Measure E)
          (coordGapSlice Ψ Ω p.1.1 (ψ p.1.2.1) p.1.2.2.1 p.1.2.2.2) = 0 := fun ⟨⟨i, j, q, r⟩, hqr⟩ ↦
      volume_eq_zero_of_countable_lineSlice i
        (measurableSet_coordGapSlice hΩ hF i (ψ j) q r)
        (countable_lineSlice_coordGapSlice hΩ hF i (ψ j) hqr)
    rw [ae_iff]
    exact measure_mono_null hbad_sub (measure_iUnion_null hslice_null)

/-- Measure-zero formulation of the unconditional Norkin–Mikhalevich–Gupal theorem: the set of
points in `Ω` where `mapConvClosure Ψ x` fails to be a singleton has Lebesgue measure zero. -/
theorem measure_diff_singletonLocus_eq_zero {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {x ∈ Ω | ¬ ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] F', mapConvClosure Ψ x = {A}} = 0 := by
  have hae := ae_iff.1 (ae_mapConvClosure_eq_singleton_of_isPsiSemismoothOn hΩ hF)
  convert hae using 2
  ext x
  simp

/-- Unconditional vector-valued almost-everywhere strict differentiability and singleton Clarke,
Bouligand, convex-closure, and correspondence sets for every $\Psi$-semismooth mapping on an open
Euclidean domain `Ω`. -/
theorem ae_strictDiff_and_singleton_of_isPsiSemismoothOn_uncond {n : ℕ}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Fmap : EuclideanSpace ℝ (Fin n) → F'}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] F')}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn Fmap Ψ Ω) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] F',
        Ψ x = {A} ∧ mapConvClosure Ψ x = {A} ∧ clarkeJacobian Fmap x = {A} ∧
          bouligandJacobian Fmap x = {A} ∧ HasStrictFDerivAt Fmap A x := by
  filter_upwards [ae_strictDiff_and_singleton_of_isPsiSemismoothOn hΩ hF
    (ae_mapConvClosure_eq_singleton_of_isPsiSemismoothOn hΩ hF)] with x hx hxΩ
  obtain ⟨A, hΨ, hcj, hbou, hstrict⟩ := hx hxΩ
  exact ⟨A, eq_singleton_of_mapConvClosure_eq_singleton (mem_of_mem_nhds (hF x hxΩ).2.1) hΨ,
    hΨ, hcj, hbou, hstrict⟩

/-- Unconditional scalar almost-everywhere strict differentiability and singleton Clarke
subdifferential, Bouligand Jacobian, convex-closure, and correspondence sets for every
$\Psi$-semismooth function on an open Euclidean domain `Ω`. -/
theorem ae_strictDiff_and_singleton_of_isPsiSemismoothOn_scalar_uncond {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hF : IsPsiSemismoothOn f Ψ Ω) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Ω → ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        Ψ x = {A} ∧ mapConvClosure Ψ x = {A} ∧ clarkeSubdiff f x = {A} ∧
          bouligandJacobian f x = {A} ∧ HasStrictFDerivAt f A x := by
  filter_upwards [ae_strictDiff_and_singleton_of_isPsiSemismoothOn_scalar hΩ hF
    (ae_mapConvClosure_eq_singleton_of_isPsiSemismoothOn hΩ hF)] with x hx hxΩ
  obtain ⟨A, hΨ, hcs, hbou, hstrict⟩ := hx hxΩ
  exact ⟨A, eq_singleton_of_mapConvClosure_eq_singleton (mem_of_mem_nhds (hF x hxΩ).2.1) hΨ,
    hΨ, hcs, hbou, hstrict⟩

end DifferentiabilityLocus

end VariationalAnalysis
