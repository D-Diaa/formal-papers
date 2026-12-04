module

public import PaperLib.Geometry.WaveFront.FrontNullFields

/-!
# Existence of Adapted Coordinates (`WaveFront.AdaptedChartExistence`)

100% proofs (under standard Lean axioms) (using only `propext`, `Classical.choice`, `Quot.sound`) of
the existence of
positively oriented adapted local coordinate systems for smooth wave fronts
`(f, ν) : dom → ℝ³ × S²` at every non-degenerate singular point of the first or second kind:

1. **Monotonicity & non-degeneracy of adapted coordinate systems**:
   - `WaveFront.IsFirstKindAdapted.mono`, `WaveFront.IsSecondKindAdapted.mono`,
   - `WaveFront.IsFirstKindAdapted.isFirstKindNonDegenerateAt`,
   - `WaveFront.IsSecondKindAdapted.isSecondKindNonDegenerateAt`.
2. **Existence of positively oriented adapted coordinate charts**:
   - `WaveFront.IsFrontOn.exists_orientedFirstKindAdaptedChart`: around any first-kind
     non-degenerate singular point `p ∈ dom` of a wave front `(f, ν)` on `dom`, there exist a local
     smooth diffeomorphism `ψ` (`ψ 0 = p`, `0 < planarJacDet ψ`), an open neighborhood `U` of `0`,
     and a smooth map `h : ℝ² → ℝ³` such that `IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U 0`.
   - `WaveFront.IsFrontOn.exists_orientedFirstKindAdaptedChart_of_isCuspidalEdgeAt`: specialization
     when `IsCuspidalEdgeAt f p`.
   - `WaveFront.IsFrontOn.exists_stronglyAdaptedSecondKindChart`: around any second-kind
     non-degenerate singular point `p ∈ dom`, there exist a local smooth diffeomorphism `ψ`
     (`ψ 0 = p`, `0 < planarJacDet ψ`), an open neighborhood `U` of `0`, `h : ℝ² → ℝ³`, and
     `ε : ℝ → ℝ` such that `IsStronglyAdaptedSecondKind (f ∘ ψ) (ν ∘ ψ) h ε U 0` (and hence
     also `IsSecondKindAdapted`).
   - `WaveFront.IsFrontOn.exists_stronglyAdaptedSecondKindChart_of_isSwallowtailFrontAt`:
     specialization when `IsSwallowtailFrontAt f p`.

## Main declarations

* `WaveFront.IsFirstKindAdapted.mono`, `WaveFront.IsSecondKindAdapted.mono`,
  `WaveFront.IsFirstKindAdapted.isFirstKindNonDegenerateAt`,
  `WaveFront.IsSecondKindAdapted.isSecondKindNonDegenerateAt`.
* `WaveFront.IsFrontOn.exists_orientedFirstKindAdaptedChart`,
  `WaveFront.IsFrontOn.exists_orientedFirstKindAdaptedChart_of_isCuspidalEdgeAt`,
  `WaveFront.IsFrontOn.exists_stronglyAdaptedSecondKindChart`,
  `WaveFront.IsFrontOn.exists_stronglyAdaptedSecondKindChart_of_isSwallowtailFrontAt`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Monotonicity and non-degeneracy of adapted coordinate systems -/

/-- Monotonicity of `IsFirstKindAdapted` under shrinking `U` to a smaller open neighborhood
`U' ⊆ U` of `p`. -/
theorem IsFirstKindAdapted.mono {f ν h : ℝ² → ℝ³} {U U' : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) (hU' : IsOpen U') (hsub : U' ⊆ U) (hp : p ∈ U') :
    IsFirstKindAdapted f ν h U' p :=
  ⟨⟨⟨hU', ha.contDiffOn_front.mono hsub, ha.contDiffOn_normal.mono hsub,
      fun _ hq ↦ ha.isFrontOn.isFrontalOn.2.2.2 _ (hsub hq)⟩,
    fun _ hq ↦ ha.isFrontOn.2 _ (hsub hq)⟩,
   hp, ha.contDiffOn_h.mono hsub,
   fun _ hq ↦ ha.partialV_eq (hsub hq),
   fun _ hq ↦ ha.inner_h_normal (hsub hq),
   fun _ hq ↦ ha.tripleProduct3_pos (hsub hq)⟩

/-- Monotonicity of `IsSecondKindAdapted` under shrinking `U` to a smaller open neighborhood
`U' ⊆ U` of `p`. -/
theorem IsSecondKindAdapted.mono {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U U' : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) (hU' : IsOpen U') (hsub : U' ⊆ U) (hp : p ∈ U') :
    IsSecondKindAdapted f ν h ε U' p :=
  ⟨⟨⟨hU', ha.contDiffOn_front.mono hsub, ha.contDiffOn_normal.mono hsub,
      fun _ hq ↦ ha.isFrontOn.isFrontalOn.2.2.2 _ (hsub hq)⟩,
    fun _ hq ↦ ha.isFrontOn.2 _ (hsub hq)⟩,
   hp, ha.contDiffOn_h.mono hsub, ha.contDiffOn_eps.mono hsub, ha.eps_at_p,
   fun _ hq ↦ ha.partialU_add_eq (hsub hq),
   fun _ hq ↦ ha.inner_h_normal (hsub hq),
   fun _ hq ↦ ha.tripleProduct3_pos (hsub hq)⟩

/-- In a first-kind adapted system, `p` is a first-kind non-degenerate singular point. -/
theorem IsFirstKindAdapted.isFirstKindNonDegenerateAt {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : IsFirstKindNonDegenerateAt f ν p := by
  obtain ⟨hnd, hpos⟩ := ha.isNonDegenerateSingularPoint
  refine ⟨hnd, fun _ ↦ EuclideanSpace.single 1 1, ⟨contDiffAt_const, ?_, ?_⟩, ?_⟩
  · intro h0; have := congrArg (fun v : ℝ² ↦ v 1) h0; simp at this
  · filter_upwards [ha.isOpen.mem_nhds ha.mem_domain] with q hq hlam0
    rw [ha.signedAreaDensity_eq hq] at hlam0
    have hqv : q 1 - p 1 = 0 := (mul_eq_zero.mp hlam0).resolve_right (ha.tripleProduct3_pos hq).ne'
    change partialV f q = 0
    rw [ha.partialV_eq hq, hqv, zero_smul]
  · change partialV (signedAreaDensity f ν) p ≠ 0
    exact hpos.ne'

/-- In a second-kind adapted system, `p` is a second-kind non-degenerate singular point. -/
theorem IsSecondKindAdapted.isSecondKindNonDegenerateAt {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) :
    IsSecondKindNonDegenerateAt f ν p := by
  obtain ⟨hnd, _⟩ := ha.isNonDegenerateSingularPoint
  have hnhds := ha.isOpen.mem_nhds ha.mem_domain
  let η : ℝ² → ℝ² := fun q ↦
    (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + ε (q 0) • EuclideanSpace.single 1 (1 : ℝ)
  have hη : IsFrontNullFieldAt f ν η p := by
    refine ⟨contDiffAt_const.add ((ha.contDiffOn_eps.contDiffAt hnhds).smul contDiffAt_const),
      ?_, ?_⟩
    · intro h0; have := congrArg (fun v : ℝ² ↦ v 0) h0; simp [η] at this
    · filter_upwards [hnhds] with q hq hlam0
      rw [ha.signedAreaDensity_eq hq] at hlam0
      have hqv : q 1 - p 1 = 0 :=
        (mul_eq_zero.mp hlam0).resolve_right (ha.tripleProduct3_pos hq).ne'
      rw [fderiv_eq_partialU_add_partialV]
      have hη0 : η q 0 = 1 := by simp [η]
      have hη1 : η q 1 = ε (q 0) := by simp [η]
      rw [hη0, hη1, one_smul, ha.partialU_add_eq hq, hqv, zero_smul]
  refine (ha.isFrontOn.isFrontalOn.isSecondKindNonDegenerateAt_iff_of_nullField
    ha.mem_domain hnd hη).mpr ?_
  have hηp : η p = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [η, ha.eps_at_p]
  rw [dirDeriv_def, hηp, ← partialU_def,
    partialU_eq_deriv ((ha.isFrontOn.isFrontalOn.contDiffAt_signedAreaDensity
      ha.mem_domain).differentiableAt (by simp))]
  have hev0 : (fun t : ℝ ↦ signedAreaDensity f ν (toLp 2 ![t, p 1])) =ᶠ[𝓝 (p 0)] fun _ ↦ 0 := by
    have hcont : Continuous (fun t : ℝ ↦ (toLp 2 ![t, p 1] : ℝ²)) := by
      have heq : (fun t : ℝ ↦ (toLp 2 ![t, p 1] : ℝ²)) =
          fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) := by
        funext t; ext i; fin_cases i <;> simp
      rw [heq]; exact (continuous_id.smul continuous_const).add continuous_const
    have htend : Tendsto (fun t : ℝ ↦ (toLp 2 ![t, p 1] : ℝ²)) (𝓝 (p 0)) (𝓝 p) :=
      Filter.Tendsto.mono_right hcont.continuousAt.tendsto (by
        have hpt : (toLp 2 ![p 0, p 1] : ℝ²) = p := by ext i; fin_cases i <;> simp
        rw [hpt])
    filter_upwards [htend.eventually hnhds] with t ht
    rw [ha.signedAreaDensity_eq ht]; simp
  rw [hev0.deriv_eq]; simp

/-! ### 2. Shared Hadamard vertical factorization & open-ball helpers -/

/-- Smooth vertical Hadamard factorization on an open ball `Metric.ball 0 r` around `0`: if
`G : ℝ² → ℝ³` is $C^\infty$ on `Metric.ball 0 r` and vanishes whenever `q 1 = 0`, then
`h = fun q ↦ ∑ i, verticalFactor (fun x ↦ G x i) 0 q • e_i` is $C^\infty$ on `Metric.ball 0 r`
and satisfies `G q = q 1 • h q` everywhere on `Metric.ball 0 r`. -/
private theorem exists_verticalFactor3On {G : ℝ² → ℝ³} {r : ℝ} (_hr : 0 < r)
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : ℝ²) r))
    (hG0 : ∀ q ∈ Metric.ball (0 : ℝ²) r, q 1 = 0 → G q = 0) :
    ∃ h : ℝ² → ℝ³, ContDiffOn ℝ ∞ h (Metric.ball (0 : ℝ²) r) ∧
      ∀ q ∈ Metric.ball (0 : ℝ²) r, G q = q 1 • h q := by
  let P3 (i : Fin 3) : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  have hGi_c (i : Fin 3) : ContDiffOn ℝ ∞ (fun q ↦ G q i) (Metric.ball 0 r) :=
    (P3 i).contDiff.contDiffOn.comp hG (mapsTo_univ _ _)
  let hi (i : Fin 3) : ℝ² → ℝ := verticalFactor (fun q ↦ G q i) 0
  have hhi_c (i : Fin 3) : ContDiffOn ℝ ∞ (hi i) (Metric.ball 0 r) :=
    contDiffOn_verticalFactor (hGi_c i)
  let h : ℝ² → ℝ³ := fun q ↦
    hi 0 q • EuclideanSpace.single 0 (1 : ℝ) +
    hi 1 q • EuclideanSpace.single 1 (1 : ℝ) +
    hi 2 q • EuclideanSpace.single 2 (1 : ℝ)
  have hhc : ContDiffOn ℝ ∞ h (Metric.ball 0 r) :=
    (((hhi_c 0).smul contDiffOn_const).add ((hhi_c 1).smul contDiffOn_const)).add
      ((hhi_c 2).smul contDiffOn_const)
  have hfac (i : Fin 3) {q : ℝ²} (hq : q ∈ Metric.ball 0 r) : G q i = q 1 * hi i q := by
    refine (verticalFactor_mul_eq ((hGi_c i).of_le (by simp)) (fun z hz hz0 ↦ ?_) hq).trans
      (by simp [hi, smul_eq_mul])
    have hz0' : z 1 = 0 := by simpa using hz0
    simp [hG0 z hz hz0']
  refine ⟨h, hhc, fun q hq ↦ ?_⟩
  ext i
  fin_cases i <;> [simpa [h] using hfac 0 hq; simpa [h] using hfac 1 hq; simpa [h] using hfac 2 hq]

/-- If `a : ℝ² → ℝ` is continuous on `Metric.ball 0 r` and `q 1 * a q = 0` on
`Metric.ball 0 r`, then `a q = 0` everywhere on `Metric.ball 0 r`. -/
private theorem eq_zero_on_ball_of_mul_coord1 {a : ℝ² → ℝ} {r : ℝ}
    (ha : ContinuousOn a (Metric.ball (0 : ℝ²) r))
    (hmul : ∀ q ∈ Metric.ball (0 : ℝ²) r, q 1 * a q = 0) :
    ∀ q ∈ Metric.ball (0 : ℝ²) r, a q = 0 := by
  intro q hq
  by_cases hqv : q 1 = 0
  · let c : ℝ → ℝ² := fun t ↦ q + t • EuclideanSpace.single 1 (1 : ℝ)
    have hct : Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
      have hc0 : c 0 = q := by simp [c]
      have hc_at : ContinuousAt c 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact (hc0 ▸ hc_at.tendsto).mono_left nhdsWithin_le_nhds
    have hcont_q : ContinuousAt a q := ha.continuousAt (Metric.isOpen_ball.mem_nhds hq)
    have hlim : Tendsto (a ∘ c) (𝓝[≠] (0 : ℝ)) (𝓝 (a q)) := hcont_q.tendsto.comp hct
    have hev0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (a ∘ c) t = 0 := by
      filter_upwards [hct.eventually (Metric.isOpen_ball.mem_nhds hq),
        self_mem_nhdsWithin] with t ht_ball ht_ne
      have ht_ne0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
      have hct1 : (c t) 1 ≠ 0 := by simp [c, hqv, ht_ne0]
      exact (mul_eq_zero.mp (hmul (c t) ht_ball)).resolve_left hct1
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  · exact (mul_eq_zero.mp (hmul q hq)).resolve_left hqv

/-- Construct a smooth `OpenPartialHomeomorph ℝ² ℝ²` at `0` from `Ψ : ℝ² → ℝ²` with
`ContDiffAt ℝ ∞ Ψ 0`, `Ψ 0 = p`, `0 < planarJacDet Ψ 0`, giving a smaller open ball
`Metric.ball 0 r ⊆ ψ.source` on which `ψ` is $C^\infty$, `MapsTo ψ (Metric.ball 0 r) dom`,
`ψ q = Ψ q`, and `0 < planarJacDet ψ q`. -/
private theorem exists_oriented_chart_on_ball {Ψ : ℝ² → ℝ²} {W dom : Set ℝ²} {p : ℝ²}
    (hW : IsOpen W) (h0W : (0 : ℝ²) ∈ W) (hdom : IsOpen dom) (hp : p ∈ dom)
    (hΨ_on : ContDiffOn ℝ ∞ Ψ W) (hΨ0 : Ψ 0 = p) (hdet0 : 0 < planarJacDet Ψ 0) :
    ∃ (ψ : OpenPartialHomeomorph ℝ² ℝ²) (r : ℝ),
      0 < r ∧ (ψ : ℝ² → ℝ²) = Ψ ∧ Metric.ball (0 : ℝ²) r ⊆ ψ.source ∧
      MapsTo ψ (Metric.ball (0 : ℝ²) r) dom ∧ ψ 0 = p ∧
      ContDiffOn ℝ ∞ ψ (Metric.ball (0 : ℝ²) r) ∧ ContDiffAt ℝ ∞ ψ.symm p ∧
      ∀ q ∈ Metric.ball (0 : ℝ²) r, 0 < planarJacDet ψ q := by
  have hΨ_c : ContDiffAt ℝ ∞ Ψ 0 := hΨ_on.contDiffAt (hW.mem_nhds h0W)
  obtain ⟨ψ, hψ_coe, h0_ψ, hψ_c, hψs_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΨ_c hdet0.ne'
  rw [hΨ0] at hψs_c
  have hψ0_eq : ψ 0 = p := by simp [hψ_coe, hΨ0]
  have hmaps_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), ψ q ∈ dom :=
    (hψ0_eq ▸ hψ_c.continuousAt.tendsto).eventually (hdom.mem_nhds hp)
  have hcd_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), ContDiffAt ℝ ∞ ψ q := by
    rw [hψ_coe]
    filter_upwards [hW.mem_nhds h0W] with q hq
    exact hΨ_on.contDiffAt (hW.mem_nhds hq)
  have hdet_ψ0 : 0 < planarJacDet ψ 0 := by rwa [hψ_coe]
  have hdet_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), 0 < planarJacDet ψ q :=
    (planarJacDet_contDiffAt hψ_c).continuousAt.eventually (Ioi_mem_nhds hdet_ψ0)
  have hall : ∀ᶠ q in 𝓝 (0 : ℝ²),
      q ∈ ψ.source ∧ ψ q ∈ dom ∧ ContDiffAt ℝ ∞ ψ q ∧ 0 < planarJacDet ψ q := by
    filter_upwards [ψ.open_source.mem_nhds h0_ψ, hmaps_ev, hcd_ev, hdet_ev] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ψ, r, hr_pos, hψ_coe, fun q hq ↦ (hball hq).1, fun q hq ↦ (hball hq).2.1,
    hψ0_eq, fun q hq ↦ (hball hq).2.2.1.contDiffWithinAt, hψs_c,
    fun q hq ↦ (hball hq).2.2.2⟩

/-! ### 3. Existence of positively oriented first-kind adapted coordinates -/

/-- **Existence of a positively oriented first-kind adapted coordinate chart (standard Lean axioms
  only)**:
for any smooth wave front `(f, ν)` on `dom` and any first-kind non-degenerate singular point
`p ∈ dom`, there exist a local smooth diffeomorphism `ψ : OpenPartialHomeomorph ℝ² ℝ²`, an open
neighborhood `U` of `0`, and a smooth vector field `h : ℝ² → ℝ³` such that `ψ 0 = p`,
`U ⊆ ψ.source`, `MapsTo ψ U dom`, `0 < planarJacDet ψ q` on `U`, `ψ` is $C^\infty$ on `U` with
$C^\infty$ inverse at `p`, and `IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U 0`. -/
theorem IsFrontOn.exists_orientedFirstKindAdaptedChart {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (h1 : IsFirstKindNonDegenerateAt f ν p) :
    ∃ (ψ : OpenPartialHomeomorph ℝ² ℝ²) (U : Set ℝ²) (h : ℝ² → ℝ³),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ ψ.source ∧ MapsTo ψ U dom ∧ ψ 0 = p ∧
      ContDiffOn ℝ ∞ ψ U ∧ ContDiffAt ℝ ∞ ψ.symm p ∧
      (∀ q ∈ U, 0 < planarJacDet ψ q) ∧
      IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U 0 := by
  obtain ⟨hnd, η, hη, hη_lam⟩ := h1
  set Λ := signedAreaDensity f ν
  have hdom : IsOpen dom := hf.isFrontalOn.isOpen
  have hΛ_on : ContDiffOn ℝ ∞ Λ dom := hf.isFrontalOn.contDiffOn_signedAreaDensity
  obtain ⟨γ, δ₀, hδ₀, hγ_on, hγ0, hdγ, hγ_sing⟩ :=
    exists_regular_levelCurve_contDiffOn hdom hp hΛ_on hnd.1 hnd.2
  have hγ_c : ContDiffAt ℝ ∞ γ 0 :=
    hγ_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
  have hγ_sing_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Λ (γ t) = 0 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
      fun t ht ↦ (hγ_sing t ht).2
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  obtain ⟨η', hη'_on, hη'⟩ :=
    hf.isFrontalOn.exists_contDiffOn_isFrontNullFieldAt hp hnd
  have hη'_lam : dirDeriv η' Λ p ≠ 0 :=
    (hf.isFrontalOn.isFirstKindNonDegenerateAt_iff_of_nullField hp hnd hη').mp
      ⟨hnd, η, hη, hη_lam⟩
  have hdet_γη' : deriv γ 0 0 * η' p 1 - deriv γ 0 1 * η' p 0 ≠ 0 :=
    (hf.isFrontalOn.isFirstKindNonDegenerateAt_iff_det_singularCurve hp hnd hη'
      hγ_c hγ0 hdγ hγ_sing_ev).mp ⟨hnd, η', hη', hη'_lam⟩
  let t₂ : ℝ := if 0 < dirDeriv η' Λ p then 1 else -1
  have ht₂_ne : t₂ ≠ 0 := by dsimp [t₂]; split_ifs <;> norm_num
  have ht₂_pos : 0 < t₂ * dirDeriv η' Λ p := by
    dsimp [t₂]; split_ifs with hp1
    · linarith
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp hp1) hη'_lam)
  let det₀' : ℝ := deriv γ 0 0 * (t₂ * η' p 1) - deriv γ 0 1 * (t₂ * η' p 0)
  have hdet₀'_ne : det₀' ≠ 0 := by
    have : det₀' = t₂ * (deriv γ 0 0 * η' p 1 - deriv γ 0 1 * η' p 0) := by dsimp [det₀']; ring
    rw [this]; exact mul_ne_zero ht₂_ne hdet_γη'
  let t₁ : ℝ := if 0 < det₀' then 1 else -1
  have ht₁_pos : 0 < t₁ * det₀' := by
    dsimp [t₁]; split_ifs with hp2
    · linarith
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp hp2) hdet₀'_ne)
  let W₁ : Set ℝ² := {q : ℝ² | |t₁ * q 0| < δ₀}
  have hW₁_open : IsOpen W₁ :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul P0.continuous)) continuous_const
  have h0W₁ : (0 : ℝ²) ∈ W₁ := by simpa [W₁] using hδ₀
  let Ψ : ℝ² → ℝ² := fun q ↦ γ (t₁ * P0 q) + (t₂ * P1 q) • η' (γ (t₁ * P0 q))
  have hγ_maps_W₁ : MapsTo (fun q : ℝ² ↦ t₁ * P0 q) W₁ (Metric.ball (0 : ℝ) δ₀) := by
    intro q hq
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hq
  have hγ_comp_on : ContDiffOn ℝ ∞ (fun q : ℝ² ↦ γ (t₁ * P0 q)) W₁ :=
    hγ_on.comp (contDiffOn_const.mul P0.contDiff.contDiffOn) hγ_maps_W₁
  have hγ_comp_maps : MapsTo (fun q : ℝ² ↦ γ (t₁ * P0 q)) W₁ dom := fun q hq ↦
    (hγ_sing (t₁ * P0 q) (hγ_maps_W₁ hq)).1
  have hη'_comp_on : ContDiffOn ℝ ∞ (fun q : ℝ² ↦ η' (γ (t₁ * P0 q))) W₁ :=
    hη'_on.comp hγ_comp_on hγ_comp_maps
  have hΨ_on : ContDiffOn ℝ ∞ Ψ W₁ :=
    hγ_comp_on.add ((contDiffOn_const.mul P1.contDiff.contDiffOn).smul hη'_comp_on)
  have hγ_comp_c : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ γ (t₁ * P0 q)) 0 :=
    hγ_comp_on.contDiffAt (hW₁_open.mem_nhds h0W₁)
  have hΨ_c : ContDiffAt ℝ ∞ Ψ 0 := hΨ_on.contDiffAt (hW₁_open.mem_nhds h0W₁)
  have hΨ0 : Ψ 0 = p := by simp [Ψ, P0, P1, hγ0]
  have hΨ_u0 : partialU Ψ 0 = t₁ • deriv γ 0 := by
    rw [partialU_eq_deriv (hΨ_c.differentiableAt (by simp))]
    have hline : (fun t : ℝ ↦ Ψ (toLp 2 ![t, (0 : ℝ²) 1])) = fun t ↦ γ (t₁ * t) := by
      funext t; simp [Ψ, P0, P1]
    have h00 : (0 : ℝ²) 0 = 0 := rfl
    rw [hline, h00]
    have hγ_d_zero : HasFDerivAt γ (fderiv ℝ γ (t₁ * 0)) (t₁ * 0) := by
      rw [mul_zero]; exact (hγ_c.differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ γ (t₁ * t)) (fderiv ℝ γ (t₁ * 0) (t₁ * 1)) 0 :=
      hγ_d_zero.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul t₁)
    have h1 : fderiv ℝ γ 0 1 = deriv γ 0 :=
      (hγ_c.differentiableAt (by simp)).hasFDerivAt.hasDerivAt.deriv.symm
    rw [hd.deriv, mul_zero, show (t₁ * (1 : ℝ)) = t₁ • (1 : ℝ) from by simp, map_smul, h1]
  have hΨ_v0 : partialV Ψ 0 = t₂ • η' p := by
    rw [partialV_eq_deriv (hΨ_c.differentiableAt (by simp))]
    have hline : (fun t : ℝ ↦ Ψ (toLp 2 ![(0 : ℝ²) 0, t])) =
        fun t ↦ p + (t₂ * t) • η' p := by
      funext t; simp [Ψ, P0, P1, hγ0]
    rw [hline]
    have hd : HasDerivAt (fun t : ℝ ↦ p + (t₂ * t) • η' p) (0 + (t₂ * 1) • η' p) 0 :=
      (hasDerivAt_const _ _).add (((hasDerivAt_id 0).const_mul t₂).smul_const _)
    simpa using hd.deriv
  have hΨ_det0 : 0 < planarJacDet Ψ 0 := by
    rw [planarJacDet_def, hΨ_u0, hΨ_v0]
    have heq : (t₁ • deriv γ 0) 0 * (t₂ • η' p) 1 - (t₁ • deriv γ 0) 1 * (t₂ • η' p) 0 =
        t₁ * det₀' := by
      simp [det₀']; ring
    rw [heq]; exact ht₁_pos
  obtain ⟨ψ, r₀, hr₀, hψ_coe, hsrc₀, hmaps₀, hψ0, hψ_on₀, hψs_c, hdet₀⟩ :=
    exists_oriented_chart_on_ball hW₁_open h0W₁ hdom hp hΨ_on hΨ0 hΨ_det0
  let f₁ : ℝ² → ℝ³ := f ∘ ψ
  let ν₁ : ℝ² → ℝ³ := ν ∘ ψ
  have hf_pull₀ : IsFrontOn f₁ ν₁ (Metric.ball 0 r₀) :=
    hf.comp_diffeo Metric.isOpen_ball hψ_on₀ hmaps₀ (fun q hq ↦ (hdet₀ q hq).ne')
  have hfv_van : ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 = 0 → partialV f₁ q = 0 := by
    have hball_u : ∀ᶠ q : ℝ² in 𝓝 0, |t₁ * q 0| < δ₀ := by
      have hc : Continuous (fun q : ℝ² ↦ |t₁ * q 0|) :=
        continuous_abs.comp (continuous_const.mul P0.continuous)
      exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa [abs_zero] using hδ₀))
    have hγ_tend : Tendsto (fun q : ℝ² ↦ γ (t₁ * P0 q)) (𝓝 0) (𝓝 p) := by
      have hp0 : γ (t₁ * P0 0) = p := by simp [P0, hγ0]
      exact hp0 ▸ hγ_comp_c.continuousAt.tendsto
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀), hball_u,
      hγ_tend.eventually hη'.2.2] with q hq_ball hq_u hnq hqv
    have hfq_c : ContDiffAt ℝ ∞ f (ψ q) :=
      hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds (hmaps₀ hq_ball))
    have hψq : ContDiffAt ℝ ∞ ψ q := hψ_on₀.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)
    have hΨ_v_eq : partialV Ψ q = t₂ • η' (γ (t₁ * q 0)) := by
      have hdiff_v : DifferentiableAt ℝ Ψ q := (hψ_coe ▸ hψq).differentiableAt (by simp)
      rw [partialV_eq_deriv hdiff_v]
      have hline : (fun t : ℝ ↦ Ψ (toLp 2 ![q 0, t])) =
          fun t ↦ γ (t₁ * q 0) + (t₂ * t) • η' (γ (t₁ * q 0)) := by
        funext t; simp [Ψ, P0, P1]
      rw [hline]
      have hd : HasDerivAt (fun t : ℝ ↦ γ (t₁ * q 0) + (t₂ * t) • η' (γ (t₁ * q 0)))
          (0 + (t₂ * 1) • η' (γ (t₁ * q 0))) (q 1) :=
        (hasDerivAt_const _ _).add (((hasDerivAt_id (q 1)).const_mul t₂).smul_const _)
      simpa using hd.deriv
    have hψq_eq : ψ q = γ (t₁ * q 0) := by
      rw [hψ_coe]; simp [Ψ, P0, P1, hqv]
    have hmem_ball : t₁ * q 0 ∈ Metric.ball (0 : ℝ) δ₀ := by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hq_u
    have hnull_r : fderiv ℝ f (γ (t₁ * q 0)) (η' (γ (t₁ * q 0))) = 0 :=
      hnq (hγ_sing (t₁ * q 0) hmem_ball).2
    rw [partialV_def, fderiv_comp q (hfq_c.differentiableAt (by simp))
        (hψq.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, ← partialV_def,
      hψ_coe, hΨ_v_eq, map_smul, ← hψ_coe, hψq_eq, hnull_r, smul_zero]
  obtain ⟨r₁, hr₁_pos, hball₁⟩ := Metric.eventually_nhds_iff.mp hfv_van
  let r₂ := min r₀ r₁
  have hr₂ : 0 < r₂ := lt_min hr₀ hr₁_pos
  have hf_pull₂ : IsFrontOn f₁ ν₁ (Metric.ball 0 r₂) :=
    ⟨⟨Metric.isOpen_ball, hf_pull₀.isFrontalOn.contDiffOn_front.mono
        (Metric.ball_subset_ball (min_le_left _ _)),
      hf_pull₀.isFrontalOn.contDiffOn_normal.mono (Metric.ball_subset_ball (min_le_left _ _)),
      fun q hq ↦ hf_pull₀.isFrontalOn.2.2.2 q (Metric.ball_subset_ball (min_le_left _ _) hq)⟩,
      fun q hq ↦ hf_pull₀.2 q (Metric.ball_subset_ball (min_le_left _ _) hq)⟩
  have hf₁_v_on : ContDiffOn ℝ ∞ (partialV f₁) (Metric.ball 0 r₂) :=
    hf_pull₂.isFrontalOn.contDiffOn_front.partialV Metric.isOpen_ball le_rfl
  obtain ⟨h, hh_on, hfac⟩ := exists_verticalFactor3On hr₂ hf₁_v_on fun q hq hqv ↦
    hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _)) hqv
  have hh0_c : ContDiffAt ℝ ∞ h 0 :=
    hh_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))
  have hf₁_0 : ContDiffAt ℝ ∞ f₁ 0 :=
    hf_pull₂.isFrontalOn.contDiffOn_front.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))
  have hν₁_0 : ContDiffAt ℝ ∞ ν₁ 0 :=
    hf_pull₂.isFrontalOn.contDiffOn_normal.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))
  have hdet_pos0 : 0 < tripleProduct3 (partialU f₁ 0) (h 0) (ν₁ 0) := by
    have hfac_lam : signedAreaDensity f₁ ν₁ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ q 1 * tripleProduct3 (partialU f₁ q) (h q) (ν₁ q) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂)] with q hq
      rw [signedAreaDensity_def, hfac q hq, tripleProduct3_smul_mid]
    have hD_c : ContDiffAt ℝ ∞ (fun q ↦ tripleProduct3 (partialU f₁ q) (h q) (ν₁ q)) 0 := by
      have hfu := hf₁_0.partialU (m := ∞) (by simp)
      have hfun : (fun q ↦ tripleProduct3 (partialU f₁ q) (h q) (ν₁ q)) =
          fun q ↦ inner ℝ (cross3 (partialU f₁ q) (h q)) (ν₁ q) :=
        funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
      rw [hfun]; exact (contDiff_cross3_prod.contDiffAt.comp 0 (hfu.prodMk hh0_c)).inner ℝ hν₁_0
    have hparV_D : partialV (signedAreaDensity f₁ ν₁) 0 =
        tripleProduct3 (partialU f₁ 0) (h 0) (ν₁ 0) := by
      have hP1_v : partialV (⇑P1) 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
      have hfac_lam' : signedAreaDensity f₁ ν₁ =ᶠ[𝓝 (0 : ℝ²)]
          fun q ↦ P1 q * tripleProduct3 (partialU f₁ q) (h q) (ν₁ q) := hfac_lam
      rw [partialV_def, hfac_lam'.fderiv_eq, ← partialV_def,
        partialV_mul P1.differentiableAt (hD_c.differentiableAt (by simp)), hP1_v]
      simp [P1]
    have hcomp_lam : signedAreaDensity f₁ ν₁ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ planarJacDet ψ q * Λ (ψ q) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with q hq
      have hfq : ContDiffAt ℝ ∞ f (ψ q) :=
        hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds (hmaps₀ hq))
      have hψq : ContDiffAt ℝ ∞ ψ q := hψ_on₀.contDiffAt (Metric.isOpen_ball.mem_nhds hq)
      exact signedAreaDensity_comp (hfq.differentiableAt (by simp)) (hψq.differentiableAt (by simp))
    have hparV_comp : partialV (signedAreaDensity f₁ ν₁) 0 =
        planarJacDet ψ 0 * dirDeriv (t₂ • η') Λ p := by
      have hψ_0 : ContDiffAt ℝ ∞ ψ 0 :=
        hψ_on₀.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
      have hΛd : DifferentiableAt ℝ Λ p :=
        (hΛ_on.contDiffAt (hdom.mem_nhds hp)).differentiableAt (by simp)
      rw [partialV_def, hcomp_lam.fderiv_eq, ← partialV_def]
      change partialV (fun q ↦ planarJacDet ψ q * (Λ ∘ ψ) q) 0 = _
      rw [partialV_mul ((planarJacDet_contDiffAt hψ_0).differentiableAt (by simp))
          ((hψ0 ▸ hΛd).comp 0 (hψ_0.differentiableAt (by simp)))]
      have hΛψ0 : (Λ ∘ ψ) 0 = 0 := by
        change Λ (ψ 0) = 0; rw [hψ0]; exact hnd.1
      have hΛψ_v : partialV (Λ ∘ ψ) 0 = dirDeriv (t₂ • η') Λ p := by
        rw [partialV_def, fderiv_comp 0 (hψ0 ▸ hΛd) (hψ_0.differentiableAt (by simp)),
          ContinuousLinearMap.comp_apply, ← partialV_def, hψ_coe, hΨ_v0, ← hψ_coe, hψ0,
          dirDeriv_def]
        rfl
      rw [hΛψ0, mul_zero, zero_add, hΛψ_v]
    rw [← hparV_D, hparV_comp]
    have hdir_eq : dirDeriv (t₂ • η') Λ p = t₂ * dirDeriv η' Λ p := by
      rw [dirDeriv_def, dirDeriv_def, Pi.smul_apply, map_smul, smul_eq_mul]
    rw [hdir_eq]
    exact mul_pos (by rwa [hψ_coe]) ht₂_pos
  have hD_cont : ContinuousAt (fun q ↦ tripleProduct3 (partialU f₁ q) (h q) (ν₁ q)) 0 := by
    have hfu := hf₁_0.partialU (m := ∞) (by simp)
    have hfun : (fun q ↦ tripleProduct3 (partialU f₁ q) (h q) (ν₁ q)) =
        fun q ↦ inner ℝ (cross3 (partialU f₁ q) (h q)) (ν₁ q) :=
      funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
    rw [hfun]; exact (contDiff_cross3_prod.continuous.continuousAt.comp
      (hfu.continuousAt.prodMk hh0_c.continuousAt)).inner hν₁_0.continuousAt
  obtain ⟨r₃, hr₃_pos, hball₃⟩ :=
    Metric.eventually_nhds_iff.mp (hD_cont.eventually (Ioi_mem_nhds hdet_pos0))
  let r := min r₂ r₃
  have hr : 0 < r := lt_min hr₂ hr₃_pos
  let U : Set ℝ² := Metric.ball 0 r
  have hsub2 : U ⊆ Metric.ball 0 r₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub0 : U ⊆ Metric.ball 0 r₀ := hsub2.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hf_pullU : IsFrontOn f₁ ν₁ U :=
    ⟨⟨Metric.isOpen_ball, hf_pull₂.isFrontalOn.contDiffOn_front.mono hsub2,
      hf_pull₂.isFrontalOn.contDiffOn_normal.mono hsub2,
      fun q hq ↦ hf_pull₂.isFrontalOn.2.2.2 q (hsub2 hq)⟩,
      fun q hq ↦ hf_pull₂.2 q (hsub2 hq)⟩
  have h_orth : ∀ q ∈ U, inner ℝ (h q) (ν₁ q) = 0 := by
    refine eq_zero_on_ball_of_mul_coord1 ?_ (fun q hq ↦ ?_)
    · exact (hh_on.mono hsub2).continuousOn.inner
        hf_pullU.isFrontalOn.contDiffOn_normal.continuousOn
    · rw [← real_inner_smul_left, ← hfac q (hsub2 hq)]
      exact hf_pullU.isFrontalOn.inner_partialV_normal hq
  refine ⟨ψ, U, h, Metric.isOpen_ball, Metric.mem_ball_self hr, hsub0.trans hsrc₀,
    hmaps₀.mono_left hsub0, hψ0, hψ_on₀.mono hsub0, hψs_c, fun q hq ↦ hdet₀ q (hsub0 hq),
    ⟨hf_pullU, Metric.mem_ball_self hr, hh_on.mono hsub2, fun q hq ↦ ?_, h_orth, fun q hq ↦ ?_⟩⟩
  · simpa using hfac q (hsub2 hq)
  · exact hball₃ (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))

/-- Specialization of `exists_orientedFirstKindAdaptedChart` when `f` is a cuspidal edge at `p`. -/
theorem IsFrontOn.exists_orientedFirstKindAdaptedChart_of_isCuspidalEdgeAt {f ν : ℝ² → ℝ³}
    {dom : Set ℝ²} (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hce : IsCuspidalEdgeAt f p) :
    ∃ (ψ : OpenPartialHomeomorph ℝ² ℝ²) (U : Set ℝ²) (h : ℝ² → ℝ³),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ ψ.source ∧ MapsTo ψ U dom ∧ ψ 0 = p ∧
      ContDiffOn ℝ ∞ ψ U ∧ ContDiffAt ℝ ∞ ψ.symm p ∧
      (∀ q ∈ U, 0 < planarJacDet ψ q) ∧
      IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U 0 :=
  hf.exists_orientedFirstKindAdaptedChart hp
    (hf.isFrontalOn.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt hp hce)

/-! ### 4. Existence of strongly adapted second-kind coordinates -/

/-- **Existence of a positively oriented strongly adapted second-kind coordinate chart (standard
  Lean axioms only)**:
for any smooth wave front `(f, ν)` on `dom` and any second-kind non-degenerate singular point
`p ∈ dom`,
there exist a local smooth diffeomorphism `ψ : OpenPartialHomeomorph ℝ² ℝ²`, an open neighborhood
`U` of `0`, a smooth vector field `h : ℝ² → ℝ³`, and a smooth scalar function `ε : ℝ → ℝ` with
`ε 0 = 0` such that `ψ 0 = p`, `U ⊆ ψ.source`, `MapsTo ψ U dom`, `0 < planarJacDet ψ q` on `U`,
`ψ` is $C^\infty$ on `U` with $C^\infty$ inverse at `p`, and
`IsStronglyAdaptedSecondKind (f ∘ ψ) (ν ∘ ψ) h ε U 0` (in particular, `IsSecondKindAdapted`). -/
theorem IsFrontOn.exists_stronglyAdaptedSecondKindChart {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (h2 : IsSecondKindNonDegenerateAt f ν p) :
    ∃ (ψ : OpenPartialHomeomorph ℝ² ℝ²) (U : Set ℝ²) (h : ℝ² → ℝ³) (ε : ℝ → ℝ),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ ψ.source ∧ MapsTo ψ U dom ∧ ψ 0 = p ∧
      ContDiffOn ℝ ∞ ψ U ∧ ContDiffAt ℝ ∞ ψ.symm p ∧
      (∀ q ∈ U, 0 < planarJacDet ψ q) ∧
      IsStronglyAdaptedSecondKind (f ∘ ψ) (ν ∘ ψ) h ε U 0 := by
  have hnd := h2.1
  obtain ⟨η, hη⟩ :=
    hf.isFrontalOn.exists_isFrontNullFieldAt_of_isNonDegenerateSingularPoint hp hnd
  have hη_lam0 : dirDeriv η (signedAreaDensity f ν) p = 0 := h2.2 η hη
  set Λ := signedAreaDensity f ν
  have hdom : IsOpen dom := hf.isFrontalOn.isOpen
  have hΛ_on : ContDiffOn ℝ ∞ Λ dom := hf.isFrontalOn.contDiffOn_signedAreaDensity
  obtain ⟨γ, δ₀, hδ₀, hγ_on, hγ0, hdγ, hγ_sing⟩ :=
    exists_regular_levelCurve_contDiffOn hdom hp hΛ_on hnd.1 hnd.2
  have hγ_c : ContDiffAt ℝ ∞ γ 0 :=
    hγ_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
  have hγ_sing_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Λ (γ t) = 0 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
      fun t ht ↦ (hγ_sing t ht).2
  have hdet_γη : deriv γ 0 0 * η p 1 - deriv γ 0 1 * η p 0 = 0 :=
    (hf.isFrontalOn.isSecondKindNonDegenerateAt_iff_det_singularCurve hp hnd hη
      hγ_c hγ0 hdγ hγ_sing_ev).mp h2
  -- Choose a constant transverse vector `w` with `dirDeriv (fun _ ↦ w) Λ p > 0`.
  let gΛ : ℝ² := toLp 2 ![partialU Λ p, partialV Λ p]
  have hgΛ_ne : gΛ ≠ 0 := by
    intro h0
    rcases (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hnd.2 with hu | hv
    · exact hu (by simpa [gΛ] using congrArg (fun v : ℝ² ↦ v 0) h0)
    · exact hv (by simpa [gΛ] using congrArg (fun v : ℝ² ↦ v 1) h0)
  have hgΛ_dir_pos : 0 < dirDeriv (fun _ ↦ gΛ) Λ p := by
    rw [dirDeriv_def, fderiv_eq_partialU_add_partialV, smul_eq_mul, smul_eq_mul]
    have hsq : partialU Λ p * partialU Λ p + partialV Λ p * partialV Λ p > 0 := by
      rcases (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hnd.2 with hu | hv
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hu) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hv)
    simpa [gΛ] using hsq
  -- Sign `s₁` so `det(s₁ γ'(0), gΛ) > 0`.
  have hcomp0 : deriv (Λ ∘ γ) 0 = 0 := by
    have hev : Λ ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hγ_sing_ev
    rw [hev.deriv_eq]; simp
  have hΛd : DifferentiableAt ℝ Λ p :=
    (hΛ_on.contDiffAt (hdom.mem_nhds hp)).differentiableAt (by simp)
  have hperp : deriv γ 0 0 * partialU Λ p + deriv γ 0 1 * partialV Λ p = 0 := by
    rw [fderiv_comp_deriv 0 (hγ0.symm ▸ hΛd) (hγ_c.differentiableAt (by simp)), hγ0,
      fderiv_eq_partialU_add_partialV, smul_eq_mul, smul_eq_mul] at hcomp0
    exact hcomp0
  have hdet_γw : deriv γ 0 0 * gΛ 1 - deriv γ 0 1 * gΛ 0 ≠ 0 := by
    have hsq1 : partialU Λ p ^ 2 + partialV Λ p ^ 2 > 0 := by
      rcases (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hnd.2 with hu | hv
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
    intro hz
    have h0 : deriv γ 0 0 * partialV Λ p - deriv γ 0 1 * partialU Λ p = 0 := by
      simpa [gΛ] using hz
    have ha : deriv γ 0 0 * (partialU Λ p ^ 2 + partialV Λ p ^ 2) = 0 := by
      linear_combination partialU Λ p * hperp + partialV Λ p * h0
    have hb : deriv γ 0 1 * (partialU Λ p ^ 2 + partialV Λ p ^ 2) = 0 := by
      linear_combination partialV Λ p * hperp - partialU Λ p * h0
    exact hdγ (by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp ha).resolve_right hsq1.ne'
      · exact (mul_eq_zero.mp hb).resolve_right hsq1.ne')
  let s₁ : ℝ := if 0 < deriv γ 0 0 * gΛ 1 - deriv γ 0 1 * gΛ 0 then 1 else -1
  have hs₁_ne : s₁ ≠ 0 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₁_pos : 0 < s₁ * (deriv γ 0 0 * gΛ 1 - deriv γ 0 1 * gΛ 0) := by
    dsimp [s₁]; split_ifs with hlt
    · linarith
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp hlt) hdet_γw)
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  -- First preliminary chart: `Ψ₀(u, v) = γ(s₁ u) + v • gΛ`.
  let W₀ : Set ℝ² := {q : ℝ² | |s₁ * q 0| < δ₀}
  have hW₀_open : IsOpen W₀ :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul P0.continuous)) continuous_const
  have h0W₀ : (0 : ℝ²) ∈ W₀ := by simpa [W₀] using hδ₀
  let Ψ₀ : ℝ² → ℝ² := fun q ↦ γ (s₁ * P0 q) + P1 q • gΛ
  have hΨ₀_on : ContDiffOn ℝ ∞ Ψ₀ W₀ := by
    have hmaps : MapsTo (fun q : ℝ² ↦ s₁ * P0 q) W₀ (Metric.ball (0 : ℝ) δ₀) := by
      intro q hq
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hq
    exact (hγ_on.comp (contDiffOn_const.mul P0.contDiff.contDiffOn) hmaps).add
      (P1.contDiff.contDiffOn.smul contDiffOn_const)
  have hΨ₀_c : ContDiffAt ℝ ∞ Ψ₀ 0 := hΨ₀_on.contDiffAt (hW₀_open.mem_nhds h0W₀)
  have hΨ₀0 : Ψ₀ 0 = p := by simp [Ψ₀, P0, P1, hγ0]
  have hΨ₀_u0 : partialU Ψ₀ 0 = s₁ • deriv γ 0 := by
    rw [partialU_eq_deriv (hΨ₀_c.differentiableAt (by simp))]
    have hline : (fun t : ℝ ↦ Ψ₀ (toLp 2 ![t, (0 : ℝ²) 1])) = fun t ↦ γ (s₁ * t) := by
      funext t; simp [Ψ₀, P0, P1]
    have h00 : (0 : ℝ²) 0 = 0 := rfl
    rw [hline, h00]
    have hγ_d_zero : HasFDerivAt γ (fderiv ℝ γ (s₁ * 0)) (s₁ * 0) := by
      rw [mul_zero]; exact (hγ_c.differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ γ (s₁ * t)) (fderiv ℝ γ (s₁ * 0) (s₁ * 1)) 0 :=
      hγ_d_zero.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s₁)
    have h1 : fderiv ℝ γ 0 1 = deriv γ 0 :=
      (hγ_c.differentiableAt (by simp)).hasFDerivAt.hasDerivAt.deriv.symm
    rw [hd.deriv, mul_zero, show (s₁ * (1 : ℝ)) = s₁ • (1 : ℝ) from by simp, map_smul, h1]
  have hΨ₀_v0 : partialV Ψ₀ 0 = gΛ := by
    rw [partialV_eq_deriv (hΨ₀_c.differentiableAt (by simp))]
    have hline : (fun t : ℝ ↦ Ψ₀ (toLp 2 ![(0 : ℝ²) 0, t])) = fun t ↦ p + t • gΛ := by
      funext t; simp [Ψ₀, P0, P1, hγ0]
    rw [hline]
    have hd : HasDerivAt (fun t : ℝ ↦ p + t • gΛ) (0 + (1 : ℝ) • gΛ) 0 :=
      (hasDerivAt_const _ _).add ((hasDerivAt_id 0).smul_const _)
    simpa using hd.deriv
  have hΨ₀_det0 : 0 < planarJacDet Ψ₀ 0 := by
    rw [planarJacDet_def, hΨ₀_u0, hΨ₀_v0]
    have heq : (s₁ • deriv γ 0) 0 * gΛ 1 - (s₁ • deriv γ 0) 1 * gΛ 0 =
        s₁ * (deriv γ 0 0 * gΛ 1 - deriv γ 0 1 * gΛ 0) := by
      simp; ring
    rw [heq]; exact hs₁_pos
  obtain ⟨ψ₀, r₀, hr₀, hψ₀_coe, hsrc₀, hmaps₀, hψ₀0, hψ₀_on, hψ₀s_c, hdet₀⟩ :=
    exists_oriented_chart_on_ball hW₀_open h0W₀ hdom hp hΨ₀_on hΨ₀0 hΨ₀_det0
  let f₁ : ℝ² → ℝ³ := f ∘ ψ₀
  let ν₁ : ℝ² → ℝ³ := ν ∘ ψ₀
  have hψ₀_at0 : ContDiffAt ℝ ∞ ψ₀ 0 :=
    hψ₀_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hf₁_c0 : ContDiffAt ℝ ∞ f₁ 0 :=
    (hψ₀0 ▸ hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds hp)).comp 0 hψ₀_at0
  have hν₁_c0 : ContDiffAt ℝ ∞ ν₁ 0 :=
    (hψ₀0 ▸ hf.isFrontalOn.contDiffOn_normal.contDiffAt (hdom.mem_nhds hp)).comp 0 hψ₀_at0
  have hf_pull₀ : IsFrontOn f₁ ν₁ (Metric.ball 0 r₀) :=
    hf.comp_diffeo Metric.isOpen_ball hψ₀_on hmaps₀ (fun q hq ↦ (hdet₀ q hq).ne')
  have hfu₁_0 : partialU f₁ 0 = 0 := by
    have hf0 : ContDiffAt ℝ ∞ f p := hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds hp)
    rw [partialU_def, fderiv_comp 0 (hψ₀0 ▸ hf0.differentiableAt (by simp))
        (hψ₀_at0.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, ← partialU_def,
      hψ₀_coe, hΨ₀_u0, ← hψ₀_coe, hψ₀0, map_smul]
    have hη_ker : fderiv ℝ f p (η p) = 0 := hη.2.2.self_of_nhds hnd.1
    rcases eq_or_ne (η p 0) 0 with hη0 | hη0
    · have hη1 : η p 1 ≠ 0 := fun h1 ↦ hη.2.1 (by ext i; fin_cases i <;> assumption)
      have hγ1_0 : deriv γ 0 0 = 0 := by
        rw [hη0, mul_zero, sub_zero] at hdet_γη
        exact (mul_eq_zero.mp hdet_γη).resolve_right hη1
      have hvec : deriv γ 0 = (deriv γ 0 1 / η p 1) • η p := by
        ext i; fin_cases i
        · simp [hγ1_0, hη0]
        · simp [div_mul_cancel₀ _ hη1]
      rw [hvec, map_smul, hη_ker, smul_zero, smul_zero]
    · have hγ1_eq : deriv γ 0 1 = (deriv γ 0 0 / η p 0) * η p 1 := by
        field_simp [hη0]; linarith [hdet_γη]
      have hvec : deriv γ 0 = (deriv γ 0 0 / η p 0) • η p := by
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ hη0]
        · simp [hγ1_eq]
      rw [hvec, map_smul, hη_ker, smul_zero, smul_zero]
  have hfv₁_0 : partialV f₁ 0 ≠ 0 := by
    intro h0
    have hnd₁ : IsNonDegenerateSingularPoint f₁ ν₁ 0 := by
      have hf_at : ContDiffAt ℝ ∞ f p :=
        hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds hp)
      have hlam_eq : signedAreaDensity f₁ ν₁ =ᶠ[𝓝 (0 : ℝ²)]
          fun q ↦ planarJacDet ψ₀ q * Λ (ψ₀ q) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with q hq
        have hfq : ContDiffAt ℝ ∞ f (ψ₀ q) :=
          hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds (hmaps₀ hq))
        have hψq : ContDiffAt ℝ ∞ ψ₀ q := hψ₀_on.contDiffAt (Metric.isOpen_ball.mem_nhds hq)
        exact signedAreaDensity_comp
          (hfq.differentiableAt (by simp)) (hψq.differentiableAt (by simp))
      have hlam0 : signedAreaDensity f₁ ν₁ 0 = 0 := by
        rw [hlam_eq.self_of_nhds]; simp [hψ₀0, show Λ p = 0 from hnd.1]
      have hd_lam : partialV (signedAreaDensity f₁ ν₁) 0 ≠ 0 := by
        rw [partialV_def, hlam_eq.fderiv_eq, ← partialV_def]
        change partialV (fun q ↦ planarJacDet ψ₀ q * (Λ ∘ ψ₀) q) 0 ≠ 0
        rw [partialV_mul ((planarJacDet_contDiffAt hψ₀_at0).differentiableAt (by simp))
            ((hψ₀0 ▸ hΛd).comp 0 (hψ₀_at0.differentiableAt (by simp)))]
        have hΛ0 : (Λ ∘ ψ₀) 0 = 0 := by change Λ (ψ₀ 0) = 0; rw [hψ₀0]; exact hnd.1
        have hΛ_v : partialV (Λ ∘ ψ₀) 0 = dirDeriv (fun _ ↦ gΛ) Λ p := by
          rw [partialV_def, fderiv_comp 0 (hψ₀0 ▸ hΛd) (hψ₀_at0.differentiableAt (by simp)),
            ContinuousLinearMap.comp_apply, ← partialV_def, hψ₀_coe, hΨ₀_v0, ← hψ₀_coe, hψ₀0,
            dirDeriv_def]
        rw [hΛ0, mul_zero, zero_add, hΛ_v]
        exact mul_ne_zero (hdet₀ 0 (Metric.mem_ball_self hr₀)).ne' hgΛ_dir_pos.ne'
      exact ⟨hlam0, fun hd0 ↦ hd_lam (by simp [partialV_def, hd0])⟩
    exact hf_pull₀.isFrontalOn.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint
      (Metric.mem_ball_self hr₀) hnd₁
      (by
        apply ContinuousLinearMap.ext; intro w
        rw [fderiv_eq_partialU_add_partialV, hfu₁_0, h0, smul_zero, smul_zero, add_zero]; rfl)
  let c : ℝ := -inner ℝ (partialU (partialV f₁) 0) (partialV f₁ 0) /
    inner ℝ (partialV f₁ 0) (partialV f₁ 0)
  let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 + c * q 0 * q 1]
  have hΦ_eq : Φ = fun q : ℝ² ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
      (P1 q + c * P0 q * P1 q) • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [Φ, P0, P1]
  have hΦ_c : ContDiff ℝ ∞ Φ := by
    rw [hΦ_eq]
    exact (P0.contDiff.smul contDiff_const).add
      ((P1.contDiff.add ((contDiff_const.mul P0.contDiff).mul P1.contDiff)).smul contDiff_const)
  have hΦ_diff : ∀ q : ℝ², DifferentiableAt ℝ Φ q := fun q ↦
    (hΦ_c.contDiffAt (x := q)).differentiableAt (by simp)
  let Ψ : ℝ² → ℝ² := fun q ↦ ψ₀ (Φ q)
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ]
  let W₂ : Set ℝ² := Φ ⁻¹' Metric.ball 0 r₀
  have hW₂_open : IsOpen W₂ := (Metric.isOpen_ball).preimage hΦ_c.continuous
  have h0W₂ : (0 : ℝ²) ∈ W₂ := by simp [W₂, hΦ0, hr₀]
  have hΨ_on : ContDiffOn ℝ ∞ Ψ W₂ := hψ₀_on.comp hΦ_c.contDiffOn (mapsTo_preimage _ _)
  have hΨ_c : ContDiffAt ℝ ∞ Ψ 0 := hΨ_on.contDiffAt (hW₂_open.mem_nhds h0W₂)
  have hΨ0 : Ψ 0 = p := by simp [Ψ, hΦ0, hψ₀0]
  have hΦ_u0 : partialU Φ 0 = EuclideanSpace.single 0 1 := by
    rw [partialU_eq_deriv (hΦ_diff 0)]
    have hline : (fun t : ℝ ↦ Φ (toLp 2 ![t, (0 : ℝ²) 1])) =
        fun t ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) := by
      funext t; ext i; fin_cases i <;> simp [Φ]
    rw [hline]
    have hd : HasDerivAt (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²))
        ((1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 :=
      (hasDerivAt_id 0).smul_const _
    simpa using hd.deriv
  have hΦ_v0 : partialV Φ 0 = EuclideanSpace.single 1 1 := by
    rw [partialV_eq_deriv (hΦ_diff 0)]
    have hline : (fun t : ℝ ↦ Φ (toLp 2 ![(0 : ℝ²) 0, t])) =
        fun t ↦ t • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
      funext t; ext i; fin_cases i <;> simp [Φ]
    rw [hline]
    have hd : HasDerivAt (fun t : ℝ ↦ t • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²))
        ((1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) 0 :=
      (hasDerivAt_id 0).smul_const _
    simpa using hd.deriv
  have hΨ_det0 : 0 < planarJacDet Ψ 0 := by
    have hdΦ : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ ℝ² := by
      apply ContinuousLinearMap.ext; intro w
      rw [fderiv_eq_partialU_add_partialV, hΦ_u0, hΦ_v0]
      ext i; fin_cases i <;> simp
    have hψ₀_at0_Φ : DifferentiableAt ℝ ψ₀ (Φ 0) := by
      rw [hΦ0]; exact hψ₀_at0.differentiableAt (by simp)
    have hU : partialU Ψ 0 = partialU ψ₀ 0 := by
      rw [partialU_def]
      change fderiv ℝ (ψ₀ ∘ Φ) 0 (EuclideanSpace.single 0 1) = _
      rw [fderiv_comp 0 hψ₀_at0_Φ (hΦ_diff 0), hdΦ, ContinuousLinearMap.comp_id, hΦ0,
        ← partialU_def]
    have hV : partialV Ψ 0 = partialV ψ₀ 0 := by
      rw [partialV_def]
      change fderiv ℝ (ψ₀ ∘ Φ) 0 (EuclideanSpace.single 1 1) = _
      rw [fderiv_comp 0 hψ₀_at0_Φ (hΦ_diff 0), hdΦ, ContinuousLinearMap.comp_id, hΦ0,
        ← partialV_def]
    rw [planarJacDet_def, hU, hV, ← planarJacDet_def]
    exact hdet₀ 0 (Metric.mem_ball_self hr₀)
  obtain ⟨ψ, r₁, hr₁, hψ_coe, hsrc₁, hmaps₁, hψ0, hψ_on₁, hψs_c, hdet₁⟩ :=
    exists_oriented_chart_on_ball hW₂_open h0W₂ hdom hp hΨ_on hΨ0 hΨ_det0
  let f₂ : ℝ² → ℝ³ := f ∘ ψ
  let ν₂ : ℝ² → ℝ³ := ν ∘ ψ
  have hf_pull₁ : IsFrontOn f₂ ν₂ (Metric.ball 0 r₁) :=
    hf.comp_diffeo Metric.isOpen_ball hψ_on₁ hmaps₁ (fun q hq ↦ (hdet₁ q hq).ne')
  have hψ_at0 : ContDiffAt ℝ ∞ ψ 0 :=
    hψ_on₁.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  have hf₂_0 : ContDiffAt ℝ ∞ f₂ 0 :=
    (hψ0 ▸ hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds hp)).comp 0 hψ_at0
  have hν₂_0 : ContDiffAt ℝ ∞ ν₂ 0 :=
    (hψ0 ▸ hf.isFrontalOn.contDiffOn_normal.contDiffAt (hdom.mem_nhds hp)).comp 0 hψ_at0
  have hfv₂_0 : partialV f₂ 0 = partialV f₁ 0 := by
    have hcomp_f : f₂ =ᶠ[𝓝 (0 : ℝ²)] f₁ ∘ Φ :=
      Eventually.of_forall fun q ↦ by simp [f₂, f₁, hψ_coe, Ψ]
    have hf₁_d_Φ : DifferentiableAt ℝ f₁ (Φ 0) := by
      rw [hΦ0]; exact hf₁_c0.differentiableAt (by simp)
    rw [partialV_def, hcomp_f.fderiv_eq, fderiv_comp 0 hf₁_d_Φ (hΦ_diff 0),
      ContinuousLinearMap.comp_apply, ← partialV_def, hΦ_v0, hΦ0, ← partialV_def]
  have hfv₂_ne0 : partialV f₂ 0 ≠ 0 := hfv₂_0 ▸ hfv₁_0
  have hsing_u : ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 = 0 → signedAreaDensity f₂ ν₂ q = 0 := by
    have hball_u : ∀ᶠ q : ℝ² in 𝓝 0, |s₁ * q 0| < δ₀ := by
      have hc : Continuous (fun q : ℝ² ↦ |s₁ * q 0|) :=
        continuous_abs.comp (continuous_const.mul P0.continuous)
      exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa [abs_zero] using hδ₀))
    have hΦ_u_mem : ∀ᶠ q in 𝓝 (0 : ℝ²), Φ q ∈ ψ₀.source :=
      (hΦ0.symm ▸ hΦ_c.continuous.continuousAt.tendsto).eventually
        (ψ₀.open_source.mem_nhds (hsrc₀ (Metric.mem_ball_self hr₀)))
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁), hball_u,
      hΦ_u_mem] with q hq_ball hq_u _ hqv
    have hψq_eq : ψ q = γ (s₁ * q 0) := by
      rw [hψ_coe]; dsimp [Ψ]; rw [hψ₀_coe]; simp [Ψ₀, Φ, P0, P1, hqv]
    have hmem_ball : s₁ * q 0 ∈ Metric.ball (0 : ℝ) δ₀ := by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hq_u
    have hfq : ContDiffAt ℝ ∞ f (ψ q) :=
      hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds (hmaps₁ hq_ball))
    have hψq : ContDiffAt ℝ ∞ ψ q := hψ_on₁.contDiffAt (Metric.isOpen_ball.mem_nhds hq_ball)
    have hlam_zero : Λ (γ (s₁ * q 0)) = 0 := (hγ_sing (s₁ * q 0) hmem_ball).2
    rw [signedAreaDensity_comp (hfq.differentiableAt (by simp)) (hψq.differentiableAt (by simp)),
      hψq_eq]
    change planarJacDet ψ q * Λ (γ (s₁ * q 0)) = 0
    rw [hlam_zero, mul_zero]
  let ι₀ : ℝ → ℝ² := fun u ↦ toLp 2 ![u, 0]
  have hι₀_c : ContDiff ℝ ∞ ι₀ := by
    have heq : ι₀ = fun u : ℝ ↦ u • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) := by
      funext u; ext i; fin_cases i <;> simp [ι₀]
    rw [heq]; exact contDiff_id.smul contDiff_const
  let ε : ℝ → ℝ := fun u ↦
    -inner ℝ (partialU f₂ (ι₀ u)) (partialV f₂ (ι₀ u)) /
      inner ℝ (partialV f₂ (ι₀ u)) (partialV f₂ (ι₀ u))
  have hε0 : ε 0 = 0 := by
    have hι0 : ι₀ 0 = 0 := by ext i; fin_cases i <;> simp [ι₀]
    have hfu₂_0 : partialU f₂ 0 = 0 := by
      have hdΦ : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ ℝ² := by
        apply ContinuousLinearMap.ext; intro w
        rw [fderiv_eq_partialU_add_partialV, hΦ_u0, hΦ_v0]
        ext i; fin_cases i <;> simp
      have hcomp_f : f₂ =ᶠ[𝓝 (0 : ℝ²)] f₁ ∘ Φ :=
        Eventually.of_forall fun q ↦ by simp [f₂, f₁, hψ_coe, Ψ]
      have hf₁_d_Φ : DifferentiableAt ℝ f₁ (Φ 0) := by
        rw [hΦ0]; exact hf₁_c0.differentiableAt (by simp)
      rw [partialU_def, hcomp_f.fderiv_eq, fderiv_comp 0 hf₁_d_Φ (hΦ_diff 0), hdΦ,
        ContinuousLinearMap.comp_id, hΦ0, ← partialU_def, hfu₁_0]
    simp [ε, hι0, hfu₂_0]
  have hι_mem : ∀ᶠ q in 𝓝 (0 : ℝ²), ι₀ (q 0) ∈ Metric.ball (0 : ℝ²) r₁ ∧
      partialV f₂ (ι₀ (q 0)) ≠ 0 := by
    have ht_ι : Tendsto (fun q : ℝ² ↦ ι₀ (q 0)) (𝓝 0) (𝓝 0) := by
      have h0 : ι₀ ((0 : ℝ²) 0) = 0 := by ext i; fin_cases i <;> simp [ι₀]
      exact h0 ▸ (hι₀_c.continuous.comp P0.continuous).continuousAt.tendsto
    have hfv_cont : ContinuousAt (partialV f₂) 0 :=
      (hf₂_0.partialV (m := ∞) (by simp)).continuousAt
    exact ht_ι.eventually (Filter.Eventually.and
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
      (hfv_cont.eventually_ne hfv₂_ne0))
  obtain ⟨r_s, hr_s_pos, hball_s⟩ := Metric.eventually_nhds_iff.mp hsing_u
  obtain ⟨r_ι, hr_ι_pos, hball_ι⟩ := Metric.eventually_nhds_iff.mp hι_mem
  let r₂ := min r₁ (min r_s r_ι)
  have hr₂ : 0 < r₂ := lt_min hr₁ (lt_min hr_s_pos hr_ι_pos)
  have hf_pull₂ : IsFrontOn f₂ ν₂ (Metric.ball 0 r₂) :=
    ⟨⟨Metric.isOpen_ball,
        hf_pull₁.isFrontalOn.contDiffOn_front.mono (Metric.ball_subset_ball (min_le_left _ _)),
        hf_pull₁.isFrontalOn.contDiffOn_normal.mono (Metric.ball_subset_ball (min_le_left _ _)),
        fun q hq ↦ hf_pull₁.isFrontalOn.2.2.2 q (Metric.ball_subset_ball (min_le_left _ _) hq)⟩,
      fun q hq ↦ hf_pull₁.2 q (Metric.ball_subset_ball (min_le_left _ _) hq)⟩
  have hε_on : ContDiffOn ℝ ∞ (fun q : ℝ² ↦ ε (q 0)) (Metric.ball 0 r₂) := by
    intro q hq
    have hιq := hball_ι (lt_of_lt_of_le (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
      (min_le_right _ _))
    have hfu_ι : ContDiffAt ℝ ∞ (partialU f₂) (ι₀ (q 0)) :=
      (hf_pull₁.isFrontalOn.contDiffOn_front.partialU Metric.isOpen_ball le_rfl).contDiffAt
        (Metric.isOpen_ball.mem_nhds hιq.1)
    have hfv_ι : ContDiffAt ℝ ∞ (partialV f₂) (ι₀ (q 0)) :=
      (hf_pull₁.isFrontalOn.contDiffOn_front.partialV Metric.isOpen_ball le_rfl).contDiffAt
        (Metric.isOpen_ball.mem_nhds hιq.1)
    have hε_c : ContDiffAt ℝ ∞ ε (q 0) :=
      (((hfu_ι.comp (q 0) hι₀_c.contDiffAt).inner ℝ
        (hfv_ι.comp (q 0) hι₀_c.contDiffAt)).neg).div
        ((hfv_ι.comp (q 0) hι₀_c.contDiffAt).inner ℝ (hfv_ι.comp (q 0) hι₀_c.contDiffAt))
        (by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hιq.2))
    exact (hε_c.comp q P0.contDiff.contDiffAt).contDiffWithinAt
  let G : ℝ² → ℝ³ := fun q ↦ partialU f₂ q + ε (q 0) • partialV f₂ q
  have hG_on : ContDiffOn ℝ ∞ G (Metric.ball 0 r₂) :=
    (hf_pull₂.isFrontalOn.contDiffOn_front.partialU Metric.isOpen_ball le_rfl).add
      (hε_on.smul (hf_pull₂.isFrontalOn.contDiffOn_front.partialV Metric.isOpen_ball le_rfl))
  have hG_van : ∀ q ∈ Metric.ball (0 : ℝ²) r₂, q 1 = 0 → G q = 0 := by
    intro q hq hqv
    have hq_line : q = ι₀ (q 0) := by ext i; fin_cases i <;> simp [ι₀, hqv]
    have hsing_q : signedAreaDensity f₂ ν₂ q = 0 :=
      hball_s (lt_of_lt_of_le (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
        (min_le_left _ _)) hqv
    have hcr0 : cross3 (partialU f₂ q) (partialV f₂ q) = 0 := by
      rw [hf_pull₂.isFrontalOn.cross3_partialU_partialV_eq hq, hsing_q, zero_smul]
    have hιq := hball_ι (lt_of_lt_of_le (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
      (min_le_right _ _))
    have hfv_q : partialV f₂ q ≠ 0 := hq_line ▸ hιq.2
    have htr := cross3_triple_right (partialV f₂ q) (partialU f₂ q)
    rw [hcr0, cross3_zero_right] at htr
    have hcol : inner ℝ (partialV f₂ q) (partialV f₂ q) • partialU f₂ q =
        inner ℝ (partialV f₂ q) (partialU f₂ q) • partialV f₂ q :=
      sub_eq_zero.mp htr.symm
    have hnorm2 : inner ℝ (partialV f₂ q) (partialV f₂ q) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hfv_q)
    have hfu_eq : partialU f₂ q =
        (inner ℝ (partialU f₂ q) (partialV f₂ q) /
          inner ℝ (partialV f₂ q) (partialV f₂ q)) • partialV f₂ q := by
      have h1 := congrArg (fun v : ℝ³ ↦ (inner ℝ (partialV f₂ q) (partialV f₂ q))⁻¹ • v) hcol
      rw [smul_smul, inv_mul_cancel₀ hnorm2, one_smul, smul_smul] at h1
      rw [real_inner_comm (partialV f₂ q) (partialU f₂ q), div_eq_inv_mul]
      exact h1
    have hε_eq : ε (q 0) = -inner ℝ (partialU f₂ q) (partialV f₂ q) /
        inner ℝ (partialV f₂ q) (partialV f₂ q) := by
      dsimp [ε]; rw [← hq_line]
    dsimp [G]
    rw [hfu_eq, hε_eq, ← add_smul, neg_div, add_neg_cancel, zero_smul]
  obtain ⟨h, hh_on, hfac⟩ := exists_verticalFactor3On hr₂ hG_on hG_van
  have hh0_c : ContDiffAt ℝ ∞ h 0 :=
    hh_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))
  have hdet_pos0 : 0 < tripleProduct3 (h 0) (partialV f₂ 0) (ν₂ 0) := by
    have hD_c : ContDiffAt ℝ ∞ (fun q ↦ tripleProduct3 (h q) (partialV f₂ q) (ν₂ q)) 0 := by
      have hfv := hf₂_0.partialV (m := ∞) (by simp)
      have hfun : (fun q ↦ tripleProduct3 (h q) (partialV f₂ q) (ν₂ q)) =
          fun q ↦ inner ℝ (cross3 (h q) (partialV f₂ q)) (ν₂ q) :=
        funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
      rw [hfun]; exact (contDiff_cross3_prod.contDiffAt.comp 0 (hh0_c.prodMk hfv)).inner ℝ hν₂_0
    have hfac_lam : signedAreaDensity f₂ ν₂ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ q 1 * tripleProduct3 (h q) (partialV f₂ q) (ν₂ q) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂)] with q hq
      have hfu_eq : partialU f₂ q = q 1 • h q - ε (q 0) • partialV f₂ q :=
        eq_sub_of_add_eq (hfac q hq)
      rw [signedAreaDensity_def, hfu_eq, tripleProduct3_eq_inner_cross3_left, cross3_sub_left,
        cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, sub_zero,
        real_inner_smul_left, ← tripleProduct3_eq_inner_cross3_left]
    have hparV_D : partialV (signedAreaDensity f₂ ν₂) 0 =
        tripleProduct3 (h 0) (partialV f₂ 0) (ν₂ 0) := by
      have hP1_v : partialV (⇑P1) 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
      have hfac_lam' : signedAreaDensity f₂ ν₂ =ᶠ[𝓝 (0 : ℝ²)]
          fun q ↦ P1 q * tripleProduct3 (h q) (partialV f₂ q) (ν₂ q) := hfac_lam
      rw [partialV_def, hfac_lam'.fderiv_eq, ← partialV_def,
        partialV_mul P1.differentiableAt (hD_c.differentiableAt (by simp)), hP1_v]
      simp [P1]
    have hcomp_lam : signedAreaDensity f₂ ν₂ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ planarJacDet ψ q * Λ (ψ q) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with q hq
      have hfq : ContDiffAt ℝ ∞ f (ψ q) :=
        hf.isFrontalOn.contDiffOn_front.contDiffAt (hdom.mem_nhds (hmaps₁ hq))
      have hψq : ContDiffAt ℝ ∞ ψ q := hψ_on₁.contDiffAt (Metric.isOpen_ball.mem_nhds hq)
      exact signedAreaDensity_comp (hfq.differentiableAt (by simp)) (hψq.differentiableAt (by simp))
    have hΨ_v0 : partialV Ψ 0 = gΛ := by
      have hdΦ : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ ℝ² := by
        apply ContinuousLinearMap.ext; intro w
        rw [fderiv_eq_partialU_add_partialV, hΦ_u0, hΦ_v0]
        ext i; fin_cases i <;> simp
      have hψ₀_at0_Φ : DifferentiableAt ℝ ψ₀ (Φ 0) := by
        rw [hΦ0]; exact hψ₀_at0.differentiableAt (by simp)
      rw [partialV_def]
      change fderiv ℝ (ψ₀ ∘ Φ) 0 (EuclideanSpace.single 1 1) = gΛ
      rw [fderiv_comp 0 hψ₀_at0_Φ (hΦ_diff 0), hdΦ, ContinuousLinearMap.comp_id, hΦ0,
        ← partialV_def, hψ₀_coe, hΨ₀_v0]
    have hparV_comp : partialV (signedAreaDensity f₂ ν₂) 0 =
        planarJacDet ψ 0 * dirDeriv (fun _ ↦ gΛ) Λ p := by
      rw [partialV_def, hcomp_lam.fderiv_eq, ← partialV_def]
      change partialV (fun q ↦ planarJacDet ψ q * (Λ ∘ ψ) q) 0 = _
      rw [partialV_mul ((planarJacDet_contDiffAt hψ_at0).differentiableAt (by simp))
          ((hψ0 ▸ hΛd).comp 0 (hψ_at0.differentiableAt (by simp)))]
      have hΛψ0 : (Λ ∘ ψ) 0 = 0 := by
        change Λ (ψ 0) = 0; rw [hψ0]; exact hnd.1
      have hΛψ_v : partialV (Λ ∘ ψ) 0 = dirDeriv (fun _ ↦ gΛ) Λ p := by
        rw [partialV_def, fderiv_comp 0 (hψ0 ▸ hΛd) (hψ_at0.differentiableAt (by simp)),
          ContinuousLinearMap.comp_apply, ← partialV_def, hψ_coe, hΨ_v0, ← hψ_coe, hψ0,
          dirDeriv_def]
      rw [hΛψ0, mul_zero, zero_add, hΛψ_v]
    rw [← hparV_D, hparV_comp]
    exact mul_pos (by rwa [hψ_coe]) hgΛ_dir_pos
  have hD_cont : ContinuousAt (fun q ↦ tripleProduct3 (h q) (partialV f₂ q) (ν₂ q)) 0 := by
    have hfv := hf₂_0.partialV (m := ∞) (by simp)
    have hfun : (fun q ↦ tripleProduct3 (h q) (partialV f₂ q) (ν₂ q)) =
        fun q ↦ inner ℝ (cross3 (h q) (partialV f₂ q)) (ν₂ q) :=
      funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
    rw [hfun]; exact (contDiff_cross3_prod.continuous.continuousAt.comp
      (hh0_c.continuousAt.prodMk hfv.continuousAt)).inner hν₂_0.continuousAt
  obtain ⟨r₃, hr₃_pos, hball₃⟩ :=
    Metric.eventually_nhds_iff.mp (hD_cont.eventually (Ioi_mem_nhds hdet_pos0))
  let r := min r₂ r₃
  have hr : 0 < r := lt_min hr₂ hr₃_pos
  let U : Set ℝ² := Metric.ball 0 r
  have hsub2 : U ⊆ Metric.ball 0 r₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub1 : U ⊆ Metric.ball 0 r₁ := hsub2.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hf_pullU : IsFrontOn f₂ ν₂ U :=
    ⟨⟨Metric.isOpen_ball, hf_pull₂.isFrontalOn.contDiffOn_front.mono hsub2,
      hf_pull₂.isFrontalOn.contDiffOn_normal.mono hsub2,
      fun q hq ↦ hf_pull₂.isFrontalOn.2.2.2 q (hsub2 hq)⟩,
      fun q hq ↦ hf_pull₂.2 q (hsub2 hq)⟩
  have h_orth : ∀ q ∈ U, inner ℝ (h q) (ν₂ q) = 0 := by
    refine eq_zero_on_ball_of_mul_coord1 ?_ (fun q hq ↦ ?_)
    · exact (hh_on.mono hsub2).continuousOn.inner
        hf_pullU.isFrontalOn.contDiffOn_normal.continuousOn
    · rw [← real_inner_smul_left, ← hfac q (hsub2 hq)]
      dsimp [G]
      rw [inner_add_left, real_inner_smul_left, hf_pullU.isFrontalOn.inner_partialU_normal hq,
        hf_pullU.isFrontalOn.inner_partialV_normal hq, mul_zero, add_zero]
  -- Finally prove strong adaptation: `⟨∂_v ∂_u f₂ 0, ∂_v f₂ 0⟩ = 0`.
  have hstrong : inner ℝ (partialV (partialU f₂) 0) (partialV f₂ 0) = 0 := by
    have hcomp_f : f₂ =ᶠ[𝓝 (0 : ℝ²)] f₁ ∘ Φ :=
      Eventually.of_forall fun q ↦ by simp [f₂, f₁, hψ_coe, Ψ]
    have hfv_ev : partialV f₂ =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ (1 + c * q 0) • partialV f₁ (Φ q) := by
      have hf₁_d_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), DifferentiableAt ℝ f₁ q :=
        ((hf₁_c0.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
          fun _ (hq : ContDiffAt ℝ 1 f₁ _) ↦ hq.differentiableAt one_ne_zero
      have hΦ_tend : Tendsto Φ (𝓝 (0 : ℝ²)) (𝓝 0) :=
        Filter.Tendsto.mono_right hΦ_c.continuous.continuousAt.tendsto (by rw [hΦ0])
      filter_upwards [hcomp_f.eventually_nhds, hΦ_tend.eventually hf₁_d_ev] with q hfq hf₁q
      have hfq' : f₂ =ᶠ[𝓝 q] f₁ ∘ Φ := hfq
      have hΦ_v : partialV Φ q = (1 + c * q 0) • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [partialV_eq_deriv (hΦ_diff q)]
        have hline : (fun t : ℝ ↦ Φ (toLp 2 ![q 0, t])) =
            fun t ↦ q 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
              ((1 + c * q 0) * t) • EuclideanSpace.single 1 (1 : ℝ) := by
          funext t; ext i; fin_cases i <;> simp [Φ]; ring
        rw [hline]
        have hd : HasDerivAt (fun t : ℝ ↦ q 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
            ((1 + c * q 0) * t) • EuclideanSpace.single 1 (1 : ℝ))
            (0 + ((1 + c * q 0) * 1) • EuclideanSpace.single 1 (1 : ℝ)) (q 1) :=
          (hasDerivAt_const _ _).add (((hasDerivAt_id (q 1)).const_mul (1 + c * q 0)).smul_const _)
        simpa using hd.deriv
      rw [partialV_def, hfq'.fderiv_eq, fderiv_comp q hf₁q (hΦ_diff q),
        ContinuousLinearMap.comp_apply, ← partialV_def, hΦ_v, map_smul, ← partialV_def]
    have hfv_u : partialU (partialV f₂) 0 = c • partialV f₁ 0 + partialU (partialV f₁) 0 := by
      have hf₁_v_d : DifferentiableAt ℝ (partialV f₁) 0 :=
        ((hf₁_c0.partialV (m := 1) (by simp))).differentiableAt one_ne_zero
      have hf₁_v_d_Φ : DifferentiableAt ℝ (partialV f₁) (Φ 0) := by
        rw [hΦ0]; exact hf₁_v_d
      have hsc_d : DifferentiableAt ℝ (fun q : ℝ² ↦ 1 + c * q 0) 0 :=
        (differentiableAt_const _).add ((differentiableAt_const _).mul P0.differentiableAt)
      have hf₁v_comp_d : DifferentiableAt ℝ (fun q : ℝ² ↦ partialV f₁ (Φ q)) 0 :=
        hf₁_v_d_Φ.comp 0 (hΦ_diff 0)
      rw [partialU_def, hfv_ev.fderiv_eq, ← partialU_def, partialU_smul hsc_d hf₁v_comp_d]
      have hsc_u : partialU (fun q : ℝ² ↦ 1 + c * q 0) 0 = c := by
        rw [partialU_eq_deriv hsc_d]
        have hline : (fun t : ℝ ↦ 1 + c * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 0) =
            fun t ↦ 1 + c * t := by
          funext t; simp
        rw [hline]
        have hd : HasDerivAt (fun t : ℝ ↦ 1 + c * t) (0 + c * 1) 0 :=
          (hasDerivAt_const _ _).add ((hasDerivAt_id 0).const_mul c)
        have h00 : (0 : ℝ²) 0 = 0 := rfl
        rw [h00, hd.deriv]; simp
      have hdΦ : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ ℝ² := by
        apply ContinuousLinearMap.ext; intro w
        rw [fderiv_eq_partialU_add_partialV, hΦ_u0, hΦ_v0]
        ext i; fin_cases i <;> simp
      have hf₁v_comp_u :
          partialU (fun q : ℝ² ↦ partialV f₁ (Φ q)) 0 = partialU (partialV f₁) 0 := by
        rw [partialU_def]
        change fderiv ℝ (partialV f₁ ∘ Φ) 0 (EuclideanSpace.single 0 1) = _
        rw [fderiv_comp 0 hf₁_v_d_Φ (hΦ_diff 0), hdΦ, ContinuousLinearMap.comp_id, hΦ0,
          ← partialU_def]
      have h00 : (0 : ℝ²) 0 = 0 := rfl
      rw [hsc_u, h00, mul_zero, add_zero, one_smul, hf₁v_comp_u, hΦ0]
    rw [← partialU_partialV_eq_partialV_partialU (hf₂_0.of_le (by simp)), hfv_u, hfv₂_0,
      inner_add_left, real_inner_smul_left]
    have hden : inner ℝ (partialV f₁ 0) (partialV f₁ 0) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hfv₁_0)
    dsimp [c]; field_simp [hden]; ring
  exact ⟨ψ, U, h, ε, Metric.isOpen_ball, Metric.mem_ball_self hr, hsub1.trans hsrc₁,
    hmaps₁.mono_left hsub1, hψ0, hψ_on₁.mono hsub1, hψs_c, fun q hq ↦ hdet₁ q (hsub1 hq),
    ⟨⟨hf_pullU, Metric.mem_ball_self hr, hh_on.mono hsub2, hε_on.mono hsub2, hε0,
      fun q hq ↦ by simpa using hfac q (hsub2 hq), h_orth,
      fun q hq ↦ hball₃ (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))⟩, hstrong⟩⟩

/-- Specialization of `exists_stronglyAdaptedSecondKindChart` when `f` is a swallowtail front at
`p`. -/
theorem IsFrontOn.exists_stronglyAdaptedSecondKindChart_of_isSwallowtailFrontAt {f ν : ℝ² → ℝ³}
    {dom : Set ℝ²} (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom)
    (hsw : IsSwallowtailFrontAt f p) :
    ∃ (ψ : OpenPartialHomeomorph ℝ² ℝ²) (U : Set ℝ²) (h : ℝ² → ℝ³) (ε : ℝ → ℝ),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ ψ.source ∧ MapsTo ψ U dom ∧ ψ 0 = p ∧
      ContDiffOn ℝ ∞ ψ U ∧ ContDiffAt ℝ ∞ ψ.symm p ∧
      (∀ q ∈ U, 0 < planarJacDet ψ q) ∧
      IsStronglyAdaptedSecondKind (f ∘ ψ) (ν ∘ ψ) h ε U 0 :=
  hf.exists_stronglyAdaptedSecondKindChart hp
    (hf.isFrontalOn.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt hp hsw).1

end

end WaveFront
