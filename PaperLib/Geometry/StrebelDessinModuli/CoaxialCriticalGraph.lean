module

public import PaperLib.Geometry.StrebelDessinModuli.CoaxialBanana
public import PaperLib.Geometry.StrebelDessinModuli.CombinatorialClassification
public import PaperLib.Geometry.StrebelDessinModuli.SphereCriticalGraph

/-!
# Coaxial Four-Banana Critical Graph Identification

This module proves conjunct **(C5)** of `IsSphereStrebelRibbonCorrespondence`: for every
`w₀ ∈ [1/2, 1)`, the coaxial four-pole differential `fourPoleQuadDiff w₀ (2 - 2 w₀)` is Strebel
on `fourPoleSet w₀` with unit circumferences, and its critical metric ribbon graph
`(sphereCriticalGraph q, sphereCriticalLength q)` is metric-isomorphic to
`(fourBananaRibbonGraph, fourBananaWeightOfParam w₀)`.

## Proof outline

1. Package the explicit coaxial ring-domain witness from `CoaxialBanana` as `coaxialWitness hw`.
2. Factor `fourPoleNumerator w₀ (2 - 2 w₀) = (X - zP)^2 (X - zM)^2`, showing `q.zeroFinset`
   consists of the two double zeros `z± = w₀ ± i √(w₀ (1 - w₀))`.
3. Apply `PaperLib.RibbonGraph.exists_fourBanana_iso_of_deg_four` to classify the critical metric
  graph
   as `(fourBananaRibbonGraph, fourBananaWeight a b)` with `a, b > 0` and `a + b = 1`.
4. Evaluate `A.CSec d` on darts incident to the pole `0` by letting `ζ = i t → 0⁺` in
   `A.sectorData_spec` and comparing with `coaxialR w₀ z± = exp(±i θ(w₀))`.
5. Deduce from `A.CSec_faceStep` that `{a, b} = {1/2 - offset(w₀), 1/2 + offset(w₀)}` and conclude
   via `areMetricIso_fourBananaWeight_iff`.

## Main declarations

* `TauCeti.RiemannSurface.sphereCriticalGraph_coaxialFourPole`.
-/

@[expose] public noncomputable section

open Filter Function OnePoint Polynomial Set Topology Metric

namespace TauCeti.RiemannSurface

/-- Explicit `StrebelWitness` for the coaxial four-pole differential
`fourPoleQuadDiff w₀ (2 - 2 w₀)` on `w₀ ∈ [1/2, 1)`. -/
private def coaxialWitness {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    StrebelWitness (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ)))
      (fourPoleSet (w₀ : ℂ)) (fun _ ↦ 1) :=
  let h := coaxialRingDomain_isStrebelWitness hw
  { U := coaxialRingDomain w₀
    φ := coaxialPhi w₀
    ψ := coaxialPsi w₀
    isOpen_U := fun p ↦ (h.1 p).1
    mem_U := fun p ↦ (h.1 p).2
    pairwise_disjoint := h.2.1
    dense_iUnion := h.2.2.1
    mapsTo_φ := fun p ↦ (h.2.2.2 p).1
    mapsTo_ψ := fun p ↦ (h.2.2.2 p).2.1
    leftInvOn := fun p ↦ (h.2.2.2 p).2.2.1
    rightInvOn := fun p ↦ (h.2.2.2 p).2.2.2.1
    φ_zero := fun p ↦ (h.2.2.2 p).2.2.2.2.1
    mdiff_φ := fun p ↦ (h.2.2.2 p).2.2.2.2.2.1
    mdiff_ψ := fun p ↦ (h.2.2.2 p).2.2.2.2.2.2.1
    coeff_pullback_φ := fun p z hz ↦ (h.2.2.2 p).2.2.2.2.2.2.2 z hz }

private theorem coaxialR_at_zeros {w₀ : ℝ} (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    let s : ℝ := Real.sqrt (w₀ * (1 - w₀))
    let zP : ℂ := (w₀ : ℂ) + Complex.I * (s : ℂ)
    let zM : ℂ := (w₀ : ℂ) - Complex.I * (s : ℂ)
    coaxialR w₀ zP = coaxialAlpha w₀ ∧
      coaxialR w₀ zM = starRingEnd ℂ (coaxialAlpha w₀) := by
  intro s zP zM
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (by linarith [hw.1]) (by linarith [hw.2]))
  have hs_sq : (s : ℂ) ^ 2 = (w₀ : ℂ) * (1 - (w₀ : ℂ)) := by
    have h1 : s ^ 2 = w₀ * (1 - w₀) := Real.sq_sqrt (mul_nonneg (by linarith [hw.1])
      (by linarith [hw.2]))
    exact_mod_cast h1
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsubP : zP - (w₀ : ℂ) = Complex.I * (s : ℂ) := by dsimp only [zP]; ring
  have hsubP_ne : zP - (w₀ : ℂ) ≠ 0 := by
    rw [hsubP]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  have halpha : coaxialAlpha w₀ = ((2 * w₀ - 1 : ℝ) : ℂ) + Complex.I * ((2 * s : ℝ) : ℂ) := by
    rw [coaxialAlpha_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, cos_coaxialTheta hw, sin_coaxialTheta w₀, mul_comm _ Complex.I]
  have hP : coaxialR w₀ zP = coaxialAlpha w₀ := by
    rw [coaxialR_def, halpha, div_eq_iff hsubP_ne, hsubP]
    dsimp only [zP]
    push_cast
    linear_combination hs_sq + (-(s : ℂ) ^ 2) * hI
  have hM : coaxialR w₀ zM = starRingEnd ℂ (coaxialAlpha w₀) := by
    have hconj : zM = starRingEnd ℂ zP := by simp [zM, zP]; ring
    rw [← hP, hconj, coaxialR_def, coaxialR_def]
    simp [map_div₀, map_mul, map_sub]
  exact ⟨hP, hM⟩

private theorem tendsto_sectorCoord_I_zero {k : ℕ} (hk : 0 < k) (j : Fin k) :
    Tendsto (fun t : ℝ ↦ sectorCoord k j (Complex.I * (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnorm : Tendsto (fun t : ℝ ↦ ‖sectorCoord k j (Complex.I * (t : ℂ))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hev : (fun t : ℝ ↦ ‖sectorCoord k j (Complex.I * (t : ℂ))‖) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ t ^ ((2 : ℝ) / (k : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [sectorCoord_def, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Complex.mul_re,
        Complex.log_re, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht),
        show (2 : ℂ) / (k : ℂ) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Real.rpow_def_of_pos ht, mul_comm (Real.log t)]
    have hcont : Tendsto (fun t : ℝ ↦ t ^ ((2 : ℝ) / (k : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := (Real.continuousAt_rpow_const (0 : ℝ) ((2 : ℝ) / (k : ℝ))
        (Or.inr (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ)))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by positivity : (2 : ℝ) / (k : ℝ) ≠ 0)] at h0
    exact hcont.congr' hev.symm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **Conjunct (C5)** of `IsSphereStrebelRibbonCorrespondence`: for `w₀ ∈ [1/2, 1)`, the coaxial
differential `fourPoleQuadDiff w₀ (2 - 2 w₀)` is Strebel on `fourPoleSet w₀` with unit
circumferences and its critical metric ribbon graph is metric-isomorphic to
`(fourBananaRibbonGraph, fourBananaWeightOfParam w₀)`. -/
theorem sphereCriticalGraph_coaxialFourPole (w₀ : ℝ) (hw : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).IsStrebelOn
        (fourPoleSet (w₀ : ℂ)) (fun _ ↦ 1) ∧
      PaperLib.RibbonGraph.AreMetricIso
        (sphereCriticalGraph (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))))
        (sphereCriticalLength (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))))
        fourBananaRibbonGraph (fourBananaWeightOfParam w₀) := by
  classical
  have hw0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  have hw1 : (w₀ : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hw.2.ne
  let q := fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))
  let P := fourPoleSet (w₀ : ℂ)
  have hq : q.IsStrebelOn P (fun _ ↦ 1) := isStrebelOn_coaxialFourPole hw
  refine ⟨hq, ?_⟩
  have hPcard : P.card = 4 := card_fourPoleSet hw0 hw1
  have hP3 : 3 ≤ P.card := by omega
  let W : StrebelWitness q P (fun _ ↦ 1) := coaxialWitness hw
  have hcrit : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hq
      ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hz)
  let A : CriticalAtlas hq hP3 W q.zeroFinset :=
    (CriticalAtlas.nonempty hq hP3 W (Finset.Subset.refl _) hcrit).some
  -- Compute `q.zeroFinset = {zP, zM}`, each a double zero.
  let s : ℝ := Real.sqrt (w₀ * (1 - w₀))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (by linarith [hw.1]) (by linarith [hw.2]))
  have hs_sq : (s : ℂ) ^ 2 = (w₀ : ℂ) * (1 - (w₀ : ℂ)) := by
    have h1 : s ^ 2 = w₀ * (1 - w₀) := Real.sq_sqrt (mul_nonneg (by linarith [hw.1])
      (by linarith [hw.2]))
    exact_mod_cast h1
  let zP : ℂ := (w₀ : ℂ) + Complex.I * (s : ℂ)
  let zM : ℂ := (w₀ : ℂ) - Complex.I * (s : ℂ)
  have hzPM_ne : zP ≠ zM := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [zP, zM, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at him
    linarith
  have hnum : fourPoleNumerator (w₀ : ℂ) (2 - 2 * (w₀ : ℂ)) =
      (Polynomial.X - Polynomial.C zP) ^ 2 * (Polynomial.X - Polynomial.C zM) ^ 2 := by
    rw [fourPoleNumerator_def]
    have hquad : (Polynomial.X - Polynomial.C zP) * (Polynomial.X - Polynomial.C zM) =
        Polynomial.X ^ 2 - Polynomial.C (2 * (w₀ : ℂ)) * Polynomial.X +
          Polynomial.C (w₀ : ℂ) := by
      have hsum : zP + zM = 2 * (w₀ : ℂ) := by dsimp only [zP, zM]; ring
      have hprod : zP * zM = (w₀ : ℂ) := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        dsimp only [zP, zM]
        linear_combination hs_sq + (-(s : ℂ) ^ 2) * hI
      calc (Polynomial.X - Polynomial.C zP) * (Polynomial.X - Polynomial.C zM)
          = Polynomial.X ^ 2 - Polynomial.C (zP + zM) * Polynomial.X +
              Polynomial.C (zP * zM) := by simp only [map_add, map_mul]; ring
        _ = Polynomial.X ^ 2 - Polynomial.C (2 * (w₀ : ℂ)) * Polynomial.X +
              Polynomial.C (w₀ : ℂ) := by rw [hsum, hprod]
    calc (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C (w₀ : ℂ)) ^ 2 +
          Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (w₀ : ℂ)) ^ 2 +
          Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2 +
          (Polynomial.C (2 - 2 * (w₀ : ℂ)) - 2 * Polynomial.X) * Polynomial.X *
            (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (w₀ : ℂ))
        = (Polynomial.X ^ 2 - Polynomial.C (2 * (w₀ : ℂ)) * Polynomial.X +
            Polynomial.C (w₀ : ℂ)) ^ 2 := by
            simp only [map_sub, map_mul, map_ofNat]; ring
      _ = ((Polynomial.X - Polynomial.C zP) * (Polynomial.X - Polynomial.C zM)) ^ 2 := by
            rw [hquad]
      _ = (Polynomial.X - Polynomial.C zP) ^ 2 * (Polynomial.X - Polynomial.C zM) ^ 2 := by
            ring
  have hrm_lin : ∀ a z : ℂ,
      ((Polynomial.X - Polynomial.C a) ^ 2).rootMultiplicity z = if z = a then 2 else 0 :=
    fun a z ↦ by
      by_cases hza : z = a
      · subst hza; simp [Polynomial.rootMultiplicity_X_sub_C_pow]
      · simp only [hza, ↓reduceIte, Polynomial.rootMultiplicity_eq_zero_iff]
        intro hroot; exact absurd hroot (by simp [Polynomial.IsRoot, sub_ne_zero.mpr hza])
  have hrm : ∀ z : ℂ, (fourPoleNumerator (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).rootMultiplicity z =
      if z = zP ∨ z = zM then 2 else 0 := fun z ↦ by
    rw [hnum]
    have hne : (Polynomial.X - Polynomial.C zP) ^ 2 * (Polynomial.X - Polynomial.C zM) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))
    rw [Polynomial.rootMultiplicity_mul hne, hrm_lin zP z, hrm_lin zM z]
    by_cases h1 : z = zP
    · simp [h1, hzPM_ne]
    · by_cases h2 : z = zM
      · simp [h2, hzPM_ne.symm]
      · simp [h1, h2]
  have hzP_notP : (zP : OnePoint ℂ) ∉ P := by
    rw [mem_fourPoleSet]; rintro (h | h | h | h)
    · have := congrArg Complex.im (OnePoint.coe_injective h); simp [zP] at this; linarith
    · have := congrArg Complex.im (OnePoint.coe_injective h); simp [zP] at this; linarith
    · have := congrArg Complex.im (OnePoint.coe_injective h); simp [zP] at this; linarith
    · exact OnePoint.coe_ne_infty _ h
  have hzM_notP : (zM : OnePoint ℂ) ∉ P := by
    rw [mem_fourPoleSet]; rintro (h | h | h | h)
    · have := congrArg Complex.im (OnePoint.coe_injective h); simp [zM] at this; linarith
    · have := congrArg Complex.im (OnePoint.coe_injective h); simp [zM] at this; linarith
    · have := congrArg Complex.im (OnePoint.coe_injective h); simp [zM] at this; linarith
    · exact OnePoint.coe_ne_infty _ h
  have hZeq : q.zeroFinset = {(zP : OnePoint ℂ), (zM : OnePoint ℂ)} := by
    ext x
    rw [QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hx : x ∈ P
    · rw [(hq.isStrebelRingPole hx).2.2.1]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro (rfl | rfl)
        · exact absurd hx hzP_notP
        · exact absurd hx hzM_notP
    · induction x using OnePoint.rec with
      | infty => exact (hx (by simp [P])).elim
      | coe z =>
        rw [order_fourPoleQuadDiff_coe_of_notMem _ _ hx, hrm z]
        split_ifs with hz
        · simp only [OnePoint.coe_eq_coe, hz, iff_true]; decide
        · simp only [OnePoint.coe_eq_coe, hz, iff_false]; decide
  have hord_two : ∀ x ∈ q.zeroFinset, q.order x = (2 : ℤ) := by
    intro x hx
    rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [order_fourPoleQuadDiff_coe_of_notMem _ _ hzP_notP, hrm zP]; simp
    · rw [order_fourPoleQuadDiff_coe_of_notMem _ _ hzM_notP, hrm zM]; simp
  -- Classify `A.toRibbonGraph` as a four-banana ribbon graph with alternating weights `a, b`.
  have hVcard : A.toRibbonGraph.vertexCount = 2 := by
    rw [PaperLib.RibbonGraph.vertexCount_def, Fintype.card_congr A.vertexEquiv, Fintype.card_coe,
      hZeq,
      Finset.card_pair (fun h ↦ hzPM_ne (OnePoint.coe_injective h))]
  have hFcard : A.toRibbonGraph.faceCount = 4 := by
    rw [PaperLib.RibbonGraph.faceCount_def, Fintype.card_congr A.faceEquiv, Fintype.card_coe,
      hPcard]
  have hdeg4 : ∀ v : A.toRibbonGraph.Vertex, A.toRibbonGraph.vertexDegree v = 4 := fun v ↦ by
    have h1 := A.vertexDegree_eq_order_add_two v
    rw [hord_two _ (A.vertexEquiv v).2] at h1
    have h2 : ((A.toRibbonGraph.vertexDegree v : ℤ) : WithTop ℤ) = ((4 : ℤ) : WithTop ℤ) := by
      have hcast : ((A.toRibbonGraph.vertexDegree v : ℤ) : WithTop ℤ) =
          (A.toRibbonGraph.vertexDegree v : WithTop ℤ) := by norm_cast
      rw [hcast, h1]; rfl
    exact_mod_cast WithTop.coe_eq_coe.mp h2
  obtain ⟨a, b, ha, hb, hab, hban⟩ := PaperLib.RibbonGraph.exists_fourBanana_iso_of_deg_four
    A.isConnected
    hVcard hdeg4 hFcard A.isMetric_edgeLen (fun f ↦ A.facePerimeter_eq_L_faceEquiv f)
  obtain ⟨φ, hφ⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hban
  -- Every dart length of `A` is either `a` or `b`, and every dart connects distinct vertices.
  have hdart_ab : ∀ d : A.Dart, A.dartLen d = a ∨ A.dartLen d = b := fun d ↦ by
    let x : Fin 8 := φ.dart.symm (A.toD d)
    have hx :=
      (PaperLib.RibbonGraph.Iso.isMetricIso_iff φ _ _).mp hφ (fourBananaRibbonGraph.edgeOf x)
    rw [φ.edgeEquiv_edgeOf, Equiv.apply_symm_apply, A.edgeLen_edgeOf] at hx
    rw [hx, fourBananaWeight_edgeOf]
    split_ifs <;> simp
  have hno_loop : ∀ d : A.Dart, (A.faceStep d).1 ≠ d.1 := fun d hEq ↦ by
    have hrev_v : (A.dartRev d).1 = d.1 := by
      have hfst : (A.faceStep d).1 = (A.dartRev d).1 := rfl
      exact hfst.symm.trans hEq
    have hv_eq : A.toRibbonGraph.vertexOf (A.toD (A.dartRev d)) =
        A.toRibbonGraph.vertexOf (A.toD d) :=
      A.vertexEquiv.injective (by simpa using hrev_v)
    let x : fourBananaRibbonGraph.D := φ.dart.symm (A.toD d)
    have hx_rev : φ.dart (fourBananaRibbonGraph.edgeRev x) = A.toD (A.dartRev d) := by
      rw [φ.map_edgeRev, Equiv.apply_symm_apply]; rfl
    have hban_v : fourBananaRibbonGraph.vertexOf (fourBananaRibbonGraph.edgeRev x) =
        fourBananaRibbonGraph.vertexOf x := by
      apply φ.vertexEquiv.injective
      rw [φ.vertexEquiv_vertexOf, φ.vertexEquiv_vertexOf, hx_rev, Equiv.apply_symm_apply, hv_eq]
    have hno : ∀ u : fourBananaRibbonGraph.D,
        fourBananaRibbonGraph.vertexOf (fourBananaRibbonGraph.edgeRev u) ≠
          fourBananaRibbonGraph.vertexOf u := by
      intro u
      rw [ne_eq, fourBananaRibbonGraph.vertexOf_eq_vertexOf_iff]
      revert u
      decide
    exact hno x hban_v
  -- Pick a dart `d` incident to the pole `0 ∈ P`.
  let p0 : P := ⟨((0 : ℂ) : OnePoint ℂ), by simp [P]⟩
  obtain ⟨d₀, hd₀⟩ := A.toRibbonGraph.faceOf_surjective (A.faceEquiv.symm p0)
  let d : A.Dart := A.ofD d₀
  have hp0 : A.pSec d = p0 := by
    have h1 := A.faceEquiv_faceOf d
    change A.faceEquiv (A.toRibbonGraph.faceOf d₀) = A.pSec d at h1
    rw [hd₀, Equiv.apply_symm_apply] at h1
    exact h1.symm
  -- Evaluate `A.CSec d'` for any dart `d'` with `A.pSec d' = p0` by taking `ζ = i t → 0⁺`.
  have hCSec_val : ∀ d' : A.Dart, A.pSec d' = p0 →
      (d'.1.1 = (zP : OnePoint ℂ) → A.CSec d' = coaxialAlpha w₀) ∧
      (d'.1.1 = (zM : OnePoint ℂ) → A.CSec d' = starRingEnd ℂ (coaxialAlpha w₀)) := by
    intro d' hp'
    have hlim_exp : Tendsto (fun t : ℝ ↦
        A.CSec d' * Complex.exp (Complex.I * ((2 * Real.pi / 1 : ℝ) : ℂ) *
          (Complex.I * (t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 (A.CSec d')) := by
      have hc : ContinuousAt (fun t : ℝ ↦
          A.CSec d' * Complex.exp (Complex.I * ((2 * Real.pi / 1 : ℝ) : ℂ) *
            (Complex.I * (t : ℂ)))) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_x : Tendsto (fun t : ℝ ↦
        (A.eOf d'.1).symm (sectorCoord (A.deg d'.1) d'.2 (Complex.I * (t : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 d'.1.1) := by
      have hcs : ContinuousAt (A.eOf d'.1).symm 0 :=
        (A.eOf d'.1).continuousAt_symm
          (by rw [A.he_tgt]; exact Metric.mem_ball_self (A.hr_pos d'.1))
      have h0 : (A.eOf d'.1).symm 0 = d'.1.1 := by
        rw [← A.he_zero d'.1, (A.eOf d'.1).left_inv (A.hz_src d'.1)]
      rw [← h0]
      exact hcs.tendsto.comp (tendsto_sectorCoord_I_zero (A.deg_pos d'.1) d'.2)
    have hψ_eq : W.ψ (A.pSec d') = coaxialPsiFinite w₀ := by
      rw [hp']; exact coaxialPsi_of_eq_zero w₀ p0 rfl
    have hcont_at : ∀ z : ℂ, z ≠ (w₀ : ℂ) →
        ContinuousAt (coaxialPsiFinite w₀) (z : OnePoint ℂ) := fun z hzw ↦ by
      have haff : ContinuousAt (fun x : OnePoint ℂ ↦ coaxialR w₀ (affineChart x))
          (z : OnePoint ℂ) := by
        have hR : ContinuousAt (coaxialR w₀) (affineChart (z : OnePoint ℂ)) := by
          rw [OnePoint.affineChart_coe]
          have hfn : coaxialR w₀ = fun u : ℂ ↦ u * (u - 1) / (u - (w₀ : ℂ)) :=
            funext (coaxialR_def w₀)
          rw [hfn]
          exact ((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hzw))
        have hca : ContinuousAt (affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) :=
          affineChart.continuousAt (by simp)
        exact hR.comp hca
      exact haff.congr (by
        filter_upwards [OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨z, rfl⟩] with x hx
        rcases hx with ⟨u, rfl⟩
        exact (coaxialPsiFinite_def w₀ (u : OnePoint ℂ)).symm)
    have hev_eq : (fun t : ℝ ↦ coaxialPsiFinite w₀
          ((A.eOf d'.1).symm (sectorCoord (A.deg d'.1) d'.2 (Complex.I * (t : ℂ))))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ A.CSec d' * Complex.exp (Complex.I * ((2 * Real.pi / 1 : ℝ) : ℂ) *
          (Complex.I * (t : ℂ))) := by
      filter_upwards [Ioo_mem_nhdsGT (A.rad_pos d'.1)] with t ht
      have hζ : Complex.I * (t : ℂ) ∈ upperHalfDisk (A.rad d'.1) := by
        refine ⟨?_, ?_⟩
        · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2
        · simp [ht.1]
      have hspec := (A.sectorData_spec d' hζ).2
      rw [hψ_eq] at hspec
      exact hspec
    have ⟨hRP, hRM⟩ := coaxialR_at_zeros hw
    have hzPw : zP ≠ (w₀ : ℂ) := fun h ↦ hzP_notP (by rw [h]; simp [P])
    have hzMw : zM ≠ (w₀ : ℂ) := fun h ↦ hzM_notP (by rw [h]; simp [P])
    constructor
    · intro hz
      have hlim_lhs : Tendsto (fun t : ℝ ↦ coaxialPsiFinite w₀
            ((A.eOf d'.1).symm (sectorCoord (A.deg d'.1) d'.2 (Complex.I * (t : ℂ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 (coaxialR w₀ zP)) := by
        have hc := (hcont_at zP hzPw).tendsto
        have hc' : Tendsto (coaxialPsiFinite w₀) (𝓝 d'.1.1) (𝓝 (coaxialR w₀ zP)) := by
          simpa [hz, coaxialPsiFinite_def] using hc
        exact hc'.comp hlim_x
      exact (tendsto_nhds_unique hlim_exp (hlim_lhs.congr' hev_eq)).trans hRP
    · intro hz
      have hlim_lhs : Tendsto (fun t : ℝ ↦ coaxialPsiFinite w₀
            ((A.eOf d'.1).symm (sectorCoord (A.deg d'.1) d'.2 (Complex.I * (t : ℂ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 (coaxialR w₀ zM)) := by
        have hc := (hcont_at zM hzMw).tendsto
        have hc' : Tendsto (coaxialPsiFinite w₀) (𝓝 d'.1.1) (𝓝 (coaxialR w₀ zM)) := by
          simpa [hz, coaxialPsiFinite_def] using hc
        exact hc'.comp hlim_x
      exact (tendsto_nhds_unique hlim_exp (hlim_lhs.congr' hev_eq)).trans hRM
  -- Apply `A.CSec_faceStep d` to extract `A.dartLen d ∈ {1/2 - offset, 1/2 + offset}`.
  have hstep := A.CSec_faceStep d
  have hp0' : A.pSec (A.faceStep d) = p0 := (A.pSec_faceStep d).trans hp0
  have hmem_Z : ∀ x ∈ q.zeroFinset, x = (zP : OnePoint ℂ) ∨ x = (zM : OnePoint ℂ) := by
    intro x hx; rwa [hZeq, Finset.mem_insert, Finset.mem_singleton] at hx
  have hd_mem : d.1.1 = (zP : OnePoint ℂ) ∨ d.1.1 = (zM : OnePoint ℂ) := hmem_Z _ d.1.2
  have hd'_mem : (A.faceStep d).1.1 = (zP : OnePoint ℂ) ∨
      (A.faceStep d).1.1 = (zM : OnePoint ℂ) := hmem_Z _ (A.faceStep d).1.2
  have hne_val : (A.faceStep d).1.1 ≠ d.1.1 := fun h ↦ hno_loop d (Subtype.ext h)
  have hlen_lt : A.dartLen d < 1 := by
    rcases hdart_ab d with h | h <;> linarith
  have hlen_pos : 0 < A.dartLen d := A.dartLen_pos d
  have hθ_pos : 0 < coaxialTheta w₀ := coaxialTheta_pos hw
  have hθ_le : coaxialTheta w₀ ≤ Real.pi / 2 := coaxialTheta_le_pi_div_two hw
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlen_val : A.dartLen d = 1 / 2 - fourBananaArcOffset w₀ ∨
      A.dartLen d = 1 / 2 + fourBananaArcOffset w₀ := by
    rw [← coaxialTheta_div_pi]
    have hconj_alpha : starRingEnd ℂ (coaxialAlpha w₀) =
        Complex.exp (Complex.I * (-(coaxialTheta w₀ : ℂ))) := by
      rw [coaxialAlpha_def, ← Complex.exp_conj]; simp
    have hstep' : A.CSec (A.faceStep d) = A.CSec d *
        Complex.exp (Complex.I * ((2 * Real.pi * A.dartLen d : ℝ) : ℂ)) := by
      simpa [div_one, mul_assoc] using hstep
    rcases hd_mem with hdP | hdM
    · have hd'M : (A.faceStep d).1.1 = (zM : OnePoint ℂ) :=
        hd'_mem.resolve_left (fun h ↦ hne_val (h.trans hdP.symm))
      rw [(hCSec_val d hp0).1 hdP, (hCSec_val (A.faceStep d) hp0').2 hd'M,
        hconj_alpha, coaxialAlpha_def, ← Complex.exp_add] at hstep'
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hstep'
      rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I =
          Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring] at hn
      have him := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, mul_zero,
        add_zero, zero_add, neg_zero] at him
      have hdiv : A.dartLen d = -(coaxialTheta w₀ / Real.pi) - (n : ℝ) := by
        have hmul : (2 * Real.pi) * A.dartLen d =
            (2 * Real.pi) * (-(coaxialTheta w₀ / Real.pi) - (n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; linarith
        exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
      have hθ_div_pos : 0 < coaxialTheta w₀ / Real.pi := div_pos hθ_pos hpi_pos
      have hθ_div_le : coaxialTheta w₀ / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ hpi_pos]; linarith
      have hn_eq : n = -1 := by
        have h1 : (-n : ℝ) < 3 / 2 := by linarith
        have h2 : (0 : ℝ) < (-n : ℝ) := by linarith
        have h1z : -n < 2 := by
          by_contra hge; push Not at hge
          have : (2 : ℝ) ≤ (-n : ℝ) := by exact_mod_cast hge
          linarith
        have h2z : 0 < -n := by
          by_contra hle; push Not at hle
          have : (-n : ℝ) ≤ 0 := by exact_mod_cast hle
          linarith
        omega
      right
      rw [hdiv, hn_eq]; push_cast
      have := coaxialTheta_div_pi (w₀ := w₀)
      linarith
    · have hd'P : (A.faceStep d).1.1 = (zP : OnePoint ℂ) :=
        hd'_mem.resolve_right (fun h ↦ hne_val (h.trans hdM.symm))
      rw [(hCSec_val d hp0).2 hdM, (hCSec_val (A.faceStep d) hp0').1 hd'P,
        hconj_alpha, coaxialAlpha_def, ← Complex.exp_add] at hstep'
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hstep'
      rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I =
          Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring] at hn
      have him := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, mul_zero,
        add_zero, zero_add, neg_zero] at him
      have hdiv : A.dartLen d = coaxialTheta w₀ / Real.pi - (n : ℝ) := by
        have hmul : (2 * Real.pi) * A.dartLen d =
            (2 * Real.pi) * (coaxialTheta w₀ / Real.pi - (n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; linarith
        exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
      have hθ_div_pos : 0 < coaxialTheta w₀ / Real.pi := div_pos hθ_pos hpi_pos
      have hθ_div_le : coaxialTheta w₀ / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ hpi_pos]; linarith
      have hn_eq : n = 0 := by
        have h1 : (-n : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < (-n : ℝ) := by linarith
        have h1z : -n < 1 := by
          by_contra hge; push Not at hge
          have : (1 : ℝ) ≤ (-n : ℝ) := by exact_mod_cast hge
          linarith
        have h2z : -1 < -n := by
          by_contra hle; push Not at hle
          have : (-n : ℝ) ≤ -1 := by exact_mod_cast hle
          linarith
        omega
      left
      rw [hdiv, hn_eq]; simp
  have hab_match : PaperLib.RibbonGraph.AreMetricIso fourBananaRibbonGraph (fourBananaWeight a b)
      fourBananaRibbonGraph (fourBananaWeightOfParam w₀) := by
    rw [fourBananaWeightOfParam_def, areMetricIso_fourBananaWeight_iff]
    rcases hdart_ab d with hd_a | hd_b <;> rcases hlen_val with hv1 | hv2
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  exact ((sphereCriticalGraph_areMetricIso_atlas A).trans hban.symm).trans hab_match

end TauCeti.RiemannSurface
