module

public import PaperLib.Analysis.PDE.SubgraphCalculus.Divergence

/-!
# Reynolds Transport Theorem on Moving Subgraphs

This module establishes the Eulerian moving-subgraph differentiation theorem, the general
boundary-defect identity, and the kinematic free-surface and impermeable-bed Reynolds transport
identities (including the incompressible specialization) on moving subgraphs `subgraphSet h (η t)`.

## Main declarations

* `SubgraphCalculus.hasDerivAt_setIntegral_subgraphSet`: Eulerian moving-subgraph time
  differentiation theorem.
* `SubgraphCalculus.deriv_setIntegral_subgraphSet`: derivative-value form of
  `hasDerivAt_setIntegral_subgraphSet`.
* `SubgraphCalculus.reynolds_transport_subgraphSet_defect`: general boundary-defect Reynolds
  transport identity isolating the free-surface kinematic defect and flat-bed normal defect.
* `SubgraphCalculus.reynolds_transport_subgraphSet_kinematic`: kinematic free-surface and
  impermeable-bed Reynolds transport theorem.
* `SubgraphCalculus.reynolds_transport_subgraphSet_incompressible`: incompressible specialization
  when `spatialDiv u₀ = 0` on `subgraphSet h (η t₀)`.
-/

@[expose] public section

noncomputable section

namespace SubgraphCalculus

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Eulerian Moving-Subgraph Differentiation and Reynolds Transport Theorem -/

section ReynoldsTransport

/-- **Eulerian moving-subgraph time-differentiation theorem.**
Let `h, t₀ : ℝ`, `S ∈ 𝓝 t₀`, `η : ℝ → ℝ² → ℝ`, and `f : ℝ → ℝ³ → ℝ`. Suppose that for all
`t ∈ S`: `η t` is measurable and satisfies `-h ≤ η t xy` everywhere, `f t` is integrable on
`subgraphSet h (η t)`, `(τ, z) ↦ f τ (xy, z)` and `(τ, z) ↦ deriv (f · (xy, z)) τ` satisfy the
open-neighborhood time-differentiation hypotheses along `{t} × uIcc (-h) (η t xy)`,
`deriv (f · p) t₀` is integrable on `subgraphSet h (η t₀)`,
`surfaceEval (f t₀) (η t₀) * deriv (η · xy) t₀` is integrable on `ℝ²`, and the pointwise column
derivative is uniformly dominated on `S` by an integrable planar function `bound`.
Then `t ↦ ∫ p in subgraphSet h (η t), f t p` has derivative at `t₀` equal to
`∫ p in subgraphSet h (η t₀), deriv (f · p) t₀ +`
`∫ xy, surfaceEval (f t₀) (η t₀) xy * deriv (η · xy) t₀`. -/
theorem hasDerivAt_setIntegral_subgraphSet
    {h t₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t₀)
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → Set (ℝ × ℝ)}
    (hη_meas : ∀ t ∈ S, Measurable (η t))
    (hη_ge : ∀ t ∈ S, ∀ xy, -h ≤ η t xy)
    (hf_int : ∀ t ∈ S, IntegrableOn (f t) (subgraphSet h (η t)) volume)
    (hη_diff : ∀ xy, ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ η τ xy) t)
    (hW_open : ∀ xy, IsOpen (W xy))
    (hW_mem : ∀ xy, ∀ t ∈ S, ∀ z ∈ Set.uIcc (-h) (η t xy), (t, z) ∈ W xy)
    (hf_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft : ∀ xy, ∀ p ∈ W xy,
      HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
        (ft p.1 (embedPlanarVertical xy p.2)) p.1)
    (hft_int : IntegrableOn (ft t₀) (subgraphSet h (η t₀)) volume)
    (hsurf_int : Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) volume)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ S,
      ‖(∫ z in (-h)..(η t xy), ft t (embedPlanarVertical xy z)) +
        f t (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t‖ ≤ bound xy) :
    HasDerivAt (fun t ↦ ∫ p in subgraphSet h (η t), f t p)
      ((∫ p in subgraphSet h (η t₀), ft t₀ p) +
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) t₀ := by
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t xy ↦ ∫ z in (-h)..(η t xy), f t (embedPlanarVertical xy z)
  let G' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t xy ↦ (∫ z in (-h)..(η t xy), ft t (embedPlanarVertical xy z)) +
      f t (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t
  have hG_eq : ∀ t ∈ S,
      (∫ p in subgraphSet h (η t), f t p) = ∫ xy : EuclideanSpace ℝ (Fin 2), G t xy :=
    fun t ht ↦ setIntegral_subgraphSet_eq_integral_planar_interval
      (hη_meas t ht) (hη_ge t ht) (hf_int t ht)
  have hG_int : ∀ t ∈ S, Integrable (G t) volume := fun t ht ↦
    integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
      (hη_meas t ht) (hη_ge t ht) (hf_int t ht)
  have ht₀ : t₀ ∈ S := mem_of_mem_nhds hS
  have hG'_col_int :
      Integrable (fun xy ↦ ∫ z in (-h)..(η t₀ xy), ft t₀ (embedPlanarVertical xy z)) volume :=
    integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
      (hη_meas t₀ ht₀) (hη_ge t₀ ht₀) hft_int
  have hG'_int : Integrable (G' t₀) volume := hG'_col_int.add hsurf_int
  have hG_diff : ∀ xy, ∀ t ∈ S, HasDerivAt (G · xy) (G' t xy) t := fun xy t ht ↦
    hasDerivAt_time_columnIntegral (hη_diff xy t ht) (hW_open xy) (hW_mem xy t ht)
      (hf_cont xy) (hft_cont xy) (hft xy)
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_planar_of_dominated (F := G) (F' := G') hS
    (eventually_of_mem hS fun t ht ↦ (hG_int t ht).aestronglyMeasurable) (hG_int t₀ ht₀)
    hG'_int.aestronglyMeasurable hbound hbound_int (Eventually.of_forall hG_diff)
  have hev_eq : (fun t ↦ ∫ p in subgraphSet h (η t), f t p) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ xy : EuclideanSpace ℝ (Fin 2), G t xy := eventually_of_mem hS hG_eq
  have hderiv_eq : (∫ xy : EuclideanSpace ℝ (Fin 2), G' t₀ xy) =
      (∫ p in subgraphSet h (η t₀), ft t₀ p) +
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀ := by
    have hsplit : G' t₀ =
        fun xy ↦ (∫ z in (-h)..(η t₀ xy), ft t₀ (embedPlanarVertical xy z)) +
          surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀ := rfl
    rw [hsplit,
      integral_add hG'_col_int hsurf_int (f := fun xy ↦
          ∫ z in (-h)..(η t₀ xy), ft t₀ (embedPlanarVertical xy z))
        (g := fun xy ↦ surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀),
      setIntegral_subgraphSet_eq_integral_planar_interval
        (hη_meas t₀ ht₀) (hη_ge t₀ ht₀) hft_int]
  rw [hderiv_eq] at hmain
  exact hmain.congr_of_eventuallyEq hev_eq

/-- Derivative-value form of `hasDerivAt_setIntegral_subgraphSet`. -/
theorem deriv_setIntegral_subgraphSet
    {h t₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t₀)
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → Set (ℝ × ℝ)}
    (hη_meas : ∀ t ∈ S, Measurable (η t))
    (hη_ge : ∀ t ∈ S, ∀ xy, -h ≤ η t xy)
    (hf_int : ∀ t ∈ S, IntegrableOn (f t) (subgraphSet h (η t)) volume)
    (hη_diff : ∀ xy, ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ η τ xy) t)
    (hW_open : ∀ xy, IsOpen (W xy))
    (hW_mem : ∀ xy, ∀ t ∈ S, ∀ z ∈ Set.uIcc (-h) (η t xy), (t, z) ∈ W xy)
    (hf_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft : ∀ xy, ∀ p ∈ W xy,
      HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
        (ft p.1 (embedPlanarVertical xy p.2)) p.1)
    (hft_int : IntegrableOn (ft t₀) (subgraphSet h (η t₀)) volume)
    (hsurf_int : Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) volume)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ S,
      ‖(∫ z in (-h)..(η t xy), ft t (embedPlanarVertical xy z)) +
        f t (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t‖ ≤ bound xy) :
    deriv (fun t ↦ ∫ p in subgraphSet h (η t), f t p) t₀ =
      (∫ p in subgraphSet h (η t₀), ft t₀ p) +
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀ :=
  (hasDerivAt_setIntegral_subgraphSet hS hη_meas hη_ge hf_int hη_diff hW_open hW_mem hf_cont
    hft_cont hft hft_int hsurf_int hbound_int hbound).deriv

/-- **Boundary-defect Reynolds transport theorem on moving subgraphs.**
Couples `hasDerivAt_setIntegral_subgraphSet` with the subgraph divergence theorem for `f t₀ • u₀`,
isolating the exact free-surface kinematic defect `∂_t η - F_η(u₀)` and flat-bed normal defect
`u₀₂(xy, -h)`. -/
theorem reynolds_transport_subgraphSet_defect
    {h t₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t₀)
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → Set (ℝ × ℝ)}
    (hη_meas : ∀ t ∈ S, Measurable (η t))
    (hη_ge : ∀ t ∈ S, ∀ xy, -h ≤ η t xy)
    (hf_int : ∀ t ∈ S, IntegrableOn (f t) (subgraphSet h (η t)) volume)
    (hη_diff : ∀ xy, ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ η τ xy) t)
    (hW_open : ∀ xy, IsOpen (W xy))
    (hW_mem : ∀ xy, ∀ t ∈ S, ∀ z ∈ Set.uIcc (-h) (η t xy), (t, z) ∈ W xy)
    (hf_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft : ∀ xy, ∀ p ∈ W xy,
      HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
        (ft p.1 (embedPlanarVertical xy p.2)) p.1)
    (hft_int : IntegrableOn (ft t₀) (subgraphSet h (η t₀)) volume)
    (hsurf_int : Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) volume)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ S,
      ‖(∫ z in (-h)..(η t xy), ft t (embedPlanarVertical xy z)) +
        f t (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t‖ ≤ bound xy)
    (hη₀_cd : ContDiff ℝ 1 (η t₀))
    {U₀ : Set (EuclideanSpace ℝ (Fin 3))} (hU₀ : IsOpen U₀)
    (hsub₀ : subgraphClosedSet h (η t₀) ⊆ U₀)
    (hf₀_cd : ContDiffOn ℝ 1 (f t₀) U₀)
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu₀_cd : ContDiffOn ℝ 1 u₀ U₀)
    (hFu_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ f t₀ p * u₀ p i.castSucc)
      (subgraphSet h (η t₀)) volume)
    (hdFu_int : ∀ j : Fin 3, IntegrableOn (partialDeriv j (fun p ↦ f t₀ p * u₀ p j))
      (subgraphSet h (η t₀)) volume)
    (hFsurf_int : ∀ i : Fin 2, Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * surfaceEval u₀ (η t₀) xy i.castSucc *
        partialDeriv i (η t₀) xy) volume)
    (hFbot_int : Integrable (fun xy ↦ bottomEval (f t₀) h xy * bottomEval u₀ h xy 2) volume) :
    HasDerivAt (fun t ↦ ∫ p in subgraphSet h (η t), f t p)
      ((∫ p in subgraphSet h (η t₀), (ft t₀ p + spatialDiv (fun q ↦ f t₀ q • u₀ q) p)) +
        (∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval (f t₀) (η t₀) xy *
            (deriv (fun τ ↦ η τ xy) t₀ - surfaceFluxIntegrand u₀ (η t₀) xy)) +
        ∫ xy : EuclideanSpace ℝ (Fin 2), bottomEval (f t₀) h xy * bottomEval u₀ h xy 2) t₀ := by
  have ht₀ : t₀ ∈ S := mem_of_mem_nhds hS
  have heul := hasDerivAt_setIntegral_subgraphSet hS hη_meas hη_ge hf_int hη_diff hW_open hW_mem
    hf_cont hft_cont hft hft_int hsurf_int hbound_int hbound
  let F₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p ↦ f t₀ p • u₀ p
  have hF₀_cd : ContDiffOn ℝ 1 F₀ U₀ := hf₀_cd.smul hu₀_cd
  have hF₀_coord : ∀ j : Fin 3, (fun p ↦ F₀ p j) = fun p ↦ f t₀ p * u₀ p j := fun j ↦ by
    funext p; simp [F₀, PiLp.smul_apply]
  have hF₀_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ F₀ p i.castSucc)
      (subgraphSet h (η t₀)) volume := fun i ↦ by rw [hF₀_coord]; exact hFu_int i
  have hdF₀_int : ∀ j : Fin 3, IntegrableOn (partialDeriv j (fun p ↦ F₀ p j))
      (subgraphSet h (η t₀)) volume := fun j ↦ by rw [hF₀_coord]; exact hdFu_int j
  have hF₀_surf_int : ∀ i : Fin 2, Integrable (fun xy ↦
      surfaceEval F₀ (η t₀) xy i.castSucc * partialDeriv i (η t₀) xy) volume := fun i ↦ by
    have hEq : (fun xy ↦ surfaceEval F₀ (η t₀) xy i.castSucc * partialDeriv i (η t₀) xy) =
        fun xy ↦ surfaceEval (f t₀) (η t₀) xy * surfaceEval u₀ (η t₀) xy i.castSucc *
          partialDeriv i (η t₀) xy := by
      funext xy; simp [F₀, surfaceEval_apply, PiLp.smul_apply]
    rw [hEq]; exact hFsurf_int i
  have hF₀_bot_int : Integrable (fun xy ↦ bottomEval F₀ h xy 2) volume := by
    have hEq : (fun xy ↦ bottomEval F₀ h xy 2) =
        fun xy ↦ bottomEval (f t₀) h xy * bottomEval u₀ h xy 2 := by
      funext xy; simp [F₀, bottomEval_apply, PiLp.smul_apply]
    rw [hEq]; exact hFbot_int
  obtain ⟨hflux₀_int, hdiv₀_eq⟩ := integral_spatialDiv_subgraphSet_eq_split hη₀_cd (hη_ge t₀ ht₀)
    hU₀ hsub₀ hF₀_cd hF₀_int hdF₀_int hF₀_surf_int hF₀_bot_int
  have hdiv_int : IntegrableOn (spatialDiv F₀) (subgraphSet h (η t₀)) volume :=
    integrableOn_spatialDiv_of_partialDeriv hdF₀_int
  have hflux_eq : surfaceFluxIntegrand F₀ (η t₀) =
      fun xy ↦ surfaceEval (f t₀) (η t₀) xy * surfaceFluxIntegrand u₀ (η t₀) xy := by
    funext xy
    rw [surfaceFluxIntegrand_def, surfaceFluxIntegrand_def]
    simp [F₀, surfaceEval_apply, real_inner_smul_left]
  have hbot_eq : (fun xy ↦ bottomEval F₀ h xy 2) =
      fun xy ↦ bottomEval (f t₀) h xy * bottomEval u₀ h xy 2 := by
    funext xy; simp [F₀, bottomEval_apply, PiLp.smul_apply]
  rw [hflux_eq] at hflux₀_int hdiv₀_eq
  rw [hbot_eq] at hdiv₀_eq
  have hdefect_eq : (fun xy ↦ surfaceEval (f t₀) (η t₀) xy *
      (deriv (fun τ ↦ η τ xy) t₀ - surfaceFluxIntegrand u₀ (η t₀) xy)) =
      (fun xy ↦ surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) -
        fun xy ↦ surfaceEval (f t₀) (η t₀) xy * surfaceFluxIntegrand u₀ (η t₀) xy := by
    funext xy; dsimp; ring
  have hbulk_add : ∫ p in subgraphSet h (η t₀), (ft t₀ p + spatialDiv F₀ p) =
      (∫ p in subgraphSet h (η t₀), ft t₀ p) + ∫ p in subgraphSet h (η t₀), spatialDiv F₀ p :=
    integral_add hft_int hdiv_int
  have hsurf_sub : ∫ xy : EuclideanSpace ℝ (Fin 2),
      surfaceEval (f t₀) (η t₀) xy *
        (deriv (fun τ ↦ η τ xy) t₀ - surfaceFluxIntegrand u₀ (η t₀) xy) =
      (∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) -
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval (f t₀) (η t₀) xy * surfaceFluxIntegrand u₀ (η t₀) xy := by
    rw [hdefect_eq]; exact integral_sub hsurf_int hflux₀_int
  refine heul.congr_deriv ?_
  change (∫ p in subgraphSet h (η t₀), ft t₀ p) +
      ∫ xy : EuclideanSpace ℝ (Fin 2),
        surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀ =
    (∫ p in subgraphSet h (η t₀), (ft t₀ p + spatialDiv F₀ p)) +
      (∫ xy : EuclideanSpace ℝ (Fin 2),
        surfaceEval (f t₀) (η t₀) xy *
          (deriv (fun τ ↦ η τ xy) t₀ - surfaceFluxIntegrand u₀ (η t₀) xy)) +
      ∫ xy : EuclideanSpace ℝ (Fin 2), bottomEval (f t₀) h xy * bottomEval u₀ h xy 2
  rw [hbulk_add, hsurf_sub, hdiv₀_eq]
  ring

/-- **Kinematic free-surface and impermeable-bed Reynolds transport theorem on moving subgraphs.**
Under `∂_t η(t₀, ·) = F_{η₀}(u₀)` and `u₀₂(·, -h) = 0`, both boundary defect integrals vanish
identically, yielding `d/dt ∫_{Ω(t)} f = ∫_{Ω(t₀)} (f_t + ⟨u₀, ∇f₀⟩ + f₀ div u₀)`. -/
theorem reynolds_transport_subgraphSet_kinematic
    {h t₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t₀)
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → Set (ℝ × ℝ)}
    (hη_meas : ∀ t ∈ S, Measurable (η t))
    (hη_ge : ∀ t ∈ S, ∀ xy, -h ≤ η t xy)
    (hf_int : ∀ t ∈ S, IntegrableOn (f t) (subgraphSet h (η t)) volume)
    (hη_diff : ∀ xy, ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ η τ xy) t)
    (hW_open : ∀ xy, IsOpen (W xy))
    (hW_mem : ∀ xy, ∀ t ∈ S, ∀ z ∈ Set.uIcc (-h) (η t xy), (t, z) ∈ W xy)
    (hf_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft : ∀ xy, ∀ p ∈ W xy,
      HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
        (ft p.1 (embedPlanarVertical xy p.2)) p.1)
    (hft_int : IntegrableOn (ft t₀) (subgraphSet h (η t₀)) volume)
    (hsurf_int : Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) volume)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ S,
      ‖(∫ z in (-h)..(η t xy), ft t (embedPlanarVertical xy z)) +
        f t (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t‖ ≤ bound xy)
    (hη₀_cd : ContDiff ℝ 1 (η t₀))
    {U₀ : Set (EuclideanSpace ℝ (Fin 3))} (hU₀ : IsOpen U₀)
    (hsub₀ : subgraphClosedSet h (η t₀) ⊆ U₀)
    (hf₀_cd : ContDiffOn ℝ 1 (f t₀) U₀)
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu₀_cd : ContDiffOn ℝ 1 u₀ U₀)
    (hFu_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ f t₀ p * u₀ p i.castSucc)
      (subgraphSet h (η t₀)) volume)
    (hdFu_int : ∀ j : Fin 3, IntegrableOn (partialDeriv j (fun p ↦ f t₀ p * u₀ p j))
      (subgraphSet h (η t₀)) volume)
    (hFsurf_int : ∀ i : Fin 2, Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * surfaceEval u₀ (η t₀) xy i.castSucc *
        partialDeriv i (η t₀) xy) volume)
    (hkin_top : ∀ xy, deriv (fun τ ↦ η τ xy) t₀ = surfaceFluxIntegrand u₀ (η t₀) xy)
    (hkin_bot : ∀ xy, bottomEval u₀ h xy 2 = 0) :
    HasDerivAt (fun t ↦ ∫ p in subgraphSet h (η t), f t p)
      (∫ p in subgraphSet h (η t₀),
        (ft t₀ p + ⟪u₀ p, spatialGrad (f t₀) p⟫_ℝ + f t₀ p * spatialDiv u₀ p)) t₀ := by
  have hFbot_int : Integrable (fun xy ↦ bottomEval (f t₀) h xy * bottomEval u₀ h xy 2) volume := by
    have h0 : (fun xy ↦ bottomEval (f t₀) h xy * bottomEval u₀ h xy 2) = 0 := by
      funext xy; change bottomEval (f t₀) h xy * bottomEval u₀ h xy 2 = 0
      rw [hkin_bot xy, mul_zero]
    rw [h0]; exact integrable_zero _ _ _
  have hdef := reynolds_transport_subgraphSet_defect hS hη_meas hη_ge hf_int hη_diff hW_open
    hW_mem hf_cont hft_cont hft hft_int hsurf_int hbound_int hbound hη₀_cd hU₀ hsub₀ hf₀_cd
    hu₀_cd hFu_int hdFu_int hFsurf_int hFbot_int
  have htop_zero : ∫ xy : EuclideanSpace ℝ (Fin 2),
      surfaceEval (f t₀) (η t₀) xy *
        (deriv (fun τ ↦ η τ xy) t₀ - surfaceFluxIntegrand u₀ (η t₀) xy) = 0 := by
    simp [hkin_top]
  have hbot_zero : ∫ xy : EuclideanSpace ℝ (Fin 2),
      bottomEval (f t₀) h xy * bottomEval u₀ h xy 2 = 0 := by
    have h0 : (fun xy ↦ bottomEval (f t₀) h xy * bottomEval u₀ h xy 2) = 0 := by
      funext xy; change bottomEval (f t₀) h xy * bottomEval u₀ h xy 2 = 0
      rw [hkin_bot xy, mul_zero]
    rw [h0]; exact integral_zero _ _
  have hcongr : Set.EqOn (fun p ↦ ft t₀ p + spatialDiv (fun q ↦ f t₀ q • u₀ q) p)
      (fun p ↦ ft t₀ p + ⟪u₀ p, spatialGrad (f t₀) p⟫_ℝ + f t₀ p * spatialDiv u₀ p)
      (subgraphSet h (η t₀)) := fun p hp ↦ by
    have hpU : p ∈ U₀ := hsub₀ (subgraphSet_subset_subgraphClosedSet h (η t₀) hp)
    have hf₀_d : DifferentiableAt ℝ (f t₀) p :=
      (hf₀_cd.contDiffAt (hU₀.mem_nhds hpU)).differentiableAt one_ne_zero
    have hu₀_d : DifferentiableAt ℝ u₀ p :=
      (hu₀_cd.contDiffAt (hU₀.mem_nhds hpU)).differentiableAt one_ne_zero
    dsimp only
    rw [spatialDiv_smul hf₀_d hu₀_d, real_inner_comm (spatialGrad (f t₀) p) (u₀ p)]
    ring
  rw [htop_zero, hbot_zero, add_zero, add_zero,
    setIntegral_congr_fun (measurableSet_subgraphSet hη₀_cd.continuous.measurable) hcongr] at hdef
  exact hdef

/-- **Incompressible kinematic Reynolds transport theorem on moving subgraphs:**
when additionally `spatialDiv u₀ p = 0` on `subgraphSet h (η t₀)`,
`d/dt ∫_{Ω(t)} f = ∫_{Ω(t₀)} (f_t + ⟨u₀, ∇f₀⟩)`. -/
theorem reynolds_transport_subgraphSet_incompressible
    {h t₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t₀)
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → Set (ℝ × ℝ)}
    (hη_meas : ∀ t ∈ S, Measurable (η t))
    (hη_ge : ∀ t ∈ S, ∀ xy, -h ≤ η t xy)
    (hf_int : ∀ t ∈ S, IntegrableOn (f t) (subgraphSet h (η t)) volume)
    (hη_diff : ∀ xy, ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ η τ xy) t)
    (hW_open : ∀ xy, IsOpen (W xy))
    (hW_mem : ∀ xy, ∀ t ∈ S, ∀ z ∈ Set.uIcc (-h) (η t xy), (t, z) ∈ W xy)
    (hf_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) (W xy))
    (hft : ∀ xy, ∀ p ∈ W xy,
      HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
        (ft p.1 (embedPlanarVertical xy p.2)) p.1)
    (hft_int : IntegrableOn (ft t₀) (subgraphSet h (η t₀)) volume)
    (hsurf_int : Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * deriv (fun τ ↦ η τ xy) t₀) volume)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ S,
      ‖(∫ z in (-h)..(η t xy), ft t (embedPlanarVertical xy z)) +
        f t (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t‖ ≤ bound xy)
    (hη₀_cd : ContDiff ℝ 1 (η t₀))
    {U₀ : Set (EuclideanSpace ℝ (Fin 3))} (hU₀ : IsOpen U₀)
    (hsub₀ : subgraphClosedSet h (η t₀) ⊆ U₀)
    (hf₀_cd : ContDiffOn ℝ 1 (f t₀) U₀)
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu₀_cd : ContDiffOn ℝ 1 u₀ U₀)
    (hFu_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ f t₀ p * u₀ p i.castSucc)
      (subgraphSet h (η t₀)) volume)
    (hdFu_int : ∀ j : Fin 3, IntegrableOn (partialDeriv j (fun p ↦ f t₀ p * u₀ p j))
      (subgraphSet h (η t₀)) volume)
    (hFsurf_int : ∀ i : Fin 2, Integrable (fun xy ↦
      surfaceEval (f t₀) (η t₀) xy * surfaceEval u₀ (η t₀) xy i.castSucc *
        partialDeriv i (η t₀) xy) volume)
    (hkin_top : ∀ xy, deriv (fun τ ↦ η τ xy) t₀ = surfaceFluxIntegrand u₀ (η t₀) xy)
    (hkin_bot : ∀ xy, bottomEval u₀ h xy 2 = 0)
    (hdiv_zero : ∀ p ∈ subgraphSet h (η t₀), spatialDiv u₀ p = 0) :
    HasDerivAt (fun t ↦ ∫ p in subgraphSet h (η t), f t p)
      (∫ p in subgraphSet h (η t₀), (ft t₀ p + ⟪u₀ p, spatialGrad (f t₀) p⟫_ℝ)) t₀ := by
  have hkin := reynolds_transport_subgraphSet_kinematic hS hη_meas hη_ge hf_int hη_diff hW_open
    hW_mem hf_cont hft_cont hft hft_int hsurf_int hbound_int hbound hη₀_cd hU₀ hsub₀ hf₀_cd
    hu₀_cd hFu_int hdFu_int hFsurf_int hkin_top hkin_bot
  refine hkin.congr_deriv ?_
  refine setIntegral_congr_fun
    (measurableSet_subgraphSet hη₀_cd.continuous.measurable) fun p hp ↦ ?_
  rw [hdiv_zero p hp, mul_zero, add_zero]

end ReynoldsTransport

end SubgraphCalculus

end
