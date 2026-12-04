module

public import PaperLib.Geometry.Complex.AlmostComplexHermitian
public import PaperLib.Geometry.Complex.FiberwiseHolomorphicBundle
public import PaperLib.Topology.Homotopy.EuclideanNeighborhoodRetract
public import PaperLib.Topology.Maps.ProperFiber
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval

/-!
# Oka Manifolds, the Convex Approximation Property, and Parametric Oka Homotopies

This module develops the foundational target-manifold and homotopy carriers of modern Oka theory:

1. **Convex Approximation Property (`HasConvexApproxProperty`) and Oka manifolds
   (`IsOkaManifold`)**: Forstnerič's characterization of Oka manifolds as Hausdorff
   second-countable smooth complex manifolds satisfying the Convex Approximation Property (CAP) on
   compact convex subsets of `ℂ^m` in the compact-open topology, together with:
   - uniform `dist < ε` approximation on compact convex sets for any compatible metric space
     structure (`HasConvexApproxProperty.exists_entire_dist_lt`);
   - closure under holomorphic retracts (`HasConvexApproxProperty.of_holomorphic_retract`,
     `IsOkaManifold.of_holomorphic_retract`);
   - closure under binary products (`HasConvexApproxProperty.prod`, `IsOkaManifold.prod`);
   - concrete unconditional witness on `Fin 0 → ℂ` (`isOkaManifold_fin_zero`).
2. **Parametric Oka homotopy (`HasParametricOkaHomotopy`)**: homotopies `h : unitInterval × (T × X)
   → Y` starting at `f`, `𝒥`-holomorphic near `K` at all times `s ∈ unitInterval`, approximating
   `f` within `ε t` on every fiber `K_t`, ending at a globally `𝒥`-holomorphic map `h (1, ·)`, and
   fixed on `Q × X`, together with stationary existence for already-`𝒥`-holomorphic maps and
   monotonicity in `ε` and `Q`.
-/

@[expose] public section

namespace OkaTheory

open AlmostComplexGeometry FiberwiseHolomorphic ProperFiber Filter Function Metric Set Topology
open scoped ContDiff Manifold

section ConvexApproxAndOkaManifolds

/-- Restriction of `g : (Fin m → ℂ) → Y` to `K : Set (Fin m → ℂ)` as an element of `C(K, Y)`. -/
def restrictContinuousMap {m : ℕ} {Y : Type*} [TopologicalSpace Y] {K : Set (Fin m → ℂ)}
    (g : (Fin m → ℂ) → Y) (hg : ContinuousOn g K) : C(K, Y) :=
  ⟨fun z : K ↦ g z.1, hg.comp_continuous continuous_subtype_val fun z ↦ z.2⟩

@[simp]
theorem restrictContinuousMap_apply {m : ℕ} {Y : Type*} [TopologicalSpace Y] {K : Set (Fin m → ℂ)}
    (g : (Fin m → ℂ) → Y) (hg : ContinuousOn g K) (z : K) :
    restrictContinuousMap g hg z = g z.1 :=
  rfl

/-- **Convex Approximation Property (CAP)** for a complex charted space `Y` with model with corners
`I_Y : ModelWithCorners ℂ E H`: for every `m : ℕ`, every compact convex subset `K ⊆ Fin m → ℂ`,
every open neighborhood `U ⊇ K`, every holomorphic map `f : U → Y`, and every compact-open
neighborhood `W` of `f|_K` in `C(K, Y)`, there exists an entire holomorphic map `F : (Fin m → ℂ) →
Y` with `F|_K ∈ W`. -/
def HasConvexApproxProperty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] (I_Y : ModelWithCorners ℂ E H) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace H Y] : Prop :=
  ∀ (m : ℕ) (K U : Set (Fin m → ℂ)),
    IsCompact K → Convex ℝ K → IsOpen U → ∀ hKU : K ⊆ U,
    ∀ (f : (Fin m → ℂ) → Y) (hf : MDifferentiableOn 𝓘(ℂ, Fin m → ℂ) I_Y f U),
    ∀ W ∈ 𝓝 (restrictContinuousMap f (hf.continuousOn.mono hKU)),
    ∃ (F : (Fin m → ℂ) → Y) (hF : MDifferentiable 𝓘(ℂ, Fin m → ℂ) I_Y F),
      restrictContinuousMap F hF.continuous.continuousOn ∈ W

/-- Definitional unfolding of `HasConvexApproxProperty`. -/
theorem hasConvexApproxProperty_def {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] (I_Y : ModelWithCorners ℂ E H) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace H Y] :
    HasConvexApproxProperty I_Y Y ↔
      ∀ (m : ℕ) (K U : Set (Fin m → ℂ)),
        IsCompact K → Convex ℝ K → IsOpen U → ∀ hKU : K ⊆ U,
        ∀ (f : (Fin m → ℂ) → Y) (hf : MDifferentiableOn 𝓘(ℂ, Fin m → ℂ) I_Y f U),
        ∀ W ∈ 𝓝 (restrictContinuousMap f (hf.continuousOn.mono hKU)),
        ∃ (F : (Fin m → ℂ) → Y) (hF : MDifferentiable 𝓘(ℂ, Fin m → ℂ) I_Y F),
          restrictContinuousMap F hF.continuous.continuousOn ∈ W :=
  Iff.rfl

/-- A complex manifold `Y` with model `I_Y : ModelWithCorners ℂ E H` is an *Oka manifold* if `Y` is
Hausdorff, second countable, smooth (`IsManifold I_Y ∞ Y`), and satisfies the Convex Approximation
Property (`HasConvexApproxProperty I_Y Y`). For boundaryless complex manifolds modelled on `E`,
take `I_Y := 𝓘(ℂ, E)`. -/
structure IsOkaManifold {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    (I_Y : ModelWithCorners ℂ E H) (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] : Prop where
  /-- Hausdorff topology on `Y`. -/
  t2 : T2Space Y
  /-- Second-countable topology on `Y`. -/
  secondCountable : SecondCountableTopology Y
  /-- Smooth complex manifold structure on `Y`. -/
  isManifold : IsManifold I_Y ∞ Y
  /-- Convex Approximation Property (CAP). -/
  convexApprox : HasConvexApproxProperty I_Y Y

/-- Unfolding characterization of `IsOkaManifold`. -/
theorem isOkaManifold_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] (I_Y : ModelWithCorners ℂ E H) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace H Y] :
    IsOkaManifold I_Y Y ↔
      T2Space Y ∧ SecondCountableTopology Y ∧ IsManifold I_Y ∞ Y ∧
        HasConvexApproxProperty I_Y Y :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Metric uniform approximation from CAP**: when `Y`'s topology is induced by a
`PseudoMetricSpace` structure, `HasConvexApproxProperty I_Y Y` yields an entire map `F` satisfying
`dist (F z) (f z) < ε` for all `z ∈ K` and any `ε > 0`. -/
theorem HasConvexApproxProperty.exists_entire_dist_lt {E H Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] {I_Y : ModelWithCorners ℂ E H}
    [PseudoMetricSpace Y] [ChartedSpace H Y]
    (hcap : HasConvexApproxProperty I_Y Y) {m : ℕ} {K U : Set (Fin m → ℂ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : (Fin m → ℂ) → Y} (hf : MDifferentiableOn 𝓘(ℂ, Fin m → ℂ) I_Y f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : (Fin m → ℂ) → Y, MDifferentiable 𝓘(ℂ, Fin m → ℂ) I_Y F ∧
      ∀ z ∈ K, dist (F z) (f z) < ε := by
  let f₀ : C(K, Y) := restrictContinuousMap f (hf.continuousOn.mono hKU)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hW_nhds : {g : C(K, Y) | ∀ z : K, dist (g z) (f₀ z) < ε} ∈ 𝓝 f₀ := by
    have hloc : ∀ z : K, ∃ C : Set K, z ∈ interior C ∧ IsCompact C ∧
        MapsTo f₀ C (Metric.ball (f₀ z) (ε / 3)) := by
      intro z
      have hopen : IsOpen (f₀ ⁻¹' Metric.ball (f₀ z) (ε / 3)) :=
        Metric.isOpen_ball.preimage f₀.continuous
      have hz : z ∈ f₀ ⁻¹' Metric.ball (f₀ z) (ε / 3) :=
        Metric.mem_ball_self (by positivity)
      rcases local_compact_nhds (hopen.mem_nhds hz) with ⟨C, hC_nhds, hC_sub, hC_comp⟩
      exact ⟨C, mem_interior_iff_mem_nhds.mpr hC_nhds, hC_comp,
        mapsTo_iff_subset_preimage.mpr hC_sub⟩
    choose C hzC hC_comp hC_maps using hloc
    rcases isCompact_univ.elim_nhds_subcover (fun z ↦ interior (C z))
        (fun z _ ↦ isOpen_interior.mem_nhds (hzC z)) with ⟨s, _, hcov⟩
    have hev : ∀ z ∈ s, ∀ᶠ g : C(K, Y) in 𝓝 f₀, MapsTo g (C z) (Metric.ball (f₀ z) (ε / 3)) :=
      fun z _ ↦ ContinuousMap.eventually_mapsTo (hC_comp z) Metric.isOpen_ball (hC_maps z)
    filter_upwards [(Filter.eventually_all_finset s).mpr hev] with g hg w
    rcases mem_iUnion₂.mp (hcov (mem_univ w)) with ⟨z, hzs, hw_int⟩
    have hwC : w ∈ C z := interior_subset hw_int
    have hgw : dist (g w) (f₀ z) < ε / 3 := hg z hzs hwC
    have hfw : dist (f₀ w) (f₀ z) < ε / 3 := hC_maps z hwC
    calc
      dist (g w) (f₀ w) ≤ dist (g w) (f₀ z) + dist (f₀ z) (f₀ w) := dist_triangle _ _ _
      _ = dist (g w) (f₀ z) + dist (f₀ w) (f₀ z) := by rw [dist_comm (f₀ z) (f₀ w)]
      _ < ε / 3 + ε / 3 := add_lt_add hgw hfw
      _ < ε := by linarith
  rcases hcap m K U hK hconv hU hKU f hf _ hW_nhds with ⟨F, hF, hFW⟩
  exact ⟨F, hF, fun z hz ↦ hFW ⟨z, hz⟩⟩

/-- **Holomorphic retract closure of CAP**: if `r : Y → Z` and `s : Z → Y` are holomorphic with
`r ∘ s = id`, and `Y` satisfies `HasConvexApproxProperty I_Y Y`, then `Z` satisfies
`HasConvexApproxProperty I_Z Z`. -/
theorem HasConvexApproxProperty.of_holomorphic_retract {E H Y E' H' Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] {I_Y : ModelWithCorners ℂ E H}
    [TopologicalSpace Y] [ChartedSpace H Y]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
    {I_Z : ModelWithCorners ℂ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
    (hY : HasConvexApproxProperty I_Y Y) {r : Y → Z} {s : Z → Y}
    (hr : MDifferentiable I_Y I_Z r) (hs : MDifferentiable I_Z I_Y s)
    (hrs : ∀ z : Z, r (s z) = z) :
    HasConvexApproxProperty I_Z Z := by
  intro m K U hK hconv hU hKU f hf W hW
  let rCM : C(Y, Z) := ⟨r, hr.continuous⟩
  have hsf : MDifferentiableOn 𝓘(ℂ, Fin m → ℂ) I_Y (s ∘ f) U :=
    hs.comp_mdifferentiableOn hf
  have hpost : Continuous (ContinuousMap.comp rCM : C(K, Y) → C(K, Z)) :=
    ContinuousMap.continuous_postcomp rCM
  have heq : rCM.comp (restrictContinuousMap (s ∘ f) (hsf.continuousOn.mono hKU)) =
      restrictContinuousMap f (hf.continuousOn.mono hKU) := by
    ext z
    exact hrs (f z.1)
  have hpre : (ContinuousMap.comp rCM) ⁻¹' W ∈
      𝓝 (restrictContinuousMap (s ∘ f) (hsf.continuousOn.mono hKU)) :=
    hpost.continuousAt.preimage_mem_nhds (by rwa [heq])
  rcases hY m K U hK hconv hU hKU (s ∘ f) hsf _ hpre with ⟨F, hF, hFW⟩
  exact ⟨r ∘ F, hr.comp hF, hFW⟩

/-- **Holomorphic retract closure of Oka manifolds**. -/
theorem IsOkaManifold.of_holomorphic_retract {E H Y E' H' Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H] {I_Y : ModelWithCorners ℂ E H}
    [TopologicalSpace Y] [ChartedSpace H Y]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
    {I_Z : ModelWithCorners ℂ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
    [T2Space Z] [SecondCountableTopology Z] [IsManifold I_Z ∞ Z]
    (hY : IsOkaManifold I_Y Y) {r : Y → Z} {s : Z → Y}
    (hr : MDifferentiable I_Y I_Z r) (hs : MDifferentiable I_Z I_Y s)
    (hrs : ∀ z : Z, r (s z) = z) :
    IsOkaManifold I_Z Z :=
  ⟨inferInstance, inferInstance, inferInstance, hY.convexApprox.of_holomorphic_retract hr hs hrs⟩

/-- **Product closure of CAP**: if `Y₁` and `Y₂` satisfy CAP, then `Y₁ × Y₂` satisfies CAP. -/
theorem HasConvexApproxProperty.prod {E₁ H₁ Y₁ E₂ H₂ Y₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℂ E₁ H₁} [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℂ E₂ H₂} [TopologicalSpace Y₂] [ChartedSpace H₂ Y₂]
    (h₁ : HasConvexApproxProperty I₁ Y₁) (h₂ : HasConvexApproxProperty I₂ Y₂) :
    HasConvexApproxProperty (I₁.prod I₂) (Y₁ × Y₂) := by
  intro m K U hK hconv hU hKU f hf W hW
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f₁ : (Fin m → ℂ) → Y₁ := Prod.fst ∘ f
  let f₂ : (Fin m → ℂ) → Y₂ := Prod.snd ∘ f
  have hf₁ : MDifferentiableOn 𝓘(ℂ, Fin m → ℂ) I₁ f₁ U :=
    mdifferentiable_fst.comp_mdifferentiableOn hf
  have hf₂ : MDifferentiableOn 𝓘(ℂ, Fin m → ℂ) I₂ f₂ U :=
    mdifferentiable_snd.comp_mdifferentiableOn hf
  let c₁ : C(K, Y₁) := restrictContinuousMap f₁ (hf₁.continuousOn.mono hKU)
  let c₂ : C(K, Y₂) := restrictContinuousMap f₂ (hf₂.continuousOn.mono hKU)
  let pairCM : C(K, Y₁) × C(K, Y₂) → C(K, Y₁ × Y₂) := fun p ↦ p.1.prodMk p.2
  have hpair_cont : Continuous pairCM := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_fst.snd.eval continuous_snd)
  have hpair_eq : pairCM (c₁, c₂) = restrictContinuousMap f (hf.continuousOn.mono hKU) := by
    ext z <;> rfl
  have hpre : pairCM ⁻¹' W ∈ 𝓝 (c₁, c₂) :=
    hpair_cont.continuousAt.preimage_mem_nhds (by rwa [hpair_eq])
  rw [nhds_prod_eq] at hpre
  rcases Filter.mem_prod_iff.mp hpre with ⟨W₁, hW₁, W₂, hW₂, hsub⟩
  rcases h₁ m K U hK hconv hU hKU f₁ hf₁ W₁ hW₁ with ⟨F₁, hF₁, hF₁W⟩
  rcases h₂ m K U hK hconv hU hKU f₂ hf₂ W₂ hW₂ with ⟨F₂, hF₂, hF₂W⟩
  have hmem : pairCM (restrictContinuousMap F₁ hF₁.continuous.continuousOn,
      restrictContinuousMap F₂ hF₂.continuous.continuousOn) ∈ W := hsub ⟨hF₁W, hF₂W⟩
  exact ⟨fun z ↦ (F₁ z, F₂ z), hF₁.prodMk hF₂, hmem⟩

/-- **Product closure of Oka manifolds**. -/
theorem IsOkaManifold.prod {E₁ H₁ Y₁ E₂ H₂ Y₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℂ E₁ H₁} [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℂ E₂ H₂} [TopologicalSpace Y₂] [ChartedSpace H₂ Y₂]
    (h₁ : IsOkaManifold I₁ Y₁) (h₂ : IsOkaManifold I₂ Y₂) :
    IsOkaManifold (I₁.prod I₂) (Y₁ × Y₂) := by
  have _ : T2Space Y₁ := h₁.t2
  have _ : T2Space Y₂ := h₂.t2
  have _ : SecondCountableTopology Y₁ := h₁.secondCountable
  have _ : SecondCountableTopology Y₂ := h₂.secondCountable
  have _ : IsManifold I₁ ∞ Y₁ := h₁.isManifold
  have _ : IsManifold I₂ ∞ Y₂ := h₂.isManifold
  exact ⟨inferInstance, inferInstance, inferInstance, h₁.convexApprox.prod h₂.convexApprox⟩

/-- Zero-dimensional complex space `Fin 0 → ℂ` is an Oka manifold. -/
theorem isOkaManifold_fin_zero : IsOkaManifold 𝓘(ℂ, Fin 0 → ℂ) (Fin 0 → ℂ) where
  t2 := inferInstance
  secondCountable := inferInstance
  isManifold := inferInstance
  convexApprox _ K _ _ _ _ hKU f hf W hW := by
    refine ⟨fun _ ↦ 0, mdifferentiable_const, ?_⟩
    have heq : restrictContinuousMap (fun _ : Fin _ → ℂ ↦ (0 : Fin 0 → ℂ))
        continuous_const.continuousOn = restrictContinuousMap f (hf.continuousOn.mono hKU) := by
      ext z i
      exact Fin.elim0 i
    rw [heq]
    exact mem_of_mem_nhds hW

end ConvexApproxAndOkaManifolds

section ParametricOkaHomotopy

variable {T E H X E' H' Y : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [PseudoMetricSpace Y] [ChartedSpace H' Y]

/-- **Parametric Oka homotopy with fine approximation and parameter-subspace interpolation**: given
a family `J : T → AlmostComplexField I X`, target structure `J_Y : AlmostComplexField I' Y`, subsets
`K U ⊆ T × X`, parameter subset `Q ⊆ T`, initial map `f : T × X → Y`, and error tolerance `ε : T →
ℝ`, `HasParametricOkaHomotopy J J_Y K U Q f ε` asserts the existence of an open neighborhood `U' ⊆
U` of `K` and a continuous homotopy `h : unitInterval × (T × X) → Y` such that:
- `(i)` `h (0, p) = f p` for all `p ∈ T × X`;
- `(ii)` `p ↦ h (s, p)` is `𝒥`-holomorphic on `U'` for every `s ∈ unitInterval`;
- `(iii)` `p ↦ h (s, p)` approximates `f` within `ε t` on `fiberSlice K t` for every `t ∈ T` and
  `s ∈ unitInterval`;
- `(iv)` `p ↦ h (1, p)` is globally `𝒥`-holomorphic on `T × X`;
- `(v)` `h (s, (t, x)) = f (t, x)` for all `s ∈ unitInterval`, `t ∈ Q`, and `x ∈ X`. -/
def HasParametricOkaHomotopy (J : T → AlmostComplexField I X) (J_Y : AlmostComplexField I' Y)
    (K U : Set (T × X)) (Q : Set T) (f : T × X → Y) (ε : T → ℝ) : Prop :=
  ∃ (U' : Set (T × X)) (h : unitInterval × (T × X) → Y),
    IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧ Continuous h ∧
    (∀ p : T × X, h (0, p) = f p) ∧
    (∀ s : unitInterval, IsFamilyJHolomorphicOn J J_Y (fun p ↦ h (s, p)) U') ∧
    (∀ s : unitInterval, ApproximatesOnFibers K f (fun p ↦ h (s, p)) ε) ∧
    IsFamilyJHolomorphic J J_Y (fun p ↦ h (1, p)) ∧
    (∀ (s : unitInterval), ∀ t ∈ Q, ∀ x : X, h (s, (t, x)) = f (t, x))

/-- Definitional unfolding of `HasParametricOkaHomotopy`. -/
theorem hasParametricOkaHomotopy_def (J : T → AlmostComplexField I X)
    (J_Y : AlmostComplexField I' Y) (K U : Set (T × X)) (Q : Set T) (f : T × X → Y) (ε : T → ℝ) :
    HasParametricOkaHomotopy J J_Y K U Q f ε ↔
      ∃ (U' : Set (T × X)) (h : unitInterval × (T × X) → Y),
        IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧ Continuous h ∧
        (∀ p : T × X, h (0, p) = f p) ∧
        (∀ s : unitInterval, IsFamilyJHolomorphicOn J J_Y (fun p ↦ h (s, p)) U') ∧
        (∀ s : unitInterval, ApproximatesOnFibers K f (fun p ↦ h (s, p)) ε) ∧
        IsFamilyJHolomorphic J J_Y (fun p ↦ h (1, p)) ∧
        (∀ (s : unitInterval), ∀ t ∈ Q, ∀ x : X, h (s, (t, x)) = f (t, x)) :=
  Iff.rfl

/-- Any globally `𝒥`-holomorphic map `f : T × X → Y` tautologically satisfies
`HasParametricOkaHomotopy` via the stationary homotopy `h (s, p) = f p`. -/
theorem hasParametricOkaHomotopy_of_isFamilyJHolomorphic {J : T → AlmostComplexField I X}
    {J_Y : AlmostComplexField I' Y} {K U : Set (T × X)} (hU : IsOpen U) (hKU : K ⊆ U) (Q : Set T)
    {f : T × X → Y} (hf : IsFamilyJHolomorphic J J_Y f) {ε : T → ℝ} (hε : ∀ t, 0 < ε t) :
    HasParametricOkaHomotopy J J_Y K U Q f ε := by
  have hf_univ : IsFamilyJHolomorphicOn J J_Y f Set.univ :=
    (isFamilyJHolomorphic_iff_on_univ J J_Y f).mp hf
  refine ⟨U, fun q ↦ f q.2, hU, hKU, Subset.rfl, hf.1.comp continuous_snd,
    fun _ ↦ rfl,
    fun _ ↦ hf_univ.mono_open (subset_univ U) hU isOpen_univ,
    fun _ ↦ ApproximatesOnFibers.refl_of_pos K f hε,
    hf, fun _ _ _ _ ↦ rfl⟩

/-- Monotonicity of `HasParametricOkaHomotopy` when shrinking the interpolation locus `Q` and
enlarging the tolerance `ε`. -/
theorem HasParametricOkaHomotopy.mono {J : T → AlmostComplexField I X}
    {J_Y : AlmostComplexField I' Y} {K U : Set (T × X)} {Q₁ Q₂ : Set T} (hQ : Q₁ ⊆ Q₂)
    {f : T × X → Y} {ε₁ ε₂ : T → ℝ} (hε : ∀ t, ε₁ t ≤ ε₂ t)
    (h : HasParametricOkaHomotopy J J_Y K U Q₂ f ε₁) :
    HasParametricOkaHomotopy J J_Y K U Q₁ f ε₂ := by
  rcases h with ⟨U', H, hU', hKU', hU'U, hH_cont, h0, hhol_U', happrox, h1, hfix⟩
  exact ⟨U', H, hU', hKU', hU'U, hH_cont, h0, hhol_U',
    fun s ↦ (happrox s).mono_eps hε, h1, fun s t ht x ↦ hfix s t (hQ ht) x⟩

end ParametricOkaHomotopy

end OkaTheory
