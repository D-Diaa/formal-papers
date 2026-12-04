module

public import PaperLib.Geometry.Riemannian.IsometricEmbeddingWitnesses
public import PaperLib.Meta.Megatheorem
import PaperLib.Geometry.Riemannian.HilbertNonImmersion
import PaperLib.Geometry.Riemannian.NashKuiperProof
import PaperLib.Geometry.Riemannian.NashSmoothProof

/-!
# Nash, Nash–Kuiper, and Hilbert Isometric Embedding Theorems

Canonical missing-pillar megatheorems for isometric embeddings of Riemannian manifolds into
Euclidean space, together with their proved corollaries and (under standard Lean axioms) base-case
and sharpness
witnesses.

## Main declarations
- `TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash`: Nash's smooth (`C^∞`) isometric
  embedding theorem into `ℝ^(nashEmbeddingDim (dim M))`, with corollaries for arbitrary ambient
  dimension `N ≥ nashEmbeddingDim (dim M)`, `C^r` (`r ≤ ∞`) regularity, isometric immersions,
  and closed embeddings of compact manifolds.
- `TauCeti.exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding`: the
  Nash–Kuiper `C¹` isometric embedding theorem in codimension `N ≥ dim M + 1`, with corollaries
  for arbitrarily small ambient balls, the flat `2`-torus in `ℝ³`, and round `n`-spheres in
  `ℝ^(n + 1)`.
- `TauCeti.UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_three`: Hilbert's
  non-immersion theorem for the complete hyperbolic plane `ℍ²` in `ℝ³`, with corollaries for
  higher regularity (`2 ≤ r`), embeddings, and isometric models.
- Base-case and sharpness (under standard Lean axioms) theorems (zero megatheorem axioms):
  `TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash_sphere`,
  `TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash_flatTorusTwo`,
  `TauCeti.not_exists_isEmbedding_euclideanSpace_of_discreteTopology_uncountable`, and
  `TauCeti.not_exists_isEmbedding_discrete_real_euclideanSpace`.
-/

public section

open Bundle Manifold Metric Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold TauCeti Topology
noncomputable section

namespace TauCeti

private lemma isIsometricEmbedding_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [K.Boundaryless]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    [RiemannianBundle (fun z : P ↦ TangentSpace K z)]
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold K r P]
    {f : M → N} {g : N → P}
    (hg : IsIsometricEmbedding J K r g) (hf : IsIsometricEmbedding I J r f) (hr : 1 ≤ r) :
    IsIsometricEmbedding I K r (g ∘ f) :=
  isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨hg.isIsometricImmersion.comp hf.isIsometricImmersion hr,
      hg.isEmbedding.comp hf.isEmbedding⟩

/-! ### 1. Nash's Smooth Isometric Embedding Theorem -/

/-- **Nash's Smooth Isometric Embedding Theorem** (Nash 1956, *Ann. of Math.* 63(1), 20–63;
Günther 1989, *Math. Nachr.* 144, 165–187): every second-countable Hausdorff boundaryless smooth
Riemannian manifold `(M, g)` of dimension `n = Module.finrank ℝ E` admits a `C^∞` isometric
embedding into `ℝ^(nashEmbeddingDim n)`. -/
theorem exists_isIsometricEmbedding_euclideanSpace_nash
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
      IsIsometricEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f :=
  exists_isIsometricEmbedding_euclideanSpace_nash_proof

section NashSmoothCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every second-countable Hausdorff boundaryless smooth Riemannian manifold admits a `C^∞`
isometric embedding into some finite-dimensional Euclidean space `ℝ^N`. -/
theorem exists_isIsometricEmbedding_euclideanSpace :
    ∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N)),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f :=
  ⟨nashEmbeddingDim (Module.finrank ℝ E),
    exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)⟩

/-- Every second-countable Hausdorff boundaryless smooth Riemannian manifold admits a `C^∞`
isometric embedding into `ℝ^N` for every `N ≥ nashEmbeddingDim (dim M)`. -/
theorem exists_isIsometricEmbedding_euclideanSpace_of_le
    {N : ℕ} (hN : nashEmbeddingDim (Module.finrank ℝ E) ≤ N) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f := by
  obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)
  exact ⟨euclideanSpaceIncl (nashEmbeddingDim (Module.finrank ℝ E)) N ∘ f,
    isIsometricEmbedding_comp (isIsometricEmbedding_euclideanSpaceIncl hN) hf (by simp)⟩

/-- Every second-countable Hausdorff boundaryless smooth Riemannian manifold admits a `C^r`
isometric embedding into `ℝ^N` for every `N ≥ nashEmbeddingDim (dim M)` and `r ≤ ∞`. -/
theorem exists_isIsometricEmbedding_euclideanSpace_of_le_top
    {N : ℕ} (hN : nashEmbeddingDim (Module.finrank ℝ E) ≤ N) {r : ℕ∞ω} (hr : r ≤ ∞) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f := by
  obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_euclideanSpace_of_le (I := I) (M := M) hN
  exact ⟨f, hf.of_le hr⟩

/-- Every second-countable Hausdorff boundaryless smooth Riemannian manifold admits a `C^∞`
isometric immersion into `ℝ^(nashEmbeddingDim (dim M))`. -/
theorem exists_isIsometricImmersion_euclideanSpace_nash :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
      IsIsometricImmersion I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f := by
  obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)
  exact ⟨f, hf.isIsometricImmersion⟩

/-- Every compact second-countable Hausdorff boundaryless smooth Riemannian manifold admits a
closed `C^∞` isometric embedding into `ℝ^(nashEmbeddingDim (dim M))`. -/
theorem exists_isClosedEmbedding_isIsometricEmbedding_euclideanSpace_nash [CompactSpace M] :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E))),
      IsIsometricEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim (Module.finrank ℝ E)))) ∞ f ∧
      IsClosedEmbedding f := by
  obtain ⟨f, hf⟩ := exists_isIsometricEmbedding_euclideanSpace_nash (I := I) (M := M)
  exact ⟨f, hf, hf.isClosedEmbedding⟩

end NashSmoothCorollaries

/-! ### 2. Nash–Kuiper `C¹` Isometric Embedding Theorem -/

/-- **Nash–Kuiper `C¹` Isometric Embedding Theorem** (Nash 1954, *Ann. of Math.* 60(3),
383–396; Kuiper 1955, *Indag. Math.* 17, 545–556, 683–689): on a compact Hausdorff
boundaryless smooth manifold `M` with a continuous Riemannian metric, any strictly short `C¹`
embedding `f₀ : M ↪ ℝ^N` in codimension `N ≥ dim M + 1` can be `C⁰`-approximated arbitrarily
closely by a `C¹` isometric embedding `f : M ↪ ℝ^N`. -/
theorem exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (hN : Module.finrank ℝ E + 1 ≤ N)
    {f₀ : M → EuclideanSpace ℝ (Fin N)}
    (hf₀ : IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, dist (f x) (f₀ x) < ε :=
  NashKuiper.nashKuiper_c1_isometricEmbedding hN hf₀ hε

/-- On a compact Hausdorff boundaryless smooth manifold with a continuous Riemannian metric, any
`C¹` smooth embedding into `ℝ^N` (`N ≥ dim M + 1`) yields a `C¹` isometric embedding into the
open ball of any positive radius `R` around the origin. -/
theorem exists_isIsometricEmbedding_one_euclideanSpace_ball_of_isSmoothEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (hN : Module.finrank ℝ E + 1 ≤ N)
    {e : M → EuclideanSpace ℝ (Fin N)}
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e)
    {R : ℝ} (hR : 0 < R) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, ‖f x‖ < R := by
  obtain ⟨c, _, hshort, hbound⟩ :=
    exists_pos_isStrictlyShortEmbedding_smul_of_compactSpace (I := I) le_rfl he (half_pos hR)
  obtain ⟨f, hf, hdist⟩ :=
    exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding
      hN hshort (half_pos hR)
  refine ⟨f, hf, fun x ↦ ?_⟩
  calc ‖f x‖ = dist (f x) 0 := (dist_zero_right _).symm
    _ ≤ dist (f x) (c • e x) + dist (c • e x) 0 := dist_triangle _ _ _
    _ = dist (f x) (c • e x) + ‖c • e x‖ := by rw [dist_zero_right]
    _ < R / 2 + R / 2 := add_lt_add (hdist x) (hbound x)
    _ = R := add_halves R

section FlatTorusNashKuiper

attribute [local instance] roundMetricCircle circleChartedSpaceAux
  instIsContMDiffRiemannianBundleCircleIso

/-- Local continuity of the round Riemannian bundle on `Circle` for Nash–Kuiper torus proofs. -/
private local instance instIsContinuousRiemannianBundleCircleNash :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 1) (n := ∞)

/-- The flat `2`-torus `S¹ × S¹` with its product round metric admits a `C¹` isometric embedding
into `ℝ³` (in sharp contrast to the `C³` non-immersion obstruction). -/
theorem exists_isIsometricEmbedding_one_flatTorusTwo_euclideanSpace_three :
    ∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
      IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) 1 f := by
  have hN :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) + 1 ≤ 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  obtain ⟨f, hf, -⟩ :=
    exists_isIsometricEmbedding_one_euclideanSpace_of_isStrictlyShortEmbedding hN
      (isStrictlyShortEmbedding_flatTorusTwoShortEmbedding.of_le (by simp)) zero_lt_one
  exact ⟨f, hf⟩

/-- For every radius `R > 0`, the flat `2`-torus `S¹ × S¹` admits a `C¹` isometric embedding
into the open ball of radius `R` in `ℝ³`. -/
theorem exists_isIsometricEmbedding_one_flatTorusTwo_euclideanSpace_three_ball
    {R : ℝ} (hR : 0 < R) :
    ∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
      IsIsometricEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) 1 f ∧ ∀ p, ‖f p‖ < R := by
  have hN :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) + 1 ≤ 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  exact exists_isIsometricEmbedding_one_euclideanSpace_ball_of_isSmoothEmbedding hN
    (isStrictlyShortEmbedding_flatTorusTwoShortEmbedding.of_le (by simp)).isSmoothEmbedding hR

end FlatTorusNashKuiper

/-- For every `n : ℕ` and every radius `R > 0`, the round unit `n`-sphere admits a `C¹` isometric
embedding into the open ball of radius `R` in `ℝ^(n + 1)` (in sharp contrast to the `C³` lower
bound `max ‖f x‖ ≥ 1` for `n ≥ 2`). -/
theorem exists_isIsometricEmbedding_one_sphere_euclideanSpace_ball
    (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)),
      IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) 1 f ∧ ∀ x, ‖f x‖ < R := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 ≤ n + 1 := by
    rw [finrank_euclideanSpace_fin]
  exact exists_isIsometricEmbedding_one_euclideanSpace_ball_of_isSmoothEmbedding hN
    ((isIsometricEmbedding_coe_sphere_euclideanSpace n).of_le (by simp)).isSmoothEmbedding hR

/-! ### 3. Hilbert's Non-Immersion Theorem for the Hyperbolic Plane -/

namespace UpperHalfSpace

/-- **Hilbert's Non-Immersion Theorem** (Hilbert 1901, *Trans. Amer. Math. Soc.* 2(1), 87–99;
Holmgren 1902, *C. R. Acad. Sci. Paris* 134, 740–743): the complete hyperbolic plane `ℍ²`
admits no `C²` isometric immersion into `ℝ³`. -/
theorem not_exists_isIsometricImmersion_two_euclideanSpace_three :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f :=
  hilbert_not_exists_isIsometricImmersion_two_euclideanSpace_three

/-- For every regularity class `r ≥ 2`, the complete hyperbolic plane `ℍ²` admits no `C^r`
isometric immersion into `ℝ³`. -/
theorem not_exists_isIsometricImmersion_euclideanSpace_three_of_two_le
    {r : ℕ∞ω} (hr : 2 ≤ r) :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r f := by
  rintro ⟨f, hf⟩
  exact not_exists_isIsometricImmersion_two_euclideanSpace_three ⟨f, hf.of_le hr⟩

/-- The complete hyperbolic plane `ℍ²` admits no `C²` isometric embedding into `ℝ³`. -/
theorem not_exists_isIsometricEmbedding_two_euclideanSpace_three :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricEmbedding 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f := by
  rintro ⟨f, hf⟩
  exact not_exists_isIsometricImmersion_two_euclideanSpace_three ⟨f, hf.isIsometricImmersion⟩

/-- The complete hyperbolic plane `ℍ²` admits no `C^∞` isometric embedding into `ℝ³`. -/
theorem not_exists_isIsometricEmbedding_top_euclideanSpace_three :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricEmbedding 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f := by
  rintro ⟨f, hf⟩
  exact not_exists_isIsometricEmbedding_two_euclideanSpace_three ⟨f, hf.of_le (by simp)⟩

end UpperHalfSpace

/-- Any boundaryless smooth Riemannian manifold isometric to the complete hyperbolic plane `ℍ²`
admits no `C²` isometric immersion into `ℝ³`. -/
theorem not_exists_isIsometricImmersion_two_euclideanSpace_three_of_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (Φ : RiemannianIsometry 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) I
      (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) M) :
    ¬ ∃ f : M → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f := by
  rintro ⟨f, hf⟩
  have hΦ : IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) I 2 Φ :=
    (RiemannianIsometry.isIsometricEmbedding Φ).isIsometricImmersion.of_le (by simp)
  exact UpperHalfSpace.not_exists_isIsometricImmersion_two_euclideanSpace_three
    ⟨f ∘ Φ, hf.comp hΦ (by norm_num)⟩

/-! ### 4. Base-Case and Sharpness (under standard Lean axioms) Theorems -/

private lemma succ_le_nashEmbeddingDim (n : ℕ) : n + 1 ≤ nashEmbeddingDim n := by
  rw [nashEmbeddingDim_def]
  rcases n with _ | n
  · simp
  · refine le_trans ((Nat.le_div_iff_mul_le zero_lt_two).mpr ?_) (le_max_right _ _)
    calc
      (n + 1 + 1) * 2 = 1 * (n + 1 + 1) * 2 := by ring
      _ ≤ (n + 1) * (n + 1 + 1) * (3 * (n + 1) + 11) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le n))) (by omega)

/-- **Base case (under standard Lean axioms) for Nash's theorem (round `n`-sphere).** Every round
unit sphere `Sⁿ`
admits an explicit `C^∞` isometric embedding into `ℝ^(nashEmbeddingDim n)` without invoking
Nash's theorem. -/
theorem exists_isIsometricEmbedding_euclideanSpace_nash_sphere (n : ℕ) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (nashEmbeddingDim n)),
      IsIsometricEmbedding (𝓡 n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim n))) ∞ f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ⟨euclideanSpaceIncl (n + 1) (nashEmbeddingDim n) ∘ Subtype.val,
    isIsometricEmbedding_comp (isIsometricEmbedding_euclideanSpaceIncl (succ_le_nashEmbeddingDim n))
      ((isIsometricEmbedding_coe_sphere_euclideanSpace n).of_le le_top) (by simp)⟩

section FlatTorusStandardAxioms

attribute [local instance] roundMetricCircle circleChartedSpaceAux
  instIsContMDiffRiemannianBundleCircleIso

/-- **Base case (under standard Lean axioms) for Nash's theorem (flat `2`-torus).** The flat
`2`-torus `S¹ × S¹`
admits an explicit `C^∞` isometric embedding into `ℝ^(nashEmbeddingDim 2)` without invoking
Nash's theorem, by composing the Clifford torus embedding into `ℝ⁴` with the coordinate
inclusion `ℝ⁴ ↪ ℝ⁵¹`. -/
theorem exists_isIsometricEmbedding_euclideanSpace_nash_flatTorusTwo :
    ∃ f : Circle × Circle → EuclideanSpace ℝ (Fin (nashEmbeddingDim 2)),
      IsIsometricEmbedding ((𝓡 1).prod (𝓡 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim 2))) ∞ f := by
  have hle : 4 ≤ nashEmbeddingDim 2 := by
    rw [nashEmbeddingDim_def]; norm_num
  exact ⟨euclideanSpaceIncl 4 (nashEmbeddingDim 2) ∘ flatTorusTwoCliffordEmbedding,
    isIsometricEmbedding_comp (isIsometricEmbedding_euclideanSpaceIncl hle)
      isIsometricEmbedding_flatTorusTwoCliffordEmbedding (by simp)⟩

end FlatTorusStandardAxioms

/-- **Second-countability sharpness for Nash's theorem (general discrete space).** No uncountable
discrete topological space admits a topological embedding into `ℝ^N` for any `N : ℕ`. -/
theorem not_exists_isEmbedding_euclideanSpace_of_discreteTopology_uncountable
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Uncountable X] (N : ℕ) :
    ¬ ∃ f : X → EuclideanSpace ℝ (Fin N), IsEmbedding f := by
  rintro ⟨f, hf⟩
  have : SecondCountableTopology X := hf.secondCountableTopology
  exact Uncountable.not_countable
    (TopologicalSpace.separableSpace_iff_countable.mp
      (inferInstance : TopologicalSpace.SeparableSpace X))

/-- **Second-countability sharpness for Nash's theorem (`ℝ` with the discrete topology).**
Equipping `ℝ` with the discrete topology `⊥` yields a Hausdorff boundaryless `0`-manifold
admitting no topological embedding into `ℝ^N` (with its standard Euclidean topology) for any
`N : ℕ`. -/
theorem not_exists_isEmbedding_discrete_real_euclideanSpace (N : ℕ) :
    ¬ ∃ f : ℝ → EuclideanSpace ℝ (Fin N),
      @IsEmbedding ℝ (EuclideanSpace ℝ (Fin N)) ⊥ inferInstance f :=
  @not_exists_isEmbedding_euclideanSpace_of_discreteTopology_uncountable
    ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl) inferInstance N

end TauCeti

end
