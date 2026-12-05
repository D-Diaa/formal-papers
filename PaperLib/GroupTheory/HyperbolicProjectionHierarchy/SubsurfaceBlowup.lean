module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy.Defs

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.TwoLine

/-!
# Bestvina–Bromberg–Fujiwara Subsurface Blowups and Base-Case Witnesses

Building on `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy.Defs`
(re-exported here via `public import`), this module develops the Bestvina–Bromberg–Fujiwara
subsurface blowup predicates, invariance properties, base-case witnesses, and sharpness
counterexamples under standard Lean axioms:

1. **Bestvina–Bromberg–Fujiwara subsurface blowups and invariance**:
   `Group.IsBBFSubsurfaceBlowup`, `Group.AdmitsBBFSubsurfaceBlowup`, simultaneous multi-factor
   metric-tree-product embeddings, and generator-change and isomorphism invariance.
2. **Base-case witnesses and hypothesis-sharpness counterexamples**:
   unconditional BBF subsurface blowups for `(Multiplicative ℤ, {ofAdd 1})` and the annular
   Dehn-twist subgroup `TopologicalSpace.annulusTwistHom.range`, non-existence obstructions on
   `Multiplicative ℚ`, `{ofAdd 2}`, and empty factor type `PEmpty`, and the discrete-`ℕ`
   surface-type sharpness counterexample showing `Mod(ℕ, ∂ℕ) ≃* Equiv.Perm ℕ` is neither finitely
   generated nor admits a BBF subsurface blowup.

## Main declarations

- `Group.IsBBFSubsurfaceBlowup`, `Group.AdmitsBBFSubsurfaceBlowup`,
  `Group.exists_simultaneous_treeProduct_of_bbfSubsurfaceBlowup`,
  `Group.AdmitsBBFSubsurfaceBlowup.exists_simultaneous_treeProduct`,
  `Group.admitsBBFSubsurfaceBlowup_congr`,
  `MulEquiv.admitsBBFSubsurfaceBlowup_image_iff`
- `Group.admitsBBFSubsurfaceBlowup_multiplicative_int`,
  `TopologicalSpace.admitsBBFSubsurfaceBlowup_annulusTwistRange`,
  `Group.not_admitsBBFSubsurfaceBlowup_multiplicative_rat`,
  `Group.not_admitsBBFSubsurfaceBlowup_multiplicative_int_two`,
  `Group.not_isBBFSubsurfaceBlowup_pempty_multiplicative_int`,
  `TopologicalSpace.not_isOrientableSurfaceOfType_nat`,
  `TopologicalSpace.manifoldBoundary2_nat`,
  `TopologicalSpace.relMappingClassGroupNatMulEquiv`,
  `TopologicalSpace.not_fg_relMappingClassGroup_nat`,
  `TopologicalSpace.not_admitsBBFSubsurfaceBlowup_relMappingClassGroup_nat`
-/

@[expose] public section

/-! ### 1. Bestvina–Bromberg–Fujiwara Subsurface Blowups and Simultaneous Tree Products -/

namespace Group

section SubsurfaceBlowup
universe u
variable {G : Type u} [Group G] {M : Type u} {V : M → Type u} {A : Type u} [Fintype A]
  {I : A → Type u} {X : ∀ a, I a → Type u} [∀ a i, MetricSpace (X a i)]

/-- A *Bestvina–Bromberg–Fujiwara subsurface blowup* for `(G, S)` consists of finiteness and
generation `Subgroup.closure S = ⊤`, `(a)` a finite index type `M` of subsurface curve graphs
`(Γ m)_{m : M}`, `(b)` a finite factor type `A`, countable index sets `(I a)_{a : A}`, and BBF
projection systems `(π a, θ a)` with `K a > 0`, `L a > 0`, connected `projectionGraph`, and
geodesic `QuasiTreeOfSpaces`, `(c)` uniform `(L₀, C₀)`-quasi-isometric piece embeddings, and
`(d)` a quasi-isometric embedding `Φ` of `(G, d_S)` into the product of `QuasiTreeOfSpaces`. -/
def IsBBFSubsurfaceBlowup (S : Set G) (Γ : ∀ m : M, SimpleGraph (V m))
    (π : ∀ a (i : I a), I a → Set (X a i)) (θ K L : A → ℝ) (L₀ C₀ : ℝ)
    (μ : ∀ a, I a → M) (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) : Prop :=
  S.Finite ∧ Finite M ∧ (∀ a : A, Countable (I a)) ∧ ∃ hS : Subgroup.closure S = ⊤,
    ∃ hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph,
    ∃ hBBF : ∀ a : A, Metric.IsBBFProjection (θ a) (π a),
    (∀ a : A, 0 < K a) ∧ ∃ hL : ∀ a : A, 0 < L a,
    ∃ hconn : ∀ a : A, (Metric.projectionGraph (π a) (K a)).Connected,
    (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace) ∧
    1 ≤ L₀ ∧ 0 ≤ C₀ ∧
    (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
      (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb a i)) ∧
    ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
      (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (wordMetricSpace hS).toPseudoMetricSpace
      (@pseudoMetricSpacePi A (fun a ↦ Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) _
        fun a ↦ ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace)
      L_G C_G Φ

/-- Definitional unfolding of `Group.IsBBFSubsurfaceBlowup`. -/
theorem isBBFSubsurfaceBlowup_def (S : Set G) (Γ : ∀ m : M, SimpleGraph (V m))
    (π : ∀ a (i : I a), I a → Set (X a i)) (θ K L : A → ℝ) (L₀ C₀ : ℝ)
    (μ : ∀ a, I a → M) (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) :
    IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ =
      (S.Finite ∧ Finite M ∧ (∀ a : A, Countable (I a)) ∧ ∃ hS : Subgroup.closure S = ⊤,
        ∃ hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph,
        ∃ hBBF : ∀ a : A, Metric.IsBBFProjection (θ a) (π a),
        (∀ a : A, 0 < K a) ∧ ∃ hL : ∀ a : A, 0 < L a,
        ∃ hconn : ∀ a : A, (Metric.projectionGraph (π a) (K a)).Connected,
        (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
          ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace) ∧
        1 ≤ L₀ ∧ 0 ≤ C₀ ∧
        (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
          (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb a i)) ∧
        ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
          (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
          (wordMetricSpace hS).toPseudoMetricSpace
          (@pseudoMetricSpacePi A (fun a ↦ Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) _
            fun a ↦ ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace)
          L_G C_G Φ) := rfl

section Accessors
variable {S : Set G} {Γ : ∀ m : M, SimpleGraph (V m)} {π : ∀ a (i : I a), I a → Set (X a i)}
  {θ K L : A → ℝ} {L₀ C₀ : ℝ} {μ : ∀ a, I a → M}
  {pieceEmb : ∀ a (i : I a), X a i → V (μ a i)}
  {Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)}

/-- Equivalence characterization of `Group.IsBBFSubsurfaceBlowup`. -/
@[grind =]
theorem isBBFSubsurfaceBlowup_iff :
    IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ ↔
      S.Finite ∧ Finite M ∧ (∀ a : A, Countable (I a)) ∧ ∃ hS : Subgroup.closure S = ⊤,
        ∃ hCurve : ∀ m : M, (Γ m).IsSubsurfaceCurveGraph,
        ∃ hBBF : ∀ a : A, Metric.IsBBFProjection (θ a) (π a),
        (∀ a : A, 0 < K a) ∧ ∃ hL : ∀ a : A, 0 < L a,
        ∃ hconn : ∀ a : A, (Metric.projectionGraph (π a) (K a)).Connected,
        (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
          ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace) ∧
        1 ≤ L₀ ∧ 0 ≤ C₀ ∧
        (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
          (hCurve (μ a i)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb a i)) ∧
        ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
          (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
          (wordMetricSpace hS).toPseudoMetricSpace
          (@pseudoMetricSpacePi A (fun a ↦ Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) _
            fun a ↦ ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace)
          L_G C_G Φ := Iff.rfl

/-- Finiteness of `S` in a BBF subsurface blowup. -/
theorem IsBBFSubsurfaceBlowup.finite_gen
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : S.Finite := h.1

/-- Finiteness of `M` in a BBF subsurface blowup. -/
theorem IsBBFSubsurfaceBlowup.finite_model
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : Finite M := h.2.1

/-- Countability of `I a` in a BBF subsurface blowup. -/
theorem IsBBFSubsurfaceBlowup.countable_index
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    Countable (I a) := h.2.2.1 a

/-- Subgroup generation `Subgroup.closure S = ⊤` in a BBF subsurface blowup. -/
theorem IsBBFSubsurfaceBlowup.closure_eq_top
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    Subgroup.closure S = ⊤ := h.2.2.2.1

/-- Finite generation `Group.FG G` from a BBF subsurface blowup. -/
theorem IsBBFSubsurfaceBlowup.fg
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : Group.FG G :=
  fg_iff.mpr ⟨S, h.closure_eq_top, h.finite_gen⟩

/-- Every model graph `Γ m` in a BBF subsurface blowup is a subsurface curve graph. -/
theorem IsBBFSubsurfaceBlowup.isSubsurfaceCurveGraph
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (m : M) :
    (Γ m).IsSubsurfaceCurveGraph := h.2.2.2.2.1 m

/-- Each factor `a : A` carries `Metric.IsBBFProjection (θ a) (π a)`. -/
theorem IsBBFSubsurfaceBlowup.isBBFProjection
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    Metric.IsBBFProjection (θ a) (π a) := h.2.2.2.2.2.1 a

/-- Positivity `0 < K a` of the projection-graph threshold in each factor. -/
theorem IsBBFSubsurfaceBlowup.K_pos
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) : 0 < K a :=
  h.2.2.2.2.2.2.1 a

/-- Positivity `0 < L a` of the attached edge length in each factor. -/
theorem IsBBFSubsurfaceBlowup.L_pos
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) : 0 < L a :=
  h.2.2.2.2.2.2.2.1 a

/-- Connectivity of `Metric.projectionGraph (π a) (K a)` in each factor. -/
theorem IsBBFSubsurfaceBlowup.connected_projectionGraph
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    (Metric.projectionGraph (π a) (K a)).Connected := h.2.2.2.2.2.2.2.2.1 a

/-- Geodesicity of `Metric.QuasiTreeOfSpaces (π a) (K a) (L a)` in each factor. -/
theorem IsBBFSubsurfaceBlowup.isGeodesicSpace_quasiTree
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) :
    @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      ((h.isBBFProjection a).metricSpaceQuasiTreeOfSpaces
        (h.connected_projectionGraph a) (h.L_pos a)).toPseudoMetricSpace := h.2.2.2.2.2.2.2.2.2.1 a

/-- Uniform piece multiplicative constant lower bound `1 ≤ L₀`. -/
theorem IsBBFSubsurfaceBlowup.one_le_L₀
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : 1 ≤ L₀ :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Uniform piece additive constant nonnegativity `0 ≤ C₀`. -/
theorem IsBBFSubsurfaceBlowup.C₀_nonneg
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) : 0 ≤ C₀ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Uniform `(L₀, C₀)`-quasi-isometric embedding of each piece `X a i` into
`(V (μ a i), d_Γ)`. -/
theorem IsBBFSubsurfaceBlowup.isQuasiIsometricEmbedding_piece
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) (a : A) (i : I a) :
    @Metric.IsQuasiIsometricEmbedding (X a i) (V (μ a i)) inferInstance
      (h.isSubsurfaceCurveGraph (μ a i)).connected.metricSpace.toPseudoMetricSpace
      L₀ C₀ (pieceEmb a i) := h.2.2.2.2.2.2.2.2.2.2.2.2.1 a i

/-- Quasi-isometric embedding of `(G, d_S)` into the finite `ℓ^∞` product of quasi-trees. -/
theorem IsBBFSubsurfaceBlowup.exists_isQuasiIsometricEmbedding_group
    (h : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    ∃ L_G C_G : ℝ, @Metric.IsQuasiIsometricEmbedding G
      (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (wordMetricSpace h.closure_eq_top).toPseudoMetricSpace
      (@pseudoMetricSpacePi A (fun a ↦ Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) _
        fun a ↦ ((h.isBBFProjection a).metricSpaceQuasiTreeOfSpaces
          (h.connected_projectionGraph a) (h.L_pos a)).toPseudoMetricSpace)
      L_G C_G Φ := h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- For every Bestvina–Bromberg–Fujiwara subsurface blowup of `(G, S)`, there exist `ℓ ≥ 1`
and uniform `L' ≥ 1`, `C' ≥ 0` such that every model curve graph `(V m, d_{Γ m})` and every
piece space `X a i` simultaneously `(L', C')`-quasi-isometrically embeds into a rank-`ℓ`
product of metric trees. -/
theorem exists_simultaneous_treeProduct_of_bbfSubsurfaceBlowup
    (hBlowup : IsBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    ∃ (ℓ : ℕ) (L' C' : ℝ), 0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
      (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
        (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
      (∀ (a : A) (i : I a), Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (X a i)) :=
  have := hBlowup.finite_model
  SimpleGraph.exists_simultaneous_treeProduct_of_subsurfaceCurveGraph_family
    hBlowup.isSubsurfaceCurveGraph hBlowup.one_le_L₀ hBlowup.C₀_nonneg
    hBlowup.isQuasiIsometricEmbedding_piece

end Accessors
end SubsurfaceBlowup

/-- A group `G : Type u` with `S : Set G` *admits a Bestvina–Bromberg–Fujiwara subsurface
blowup* if there exist a finite curve-graph model family, geodesic BBF quasi-trees of spaces,
uniform piece embeddings, and a quasi-isometric embedding of `(G, d_S)` into their `ℓ^∞`
product. -/
def AdmitsBBFSubsurfaceBlowup.{u} {G : Type u} [Group G] (S : Set G) : Prop :=
  ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
    (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
    (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
    (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
    (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)),
    @IsBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ pieceEmb Φ

/-- Definitional unfolding of `Group.AdmitsBBFSubsurfaceBlowup`. -/
theorem admitsBBFSubsurfaceBlowup_def.{u} {G : Type u} [Group G] (S : Set G) :
    AdmitsBBFSubsurfaceBlowup.{u} S =
      ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
        (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
        (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
        (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
        (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
        (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)),
        @IsBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
          pieceEmb Φ :=
  rfl

/-- Equivalence characterization of `Group.AdmitsBBFSubsurfaceBlowup`. -/
@[grind =]
theorem admitsBBFSubsurfaceBlowup_iff.{u} {G : Type u} [Group G] {S : Set G} :
    AdmitsBBFSubsurfaceBlowup.{u} S ↔
      ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
        (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
        (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
        (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
        (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
        (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)),
        @IsBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
          pieceEmb Φ :=
  Iff.rfl

/-- `AdmitsBBFSubsurfaceBlowup S` entails finiteness of `S`. -/
theorem AdmitsBBFSubsurfaceBlowup.finite_gen.{u} {G : Type u} [Group G] {S : Set G}
    (h : AdmitsBBFSubsurfaceBlowup.{u} S) : S.Finite :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB⟩ := h; hB.finite_gen

/-- `AdmitsBBFSubsurfaceBlowup S` entails `Subgroup.closure S = ⊤`. -/
theorem AdmitsBBFSubsurfaceBlowup.closure_eq_top.{u} {G : Type u} [Group G] {S : Set G}
    (h : AdmitsBBFSubsurfaceBlowup.{u} S) : Subgroup.closure S = ⊤ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB⟩ := h; hB.closure_eq_top

/-- Every group admitting a BBF subsurface blowup is finitely generated (`Group.FG`). -/
theorem AdmitsBBFSubsurfaceBlowup.fg.{u} {G : Type u} [Group G] {S : Set G}
    (h : AdmitsBBFSubsurfaceBlowup.{u} S) : Group.FG G :=
  fg_iff.mpr ⟨S, h.closure_eq_top, h.finite_gen⟩

/-- Existential elimination of `Group.AdmitsBBFSubsurfaceBlowup`, unpacking uniform rank-`ℓ`
`(L', C')` metric-tree-product embeddings across all model curve graphs and piece spaces. -/
theorem AdmitsBBFSubsurfaceBlowup.exists_simultaneous_treeProduct.{u} {G : Type u} [Group G]
    {S : Set G} (hAdmits : AdmitsBBFSubsurfaceBlowup.{u} S) :
    ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
      (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
      (Φ : G → ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (X a i)
          (instX a i).toPseudoMetricSpace) := by
  obtain ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ,
    hBlowup⟩ := hAdmits
  let _ := instFinA; let _ := instX
  obtain ⟨ℓ, L', C', hℓ, hL', hC', hMod, hPiece⟩ :=
    exists_simultaneous_treeProduct_of_bbfSubsurfaceBlowup hBlowup
  exact ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, hBlowup,
    ℓ, L', C', hℓ, hL', hC', hMod, hPiece⟩

private lemma AdmitsBBFSubsurfaceBlowup.pullback_qi.{u} {G₁ G₂ : Type u} [Group G₁]
    [Group G₂] {S₁ : Set G₁} (hAdmits : AdmitsBBFSubsurfaceBlowup.{u} S₁) {S₂ : Set G₂}
    (h₂_fin : S₂.Finite) (h₂ : Subgroup.closure S₂ = ⊤)
    {L₁ C₁ : ℝ} {f : G₂ → G₁}
    (hf : ∀ h₁ : Subgroup.closure S₁ = ⊤, @Metric.IsQuasiIsometricEmbedding G₂ G₁
      (wordMetricSpace h₂).toPseudoMetricSpace (wordMetricSpace h₁).toPseudoMetricSpace
      L₁ C₁ f) :
    AdmitsBBFSubsurfaceBlowup.{u} S₂ := by
  obtain ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, _,
    hFinM, hCountI, h₁, hCurve, hBBF, hK, hL, hconn, hGeo, hL₀, hC₀, hPiece,
    L_G, C_G, hΦ⟩ := hAdmits
  let _ := instFinA; let _ := instX
  let pPi := @pseudoMetricSpacePi A (fun a ↦ Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) _
    fun a ↦ ((hBBF a).metricSpaceQuasiTreeOfSpaces (hconn a) (hL a)).toPseudoMetricSpace
  exact ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ ∘ f,
    h₂_fin, hFinM, hCountI, h₂, hCurve, hBBF, hK, hL, hconn, hGeo, hL₀, hC₀, hPiece,
    L₁ * L_G, L_G * C₁ + C_G, @Metric.IsQuasiIsometricEmbedding.comp G₂ G₁
      (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (wordMetricSpace h₂).toPseudoMetricSpace (wordMetricSpace h₁).toPseudoMetricSpace
      pPi L₁ C₁ L_G C_G Φ f hΦ (hf h₁)⟩

/-- Generator-change invariance of `AdmitsBBFSubsurfaceBlowup` across finite generating sets. -/
theorem admitsBBFSubsurfaceBlowup_congr.{u} {G : Type u} [Group G] {P Q : Set G}
    (hP_fin : P.Finite) (hP : Subgroup.closure P = ⊤)
    (hQ_fin : Q.Finite) (hQ : Subgroup.closure Q = ⊤) :
    AdmitsBBFSubsurfaceBlowup.{u} P ↔ AdmitsBBFSubsurfaceBlowup.{u} Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, hqi⟩ :=
      exists_isQuasiIsometricEmbedding_id_wordMetricSpace hQ_fin hQ hP_fin hP
    exact h.pullback_qi hQ_fin hQ fun _ ↦ hqi
  · obtain ⟨_, _, hqi⟩ :=
      exists_isQuasiIsometricEmbedding_id_wordMetricSpace hP_fin hP hQ_fin hQ
    exact h.pullback_qi hP_fin hP fun _ ↦ hqi

/-- Group isomorphisms in `Type u` preserve `Group.AdmitsBBFSubsurfaceBlowup` along imaged
generating sets. -/
theorem _root_.MulEquiv.admitsBBFSubsurfaceBlowup_image_iff.{u} {G₁ G₂ : Type u}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {S : Set G₁} :
    AdmitsBBFSubsurfaceBlowup.{u} (e '' S) ↔ AdmitsBBFSubsurfaceBlowup.{u} S := by
  have push : ∀ {H₁ H₂ : Type u} [Group H₁] [Group H₂] (f : H₁ ≃* H₂)
      {T : Set H₁}, AdmitsBBFSubsurfaceBlowup.{u} T →
      AdmitsBBFSubsurfaceBlowup.{u} (f '' T) := by
    intro H₁ H₂ _ _ f T hAdmits
    have hTf : Subgroup.closure (f '' T) = ⊤ := by
      change Subgroup.closure (f.toMonoidHom '' T) = ⊤
      rw [← MonoidHom.map_closure, hAdmits.closure_eq_top,
        Subgroup.map_top_of_surjective _ f.surjective]
    refine hAdmits.pullback_qi (hAdmits.finite_gen.image f) hTf
      (L₁ := 1) (C₁ := 0) (f := f.symm) fun hT ↦
      @Isometry.isQuasiIsometricEmbedding H₂ H₁
        (wordMetricSpace hTf).toPseudoMetricSpace (wordMetricSpace hT).toPseudoMetricSpace
        f.symm (@Isometry.of_dist_eq H₂ H₁
          (wordMetricSpace hTf).toPseudoMetricSpace (wordMetricSpace hT).toPseudoMetricSpace
          f.symm fun x y ↦ by
            rw [wordMetricSpace_dist_eq, wordMetricSpace_dist_eq]
            have h := f.signedWordDist_image hT (f.symm x) (f.symm y)
            rw [f.apply_symm_apply, f.apply_symm_apply] at h; exact congrArg Nat.cast h.symm)
  exact ⟨fun h ↦ (show e.symm '' (e '' S) = S by ext; simp) ▸ push e.symm h, push e⟩


/-! ### 2. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/
private lemma isQuasiIsometricEmbedding_floor_addCayley :
    @Metric.IsQuasiIsometricEmbedding ℝ ℤ inferInstance
      SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
      1 1 Int.floor := by
  let mZ := SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace
  rw [@Metric.isQuasiIsometricEmbedding_iff ℝ ℤ inferInstance mZ.toPseudoMetricSpace]
  refine ⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩
  rw [SimpleGraph.Connected.metricSpace_dist_eq, SimpleGraph.addCayley_int_singleton_one_dist,
    Real.dist_eq, inv_one, one_mul]
  have hcast : ((⌊x⌋ - ⌊y⌋).natAbs : ℝ) = |(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)| := by
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (⌊x⌋ - ⌊y⌋) <;>
      rw [← Int.cast_sub, hk] <;> simp
  rw [hcast]
  have hdiff : |(x - y) - ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ))| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.floor_le x, Int.lt_floor_add_one y],
      by linarith [Int.lt_floor_add_one x, Int.floor_le y]⟩
  have htri1 := abs_sub_abs_le_abs_sub (x - y) ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ))
  have htri2 := abs_sub_abs_le_abs_sub ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)) (x - y)
  rw [abs_sub_comm ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)) (x - y)] at htri2
  exact ⟨by linarith, by linarith⟩

/-- Unconditional positive `[Nontrivial]` witness: `(Multiplicative ℤ, {Multiplicative.ofAdd 1})`
admits a Bestvina–Bromberg–Fujiwara subsurface blowup over a nonempty factor set (`PUnit`) via
`SimpleGraph.addCayley {(1 : ℤ)}` and `Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9`. -/
theorem admitsBBFSubsurfaceBlowup_multiplicative_int :
    AdmitsBBFSubsurfaceBlowup.{0}
      ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) := by
  let Φ : Multiplicative ℤ →
      ∀ _ : PUnit, Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9 :=
    fun g _ ↦ Metric.QuasiTreeOfSpaces.pieceIncl Metric.twoLineBBFProj 3 9 0
      ((Multiplicative.toAdd g : ℤ) : ℝ)
  let mZ := wordMetricSpace closure_multiplicative_int_singleton_one
  refine ⟨PUnit, fun _ ↦ ℤ, fun _ ↦ SimpleGraph.addCayley {(1 : ℤ)}, PUnit, inferInstance,
    fun _ ↦ Fin 2, fun _ _ ↦ ℝ, fun _ _ ↦ inferInstance, fun _ ↦ Metric.twoLineBBFProj,
    fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ 9, 1, 1, fun _ _ ↦ PUnit.unit, fun _ _ ↦ Int.floor, Φ,
    Set.finite_singleton _, inferInstance, fun _ ↦ inferInstance,
    closure_multiplicative_int_singleton_one,
    fun _ ↦ SimpleGraph.isSubsurfaceCurveGraph_addCayley_int_singleton_one,
    fun _ ↦ Metric.isBBFProjection_twoLineBBFProj, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ Metric.connected_projectionGraph_twoLineBBFProj,
    fun _ ↦ Metric.isGeodesicSpace_twoLineQuasiTree, le_rfl, zero_le_one,
    fun _ _ ↦ isQuasiIsometricEmbedding_floor_addCayley, 1, 0, ?_⟩
  refine @Isometry.isQuasiIsometricEmbedding (Multiplicative ℤ)
    (∀ _ : PUnit, Metric.QuasiTreeOfSpaces Metric.twoLineBBFProj 3 9) mZ.toPseudoMetricSpace
    inferInstance Φ
    (@Isometry.of_dist_eq _ _ mZ.toPseudoMetricSpace inferInstance Φ fun g h ↦ ?_)
  change dist (fun _ : PUnit ↦ Φ g PUnit.unit) (fun _ : PUnit ↦ Φ h PUnit.unit) = _
  rw [dist_pi_const (Φ g PUnit.unit) (Φ h PUnit.unit)]; dsimp only [Φ]
  rw [(Metric.isometry_pieceIncl_twoLineBBFProj 0).dist_eq, Real.dist_eq, wordMetricSpace_dist_eq,
    ← ofAdd_toAdd g, ← ofAdd_toAdd h, signedWordDist_multiplicative_int_singleton_one,
    toAdd_ofAdd, toAdd_ofAdd, ← Int.cast_sub]
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd g - Multiplicative.toAdd h) <;>
    simp [hk]

private lemma not_fg_multiplicative_rat : ¬ Group.FG (Multiplicative ℚ) := by
  rw [Group.fg_iff]; rintro ⟨S, hS_top, hS_fin⟩; classical
  let s : Finset ℚ := hS_fin.toFinset.image Multiplicative.toAdd
  let D : ℕ := ∏ q ∈ s, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.pos
  let H : Subgroup (Multiplicative ℚ) :=
    { carrier := {g | ∃ z : ℤ, Multiplicative.toAdd g = (z : ℚ) / (D : ℚ)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨za, hza⟩ ⟨zb, hzb⟩ ↦
        ⟨za + zb, by rw [toAdd_mul, hza, hzb, Int.cast_add, add_div]⟩
      inv_mem' := fun ⟨za, hza⟩ ↦ ⟨-za, by rw [toAdd_inv, hza, Int.cast_neg, neg_div]⟩ }
  have hsub : S ⊆ (H : Set (Multiplicative ℚ)) := fun g hg ↦ by
    let q : ℚ := Multiplicative.toAdd g
    have hq_mem : q ∈ s := Finset.mem_image.mpr ⟨g, hS_fin.mem_toFinset.mpr hg, rfl⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq_mem
    have hk_ne : (k : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun hk0 ↦ hD_pos.ne' (by simp [D, hk, hk0])
    have hD_eq : (D : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    refine ⟨q.num * (k : ℤ), ?_⟩
    change q = ((q.num * (k : ℤ) : ℤ) : ℚ) / (D : ℚ)
    rw [hD_eq, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hk_ne, Rat.num_div_den]
  have htop : H = ⊤ := top_unique (hS_top ▸ (Subgroup.closure_le H).mpr hsub)
  obtain ⟨z, hz⟩ := htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 / ((D : ℚ) + 1)))
  change (1 : ℚ) / ((D : ℚ) + 1) = (z : ℚ) / (D : ℚ) at hz
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD1_pos : (0 : ℚ) < (D : ℚ) + 1 := by positivity
  have hcross : (D : ℚ) = (z : ℚ) * ((D : ℚ) + 1) := by
    have := (div_eq_div_iff hD1_pos.ne' hD_ne).mp hz; linarith
  have heq_int : (D : ℤ) = z * ((D : ℤ) + 1) := by exact_mod_cast hcross
  have hD_int_pos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
  rcases le_or_gt z 0 with hz0 | hz1
  · nlinarith
  · have : 1 ≤ z := hz1; nlinarith

/-- Universal negative `[Nontrivial]` witness: `(Multiplicative ℚ, S)` admits no BBF subsurface
blowup for any subset `S : Set (Multiplicative ℚ)`. -/
theorem not_admitsBBFSubsurfaceBlowup_multiplicative_rat (S : Set (Multiplicative ℚ)) :
    ¬ AdmitsBBFSubsurfaceBlowup.{0} S := fun h ↦ not_fg_multiplicative_rat h.fg

/-- Negative `[Nontrivial]` witness on `Multiplicative ℤ`: `{Multiplicative.ofAdd 2}` admits no
BBF subsurface blowup. -/
theorem not_admitsBBFSubsurfaceBlowup_multiplicative_int_two :
    ¬ AdmitsBBFSubsurfaceBlowup.{0}
        ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ)) := by
  intro h
  let E : Subgroup (Multiplicative ℤ) :=
    { carrier := {g | Even (Multiplicative.toAdd g)}, one_mem' := by simp
      mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, toAdd_mul]; exact ha.add hb
      inv_mem' := fun ha ↦ by rw [Set.mem_ofPred_eq, toAdd_inv]; exact ha.neg }
  have hle : Subgroup.closure ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ)) ≤ E :=
    (Subgroup.closure_le E).mpr fun g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact ⟨1, rfl⟩
  obtain ⟨k, hk⟩ := hle (h.closure_eq_top ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ℤ)))
  change (1 : ℤ) = k + k at hk; omega

/-- Geometric unboundedness obstruction: `(Multiplicative ℤ, {Multiplicative.ofAdd 1})` admits no
BBF subsurface blowup over the empty factor type `PEmpty`. -/
theorem not_isBBFSubsurfaceBlowup_pempty_multiplicative_int
    {M : Type} {V : M → Type} (Γ : ∀ m : M, SimpleGraph (V m))
    {I : PEmpty → Type} {X : ∀ a, I a → Type} [∀ a i, MetricSpace (X a i)]
    (π : ∀ a (i : I a), I a → Set (X a i)) (θ K L : PEmpty → ℝ)
    (L₀ C₀ : ℝ) (μ : ∀ a, I a → M) (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : Multiplicative ℤ → ∀ a : PEmpty, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) :
    ¬ IsBBFSubsurfaceBlowup.{0} ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
        Γ π θ K L L₀ C₀ μ pieceEmb Φ := by
  intro hB; obtain ⟨L_G, C_G, hΦ⟩ := hB.exists_isQuasiIsometricEmbedding_group
  let mZ := wordMetricSpace hB.closure_eq_top
  let pPi := @pseudoMetricSpacePi PEmpty (fun a ↦ Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) _
    fun a ↦ ((hB.isBBFProjection a).metricSpaceQuasiTreeOfSpaces
      (hB.connected_projectionGraph a) (hB.L_pos a)).toPseudoMetricSpace
  have hL_pos := @Metric.IsQuasiIsometricEmbedding.pos _ _ mZ.toPseudoMetricSpace pPi L_G C_G Φ hΦ
  let k : ℕ := ⌈L_G * C_G⌉₊ + 1
  have hlo := @Metric.IsQuasiIsometricEmbedding.le_dist _ _ mZ.toPseudoMetricSpace pPi L_G C_G Φ
    hΦ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd (k : ℤ))
  have hd_zero : @Dist.dist _ pPi.toDist (Φ (Multiplicative.ofAdd 0))
      (Φ (Multiplicative.ofAdd (k : ℤ))) = 0 := by
    rw [show Φ (Multiplicative.ofAdd 0) = Φ (Multiplicative.ofAdd (k : ℤ)) from
      funext fun a ↦ PEmpty.elim a]; exact @dist_self _ pPi _
  have hd_word : @Dist.dist _ mZ.toDist (Multiplicative.ofAdd 0)
      (Multiplicative.ofAdd (k : ℤ)) = (k : ℝ) := by
    rw [wordMetricSpace_dist_eq, signedWordDist_multiplicative_int_singleton_one]; simp
  rw [hd_zero, hd_word] at hlo
  have hmul := mul_le_mul_of_nonneg_left (show L_G⁻¹ * (k : ℝ) ≤ C_G by linarith) hL_pos.le
  rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
  have hk_gt : L_G * C_G < (k : ℝ) := by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil (L_G * C_G)]
  linarith

end Group

namespace TopologicalSpace

/-- Unconditional topological `[Nontrivial]` witness: `(annulusTwistHom.range, {annulusTwistGen})`
admits a Bestvina–Bromberg–Fujiwara subsurface blowup over a nonempty factor set (`PUnit`). -/
theorem admitsBBFSubsurfaceBlowup_annulusTwistRange :
    Group.AdmitsBBFSubsurfaceBlowup.{0} ({annulusTwistGen} : Set annulusTwistHom.range) := by
  let e : Multiplicative ℤ ≃* annulusTwistHom.range :=
    MonoidHom.ofInjective annulusTwistHom_injective
  have himg : e '' ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) =
      {annulusTwistGen} := by
    rw [Set.image_singleton, annulusTwistGen_def]; rfl
  rw [← himg, e.admitsBBFSubsurfaceBlowup_image_iff]
  exact Group.admitsBBFSubsurfaceBlowup_multiplicative_int

private lemma exists_unit_ne_dist_lt_euclideanSpace_fin_two
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧ v ≠ u ∧ dist v u < ε := by
  let t : ℝ := ε / 3
  have ht : 0 < t := by positivity
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
    linarith
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  let v' : EuclideanSpace ℝ (Fin 2) := u + t • w
  have hv'_sq : ‖v'‖ ^ 2 = 1 + t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v', w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hu_sq]
  have hv'_ge : 1 ≤ ‖v'‖ := by nlinarith [norm_nonneg v']
  have hv'_pos : 0 < ‖v'‖ := by linarith
  have hv'_le : ‖v'‖ ≤ 1 + t := by
    calc ‖v'‖ ≤ ‖u‖ + ‖t • w‖ := norm_add_le u (t • w)
      _ = 1 + t := by rw [hu, norm_smul, Real.norm_of_nonneg ht.le, hw, mul_one]
  refine ⟨‖v'‖⁻¹ • v', ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'_pos.le), inv_mul_cancel₀ hv'_pos.ne']
  · intro heq
    have hv'eq : v' = ‖v'‖ • u := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖v'‖ • x) heq
      simpa [smul_smul, mul_inv_cancel₀ hv'_pos.ne'] using h
    have h0 : u 0 - t * u 1 = ‖v'‖ * u 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hv'eq
      simpa [v', w, sub_eq_add_neg] using this
    have h1 : u 1 + t * u 0 = ‖v'‖ * u 1 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hv'eq
      simpa [v', w] using this
    nlinarith [hu_sq]
  · rw [dist_eq_norm, show ‖v'‖⁻¹ • v' - u = (‖v'‖⁻¹ - 1) • v' + (v' - u) by
        rw [sub_smul, one_smul]; abel]
    have hinv_le : ‖v'‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv'_ge
    have h1 : ‖(‖v'‖⁻¹ - 1) • v'‖ = ‖v'‖ - 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, sub_mul,
        one_mul, inv_mul_cancel₀ hv'_pos.ne']
    have h2 : ‖v' - u‖ = t := by
      rw [show v' - u = t • w by simp [v'], norm_smul, Real.norm_of_nonneg ht.le, hw, mul_one]
    calc ‖(‖v'‖⁻¹ - 1) • v' + (v' - u)‖
        ≤ ‖(‖v'‖⁻¹ - 1) • v'‖ + ‖v' - u‖ := norm_add_le _ _
      _ = (‖v'‖ - 1) + t := by rw [h1, h2]
      _ ≤ t + t := by linarith
      _ < ε := by dsimp only [t]; linarith

private lemma not_isOpen_singleton_frontier_handlebody (g : ℕ)
    (x : frontier (TauCeti.handlebody g)) :
    ¬ IsOpen ({x} : Set (frontier (TauCeti.handlebody g))) := by
  intro hopen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x rfl
  rcases x with ⟨⟨z, t⟩, hx_cl, hx_nint⟩
  have hx_mem : (z, t) ∈ TauCeti.handlebody g := (TauCeti.isClosed_handlebody g).closure_eq ▸ hx_cl
  obtain ⟨hz, ht⟩ := TauCeti.mem_handlebody.mp hx_mem
  have hhb : TauCeti.handlebody g = TauCeti.planarSurface g ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext p; exact TauCeti.mem_handlebody
  have hint_eq : interior (TauCeti.handlebody g) =
      interior (TauCeti.planarSurface g) ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    rw [hhb, interior_prod_eq, interior_Icc]
  by_cases hz_int : z ∈ interior (TauCeti.planarSurface g)
  · have ht_nint : t ∉ Set.Ioo (-1 : ℝ) 1 := fun ht' ↦
      hx_nint (hint_eq ▸ Set.mk_mem_prod hz_int ht')
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    let δ : ℝ := min δ₁ r / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hr)
    have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hr)) (min_le_left _ _)
    have hδ_ltr : δ < r := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hr)) (min_le_right _ _)
    let z' : ℂ := z + (δ : ℂ)
    have hz'_dist : dist z' z = δ := by
      rw [Complex.dist_eq, show z' - z = (δ : ℂ) by simp [z'], Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
    have hz'_mem : z' ∈ TauCeti.planarSurface g :=
      hball₁ (Metric.mem_ball.mpr (hz'_dist.trans_lt hδ_lt₁))
    have hfr : (z', t) ∈ frontier (TauCeti.handlebody g) :=
      ⟨subset_closure (TauCeti.mem_handlebody.mpr ⟨hz'_mem, ht⟩),
        fun h ↦ ht_nint (hint_eq ▸ h).2⟩
    have hdist : dist (⟨(z', t), hfr⟩ : frontier (TauCeti.handlebody g))
        ⟨(z, t), hx_cl, hx_nint⟩ < r := by
      rw [Subtype.dist_eq, Prod.dist_eq, hz'_dist, dist_self, max_eq_left hδ_pos.le]
      exact hδ_ltr
    have heq : z' = z := congrArg (fun y : frontier (TauCeti.handlebody g) ↦ y.1.1)
      (Set.mem_singleton_iff.mp (hball (Metric.mem_ball.mpr hdist)))
    have hδ0 : (δ : ℂ) = 0 := by linear_combination heq
    exact hδ_pos.ne' (Complex.ofReal_eq_zero.mp hδ0)
  · let δ : ℝ := min (1 / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_ltr : δ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    let t' : ℝ := if t ≤ 0 then t + δ else t - δ
    have ht' : t' ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp only [t']; rcases ht with ⟨hlo, hhi⟩
      split_ifs <;> constructor <;> linarith
    have hfr : (z, t') ∈ frontier (TauCeti.handlebody g) :=
      ⟨subset_closure (TauCeti.mem_handlebody.mpr ⟨hz, ht'⟩),
        fun h ↦ hz_int (hint_eq ▸ h).1⟩
    have hdist : dist (⟨(z, t'), hfr⟩ : frontier (TauCeti.handlebody g))
        ⟨(z, t), hx_cl, hx_nint⟩ < r := by
      rw [Subtype.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq]
      have habs : |t' - t| = δ := by
        dsimp only [t']; split_ifs
        · rw [add_sub_cancel_left, abs_of_pos hδ_pos]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      rw [habs, max_eq_right hδ_pos.le]
      exact hδ_ltr
    have heq : t' = t := congrArg (fun y : frontier (TauCeti.handlebody g) ↦ y.1.2)
      (Set.mem_singleton_iff.mp (hball (Metric.mem_ball.mpr hdist)))
    dsimp only [t'] at heq
    split_ifs at heq <;> linarith

/-- Surface-type sharpness counterexample: discrete `ℕ` is not an orientable surface of any
topological type `(g, b, n)`. -/
theorem not_isOrientableSurfaceOfType_nat (g b n : ℕ) :
    ¬ IsOrientableSurfaceOfType g b n ℕ := by
  rw [isOrientableSurfaceOfType_iff]
  rintro ⟨δ, p, hδ, -, hdisj, ⟨e⟩⟩
  let S : Set (frontier (TauCeti.handlebody g)) :=
    (δ '' (Set.univ ×ˢ (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∪
      Set.range p)ᶜ
  let y₀ : S := e 0
  have hy₀_open : IsOpen ({y₀} : Set S) := by
    have hpre : e.symm ⁻¹' ({0} : Set ℕ) = {y₀} := by
      ext y; simp [y₀, Homeomorph.symm_apply_eq]
    exact hpre ▸ (isOpen_discrete _).preimage e.symm.continuous
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hy₀_open
  have hy₀_U : y₀.1 ∈ U := by
    have : y₀ ∈ (Subtype.val ⁻¹' U : Set S) := hU_eq.symm ▸ Set.mem_singleton y₀
    exact this
  have hU_uniq : ∀ y : frontier (TauCeti.handlebody g), y ∈ U → y ∈ S → y = y₀.1 := by
    intro y hyU hyS
    have hmem : (⟨y, hyS⟩ : S) ∈ ({y₀} : Set S) := hU_eq ▸ hyU
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  by_cases hy₀_δ : y₀.1 ∈ Set.range δ
  · obtain ⟨⟨j, u⟩, hju⟩ := hy₀_δ
    have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hu_not_lt : ¬ ‖u.1‖ < 1 := by
      intro hlt
      exact y₀.2 (Or.inl ⟨(j, u), ⟨trivial, mem_ball_zero_iff.mpr hlt⟩, hju⟩)
    have hu_norm : ‖u.1‖ = 1 := le_antisymm hu_le (not_lt.mp hu_not_lt)
    have hf_cont : Continuous (fun v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        δ (j, v)) := hδ.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hf_cont) u
      (by simpa [hju] using hy₀_U)
    obtain ⟨v, hv_norm, hvu, hv_dist⟩ :=
      exists_unit_ne_dist_lt_euclideanSpace_fin_two hu_norm hε
    let v' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨v, mem_closedBall_zero_iff.mpr hv_norm.le⟩
    have hv'_U : δ (j, v') ∈ U :=
      hball (Metric.mem_ball.mpr (by simpa [Subtype.dist_eq] using hv_dist))
    have hv'_S : δ (j, v') ∈ S := by
      rintro (⟨⟨j', w⟩, ⟨-, hw⟩, hdw⟩ | hdp)
      · have hw_eq : (j', w) = (j, v') := hδ.injective hdw
        have hlt : ‖v‖ < 1 := by
          have : w.1 = v := congrArg (fun x ↦ x.2.1) hw_eq
          exact this ▸ mem_ball_zero_iff.mp hw
        linarith
      · exact Set.disjoint_left.mp hdisj ⟨(j, v'), rfl⟩ hdp
    have heq : δ (j, v') = δ (j, u) := (hU_uniq _ hv'_U hv'_S).trans hju.symm
    exact hvu (congrArg (fun x ↦ x.2.1) (hδ.injective heq))
  · have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have hδ_closed : IsClosed (Set.range δ) := (isCompact_range hδ.continuous).isClosed
    have hp_closed : IsClosed (Set.range p) := (Set.finite_range p).isClosed
    have hV_open : IsOpen (U ∩ (Set.range δ ∪ Set.range p)ᶜ) :=
      hU_open.inter (hδ_closed.union hp_closed).isOpen_compl
    have hV_eq : U ∩ (Set.range δ ∪ Set.range p)ᶜ = {y₀.1} := by
      ext y
      refine ⟨fun ⟨hyU, hy_compl⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hyS : y ∈ S := by
          rintro (⟨x, -, rfl⟩ | hp')
          · exact hy_compl (Or.inl ⟨x, rfl⟩)
          · exact hy_compl (Or.inr hp')
        exact Set.mem_singleton_iff.mpr (hU_uniq y hyU hyS)
      · rw [Set.mem_singleton_iff.mp hy]
        refine ⟨hy₀_U, ?_⟩
        rintro (hδ' | hp')
        · exact hy₀_δ hδ'
        · exact y₀.2 (Or.inr hp')
    exact not_isOpen_singleton_frontier_handlebody g y₀.1 (hV_eq ▸ hV_open)

/-- The discrete countable space `ℕ` has empty $2$-manifold boundary: every singleton `{n}` is
open in `ℕ`, whereas every nonempty open set in `ℝ × Set.Ici (0 : ℝ)` is infinite. -/
theorem manifoldBoundary2_nat : manifoldBoundary2 ℕ = ∅ := by
  ext n
  simp only [mem_manifoldBoundary2_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨φ, hn, -⟩
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' ({n} : Set ℕ)) :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (isOpen_discrete _)
  have hmem : φ n ∈ φ.target ∩ φ.symm ⁻¹' ({n} : Set ℕ) :=
    ⟨φ.map_source hn, by simp [φ.left_inv hn]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (φ n) hmem
  let q : ℝ × Set.Ici (0 : ℝ) := ((φ n).1 + ε / 2, (φ n).2)
  have hdist : dist q (φ n) < ε := by
    rw [Prod.dist_eq, Subtype.dist_eq, dist_self, Real.dist_eq]
    have habs : |(φ n).1 + ε / 2 - (φ n).1| = ε / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
    rw [habs, max_eq_left (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨hq_tgt, hq_pre⟩ := hball (Metric.mem_ball.mpr hdist)
  have hq_eq : q = φ n :=
    (φ.right_inv hq_tgt).symm.trans (congrArg φ (Set.mem_singleton_iff.mp hq_pre))
  have h1 : (φ n).1 + ε / 2 = (φ n).1 := congrArg Prod.fst hq_eq
  linarith

/-- Explicit group isomorphism `Mod(ℕ, ∂ℕ) ≃* Sym(ℕ)`: every permutation of discrete `ℕ` is a
self-homeomorphism fixing `∂ℕ = ∅`, and every isotopy on discrete `ℕ` is constant in time. -/
noncomputable def relMappingClassGroupNatMulEquiv :
    Homeomorph.RelMappingClassGroup ℕ (manifoldBoundary2 ℕ) ≃* Equiv.Perm ℕ :=
  let toPerm : fixingSubgroup (ℕ ≃ₜ ℕ) (manifoldBoundary2 ℕ) →* Equiv.Perm ℕ :=
    { toFun := fun f ↦ f.1.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let fwd : Homeomorph.RelMappingClassGroup ℕ (manifoldBoundary2 ℕ) →* Equiv.Perm ℕ :=
    QuotientGroup.lift (Homeomorph.relIsotopyIdentitySubgroup ℕ (manifoldBoundary2 ℕ)) toPerm
      fun f hf ↦ by
        obtain ⟨Φ, _, _, h0, h1⟩ := (Homeomorph.mem_relIsotopyIdentitySubgroup_iff).mp hf
        ext n
        let γ : unitInterval → ℕ := fun t ↦ (Φ (t, n)).2
        have hγ_cont : Continuous γ :=
          continuous_snd.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const))
        have hclopen : IsClopen (γ ⁻¹' {γ 0}) :=
          ⟨(isClosed_discrete _).preimage hγ_cont, (isOpen_discrete _).preimage hγ_cont⟩
        have hne : (γ ⁻¹' {γ 0}).Nonempty := ⟨0, Set.mem_singleton _⟩
        have huniv : γ ⁻¹' {γ 0} = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
        have hγ1 : γ 1 = γ 0 :=
          Set.mem_singleton_iff.mp (show (1 : unitInterval) ∈ γ ⁻¹' {γ 0} by rw [huniv]; trivial)
        exact (h1 n).symm.trans (hγ1.trans (h0 n))
  { toFun := fwd
    invFun := fun σ ↦ Homeomorph.RelMappingClassGroup.mk
      ⟨{ toEquiv := σ
         continuous_toFun := continuous_of_discreteTopology
         continuous_invFun := continuous_of_discreteTopology },
       (mem_fixingSubgroup_iff (ℕ ≃ₜ ℕ)).mpr fun _ ha ↦ (manifoldBoundary2_nat ▸ ha).elim⟩
    left_inv := fun q ↦ by
      obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective (manifoldBoundary2 ℕ) q
      exact congrArg Homeomorph.RelMappingClassGroup.mk (Subtype.ext (Homeomorph.ext fun _ ↦ rfl))
    right_inv := fun _ ↦ rfl
    map_mul' := map_mul fwd }

/-- Forward evaluation of `TopologicalSpace.relMappingClassGroupNatMulEquiv` on a relative mapping
class `RelMappingClassGroup.mk f`. -/
@[simp, grind =] theorem relMappingClassGroupNatMulEquiv_apply_mk
    (f : fixingSubgroup (ℕ ≃ₜ ℕ) (manifoldBoundary2 ℕ)) :
    relMappingClassGroupNatMulEquiv (Homeomorph.RelMappingClassGroup.mk f) = f.1.toEquiv := rfl

/-- Inverse evaluation of `TopologicalSpace.relMappingClassGroupNatMulEquiv` on a permutation
`σ : Equiv.Perm ℕ`. -/
@[simp, grind =] theorem relMappingClassGroupNatMulEquiv_symm_apply (σ : Equiv.Perm ℕ) :
    relMappingClassGroupNatMulEquiv.symm σ =
      Homeomorph.RelMappingClassGroup.mk
        ⟨{ toEquiv := σ
           continuous_toFun := continuous_of_discreteTopology
           continuous_invFun := continuous_of_discreteTopology },
         (mem_fixingSubgroup_iff (ℕ ≃ₜ ℕ)).mpr fun _ ha ↦ (manifoldBoundary2_nat ▸ ha).elim⟩ := rfl

/-- Surface-type sharpness counterexample for
`Group.fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup`: dropping
`IsOrientableSurfaceOfType g b n X` while retaining `[Nontrivial]`, `T2Space`, and
`SecondCountableTopology` on discrete `ℕ` yields an uncountable relative mapping class group
`Mod(ℕ, ∂ℕ) ≅ Sym(ℕ)` that is not finitely generated. -/
theorem not_fg_relMappingClassGroup_nat :
    ¬ Group.FG (Homeomorph.RelMappingClassGroup ℕ (manifoldBoundary2 ℕ)) := by
  intro hfg
  have : Countable (Homeomorph.RelMappingClassGroup ℕ (manifoldBoundary2 ℕ)) :=
    Group.countable_of_fg
  have : Countable (Equiv.Perm ℕ) := relMappingClassGroupNatMulEquiv.symm.injective.countable
  let swap (b : ℕ → Bool) (n : ℕ) : ℕ :=
    if b (n / 2) then if n % 2 = 0 then n + 1 else n - 1 else n
  have hswap_inv (b : ℕ → Bool) : Function.Involutive (swap b) := fun n ↦ by
    dsimp only [swap]
    by_cases hb : b (n / 2) = true
    · by_cases hev : n % 2 = 0
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 ≠ 0 := by omega
        simp [hb, hev, hdiv, hmod]
      · have hdiv : (n - 1) / 2 = n / 2 := by omega
        have hmod : (n - 1) % 2 = 0 := by omega
        simp [hb, hev, hdiv, hmod]; omega
    · simp [hb]
  let ψ : (ℕ → Bool) → Equiv.Perm ℕ := fun b ↦ (hswap_inv b).toPerm
  have hψ : Function.Injective ψ := fun b₁ b₂ heq ↦ funext fun k ↦ by
    have h2k : swap b₁ (2 * k) = swap b₂ (2 * k) :=
      congrArg (fun σ : Equiv.Perm ℕ ↦ σ (2 * k)) heq
    dsimp only [swap] at h2k
    rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega] at h2k
    cases hb₁ : b₁ k <;> cases hb₂ : b₂ k <;> simp [hb₁, hb₂] at h2k ⊢
  have : Countable (ℕ → Bool) := hψ.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he (fun n ↦ !(e n n))
  have hkk := congrFun hk k
  cases h : e k k <;> simp [h] at hkk

/-- Surface-type sharpness counterexample: no subset `S` of `Mod(ℕ, ∂ℕ)` admits a
Bestvina–Bromberg–Fujiwara subsurface blowup. -/
theorem not_admitsBBFSubsurfaceBlowup_relMappingClassGroup_nat
    (S : Set (Homeomorph.RelMappingClassGroup ℕ (manifoldBoundary2 ℕ))) :
    ¬ Group.AdmitsBBFSubsurfaceBlowup.{0} S :=
  fun h ↦ not_fg_relMappingClassGroup_nat h.fg

end TopologicalSpace
