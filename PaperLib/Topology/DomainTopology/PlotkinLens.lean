module

public import PaperLib.Topology.DomainTopology.HyperspaceFunctor
public import PaperLib.Topology.DomainTopology.AValuation
public import PaperLib.Topology.DomainTopology.DomainSeparation
public import PaperLib.Topology.DomainTopology.SemitopologicalCone

/-!
# Quasi-Lenses, Plotkin Lenses, and the Plotkin Powerdomain Functor

This module develops Heckmann's quasi-lenses (`TopologicalSpace.QuasiLens`), the Plotkin
powerdomain of nonempty lenses (`TopologicalSpace.PlotkinLens`), cone-convex Plotkin lenses
(`TopologicalSpace.PlotkinConvexLens`), their Vietoris topologies, specialization orders, $T_0$
separation, topological embeddings into hyperspaces and $\mathbf{A}$-valuations, endofunctors on
$\mathbf{Top}$, the homeomorphism between Plotkin lenses and quasi-lenses under the lens closure
property `(*)`, and non-degenerate positive and negative witnesses.

## Main declarations

- `TopologicalSpace.QuasiLens`, `TopologicalSpace.QuasiLens.toSmyth`,
  `TopologicalSpace.QuasiLens.toHoare`, `TopologicalSpace.QuasiLens.box`,
  `TopologicalSpace.QuasiLens.diamond`, `TopologicalSpace.QuasiLens.instTopologicalSpace`,
  `TopologicalSpace.QuasiLens.toSmyth_toHoare_isEmbedding`,
  `TopologicalSpace.QuasiLens.specializes_iff`, `TopologicalSpace.QuasiLens.instT0Space`,
  `TopologicalSpace.QuasiLens.principal`, `TopologicalSpace.QuasiLens.map`,
  `TopologicalSpace.QuasiLens.toAValuation`,
  `TopologicalSpace.QuasiLens.isEmbedding_toAValuation`,
  `TopologicalSpace.QuasiLens.toAValuation_naturality`, `TopCat.quasiLensFunctor`: quasi-lenses,
  their product Vietoris embedding, $\mathbf{A}$-valuation embedding, and $\mathbf{Top}$
  endofunctor.
- `TopologicalSpace.PlotkinLens`, `TopologicalSpace.PlotkinLens.nhdsKer_inter_closure_eq`,
  `TopologicalSpace.PlotkinLens.principal`, `TopologicalSpace.PlotkinLens.box`,
  `TopologicalSpace.PlotkinLens.diamond`, `TopologicalSpace.PlotkinLens.instTopologicalSpace`,
  `TopologicalSpace.PlotkinLens.toQuasiLens`,
  `TopologicalSpace.PlotkinLens.isEmbedding_toQuasiLens`,
  `TopologicalSpace.PlotkinLens.specializes_iff`, `TopologicalSpace.PlotkinLens.instT0Space`,
  `TopologicalSpace.PlotkinLens.map`, `TopologicalSpace.PlotkinLens.unit`,
  `TopologicalSpace.PlotkinLens.unit_naturality`, `TopCat.plotkinFunctor`: Plotkin lenses,
  embedding into quasi-lenses, Egli–Milner specialization order, natural principal unit, and
  Plotkin powerdomain endofunctor on $\mathbf{Top}$.
- `TopologicalSpace.PlotkinLens.ofQuasiLens`,
  `TopologicalSpace.PlotkinLens.homeomorphQuasiLensOfHasLensClosureProperty`,
  `TopologicalSpace.PlotkinLens.surjective_toQuasiLens_of_hasLensClosureProperty`,
  `TopologicalSpace.PlotkinLens.surjective_toQuasiLens_of_weaklyHausdorffSpace`: coincidence of
  Plotkin lenses and quasi-lenses under `HasLensClosureProperty` and `WeaklyHausdorffSpace`.
- `TopologicalSpace.PlotkinConvexLens`: subtype of cone-convex Plotkin lenses over an
  `ℝ≥0`-module.
- `TopologicalSpace.nontrivial_plotkinLens_bool`, `TopologicalSpace.nontrivial_quasiLens_bool`,
  `TopologicalSpace.not_surjective_quasiLens_toAValuation_cofinite_nat`,
  `TopologicalSpace.nontrivial_plotkinConvexLens_scott_ennreal`: non-degenerate positive and
  negative witnesses.
-/

public section

open CategoryTheory Filter Set Topology
open scoped NNReal ENNReal

universe u

namespace TopologicalSpace

private lemma nhdsKer_image_eq_self {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompactSaturated K) :
    nhdsKer (id '' K) = K := by
  rw [image_id]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_nhdsKer
  obtain ⟨y, hy, hxy⟩ := mem_nhdsKer_iff_specializes.mp hx
  exact hK.stableUnderGeneralization hxy hy

private lemma nhdsKer_image_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) {K : Set X} (hK : IsCompactSaturated K) :
    nhdsKer ((g.comp f) '' K) = nhdsKer (g '' nhdsKer (f '' K)) := by
  have hcomp : ((g.comp f : C(X, Z)) '' K) = g '' (f '' K) := image_comp g f K
  rw [hcomp]
  refine Subset.antisymm (nhdsKer_mono (image_mono subset_nhdsKer)) ?_
  have hsat : StableUnderGeneralization (nhdsKer (g '' (f '' K))) :=
    ((hK.isCompact.image f.continuous).image
      g.continuous).isCompactSaturated_nhdsKer.stableUnderGeneralization
  refine PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization
    (fun z hz ↦ ?_) hsat
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨w, hw, hyw⟩ := mem_nhdsKer_iff_specializes.mp hy
  exact mem_nhdsKer_iff_specializes.mpr ⟨g w, mem_image_of_mem g hw, hyw.map g.continuous⟩

private lemma closure_image_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (s : Set X) :
    closure ((g.comp f) '' s) = closure (g '' closure (f '' s)) := by
  change closure ((g ∘ f) '' s) = closure (g '' closure (f '' s))
  rw [image_comp]
  exact Subset.antisymm (closure_mono (image_mono subset_closure))
    (closure_minimal (image_subset_iff.mpr
      (closure_minimal (image_subset_iff.mp subset_closure)
        (isClosed_closure.preimage g.continuous))) isClosed_closure)

/-! ### 1. Quasi-Lenses and Their Hyperspace and $\mathbf{A}$-Valuation Embeddings -/

/-- A *quasi-lens* on a topological space $X$ is a pair $(Q, C)$ consisting of a compact saturated
set $Q$ and a closed set $C$ with $Q \cap C \neq \emptyset$, $Q \subseteq \mathrm{nhdsKer}(Q \cap
C)$, and $C \subseteq \overline{U \cap C}$ for every open neighborhood $U \supseteq Q$. -/
@[ext]
structure QuasiLens (X : Type*) [TopologicalSpace X] where
  /-- The upper compact saturated component of the quasi-lens. -/
  upper : Set X
  /-- The lower closed component of the quasi-lens. -/
  lower : Set X
  /-- The upper component is compact and saturated. -/
  isCompactSaturated_upper : IsCompactSaturated upper
  /-- The lower component is closed. -/
  isClosed_lower : IsClosed lower
  /-- The intersection `upper ∩ lower` is nonempty. -/
  inter_nonempty : (upper ∩ lower).Nonempty
  /-- The upper component is contained in `nhdsKer (upper ∩ lower)`. -/
  upper_subset_nhdsKer_inter : upper ⊆ nhdsKer (upper ∩ lower)
  /-- For every open neighborhood `U` of `upper`, `lower` is contained in `closure (U ∩ lower)`. -/
  lower_subset_closure_inter_open :
    ∀ U : Set X, IsOpen U → upper ⊆ U → lower ⊆ closure (U ∩ lower)

namespace QuasiLens

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The upper component of a quasi-lens is nonempty. -/
theorem upper_nonempty (q : QuasiLens X) : q.upper.Nonempty :=
  q.inter_nonempty.mono inter_subset_left

/-- The lower component of a quasi-lens is nonempty. -/
theorem lower_nonempty (q : QuasiLens X) : q.lower.Nonempty :=
  q.inter_nonempty.mono inter_subset_right

/-- The neighborhood kernel of `q.upper ∩ q.lower` recovers `q.upper`. -/
theorem nhdsKer_inter_eq_upper (q : QuasiLens X) : nhdsKer (q.upper ∩ q.lower) = q.upper :=
  Subset.antisymm
    (PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization inter_subset_left
      q.isCompactSaturated_upper.stableUnderGeneralization)
    q.upper_subset_nhdsKer_inter

/-- Projection of a quasi-lens to its upper component in `SmythHyperspace X`. -/
@[expose]
def toSmyth (q : QuasiLens X) : SmythHyperspace X :=
  ⟨q.upper, q.upper_nonempty, q.isCompactSaturated_upper⟩

/-- Definitional unfolding of `QuasiLens.toSmyth`. -/
theorem toSmyth_def (q : QuasiLens X) :
    q.toSmyth = ⟨q.upper, q.upper_nonempty, q.isCompactSaturated_upper⟩ :=
  rfl

/-- Underlying compact saturated carrier of `q.toSmyth`. -/
@[simp, grind =]
theorem carrier_toSmyth (q : QuasiLens X) : q.toSmyth.carrier = q.upper :=
  rfl

/-- Projection of a quasi-lens to its lower component in `HoareHyperspace X`. -/
@[expose]
def toHoare (q : QuasiLens X) : HoareHyperspace X :=
  ⟨q.lower, q.lower_nonempty, q.isClosed_lower⟩

/-- Definitional unfolding of `QuasiLens.toHoare`. -/
theorem toHoare_def (q : QuasiLens X) :
    q.toHoare = ⟨q.lower, q.lower_nonempty, q.isClosed_lower⟩ :=
  rfl

/-- Underlying closed carrier of `q.toHoare`. -/
@[simp, grind =]
theorem carrier_toHoare (q : QuasiLens X) : q.toHoare.carrier = q.lower :=
  rfl

/-- The upper Vietoris subbasic box $\Box U = \{q \mid q.\mathrm{upper} \subseteq U\}$ in
`QuasiLens X`. -/
@[expose]
def box (U : Set X) : Set (QuasiLens X) :=
  {q | q.upper ⊆ U}

/-- Definitional unfolding of `QuasiLens.box`. -/
theorem box_def (U : Set X) : box U = {q : QuasiLens X | q.upper ⊆ U} :=
  rfl

/-- Membership characterization for `QuasiLens.box`. -/
@[simp, grind =]
theorem mem_box_iff {U : Set X} {q : QuasiLens X} : q ∈ box U ↔ q.upper ⊆ U :=
  Iff.rfl

/-- The lower Vietoris subbasic diamond $\Diamond U = \{q \mid (q.\mathrm{lower} \cap U) \neq
\emptyset\}$ in `QuasiLens X`. -/
@[expose]
def diamond (U : Set X) : Set (QuasiLens X) :=
  {q | (q.lower ∩ U).Nonempty}

/-- Definitional unfolding of `QuasiLens.diamond`. -/
theorem diamond_def (U : Set X) :
    diamond U = {q : QuasiLens X | (q.lower ∩ U).Nonempty} :=
  rfl

/-- Membership characterization for `QuasiLens.diamond`. -/
@[simp, grind =]
theorem mem_diamond_iff {U : Set X} {q : QuasiLens X} :
    q ∈ diamond U ↔ (q.lower ∩ U).Nonempty :=
  Iff.rfl

/-- The Vietoris topology on `QuasiLens X`, generated by `box U` and `diamond U` for open subsets
`U ⊆ X`. -/
instance instTopologicalSpace : TopologicalSpace (QuasiLens X) :=
  generateFrom {W | ∃ U : Set X, IsOpen U ∧ (W = box U ∨ W = diamond U)}

/-- For every open `U ⊆ X`, `QuasiLens.box U` is open in `QuasiLens X`. -/
theorem isOpen_box {U : Set X} (hU : IsOpen U) : IsOpen (box U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, Or.inl rfl⟩

/-- For every open `U ⊆ X`, `QuasiLens.diamond U` is open in `QuasiLens X`. -/
theorem isOpen_diamond {U : Set X} (hU : IsOpen U) : IsOpen (diamond U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, Or.inr rfl⟩

/-- The projection `QuasiLens.toSmyth` into `SmythHyperspace X` is continuous. -/
theorem continuous_toSmyth : Continuous (toSmyth : QuasiLens X → SmythHyperspace X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl⟩
  exact isOpen_box hU

/-- The projection `QuasiLens.toHoare` into `HoareHyperspace X` is continuous. -/
theorem continuous_toHoare : Continuous (toHoare : QuasiLens X → HoareHyperspace X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl⟩
  exact isOpen_diamond hU

/-- Pairing `toSmyth` and `toHoare` embeds `QuasiLens X` into
`SmythHyperspace X × HoareHyperspace X`. -/
theorem toSmyth_toHoare_isEmbedding :
    Topology.IsEmbedding (fun q : QuasiLens X ↦ (q.toSmyth, q.toHoare)) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun q₁ q₂ h ↦ ?_⟩
  · exact continuous_iff_le_induced.mp (continuous_toSmyth.prodMk continuous_toHoare)
  · change induced (fun q : QuasiLens X ↦ (q.toSmyth, q.toHoare)) inferInstance ≤ generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro W ⟨U, hU, rfl | rfl⟩
    · exact ⟨smythBox U ×ˢ Set.univ, (isOpen_smythBox hU).prod isOpen_univ, by ext q; simp⟩
    · exact ⟨Set.univ ×ˢ hoareDiamond U, isOpen_univ.prod (isOpen_hoareDiamond hU),
        by ext q; simp⟩
  · exact QuasiLens.ext (congrArg (fun p ↦ p.1.carrier) h) (congrArg (fun p ↦ p.2.carrier) h)

/-- Specialization in `QuasiLens X` is characterized by `q₁.upper ⊆ q₂.upper` and
`q₂.lower ⊆ q₁.lower`. -/
theorem specializes_iff {q₁ q₂ : QuasiLens X} :
    q₁ ⤳ q₂ ↔ q₁.upper ⊆ q₂.upper ∧ q₂.lower ⊆ q₁.lower := by
  have hind := (toSmyth_toHoare_isEmbedding (X := X)).isInducing.specializes_iff
    (x := q₁) (y := q₂)
  have hS : q₁.toSmyth ⤳ q₂.toSmyth ↔ q₁.upper ⊆ q₂.upper :=
    UpperVietorisSpace.specializes_iff_subset (𝒢 := nonemptyCompactSaturateds X)
      (fun _ hK ↦ hK.2.stableUnderGeneralization)
  have hH : q₁.toHoare ⤳ q₂.toHoare ↔ q₂.lower ⊆ q₁.lower :=
    LowerVietorisSpace.specializes_iff_subset (𝒢 := {F : Set X | F.Nonempty ∧ IsClosed F})
      (fun _ hF ↦ hF.2)
  rw [← hind, specializes_prod, hS, hH]

/-- `QuasiLens X` is a $T_0$ space for every topological space `X`. -/
instance instT0Space : T0Space (QuasiLens X) :=
  toSmyth_toHoare_isEmbedding.t0Space

/-- The principal quasi-lens at `x : X`, given by `(nhdsKer {x}, closure {x})`. -/
@[expose]
def principal (x : X) : QuasiLens X where
  upper := nhdsKer ({x} : Set X)
  lower := closure ({x} : Set X)
  isCompactSaturated_upper := isCompactSaturated_nhdsKer_singleton x
  isClosed_lower := isClosed_closure
  inter_nonempty := ⟨x, subset_nhdsKer (mem_singleton x), subset_closure (mem_singleton x)⟩
  upper_subset_nhdsKer_inter :=
    nhdsKer_mono (singleton_subset_iff.mpr
      ⟨subset_nhdsKer (mem_singleton x), subset_closure (mem_singleton x)⟩)
  lower_subset_closure_inter_open _ _ hU :=
    closure_mono (singleton_subset_iff.mpr
      ⟨hU (subset_nhdsKer (mem_singleton x)), subset_closure (mem_singleton x)⟩)

/-- Definitional unfolding of `QuasiLens.principal`. -/
theorem principal_def (x : X) :
    (principal x).upper = nhdsKer ({x} : Set X) ∧ (principal x).lower = closure ({x} : Set X) :=
  ⟨rfl, rfl⟩

/-- The upper component of `QuasiLens.principal x` is `nhdsKer {x}`. -/
@[simp, grind =]
theorem upper_principal (x : X) : (principal x).upper = nhdsKer ({x} : Set X) :=
  rfl

/-- The lower component of `QuasiLens.principal x` is `closure {x}`. -/
@[simp, grind =]
theorem lower_principal (x : X) : (principal x).lower = closure ({x} : Set X) :=
  rfl

/-- The principal quasi-lens map `x ↦ QuasiLens.principal x` is continuous. -/
theorem continuous_principal : Continuous (principal : X → QuasiLens X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl | rfl⟩
  · have hpre : (principal : X → QuasiLens X) ⁻¹' box U = U := by
      ext x
      simp [hU.nhdsKer_subset]
    rw [hpre]
    exact hU
  · have hpre : (principal : X → QuasiLens X) ⁻¹' diamond U = U := by
      ext x
      simp [closure_inter_open_nonempty_iff hU]
    rw [hpre]
    exact hU

end Basic

section Map

/-- Continuous pushforward `C(QuasiLens X, QuasiLens Y)` along `f : C(X, Y)`, sending
`(Q, C)` to `(nhdsKer (f '' Q), closure (f '' C))`. -/
@[expose]
def map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(QuasiLens X, QuasiLens Y) where
  toFun q :=
    { upper := nhdsKer (f '' q.upper)
      lower := closure (f '' q.lower)
      isCompactSaturated_upper := q.isCompactSaturated_upper.nhdsKer_image f.continuous
      isClosed_lower := isClosed_closure
      inter_nonempty :=
        let ⟨x, hx⟩ := q.inter_nonempty
        ⟨f x, subset_nhdsKer (mem_image_of_mem f hx.1), subset_closure (mem_image_of_mem f hx.2)⟩
      upper_subset_nhdsKer_inter := by
        refine PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization ?_
          (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer _)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨w, hw, hxw⟩ := mem_nhdsKer_iff_specializes.mp (q.upper_subset_nhdsKer_inter hx)
        exact mem_nhdsKer_iff_specializes.mpr ⟨f w,
          ⟨subset_nhdsKer (mem_image_of_mem f hw.1), subset_closure (mem_image_of_mem f hw.2)⟩,
          hxw.map f.continuous⟩
      lower_subset_closure_inter_open := fun V hV hsub ↦ by
        have hqU : q.upper ⊆ f ⁻¹' V := image_subset_iff.mp (subset_nhdsKer.trans hsub)
        have hlow : q.lower ⊆ closure ((f ⁻¹' V) ∩ q.lower) :=
          q.lower_subset_closure_inter_open (f ⁻¹' V) (hV.preimage f.continuous) hqU
        refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨x, hx, rfl⟩
        have hfx : f x ∈ closure (f '' ((f ⁻¹' V) ∩ q.lower)) :=
          image_closure_subset_closure_image f.continuous (mem_image_of_mem f (hlow hx))
        refine closure_mono ?_ hfx
        rintro _ ⟨w, ⟨hwV, hwl⟩, rfl⟩
        exact ⟨hwV, subset_closure (mem_image_of_mem f hwl)⟩ }
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl | rfl⟩
    · convert isOpen_box (hV.preimage f.continuous)
      ext q
      simp only [mem_preimage, mem_box_iff]
      exact ⟨fun h ↦ image_subset_iff.mp (subset_nhdsKer.trans h),
        fun h ↦ nhdsKer_minimal (image_subset_iff.mpr h) hV⟩
    · convert isOpen_diamond (hV.preimage f.continuous)
      ext q
      simp only [mem_preimage, mem_diamond_iff, closure_inter_open_nonempty_iff hV]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxV⟩ ↦ ⟨x, hx, hxV⟩,
        fun ⟨x, hx, hxV⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxV⟩⟩

/-- Definitional unfolding of `QuasiLens.map`. -/
theorem map_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (q : QuasiLens X) :
    (map f q).upper = nhdsKer (f '' q.upper) ∧ (map f q).lower = closure (f '' q.lower) :=
  ⟨rfl, rfl⟩

/-- The upper component of `QuasiLens.map f q` is `nhdsKer (f '' q.upper)`. -/
@[simp, grind =]
theorem upper_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (q : QuasiLens X) :
    (map f q).upper = nhdsKer (f '' q.upper) :=
  rfl

/-- The lower component of `QuasiLens.map f q` is `closure (f '' q.lower)`. -/
@[simp, grind =]
theorem lower_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (q : QuasiLens X) :
    (map f q).lower = closure (f '' q.lower) :=
  rfl

/-- Preimage of `QuasiLens.box V` under `QuasiLens.map f` for open `V ⊆ Y`. -/
theorem preimage_map_box {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {V : Set Y} (hV : IsOpen V) :
    map f ⁻¹' box V = box (f ⁻¹' V) := by
  ext q
  simp only [mem_preimage, mem_box_iff, upper_map]
  exact ⟨fun h ↦ image_subset_iff.mp (subset_nhdsKer.trans h),
    fun h ↦ nhdsKer_minimal (image_subset_iff.mpr h) hV⟩

/-- Preimage of `QuasiLens.diamond V` under `QuasiLens.map f` for open `V ⊆ Y`. -/
theorem preimage_map_diamond {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {V : Set Y} (hV : IsOpen V) :
    map f ⁻¹' diamond V = diamond (f ⁻¹' V) := by
  ext q
  simp only [mem_preimage, mem_diamond_iff, lower_map, closure_inter_open_nonempty_iff hV]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxV⟩ ↦ ⟨x, hx, hxV⟩,
    fun ⟨x, hx, hxV⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxV⟩⟩

/-- `QuasiLens.map` preserves the identity continuous map. -/
@[simp, grind =]
theorem map_id (X : Type*) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (QuasiLens X) := by
  refine ContinuousMap.ext fun q ↦ QuasiLens.ext ?_ ?_
  · rw [upper_map, ContinuousMap.coe_id, nhdsKer_image_eq_self q.isCompactSaturated_upper]
    rfl
  · rw [lower_map, ContinuousMap.coe_id, image_id, q.isClosed_lower.closure_eq]
    rfl

/-- `QuasiLens.map` preserves composition of continuous maps. -/
theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = (map g).comp (map f) := by
  refine ContinuousMap.ext fun q ↦ QuasiLens.ext ?_ ?_
  · rw [upper_map, ContinuousMap.comp_apply, upper_map, upper_map,
      nhdsKer_image_comp g f q.isCompactSaturated_upper]
  · rw [lower_map, ContinuousMap.comp_apply, lower_map, lower_map,
      closure_image_comp g f q.lower]

/-- Pushforward sends `QuasiLens.principal x` to `QuasiLens.principal (f x)`. -/
@[simp, grind =]
theorem map_principal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    map f (principal x) = principal (f x) := by
  refine QuasiLens.ext ?_ ?_
  · simp only [upper_map, upper_principal]
    refine Subset.antisymm ?_ (nhdsKer_mono (singleton_subset_iff.mpr
      (mem_image_of_mem f (subset_nhdsKer (mem_singleton x)))))
    refine PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization (fun y hy ↦ ?_)
      (isCompactSaturated_nhdsKer_singleton (f x)).stableUnderGeneralization
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨w, hw, hzw⟩ := mem_nhdsKer_iff_specializes.mp hz
    rw [mem_singleton_iff] at hw
    exact mem_nhdsKer_iff_specializes.mpr ⟨f x, mem_singleton (f x), (hw ▸ hzw).map f.continuous⟩
  · simp only [lower_map, lower_principal]
    refine Subset.antisymm ?_ (closure_mono (singleton_subset_iff.mpr
      (mem_image_of_mem f (subset_closure (mem_singleton x)))))
    have himg : f '' closure ({x} : Set X) ⊆ closure ({f x} : Set Y) := by
      simpa [image_singleton] using image_closure_subset_closure_image f.continuous (s := {x})
    exact closure_minimal himg isClosed_closure

end Map

/-! ### 2. Embedding of Quasi-Lenses into $\mathbf{A}$-Valuations -/

section Valuation

private lemma exists_upperBound_finset_directed {α : Type*} [Preorder α] {d : Set α}
    (hdne : d.Nonempty) (hddir : DirectedOn (· ≤ ·) d) (t : Finset d) :
    ∃ U₀ ∈ d, ∀ U ∈ t, (U : α) ≤ U₀ := by
  let inst := Classical.propDecidable
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨U₀, hU₀⟩ := hdne
    exact ⟨U₀, hU₀, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | insert a s _ ih =>
    obtain ⟨U₁, hU₁, hs⟩ := ih
    obtain ⟨U₀, hU₀, ha₀, h₁₀⟩ := hddir a.1 a.2 U₁ hU₁
    refine ⟨U₀, hU₀, fun U hUmem ↦ ?_⟩
    rcases Finset.mem_insert.mp hUmem with rfl | hUs
    · exact ha₀
    · exact (hs U hUs).trans h₁₀

/-- The canonical embedding `C(QuasiLens X, AValuation X)` sending `q` to the $\mathbf{A}$-valuation
mapping `U` to `.one` if `q.upper ⊆ U`, `.mid` if `q.lower ∩ U` is nonempty, and `.zero`
otherwise. -/
@[expose]
noncomputable def toAValuation {X : Type*} [TopologicalSpace X] :
    C(QuasiLens X, AValuation X) where
  toFun q :=
    let inst := Classical.propDecidable
    let eval : Opens X → ThreePointChain := fun U ↦
      if q.upper ⊆ (U : Set X) then .one
      else if (q.lower ∩ (U : Set X)).Nonempty then .mid else .zero
    { toFun := eval
      map_bot' := by
        have hup : ¬ (q.upper ⊆ ((⊥ : Opens X) : Set X)) := by
          intro h
          obtain ⟨x, hx⟩ := q.upper_nonempty
          exact (h hx : x ∈ (⊥ : Opens X))
        have hlow : ¬ (q.lower ∩ ((⊥ : Opens X) : Set X)).Nonempty := by
          rintro ⟨x, -, hx⟩
          exact hx
        dsimp only [eval]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hup),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlow)]
      map_top' := by
        dsimp only [eval]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd (subset_univ q.upper) h)
      scottContinuous' := by
        intro d hdne hddir W hW
        have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
        have hmono : ∀ {U V : Opens X}, U ≤ V → eval U ≤ eval V := by
          intro U V hUV
          dsimp only [eval]
          split_ifs with hU₁ hV₁ hV₂ hU₂ hV₁' hV₂'
          · exact le_rfl
          · exact absurd (hU₁.trans hUV) hV₁
          · exact absurd (hU₁.trans hUV) hV₁
          · exact le_top
          · exact le_rfl
          · exact absurd (hU₂.mono (inter_subset_inter_right q.lower hUV)) hV₂'
          · exact bot_le
          · exact bot_le
          · exact bot_le
        refine ⟨?_, ?_⟩
        · rintro _ ⟨U, hUd, rfl⟩
          exact hmono (hW.1 hUd)
        · intro b hb
          dsimp only [eval]
          split_ifs with hW₁ hW₂
          · have hcov : q.upper ⊆ ⋃ U : d, (U.1 : Set X) := by
              intro x hx
              have hxW : x ∈ (sSup d : Opens X) := hWeq ▸ hW₁ hx
              rw [Opens.mem_sSup] at hxW
              obtain ⟨U, hUd, hxU⟩ := hxW
              exact mem_iUnion.mpr ⟨⟨U, hUd⟩, hxU⟩
            obtain ⟨t, ht⟩ := q.isCompactSaturated_upper.isCompact.elim_finite_subcover
              (fun U : d ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov
            obtain ⟨U₀, hU₀d, hU₀⟩ := exists_upperBound_finset_directed hdne hddir t
            have hqU₀ : q.upper ⊆ (U₀ : Set X) := by
              intro x hx
              obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht hx)
              exact hU₀ U hUt hxU
            have hmem : ThreePointChain.one ∈ eval '' d := ⟨U₀, hU₀d, by simp [eval, hqU₀]⟩
            exact hb hmem
          · obtain ⟨x, hxl, hxW⟩ := hW₂
            have hxSup : x ∈ (sSup d : Opens X) := hWeq ▸ hxW
            rw [Opens.mem_sSup] at hxSup
            obtain ⟨U₀, hU₀d, hxU₀⟩ := hxSup
            have hneU₀ : (q.lower ∩ (U₀ : Set X)).Nonempty := ⟨x, hxl, hxU₀⟩
            have hleU₀ : ThreePointChain.mid ≤ eval U₀ := by
              dsimp only [eval]
              split_ifs with hqU₀
              · exact ThreePointChain.mid_lt_one.le
              · exact le_rfl
            exact hleU₀.trans (hb ⟨U₀, hU₀d, rfl⟩)
          · exact bot_le
      map_sup_of_eq_zero' := by
        intro U V hU
        dsimp only [eval] at hU ⊢
        have hnot_up : ¬ (q.upper ⊆ (U : Set X)) := by
          intro h
          simp [h] at hU
        have hnot_low : ¬ (q.lower ∩ (U : Set X)).Nonempty := by
          intro h
          simp [hnot_up, h] at hU
        have hup_iff : q.upper ⊆ ((U ⊔ V : Opens X) : Set X) ↔ q.upper ⊆ (V : Set X) := by
          refine ⟨fun h x hx ↦ ?_, fun h ↦ h.trans subset_union_right⟩
          obtain ⟨y, hy, hxy⟩ := mem_nhdsKer_iff_specializes.mp (q.upper_subset_nhdsKer_inter hx)
          rcases h hy.1 with hyU | hyV
          · exact False.elim (hnot_low ⟨y, hy.2, hyU⟩)
          · exact hxy.mem_open V.isOpen hyV
        have hlow_iff : (q.lower ∩ ((U ⊔ V : Opens X) : Set X)).Nonempty ↔
            (q.lower ∩ (V : Set X)).Nonempty := by
          change (q.lower ∩ ((U : Set X) ∪ (V : Set X))).Nonempty ↔ (q.lower ∩ (V : Set X)).Nonempty
          rw [inter_union_distrib_left, union_nonempty]
          refine ⟨fun h ↦ h.elim (fun h' ↦ False.elim (hnot_low h')) id, Or.inr⟩
        simp only [hup_iff, hlow_iff]
      map_inf_of_eq_one' := by
        intro U V hU
        dsimp only [eval] at hU ⊢
        have hqU : q.upper ⊆ (U : Set X) := by
          by_contra hnot
          have hne : (if q.upper ⊆ (U : Set X) then ThreePointChain.one
              else if (q.lower ∩ (U : Set X)).Nonempty then .mid else .zero) ≠ .one := by
            split_ifs
            · exact ThreePointChain.mid_lt_one.ne
            · exact ThreePointChain.zero_lt_one.ne
          exact hne hU
        have hup_iff : q.upper ⊆ ((U ⊓ V : Opens X) : Set X) ↔ q.upper ⊆ (V : Set X) := by
          change q.upper ⊆ (U : Set X) ∩ (V : Set X) ↔ q.upper ⊆ (V : Set X)
          exact ⟨fun h ↦ h.trans inter_subset_right, fun h ↦ subset_inter hqU h⟩
        have hlow_iff : (q.lower ∩ ((U ⊓ V : Opens X) : Set X)).Nonempty ↔
            (q.lower ∩ (V : Set X)).Nonempty := by
          refine ⟨fun ⟨x, hxl, _, hxV⟩ ↦ ⟨x, hxl, hxV⟩, fun ⟨x, hxl, hxV⟩ ↦ ?_⟩
          have hxcl : x ∈ closure ((U : Set X) ∩ q.lower) :=
            q.lower_subset_closure_inter_open (U : Set X) U.isOpen hqU hxl
          obtain ⟨y, hyV, hyU, hyl⟩ := mem_closure_iff.mp hxcl (V : Set X) V.isOpen hxV
          exact ⟨y, hyl, hyU, hyV⟩
        simp only [hup_iff, hlow_iff] }
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, hU, rfl | rfl⟩
    · convert isOpen_box hU
      ext q
      let inst := Classical.propDecidable
      rw [mem_preimage, AValuation.mem_box_of_isOpen_iff hU, mem_box_iff]
      change (if q.upper ⊆ ((⟨U, hU⟩ : Opens X) : Set X) then ThreePointChain.one
        else if (q.lower ∩ ((⟨U, hU⟩ : Opens X) : Set X)).Nonempty then .mid else .zero) = .one ↔
        q.upper ⊆ U
      rw [Opens.coe_mk]
      split_ifs with h <;> simp [h]
    · convert isOpen_diamond hU
      ext q
      let inst := Classical.propDecidable
      rw [mem_preimage, AValuation.mem_diamond_of_isOpen_iff hU, mem_diamond_iff]
      change ThreePointChain.mid ≤
        (if q.upper ⊆ ((⟨U, hU⟩ : Opens X) : Set X) then ThreePointChain.one
        else if (q.lower ∩ ((⟨U, hU⟩ : Opens X) : Set X)).Nonempty then .mid else .zero) ↔
        (q.lower ∩ U).Nonempty
      rw [Opens.coe_mk]
      split_ifs with h1 h2
      · refine ⟨fun _ ↦ ?_, fun _ ↦ ThreePointChain.mid_lt_one.le⟩
        obtain ⟨x, hxU, hxl⟩ := q.inter_nonempty
        exact ⟨x, hxl, h1 hxU⟩
      · simp [h2]
      · simp [h2]

/-- Definitional formula for `QuasiLens.toAValuation`. -/
theorem toAValuation_def {X : Type*} [TopologicalSpace X] (q : QuasiLens X) :
    ⇑(toAValuation q) = fun U : Opens X ↦
      @ite _ (q.upper ⊆ (U : Set X)) (Classical.propDecidable _) .one
        (@ite _ (q.lower ∩ (U : Set X)).Nonempty (Classical.propDecidable _) .mid .zero) :=
  rfl

/-- Evaluation of `QuasiLens.toAValuation q` on an open set `U : Opens X`. -/
@[simp, grind =]
theorem toAValuation_apply {X : Type*} [TopologicalSpace X] (q : QuasiLens X) (U : Opens X) :
    toAValuation q U =
      @ite _ (q.upper ⊆ (U : Set X)) (Classical.propDecidable _) .one
        (@ite _ (q.lower ∩ (U : Set X)).Nonempty (Classical.propDecidable _) .mid .zero) :=
  rfl

private lemma preimage_toAValuation_box {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) :
    (toAValuation : QuasiLens X → AValuation X) ⁻¹' AValuation.box U = box U := by
  ext q
  let inst := Classical.propDecidable
  rw [mem_preimage, AValuation.mem_box_of_isOpen_iff hU, mem_box_iff, toAValuation_apply,
    Opens.coe_mk]
  split_ifs with h <;> simp [h]

private lemma preimage_toAValuation_diamond {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) :
    (toAValuation : QuasiLens X → AValuation X) ⁻¹' AValuation.diamond U = diamond U := by
  ext q
  let inst := Classical.propDecidable
  rw [mem_preimage, AValuation.mem_diamond_of_isOpen_iff hU, mem_diamond_iff, toAValuation_apply,
    Opens.coe_mk]
  split_ifs with h1 h2
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ThreePointChain.mid_lt_one.le⟩
    obtain ⟨x, hxU, hxl⟩ := q.inter_nonempty
    exact ⟨x, hxl, h1 hxU⟩
  · simp [h2]
  · simp [h2]

private lemma upper_subset_of_toAValuation_eq {X : Type*} [TopologicalSpace X]
    {q₁ q₂ : QuasiLens X} (h : toAValuation q₁ = toAValuation q₂) :
    q₁.upper ⊆ q₂.upper := by
  intro x hx₁
  by_contra hx₂
  have hUo : IsOpen (closure ({x} : Set X))ᶜ := isClosed_closure.isOpen_compl
  have hq₂U : q₂.upper ⊆ (closure ({x} : Set X))ᶜ := by
    intro y hy₂ hycl
    exact hx₂ (q₂.isCompactSaturated_upper.stableUnderGeneralization
      (specializes_iff_mem_closure.mpr hycl) hy₂)
  have hmem₂ : toAValuation q₂ ∈ AValuation.box (closure ({x} : Set X))ᶜ := by
    rw [← mem_preimage, preimage_toAValuation_box hUo]
    exact hq₂U
  have hmem₁ : toAValuation q₁ ∈ AValuation.box (closure ({x} : Set X))ᶜ := h ▸ hmem₂
  rw [← mem_preimage, preimage_toAValuation_box hUo] at hmem₁
  exact hmem₁ hx₁ (subset_closure (mem_singleton x))

private lemma lower_subset_of_toAValuation_eq {X : Type*} [TopologicalSpace X]
    {q₁ q₂ : QuasiLens X} (h : toAValuation q₁ = toAValuation q₂) :
    q₁.lower ⊆ q₂.lower := by
  intro x hx₁
  by_contra hx₂
  have hUo : IsOpen q₂.lowerᶜ := q₂.isClosed_lower.isOpen_compl
  have hmem₁ : toAValuation q₁ ∈ AValuation.diamond q₂.lowerᶜ := by
    rw [← mem_preimage, preimage_toAValuation_diamond hUo]
    exact ⟨x, hx₁, hx₂⟩
  have hmem₂ : toAValuation q₂ ∈ AValuation.diamond q₂.lowerᶜ := h ▸ hmem₁
  rw [← mem_preimage, preimage_toAValuation_diamond hUo] at hmem₂
  obtain ⟨y, hy₂, hyc⟩ := hmem₂
  exact hyc hy₂

/-- `QuasiLens.toAValuation` is a topological embedding of `QuasiLens X` into `AValuation X`. -/
theorem isEmbedding_toAValuation {X : Type*} [TopologicalSpace X] :
    Topology.IsEmbedding (toAValuation : QuasiLens X → AValuation X) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun q₁ q₂ h ↦ ?_⟩
  · exact continuous_iff_le_induced.mp toAValuation.continuous
  · change induced (fun q : QuasiLens X ↦ toAValuation q) inferInstance ≤ generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro W ⟨U, hU, rfl | rfl⟩
    · rw [← preimage_toAValuation_box hU]
      exact ⟨AValuation.box U, AValuation.isOpen_box hU, rfl⟩
    · rw [← preimage_toAValuation_diamond hU]
      exact ⟨AValuation.diamond U, AValuation.isOpen_diamond hU, rfl⟩
  · exact QuasiLens.ext
      (Subset.antisymm (upper_subset_of_toAValuation_eq h) (upper_subset_of_toAValuation_eq h.symm))
      (Subset.antisymm (lower_subset_of_toAValuation_eq h) (lower_subset_of_toAValuation_eq h.symm))

/-- Naturality of `QuasiLens.toAValuation` with respect to continuous maps. -/
theorem toAValuation_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (AValuation.map f).comp toAValuation = toAValuation.comp (QuasiLens.map f) := by
  ext q V
  have hup : (q.upper ⊆ ((Opens.comap f V : Opens X) : Set X)) ↔
      (nhdsKer (f '' q.upper) ⊆ (V : Set Y)) := by
    rw [Opens.coe_comap]
    exact ⟨fun h ↦ nhdsKer_minimal (image_subset_iff.mpr h) V.isOpen,
      fun h ↦ image_subset_iff.mp (subset_nhdsKer.trans h)⟩
  have hlow : (q.lower ∩ ((Opens.comap f V : Opens X) : Set X)).Nonempty ↔
      (closure (f '' q.lower) ∩ (V : Set Y)).Nonempty := by
    rw [Opens.coe_comap, closure_inter_open_nonempty_iff V.isOpen]
    exact ⟨fun ⟨x, hx, hxV⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxV⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxV⟩ ↦ ⟨x, hx, hxV⟩⟩
  simp only [ContinuousMap.comp_apply, AValuation.map_apply, toAValuation_apply,
    upper_map, lower_map]
  let inst := Classical.propDecidable
  exact ite_congr (propext hup) (fun _ ↦ rfl)
    (fun _ ↦ ite_congr (propext hlow) (fun _ ↦ rfl) (fun _ ↦ rfl))

end Valuation

end QuasiLens

end TopologicalSpace

namespace TopCat

/-- The quasi-lens endofunctor on $\mathbf{Top}$ sending $X$ to `TopologicalSpace.QuasiLens X`. -/
@[expose]
def quasiLensFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.QuasiLens X)
  map f := TopCat.ofHom (TopologicalSpace.QuasiLens.map f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.QuasiLens.map_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.QuasiLens.map_comp g.hom f.hom)

/-- Definitional formula for `TopCat.quasiLensFunctor`. -/
theorem quasiLensFunctor_def :
    quasiLensFunctor =
      { obj := fun X ↦ TopCat.of (TopologicalSpace.QuasiLens X)
        map := fun f ↦ TopCat.ofHom (TopologicalSpace.QuasiLens.map f.hom)
        map_id := fun X ↦ TopCat.hom_ext (TopologicalSpace.QuasiLens.map_id X)
        map_comp := fun f g ↦ TopCat.hom_ext (TopologicalSpace.QuasiLens.map_comp g.hom f.hom) } :=
  rfl

/-- Object action of `TopCat.quasiLensFunctor`. -/
@[grind =]
theorem quasiLensFunctor_obj (X : TopCat.{u}) :
    quasiLensFunctor.obj X = TopCat.of (TopologicalSpace.QuasiLens X) :=
  rfl

/-- Morphism action of `TopCat.quasiLensFunctor`. -/
@[simp, grind =]
theorem quasiLensFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (q : TopologicalSpace.QuasiLens X) :
    quasiLensFunctor.map f q = TopologicalSpace.QuasiLens.map f.hom q :=
  rfl

end TopCat

namespace TopologicalSpace

/-! ### 3. Plotkin Lenses and the Plotkin Powerdomain Functor -/

/-- A *Plotkin lens* on a topological space $X$ is a nonempty subset $L \subseteq X$ expressible
as $L = K \cap F$ for some compact saturated subset $K \subseteq X$ and closed subset
$F \subseteq X$. -/
structure PlotkinLens (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Witness that `carrier` is nonempty. -/
  nonempty : carrier.Nonempty
  /-- Witness that `carrier = K ∩ F` for some compact saturated `K` and closed `F`. -/
  exists_compactSaturated_closed :
    ∃ K F : Set X, IsCompactSaturated K ∧ IsClosed F ∧ carrier = K ∩ F

namespace PlotkinLens

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The carrier projection `PlotkinLens.carrier` is injective. -/
theorem carrier_injective : Function.Injective (carrier : PlotkinLens X → Set X) := by
  rintro ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩ h
  cases h
  rfl

instance instSetLike : SetLike (PlotkinLens X) X where
  coe := PlotkinLens.carrier
  coe_injective := carrier_injective

instance instPartialOrder : PartialOrder (PlotkinLens X) :=
  fast_instance% .ofSetLike (PlotkinLens X)

instance instCanLift :
    CanLift (Set X) (PlotkinLens X) (↑)
      (fun s ↦ s.Nonempty ∧ ∃ K F : Set X, IsCompactSaturated K ∧ IsClosed F ∧ s = K ∩ F) where
  prf s hs := ⟨⟨s, hs.1, hs.2⟩, rfl⟩

/-- Coercion from `PlotkinLens X` to `Set X` applied to `mk`. -/
@[simp, grind =]
theorem coe_mk (s : Set X) (hne : s.Nonempty)
    (hKF : ∃ K F : Set X, IsCompactSaturated K ∧ IsClosed F ∧ s = K ∩ F) :
    ((⟨s, hne, hKF⟩ : PlotkinLens X) : Set X) = s :=
  rfl

/-- Membership in `PlotkinLens.mk s hne hKF`. -/
@[simp, grind =]
theorem mem_mk {s : Set X} {hne : s.Nonempty}
    {hKF : ∃ K F : Set X, IsCompactSaturated K ∧ IsClosed F ∧ s = K ∩ F} {x : X} :
    x ∈ (⟨s, hne, hKF⟩ : PlotkinLens X) ↔ x ∈ s :=
  Iff.rfl

/-- `L.carrier` equals the coercion `(L : Set X)`. -/
@[simp]
theorem carrier_eq_coe (L : PlotkinLens X) : L.carrier = (L : Set X) :=
  rfl

/-- Reconstructing `PlotkinLens.mk` from `(L : Set X)` yields `L`. -/
@[simp]
theorem mk_coe (L : PlotkinLens X) :
    (⟨(L : Set X), L.nonempty, L.exists_compactSaturated_closed⟩ : PlotkinLens X) = L :=
  rfl

/-- Coercion `(↑) : PlotkinLens X → Set X` is injective. -/
theorem coe_injective : Function.Injective ((↑) : PlotkinLens X → Set X) :=
  carrier_injective

/-- Extensionality for `PlotkinLens X` in terms of set coercions. -/
@[ext]
theorem ext_coe {L₁ L₂ : PlotkinLens X} (h : (L₁ : Set X) = L₂) : L₁ = L₂ :=
  SetLike.ext' h

/-- Every Plotkin lens has nonempty underlying set. -/
protected theorem nonempty' (L : PlotkinLens X) : (L : Set X).Nonempty :=
  L.nonempty

/-- Every Plotkin lens is compact. -/
protected theorem isCompact (L : PlotkinLens X) : IsCompact (L : Set X) := by
  obtain ⟨K, F, hK, hF, hEq⟩ := L.exists_compactSaturated_closed
  change IsCompact L.carrier
  rw [hEq]
  exact hK.isCompact.inter_right hF

/-- Every Plotkin lens equals `nhdsKer L ∩ closure L`. -/
theorem nhdsKer_inter_closure_eq (L : PlotkinLens X) :
    nhdsKer (L : Set X) ∩ closure (L : Set X) = L := by
  obtain ⟨K, F, hK, hF, hEq⟩ := L.exists_compactSaturated_closed
  change nhdsKer L.carrier ∩ closure L.carrier = L.carrier
  refine Subset.antisymm ?_ (subset_inter subset_nhdsKer subset_closure)
  have hker : nhdsKer L.carrier ⊆ K :=
    PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization (hEq ▸ inter_subset_left)
      hK.stableUnderGeneralization
  have hcl : closure L.carrier ⊆ F :=
    closure_minimal (hEq ▸ inter_subset_right) hF
  exact (inter_subset_inter hker hcl).trans hEq.symm.subset

/-- The principal Plotkin lens at `x : X`, given by `nhdsKer {x} ∩ closure {x}`. -/
@[expose]
def principal (x : X) : PlotkinLens X where
  carrier := nhdsKer ({x} : Set X) ∩ closure ({x} : Set X)
  nonempty := ⟨x, subset_nhdsKer (mem_singleton x), subset_closure (mem_singleton x)⟩
  exists_compactSaturated_closed :=
    ⟨nhdsKer ({x} : Set X), closure ({x} : Set X),
      isCompactSaturated_nhdsKer_singleton x, isClosed_closure, rfl⟩

/-- Definitional unfolding of `PlotkinLens.principal`. -/
theorem principal_def (x : X) :
    ((principal x : PlotkinLens X) : Set X) = nhdsKer ({x} : Set X) ∩ closure ({x} : Set X) :=
  rfl

/-- Underlying set of `PlotkinLens.principal x`. -/
@[simp, grind =]
theorem coe_principal (x : X) :
    ((principal x : PlotkinLens X) : Set X) = nhdsKer ({x} : Set X) ∩ closure ({x} : Set X) :=
  rfl

/-- In a $T_0$ space, `nhdsKer {x} ∩ closure {x}` collapses to the singleton `{x}`. -/
@[simp]
theorem nhdsKer_singleton_inter_closure_singleton [T0Space X] (x : X) :
    nhdsKer ({x} : Set X) ∩ closure ({x} : Set X) = {x} := by
  ext y
  rw [mem_inter_iff, mem_nhdsKer_singleton, ← specializes_iff_mem_closure,
    ← inseparable_iff_specializes_and, inseparable_iff_eq, mem_singleton_iff]

/-- In a $T_0$ space, the underlying set of `PlotkinLens.principal x` is `{x}`. -/
theorem coe_principal_of_t0Space [T0Space X] (x : X) :
    ((principal x : PlotkinLens X) : Set X) = {x} := by
  simp

/-- The upper Vietoris subbasic box $\Box U = \{L \mid L \subseteq U\}$ in `PlotkinLens X`. -/
@[expose]
def box (U : Set X) : Set (PlotkinLens X) :=
  {L | (L : Set X) ⊆ U}

/-- Definitional unfolding of `PlotkinLens.box`. -/
theorem box_def (U : Set X) : box U = {L : PlotkinLens X | (L : Set X) ⊆ U} :=
  rfl

/-- Membership characterization for `PlotkinLens.box`. -/
@[simp, grind =]
theorem mem_box_iff {U : Set X} {L : PlotkinLens X} : L ∈ box U ↔ (L : Set X) ⊆ U :=
  Iff.rfl

/-- The lower Vietoris subbasic diamond $\Diamond U = \{L \mid (L \cap U) \neq \emptyset\}$ in
`PlotkinLens X`. -/
@[expose]
def diamond (U : Set X) : Set (PlotkinLens X) :=
  {L | ((L : Set X) ∩ U).Nonempty}

/-- Definitional unfolding of `PlotkinLens.diamond`. -/
theorem diamond_def (U : Set X) :
    diamond U = {L : PlotkinLens X | ((L : Set X) ∩ U).Nonempty} :=
  rfl

/-- Membership characterization for `PlotkinLens.diamond`. -/
@[simp, grind =]
theorem mem_diamond_iff {U : Set X} {L : PlotkinLens X} :
    L ∈ diamond U ↔ ((L : Set X) ∩ U).Nonempty :=
  Iff.rfl

/-- The Vietoris topology on `PlotkinLens X`, generated by `box U` and `diamond U` for open subsets
`U ⊆ X`. -/
instance instTopologicalSpace : TopologicalSpace (PlotkinLens X) :=
  generateFrom {W | ∃ U : Set X, IsOpen U ∧ (W = box U ∨ W = diamond U)}

/-- For every open `U ⊆ X`, `PlotkinLens.box U` is open in `PlotkinLens X`. -/
theorem isOpen_box {U : Set X} (hU : IsOpen U) : IsOpen (box U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, Or.inl rfl⟩

/-- For every open `U ⊆ X`, `PlotkinLens.diamond U` is open in `PlotkinLens X`. -/
theorem isOpen_diamond {U : Set X} (hU : IsOpen U) : IsOpen (diamond U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, Or.inr rfl⟩

/-- The canonical embedding `C(PlotkinLens X, QuasiLens X)` sending `L` to
`(nhdsKer L, closure L)`. -/
@[expose]
def toQuasiLens : C(PlotkinLens X, QuasiLens X) where
  toFun L :=
    { upper := nhdsKer (L : Set X)
      lower := closure (L : Set X)
      isCompactSaturated_upper := L.isCompact.isCompactSaturated_nhdsKer
      isClosed_lower := isClosed_closure
      inter_nonempty := by
        rw [L.nhdsKer_inter_closure_eq]
        exact L.nonempty
      upper_subset_nhdsKer_inter := by
        rw [L.nhdsKer_inter_closure_eq]
      lower_subset_closure_inter_open := fun U _ hsub ↦
        closure_mono (subset_inter (subset_nhdsKer.trans hsub) subset_closure) }
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, hU, rfl | rfl⟩
    · convert isOpen_box hU
      ext L
      simp only [mem_preimage, QuasiLens.mem_box_iff, mem_box_iff]
      exact ⟨fun h ↦ subset_nhdsKer.trans h, fun h ↦ nhdsKer_minimal h hU⟩
    · convert isOpen_diamond hU
      ext L
      simp only [mem_preimage, QuasiLens.mem_diamond_iff, mem_diamond_iff,
        closure_inter_open_nonempty_iff hU]

/-- Definitional formula for `PlotkinLens.toQuasiLens`. -/
theorem toQuasiLens_def (L : PlotkinLens X) :
    (toQuasiLens L).upper = nhdsKer (L : Set X) ∧ (toQuasiLens L).lower = closure (L : Set X) :=
  ⟨rfl, rfl⟩

/-- The upper component of `L.toQuasiLens` is `nhdsKer L`. -/
@[simp, grind =]
theorem upper_toQuasiLens (L : PlotkinLens X) :
    (toQuasiLens L).upper = nhdsKer (L : Set X) :=
  rfl

/-- The lower component of `L.toQuasiLens` is `closure L`. -/
@[simp, grind =]
theorem lower_toQuasiLens (L : PlotkinLens X) :
    (toQuasiLens L).lower = closure (L : Set X) :=
  rfl

private lemma preimage_toQuasiLens_box {U : Set X} (hU : IsOpen U) :
    (toQuasiLens : PlotkinLens X → QuasiLens X) ⁻¹' QuasiLens.box U = box U := by
  ext L
  simp only [mem_preimage, QuasiLens.mem_box_iff, mem_box_iff, upper_toQuasiLens]
  exact ⟨fun h ↦ subset_nhdsKer.trans h, fun h ↦ nhdsKer_minimal h hU⟩

private lemma preimage_toQuasiLens_diamond {U : Set X} (hU : IsOpen U) :
    (toQuasiLens : PlotkinLens X → QuasiLens X) ⁻¹' QuasiLens.diamond U = diamond U := by
  ext L
  simp only [mem_preimage, QuasiLens.mem_diamond_iff, mem_diamond_iff, lower_toQuasiLens,
    closure_inter_open_nonempty_iff hU]

/-- `PlotkinLens.toQuasiLens` sends `PlotkinLens.principal x` to `QuasiLens.principal x`. -/
@[simp]
theorem toQuasiLens_principal (x : X) :
    toQuasiLens (principal x) = QuasiLens.principal x := by
  refine QuasiLens.ext ?_ ?_
  · simp only [upper_toQuasiLens, coe_principal, QuasiLens.upper_principal]
    exact Subset.antisymm
      (PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization inter_subset_left
        (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer _))
      (nhdsKer_mono (singleton_subset_iff.mpr
        ⟨subset_nhdsKer (mem_singleton x), subset_closure (mem_singleton x)⟩))
  · simp only [lower_toQuasiLens, coe_principal, QuasiLens.lower_principal]
    exact Subset.antisymm
      (closure_minimal inter_subset_right isClosed_closure)
      (closure_mono (singleton_subset_iff.mpr
        ⟨subset_nhdsKer (mem_singleton x), subset_closure (mem_singleton x)⟩))

/-- `PlotkinLens.toQuasiLens` is a topological embedding into `QuasiLens X`. -/
theorem isEmbedding_toQuasiLens :
    Topology.IsEmbedding (toQuasiLens : PlotkinLens X → QuasiLens X) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun L₁ L₂ h ↦ ?_⟩
  · exact continuous_iff_le_induced.mp toQuasiLens.continuous
  · change induced (fun L : PlotkinLens X ↦ toQuasiLens L) inferInstance ≤ generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro W ⟨U, hU, rfl | rfl⟩
    · rw [← preimage_toQuasiLens_box hU]
      exact ⟨QuasiLens.box U, QuasiLens.isOpen_box hU, rfl⟩
    · rw [← preimage_toQuasiLens_diamond hU]
      exact ⟨QuasiLens.diamond U, QuasiLens.isOpen_diamond hU, rfl⟩
  · apply ext_coe
    rw [← L₁.nhdsKer_inter_closure_eq, ← L₂.nhdsKer_inter_closure_eq]
    have hu : nhdsKer (L₁ : Set X) = nhdsKer (L₂ : Set X) := congrArg QuasiLens.upper h
    have hl : closure (L₁ : Set X) = closure (L₂ : Set X) := congrArg QuasiLens.lower h
    rw [hu, hl]

/-- Specialization in `PlotkinLens X` is the Egli–Milner order:
`L₁ ⤳ L₂ ↔ (L₁ : Set X) ⊆ nhdsKer (L₂ : Set X) ∧ (L₂ : Set X) ⊆ closure (L₁ : Set X)`. -/
theorem specializes_iff {L₁ L₂ : PlotkinLens X} :
    L₁ ⤳ L₂ ↔ (L₁ : Set X) ⊆ nhdsKer (L₂ : Set X) ∧ (L₂ : Set X) ⊆ closure (L₁ : Set X) := by
  have hind := (isEmbedding_toQuasiLens (X := X)).isInducing.specializes_iff (x := L₁) (y := L₂)
  rw [← hind, QuasiLens.specializes_iff, upper_toQuasiLens, upper_toQuasiLens,
    lower_toQuasiLens, lower_toQuasiLens,
    PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer (L₂ : Set X)),
    isClosed_closure.closure_subset_iff]

/-- Equivalent characterization of specialization in `PlotkinLens X` via `nhdsKer` and `closure`
inclusions. -/
theorem specializes_iff_nhdsKer_and_closure {L₁ L₂ : PlotkinLens X} :
    L₁ ⤳ L₂ ↔
      nhdsKer (L₁ : Set X) ⊆ nhdsKer (L₂ : Set X) ∧
        closure (L₂ : Set X) ⊆ closure (L₁ : Set X) := by
  rw [specializes_iff,
    PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer (L₂ : Set X)),
    isClosed_closure.closure_subset_iff]

/-- `PlotkinLens X` is a $T_0$ space for every topological space `X`. -/
instance instT0Space : T0Space (PlotkinLens X) :=
  isEmbedding_toQuasiLens.t0Space

end Basic

section MapAndUnit

/-- Continuous pushforward `C(PlotkinLens X, PlotkinLens Y)` along `f : C(X, Y)`, sending
`L` to `nhdsKer (f '' L) ∩ closure (f '' L)`. -/
@[expose]
def map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(PlotkinLens X, PlotkinLens Y) where
  toFun L :=
    { carrier := nhdsKer (f '' (L : Set X)) ∩ closure (f '' (L : Set X))
      nonempty :=
        let ⟨x, hx⟩ := L.nonempty
        ⟨f x, subset_nhdsKer (mem_image_of_mem f hx), subset_closure (mem_image_of_mem f hx)⟩
      exists_compactSaturated_closed :=
        ⟨nhdsKer (f '' (L : Set X)), closure (f '' (L : Set X)),
          (L.isCompact.image f.continuous).isCompactSaturated_nhdsKer, isClosed_closure, rfl⟩ }
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl | rfl⟩
    · convert isOpen_box (hV.preimage f.continuous)
      ext L
      simp only [mem_preimage, mem_box_iff]
      exact ⟨fun h ↦ image_subset_iff.mp ((subset_inter subset_nhdsKer subset_closure).trans h),
        fun h ↦ inter_subset_left.trans (nhdsKer_minimal (image_subset_iff.mpr h) hV)⟩
    · convert isOpen_diamond (hV.preimage f.continuous)
      ext L
      simp only [mem_preimage, mem_diamond_iff]
      refine ⟨fun ⟨y, ⟨_, hycl⟩, hyV⟩ ↦ ?_, fun ⟨x, hxL, hxV⟩ ↦
        ⟨f x, ⟨subset_nhdsKer (mem_image_of_mem f hxL), subset_closure (mem_image_of_mem f hxL)⟩,
          hxV⟩⟩
      obtain ⟨_, ⟨x, hxL, rfl⟩, hxV⟩ :=
        (closure_inter_open_nonempty_iff hV).mp ⟨y, hycl, hyV⟩
      exact ⟨x, hxL, hxV⟩

/-- Definitional unfolding of `PlotkinLens.map`. -/
theorem map_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : PlotkinLens X) :
    ((map f L : PlotkinLens Y) : Set Y) =
      nhdsKer (f '' (L : Set X)) ∩ closure (f '' (L : Set X)) :=
  rfl

/-- Underlying set of `PlotkinLens.map f L`. -/
@[simp, grind =]
theorem coe_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : PlotkinLens X) :
    ((map f L : PlotkinLens Y) : Set Y) =
      nhdsKer (f '' (L : Set X)) ∩ closure (f '' (L : Set X)) :=
  rfl

/-- `PlotkinLens.toQuasiLens` intertwines `PlotkinLens.map` and `QuasiLens.map`. -/
@[simp]
theorem toQuasiLens_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (L : PlotkinLens X) :
    toQuasiLens (map f L) = QuasiLens.map f (toQuasiLens L) := by
  refine QuasiLens.ext ?_ ?_
  · simp only [upper_toQuasiLens, coe_map, QuasiLens.upper_map]
    refine Subset.antisymm
      ((PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization inter_subset_left
        (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer _)).trans
        (nhdsKer_mono (image_mono subset_nhdsKer)))
      (PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization ?_
        (PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer _))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := mem_nhdsKer_iff_specializes.mp hx
    have hfw : f w ∈ nhdsKer (f '' (L : Set X)) ∩ closure (f '' (L : Set X)) :=
      ⟨subset_nhdsKer (mem_image_of_mem f hw), subset_closure (mem_image_of_mem f hw)⟩
    exact mem_nhdsKer_iff_specializes.mpr ⟨f w, hfw, hxw.map f.continuous⟩
  · simp only [lower_toQuasiLens, coe_map, QuasiLens.lower_map]
    refine Subset.antisymm
      ((closure_minimal inter_subset_right isClosed_closure).trans
        (closure_mono (image_mono subset_closure)))
      ?_
    have himg : f '' closure (L : Set X) ⊆
        closure (nhdsKer (f '' (L : Set X)) ∩ closure (f '' (L : Set X))) := by
      refine (image_closure_subset_closure_image f.continuous).trans (closure_mono ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨subset_nhdsKer (mem_image_of_mem f hx), subset_closure (mem_image_of_mem f hx)⟩
    exact closure_minimal himg isClosed_closure

/-- Preimage of `PlotkinLens.box V` under `PlotkinLens.map f` for open `V ⊆ Y`. -/
theorem preimage_map_box {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {V : Set Y} (hV : IsOpen V) :
    map f ⁻¹' box V = box (f ⁻¹' V) := by
  ext L
  simp only [mem_preimage, mem_box_iff, coe_map]
  refine ⟨fun h ↦ image_subset_iff.mp ((subset_inter subset_nhdsKer subset_closure).trans h),
    fun h ↦ inter_subset_left.trans (nhdsKer_minimal (image_subset_iff.mpr h) hV)⟩

/-- Preimage of `PlotkinLens.diamond V` under `PlotkinLens.map f` for open `V ⊆ Y`. -/
theorem preimage_map_diamond {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {V : Set Y} (hV : IsOpen V) :
    map f ⁻¹' diamond V = diamond (f ⁻¹' V) := by
  ext L
  simp only [mem_preimage, mem_diamond_iff, coe_map]
  refine ⟨fun ⟨y, ⟨_, hycl⟩, hyV⟩ ↦ ?_, fun ⟨x, hxL, hxV⟩ ↦
    ⟨f x, ⟨subset_nhdsKer (mem_image_of_mem f hxL), subset_closure (mem_image_of_mem f hxL)⟩,
      hxV⟩⟩
  obtain ⟨_, ⟨x, hxL, rfl⟩, hxV⟩ :=
    (closure_inter_open_nonempty_iff hV).mp ⟨y, hycl, hyV⟩
  exact ⟨x, hxL, hxV⟩

/-- `PlotkinLens.map` preserves the identity continuous map. -/
@[simp, grind =]
theorem map_id (X : Type*) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (PlotkinLens X) := by
  refine ContinuousMap.ext fun L ↦ ext_coe ?_
  simp [L.nhdsKer_inter_closure_eq]

/-- `PlotkinLens.map` preserves composition of continuous maps. -/
theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = (map g).comp (map f) := by
  refine ContinuousMap.ext fun L ↦ isEmbedding_toQuasiLens.injective ?_
  simp [QuasiLens.map_comp]

/-- The canonical principal unit `C(X, PlotkinLens X)` sending `x ↦ PlotkinLens.principal x`. -/
@[expose]
def unit (X : Type*) [TopologicalSpace X] : C(X, PlotkinLens X) where
  toFun := principal
  continuous_toFun := by
    rw [isEmbedding_toQuasiLens.isInducing.continuous_iff]
    have hcomp : (toQuasiLens : PlotkinLens X → QuasiLens X) ∘ principal = QuasiLens.principal :=
      funext toQuasiLens_principal
    rw [hcomp]
    exact QuasiLens.continuous_principal

/-- Definitional formula for `PlotkinLens.unit`. -/
theorem unit_def (X : Type*) [TopologicalSpace X] (x : X) :
    unit X x = principal x :=
  rfl

/-- Evaluation of `PlotkinLens.unit X` at a point `x : X`. -/
@[simp, grind =]
theorem unit_apply (X : Type*) [TopologicalSpace X] (x : X) :
    unit X x = principal x :=
  rfl

/-- Naturality of `PlotkinLens.unit` with respect to continuous maps. -/
theorem unit_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (map f).comp (unit X) = (unit Y).comp f := by
  refine ContinuousMap.ext fun x ↦ isEmbedding_toQuasiLens.injective ?_
  simp

end MapAndUnit

/-! ### 4. Coincidence of Plotkin Lenses and Quasi-Lenses under Property `(*)` -/

section LensClosureHomeomorph

variable {X : Type*} [TopologicalSpace X]

/-- Under the lens closure property `(*)`, every quasi-lens `q` defines a Plotkin lens with
carrier `q.upper ∩ q.lower`. -/
@[expose]
def ofQuasiLens (hX : HasLensClosureProperty X) (q : QuasiLens X) : PlotkinLens X :=
  let _ := hX
  { carrier := q.upper ∩ q.lower
    nonempty := q.inter_nonempty
    exists_compactSaturated_closed :=
      ⟨q.upper, q.lower, q.isCompactSaturated_upper, q.isClosed_lower, rfl⟩ }

/-- Definitional unfolding of `PlotkinLens.ofQuasiLens`. -/
theorem ofQuasiLens_def (hX : HasLensClosureProperty X) (q : QuasiLens X) :
    ((ofQuasiLens hX q : PlotkinLens X) : Set X) = q.upper ∩ q.lower :=
  rfl

/-- Underlying set of `PlotkinLens.ofQuasiLens hX q`. -/
@[simp, grind =]
theorem coe_ofQuasiLens (hX : HasLensClosureProperty X) (q : QuasiLens X) :
    ((ofQuasiLens hX q : PlotkinLens X) : Set X) = q.upper ∩ q.lower :=
  rfl

/-- Under `HasLensClosureProperty X`, `toQuasiLens` is a left inverse to `ofQuasiLens hX`. -/
@[simp]
theorem toQuasiLens_ofQuasiLens (hX : HasLensClosureProperty X) (q : QuasiLens X) :
    toQuasiLens (ofQuasiLens hX q) = q := by
  refine QuasiLens.ext ?_ ?_
  · simp only [upper_toQuasiLens, coe_ofQuasiLens, q.nhdsKer_inter_eq_upper]
  · simp only [lower_toQuasiLens, coe_ofQuasiLens]
    exact Subset.antisymm
      (closure_minimal inter_subset_right q.isClosed_lower)
      (hX q.isCompactSaturated_upper q.isClosed_lower q.lower_subset_closure_inter_open)

/-- Under `HasLensClosureProperty X`, `ofQuasiLens hX` is a left inverse to `toQuasiLens`. -/
@[simp]
theorem ofQuasiLens_toQuasiLens (hX : HasLensClosureProperty X) (L : PlotkinLens X) :
    ofQuasiLens hX (toQuasiLens L) = L := by
  apply ext_coe
  simp [L.nhdsKer_inter_closure_eq]

/-- Under the lens closure property `(*)`, `PlotkinLens X` is canonically homeomorphic to
`QuasiLens X`. -/
@[expose]
def homeomorphQuasiLensOfHasLensClosureProperty (hX : HasLensClosureProperty X) :
    PlotkinLens X ≃ₜ QuasiLens X where
  toFun := toQuasiLens
  invFun := ofQuasiLens hX
  left_inv := ofQuasiLens_toQuasiLens hX
  right_inv := toQuasiLens_ofQuasiLens hX
  continuous_toFun := toQuasiLens.continuous
  continuous_invFun := isEmbedding_toQuasiLens.isInducing.continuous_iff.mpr (by
    have hcomp : (toQuasiLens : PlotkinLens X → QuasiLens X) ∘ ofQuasiLens hX = id :=
      funext (toQuasiLens_ofQuasiLens hX)
    rw [hcomp]
    exact continuous_id)

/-- Definitional unfolding of `PlotkinLens.homeomorphQuasiLensOfHasLensClosureProperty`. -/
theorem homeomorphQuasiLensOfHasLensClosureProperty_def (hX : HasLensClosureProperty X) :
    ⇑(homeomorphQuasiLensOfHasLensClosureProperty hX) = toQuasiLens :=
  rfl

/-- Evaluation of `PlotkinLens.homeomorphQuasiLensOfHasLensClosureProperty`. -/
@[simp, grind =]
theorem homeomorphQuasiLensOfHasLensClosureProperty_apply (hX : HasLensClosureProperty X)
    (L : PlotkinLens X) :
    homeomorphQuasiLensOfHasLensClosureProperty hX L = toQuasiLens L :=
  rfl

/-- Evaluation of `(PlotkinLens.homeomorphQuasiLensOfHasLensClosureProperty hX).symm`. -/
@[simp, grind =]
theorem homeomorphQuasiLensOfHasLensClosureProperty_symm_apply (hX : HasLensClosureProperty X)
    (q : QuasiLens X) :
    (homeomorphQuasiLensOfHasLensClosureProperty hX).symm q = ofQuasiLens hX q :=
  rfl

/-- Under `HasLensClosureProperty X`, `PlotkinLens.toQuasiLens` is surjective. -/
theorem surjective_toQuasiLens_of_hasLensClosureProperty (hX : HasLensClosureProperty X) :
    Function.Surjective (toQuasiLens : PlotkinLens X → QuasiLens X) :=
  fun q ↦ ⟨ofQuasiLens hX q, toQuasiLens_ofQuasiLens hX q⟩

/-- In every weakly Hausdorff space, `PlotkinLens.toQuasiLens` is surjective. -/
theorem surjective_toQuasiLens_of_weaklyHausdorffSpace [WeaklyHausdorffSpace X] :
    Function.Surjective (toQuasiLens : PlotkinLens X → QuasiLens X) :=
  surjective_toQuasiLens_of_hasLensClosureProperty
    HasLensClosureProperty.of_weaklyHausdorffSpace

end LensClosureHomeomorph

end PlotkinLens

end TopologicalSpace

namespace TopCat

/-- The Plotkin powerdomain endofunctor on $\mathbf{Top}$ sending $X$ to
`TopologicalSpace.PlotkinLens X`. -/
@[expose]
def plotkinFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.PlotkinLens X)
  map f := TopCat.ofHom (TopologicalSpace.PlotkinLens.map f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.PlotkinLens.map_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.PlotkinLens.map_comp g.hom f.hom)

/-- Definitional formula for `TopCat.plotkinFunctor`. -/
theorem plotkinFunctor_def :
    plotkinFunctor =
      { obj := fun X ↦ TopCat.of (TopologicalSpace.PlotkinLens X)
        map := fun f ↦ TopCat.ofHom (TopologicalSpace.PlotkinLens.map f.hom)
        map_id := fun X ↦ TopCat.hom_ext (TopologicalSpace.PlotkinLens.map_id X)
        map_comp := fun f g ↦
          TopCat.hom_ext (TopologicalSpace.PlotkinLens.map_comp g.hom f.hom) } :=
  rfl

/-- Object action of `TopCat.plotkinFunctor`. -/
@[grind =]
theorem plotkinFunctor_obj (X : TopCat.{u}) :
    plotkinFunctor.obj X = TopCat.of (TopologicalSpace.PlotkinLens X) :=
  rfl

/-- Morphism action of `TopCat.plotkinFunctor`. -/
@[simp, grind =]
theorem plotkinFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (L : TopologicalSpace.PlotkinLens X) :
    plotkinFunctor.map f L = TopologicalSpace.PlotkinLens.map f.hom L :=
  rfl

end TopCat

namespace TopologicalSpace

/-! ### 5. Cone-Convex Plotkin Lenses -/

/-- The subtype of cone-convex Plotkin lenses in a topological $\mathbb{R}_{\ge 0}$-module `Z`. -/
abbrev PlotkinConvexLens (Z : Type*) [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ≥0 Z] :
    Type _ :=
  { L : PlotkinLens Z // IsConeConvex (L : Set Z) }

/-- The subspace of cone-convex Plotkin lenses is a $T_0$ space. -/
instance PlotkinConvexLens.instT0Space (Z : Type*) [TopologicalSpace Z] [AddCommMonoid Z]
    [Module ℝ≥0 Z] : T0Space (PlotkinConvexLens Z) :=
  inferInstance

/-! ### 6. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- `PlotkinLens Bool` is nontrivial, witnessed by the principal lenses at `true` and `false`. -/
theorem nontrivial_plotkinLens_bool : Nontrivial (PlotkinLens Bool) := by
  refine ⟨⟨PlotkinLens.principal true, PlotkinLens.principal false, fun h ↦ ?_⟩⟩
  have hmem : true ∈ (PlotkinLens.principal false : Set Bool) := by
    rw [← h]
    exact ⟨subset_nhdsKer (mem_singleton true), subset_closure (mem_singleton true)⟩
  have hcl : true ∈ closure ({false} : Set Bool) := hmem.2
  rw [isClosed_singleton.closure_eq] at hcl
  simp at hcl

/-- `QuasiLens Bool` is nontrivial, witnessed by the principal quasi-lenses at `true` and
`false`. -/
theorem nontrivial_quasiLens_bool : Nontrivial (QuasiLens Bool) := by
  refine ⟨⟨QuasiLens.principal true, QuasiLens.principal false, fun h ↦ ?_⟩⟩
  have hmem : true ∈ (QuasiLens.principal false).lower := by
    rw [← h]
    exact subset_closure (mem_singleton true)
  rw [QuasiLens.lower_principal, isClosed_singleton.closure_eq] at hmem
  simp at hmem

/-- Negative witness: `QuasiLens.toAValuation` is not surjective on `CofiniteTopology ℕ`, since
the $\mathbf{A}$-valuation sending nonempty open sets to `1` and `∅` to `0` has no quasi-lens
preimage. -/
theorem not_surjective_quasiLens_toAValuation_cofinite_nat :
    ¬ Function.Surjective
      (QuasiLens.toAValuation :
        QuasiLens (CofiniteTopology ℕ) → AValuation (CofiniteTopology ℕ)) := by
  intro hsurj
  let inst := Classical.propDecidable
  let α : AValuation (CofiniteTopology ℕ) :=
    { toFun := fun U ↦ if (U : Set (CofiniteTopology ℕ)).Nonempty then .one else .zero
      map_bot' := by simp
      map_top' := by simp
      scottContinuous' := by
        intro d _ _ W hW
        have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
        refine ⟨?_, fun b hb ↦ ?_⟩
        · rintro _ ⟨U, hUd, rfl⟩
          dsimp only
          split_ifs with hU hWne
          · exact le_rfl
          · exact absurd (hU.mono (hW.1 hUd)) hWne
          · exact bot_le
          · exact le_rfl
        · dsimp only
          split_ifs with hWne
          · obtain ⟨x, hxW⟩ := hWne
            have hxSup : x ∈ (sSup d : Opens (CofiniteTopology ℕ)) := hWeq ▸ hxW
            rw [Opens.mem_sSup] at hxSup
            obtain ⟨U, hUd, hxU⟩ := hxSup
            exact hb ⟨U, hUd, ite_eq_left_iff.mpr fun h ↦ absurd ⟨x, hxU⟩ h⟩
          · exact bot_le
      map_sup_of_eq_zero' := by
        intro U V hU
        have hUempty : (U : Set (CofiniteTopology ℕ)) = ∅ := by
          rw [← not_nonempty_iff_eq_empty]
          intro hne
          have h1 : (if (U : Set (CofiniteTopology ℕ)).Nonempty then ThreePointChain.one
              else .zero) = .one := ite_eq_left_iff.mpr fun h ↦ absurd hne h
          exact ThreePointChain.zero_lt_one.ne (hU.symm.trans h1)
        rw [show U = ⊥ from SetLike.coe_injective hUempty, bot_sup_eq]
      map_inf_of_eq_one' := by
        intro U V hU
        have hUne : (U : Set (CofiniteTopology ℕ)).Nonempty := by
          by_contra hnot
          have h0 : (if (U : Set (CofiniteTopology ℕ)).Nonempty then ThreePointChain.one
              else .zero) = .zero := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
          exact ThreePointChain.zero_lt_one.ne (h0.symm.trans hU)
        change (if ((U : Set (CofiniteTopology ℕ)) ∩ (V : Set (CofiniteTopology ℕ))).Nonempty
          then ThreePointChain.one else .zero) = _
        by_cases hV : (V : Set (CofiniteTopology ℕ)).Nonempty
        · have hUV :
              ((U : Set (CofiniteTopology ℕ)) ∩ (V : Set (CofiniteTopology ℕ))).Nonempty := by
            by_contra! hdisj
            have hUc := (CofiniteTopology.isOpen_iff.mp U.isOpen) hUne
            have hVc := (CofiniteTopology.isOpen_iff.mp V.isOpen) hV
            have huniv : (Set.univ : Set (CofiniteTopology ℕ)) =
                (U : Set (CofiniteTopology ℕ))ᶜ ∪ (V : Set (CofiniteTopology ℕ))ᶜ := by
              ext x
              simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
              by_contra! hx
              have hmem : x ∈ (U : Set (CofiniteTopology ℕ)) ∩ (V : Set (CofiniteTopology ℕ)) :=
                ⟨hx.1, hx.2⟩
              rw [hdisj] at hmem
              exact hmem
            have hinf : Infinite (CofiniteTopology ℕ) :=
              (Equiv.infinite_iff CofiniteTopology.of.symm).mpr inferInstance
            exact Set.infinite_univ_iff.mpr hinf (huniv ▸ hUc.union hVc)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hUV h,
            ite_eq_left_iff.mpr fun h ↦ absurd hV h]
        · have hUV : ¬ ((U : Set (CofiniteTopology ℕ)) ∩
              (V : Set (CofiniteTopology ℕ))).Nonempty :=
            fun h ↦ hV (h.mono inter_subset_right)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUV,
            ite_eq_right_iff.mpr fun h ↦ absurd h hV] }
  obtain ⟨q, hq⟩ := hsurj α
  obtain ⟨x, hx⟩ := q.upper_nonempty
  obtain ⟨k, rfl⟩ := CofiniteTopology.of.surjective x
  let V : Opens (CofiniteTopology ℕ) :=
    ⟨({CofiniteTopology.of k} : Set (CofiniteTopology ℕ))ᶜ, isClosed_singleton.isOpen_compl⟩
  have hVne : (V : Set (CofiniteTopology ℕ)).Nonempty :=
    ⟨CofiniteTopology.of (k + 1), fun heq ↦
      Nat.succ_ne_self k (CofiniteTopology.of.injective (mem_singleton_iff.mp heq))⟩
  have hqV : QuasiLens.toAValuation q V = ThreePointChain.one :=
    hq ▸ (ite_eq_left_iff.mpr fun h ↦ absurd hVne h : α V = ThreePointChain.one)
  have hsub : q.upper ⊆ (V : Set (CofiniteTopology ℕ)) := by
    rw [QuasiLens.toAValuation_apply] at hqV
    by_contra hnot
    have hne : @ite _ (q.upper ⊆ (V : Set (CofiniteTopology ℕ)))
        (Classical.propDecidable _) ThreePointChain.one
        (@ite _ (q.lower ∩ (V : Set (CofiniteTopology ℕ))).Nonempty
          (Classical.propDecidable _) .mid .zero) ≠ .one := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      by_cases h2 : (q.lower ∩ (V : Set (CofiniteTopology ℕ))).Nonempty
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact ThreePointChain.mid_lt_one.ne
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        exact ThreePointChain.zero_lt_one.ne
    exact hne hqV
  exact hsub hx (mem_singleton _)

/-- Positive witness: the space of cone-convex Plotkin lenses on `ℝ≥0∞` equipped with the Scott
topology is nontrivial. -/
theorem nontrivial_plotkinConvexLens_scott_ennreal :
    @Nontrivial (@PlotkinConvexLens ℝ≥0∞ (Topology.scott ℝ≥0∞ Set.univ) _ _) := by
  let _ : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
  have hScott : Topology.IsScott ℝ≥0∞ Set.univ := ⟨rfl⟩
  have hT0 : T0Space ℝ≥0∞ :=
    @Homeomorph.t0Space (Topology.WithScott ℝ≥0∞) ℝ≥0∞ _ _ inferInstance
      Topology.IsScott.withScottHomeomorph
  refine ⟨⟨⟨PlotkinLens.principal 0, ?_⟩, ⟨PlotkinLens.principal 1, ?_⟩, fun h ↦ ?_⟩⟩
  · rw [PlotkinLens.coe_principal_of_t0Space]
    exact isConeConvex_singleton (0 : ℝ≥0∞)
  · rw [PlotkinLens.coe_principal_of_t0Space]
    exact isConeConvex_singleton (1 : ℝ≥0∞)
  · have hL : (PlotkinLens.principal (0 : ℝ≥0∞) : PlotkinLens ℝ≥0∞) =
        PlotkinLens.principal 1 := congrArg Subtype.val h
    have hmem : (0 : ℝ≥0∞) ∈ (PlotkinLens.principal (1 : ℝ≥0∞) : Set ℝ≥0∞) := by
      rw [← hL, PlotkinLens.coe_principal_of_t0Space]
      exact mem_singleton 0
    rw [PlotkinLens.coe_principal_of_t0Space, mem_singleton_iff] at hmem
    exact zero_ne_one hmem

end Witnesses

end TopologicalSpace
