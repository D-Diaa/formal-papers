module

public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finset.Sort

/-!
# Ambient and Global Radio Labelings, Labeling Spans, and Radio Numbers

Reusable foundations for ambient subset radio labelings, global radio labelings, labeling extrema
and spans, induced strictly increasing vertex enumerations, and subset, subgraph, and global radio
numbers on canonical Mathlib `SimpleGraph` carriers.

Given a simple graph `G` on `V`, a subset `s : Set V`, and a vertex labeling `f : V → ℕ`, `f` is
an ambient radio labeling of `G` on `s` (`PaperLib.SimpleGraph.IsRadioLabelingOn G s f`) if every
pair of distinct vertices `u, v ∈ s` satisfies
`|f u - f v| ≥ G.diam + 1 - G.dist u v`.
Global diameter-parameterized radio labelings (`PaperLib.SimpleGraph.IsDiamRadioLabeling G f`)
correspond to `s = Set.univ`. Measuring cost via the translation-invariant span
`max_s f - min_s f` (`0` on `∅`) yields monotone subset, subgraph, and global
diameter-parameterized radio numbers (`PaperLib.SimpleGraph.subsetRadioNumber`,
`PaperLib.SimpleGraph.subgraphAmbientRadioNumber`, `PaperLib.SimpleGraph.diamRadioNumber`)
attained by normalized labelings with minimum label `0`.

## Main definitions

- `PaperLib.SimpleGraph.IsRadioLabelingOn`, `PaperLib.SimpleGraph.IsDiamRadioLabeling`:
  ambient subset and global diameter-parameterized radio labeling predicates.
- `PaperLib.SimpleGraph.finsetLabelingMin`, `PaperLib.SimpleGraph.finsetLabelingMax`,
  `PaperLib.SimpleGraph.finsetLabelingSpan`, `PaperLib.SimpleGraph.setLabelingMin`,
  `PaperLib.SimpleGraph.setLabelingMax`, `PaperLib.SimpleGraph.setLabelingSpan`,
  `PaperLib.SimpleGraph.labelingMin`, `PaperLib.SimpleGraph.labelingMax`,
  `PaperLib.SimpleGraph.labelingSpan`: labeling extrema and spans on finite subsets and types.
- `PaperLib.SimpleGraph.radioOrderEquiv`: unique strictly `f`-increasing enumeration of a finite
  subset on which `f` is injective.
- `PaperLib.SimpleGraph.subsetRadioNumber`, `PaperLib.SimpleGraph.subgraphAmbientRadioNumber`,
  `PaperLib.SimpleGraph.diamRadioNumber`: subset, subgraph, and global radio numbers.

## Main results

- **Radio labeling characterizations & symmetries**: `PaperLib.SimpleGraph.isRadioLabelingOn_iff`,
  `PaperLib.SimpleGraph.isRadioLabelingOn_iff_le`, `PaperLib.SimpleGraph.isDiamRadioLabeling_iff`,
  `PaperLib.SimpleGraph.isDiamRadioLabeling_iff_le`,
  `PaperLib.SimpleGraph.isRadioLabelingOn_univ_iff`,
  `PaperLib.SimpleGraph.IsDiamRadioLabeling.isRadioLabelingOn`,
  `PaperLib.SimpleGraph.IsRadioLabelingOn.mono`,
  `PaperLib.SimpleGraph.IsRadioLabelingOn.add_const`,
  `PaperLib.SimpleGraph.IsRadioLabelingOn.sub_const`,
  `PaperLib.SimpleGraph.IsRadioLabelingOn.const_sub`,
  `PaperLib.SimpleGraph.IsDiamRadioLabeling.add_const`,
  `PaperLib.SimpleGraph.IsDiamRadioLabeling.sub_const`,
  `PaperLib.SimpleGraph.IsDiamRadioLabeling.const_sub`,
  `PaperLib.SimpleGraph.Iso.isRadioLabelingOn_iff`,
  `PaperLib.SimpleGraph.Iso.isDiamRadioLabeling_iff`.
- **Injectivity**: `PaperLib.SimpleGraph.IsRadioLabelingOn.injOn`,
  `PaperLib.SimpleGraph.IsDiamRadioLabeling.injective`,
  `PaperLib.SimpleGraph.IsRadioLabelingOn.injOn_of_connected`,
  `PaperLib.SimpleGraph.IsDiamRadioLabeling.injective_of_connected`.
- **Span calculus**: `PaperLib.SimpleGraph.setLabelingSpan_mono`,
  `PaperLib.SimpleGraph.setLabelingMin_sub_min`, `PaperLib.SimpleGraph.setLabelingMax_sub_min`,
  `PaperLib.SimpleGraph.setLabelingSpan_sub_min`,
  `PaperLib.SimpleGraph.setLabelingSpan_const_sub`.
- **Sorted enumeration & telescoping**: `PaperLib.SimpleGraph.strictMono_radioOrderEquiv`,
  `PaperLib.SimpleGraph.radioOrderEquiv_unique`, `PaperLib.SimpleGraph.radioOrderEquiv_step`,
  `PaperLib.SimpleGraph.radioOrderEquiv_two_step`,
  `PaperLib.SimpleGraph.f_radioOrderEquiv_zero_eq_finsetLabelingMin`,
  `PaperLib.SimpleGraph.f_radioOrderEquiv_last_eq_finsetLabelingMax`,
  `PaperLib.SimpleGraph.finsetLabelingSpan_eq_sum_radioOrderEquiv_sub`.
- **Radio numbers & witnesses**: `PaperLib.SimpleGraph.exists_isDiamRadioLabeling`,
  `PaperLib.SimpleGraph.exists_isRadioLabelingOn_eq_subsetRadioNumber`,
  `PaperLib.SimpleGraph.subsetRadioNumber_le_iff`,
  `PaperLib.SimpleGraph.le_subsetRadioNumber_iff`,
  `PaperLib.SimpleGraph.subsetRadioNumber_mono`,
  `PaperLib.SimpleGraph.subgraphAmbientRadioNumber_mono`,
  `PaperLib.SimpleGraph.diamRadioNumber_eq_subsetRadioNumber_univ`,
  `PaperLib.SimpleGraph.exists_isDiamRadioLabeling_eq_diamRadioNumber`,
  `PaperLib.SimpleGraph.diamRadioNumber_le_iff`,
  `PaperLib.SimpleGraph.le_diamRadioNumber_iff`,
  `PaperLib.SimpleGraph.Iso.subsetRadioNumber_image`,
  `PaperLib.SimpleGraph.Iso.diamRadioNumber_eq`,
  `PaperLib.SimpleGraph.isDiamRadioLabeling_top_fin_two_val`,
  `PaperLib.SimpleGraph.not_isDiamRadioLabeling_top_fin_two_zero`,
  `PaperLib.SimpleGraph.diamRadioNumber_top_fin_two`.

## References

- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  DOI: `10.1201/9780429438868`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2008,
  DOI: `10.1007/978-1-84628-970-5`.
- D. D.-F. Liu, *Radio number for trees*, Discrete Mathematics, 2008,
  DOI: `10.1016/j.disc.2007.03.066`.
- J. van den Heuvel, R. A. Leese, and M. A. Shepherd, *Graph labeling and radio channel
  assignment*, Journal of Graph Theory, 1998,
  DOI: `10.1002/(sici)1097-0118(199812)29:4<263::aid-jgt5>3.0.co;2-v`.
- J. R. Griggs and R. K. Yeh, *Labelling Graphs with a Condition at Distance 2*, SIAM Journal on
  Discrete Mathematics, 1992, DOI: `10.1137/0405048`.
- R. K. Yeh, *A survey on labeling graphs with a condition at distance two*, Discrete Mathematics,
  2006, DOI: `10.1016/j.disc.2005.11.029`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Ambient and Global Radio Labeling Predicates -/

section Predicates

variable {V W : Type*}

/-- A labeling `f : V → ℕ` is an **ambient radio labeling** of `G` on a vertex subset `s` if every
pair of distinct vertices `u, v ∈ s` satisfies
`G.diam + 1 - G.dist u v ≤ |(f u : ℤ) - (f v : ℤ)|`. -/
@[expose]
def IsRadioLabelingOn (G : SimpleGraph V) (s : Set V) (f : V → ℕ) : Prop :=
  ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v →
    G.diam + 1 - G.dist u v ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ))

lemma isRadioLabelingOn_def (G : SimpleGraph V) (s : Set V) (f : V → ℕ) :
    IsRadioLabelingOn G s f =
      (∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v →
        G.diam + 1 - G.dist u v ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ))) := rfl

@[grind =]
lemma isRadioLabelingOn_iff (G : SimpleGraph V) (s : Set V) (f : V → ℕ) :
    IsRadioLabelingOn G s f ↔
      ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v →
        G.diam + 1 - G.dist u v ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := Iff.rfl

/-- A labeling `f : V → ℕ` is a **global radio labeling** (or simply **radio labeling**) of `G` if
every pair of distinct vertices `u, v : V` satisfies
`G.diam + 1 - G.dist u v ≤ |(f u : ℤ) - (f v : ℤ)|`. -/
@[expose]
def IsDiamRadioLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v →
    G.diam + 1 - G.dist u v ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ))

lemma isDiamRadioLabeling_def (G : SimpleGraph V) (f : V → ℕ) :
    IsDiamRadioLabeling G f =
      (∀ ⦃u v : V⦄, u ≠ v →
        G.diam + 1 - G.dist u v ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ))) := rfl

@[grind =]
lemma isDiamRadioLabeling_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsDiamRadioLabeling G f ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        G.diam + 1 - G.dist u v ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := Iff.rfl

@[simp]
lemma isRadioLabelingOn_univ_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsRadioLabelingOn G Set.univ f ↔ IsDiamRadioLabeling G f := by
  simp [isRadioLabelingOn_iff, isDiamRadioLabeling_iff]

/-- Every global radio labeling of `G` restricts to an ambient radio labeling on any subset `s`. -/
lemma IsDiamRadioLabeling.isRadioLabelingOn {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) (s : Set V) : IsRadioLabelingOn G s f :=
  fun _ _ _ _ hne ↦ hf hne

/-- Natural-number ordered-pair characterization of an ambient radio labeling on `s`, avoiding
`Int.natAbs` by restricting to pairs with `f u ≤ f v`. -/
theorem isRadioLabelingOn_iff_le {G : SimpleGraph V} {s : Set V} {f : V → ℕ} :
    IsRadioLabelingOn G s f ↔
      ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → u ≠ v → f u ≤ f v →
        G.diam + 1 - G.dist u v ≤ f v - f u := by
  refine ⟨fun hf u hu v hv hne hle ↦ ?_, fun h u hu v hv hne ↦ ?_⟩
  · have hrad := hf hu hv hne; omega
  · rcases le_total (f u) (f v) with hle | hle
    · have hrad := h hu hv hne hle; omega
    · have hrad := h hv hu hne.symm hle
      rw [G.dist_comm] at hrad; omega

/-- Natural-number ordered-pair characterization of a global radio labeling, avoiding
`Int.natAbs`. -/
theorem isDiamRadioLabeling_iff_le {G : SimpleGraph V} {f : V → ℕ} :
    IsDiamRadioLabeling G f ↔
      ∀ ⦃u v : V⦄, u ≠ v → f u ≤ f v → G.diam + 1 - G.dist u v ≤ f v - f u := by
  rw [← isRadioLabelingOn_univ_iff, isRadioLabelingOn_iff_le]; simp

/-- Ordered-pair elimination rule for an ambient radio labeling on `s`. -/
lemma IsRadioLabelingOn.le_sub_of_le {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) {u v : V} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v)
    (hle : f u ≤ f v) : G.diam + 1 - G.dist u v ≤ f v - f u :=
  isRadioLabelingOn_iff_le.mp hf hu hv hne hle

/-- Ordered-pair elimination rule for a global radio labeling. -/
lemma IsDiamRadioLabeling.le_sub_of_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) {u v : V} (hne : u ≠ v) (hle : f u ≤ f v) :
    G.diam + 1 - G.dist u v ≤ f v - f u :=
  isDiamRadioLabeling_iff_le.mp hf hne hle

/-- Restriction monotonicity: an ambient radio labeling on `s` restricts to any subset `t ⊆ s`. -/
theorem IsRadioLabelingOn.mono {G : SimpleGraph V} {s t : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) (hts : t ⊆ s) : IsRadioLabelingOn G t f :=
  fun _ hu _ hv hne ↦ hf (hts hu) (hts hv) hne

@[simp]
lemma isRadioLabelingOn_empty (G : SimpleGraph V) (f : V → ℕ) : IsRadioLabelingOn G ∅ f :=
  fun _ hu ↦ False.elim hu

@[simp]
lemma isRadioLabelingOn_singleton (G : SimpleGraph V) (u : V) (f : V → ℕ) :
    IsRadioLabelingOn G {u} f := by
  intro x hx y hy hne
  rw [Set.mem_singleton_iff] at hx hy
  exact False.elim (hne (hx.trans hy.symm))

@[simp]
lemma isDiamRadioLabeling_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (f : V → ℕ) :
    IsDiamRadioLabeling G f :=
  fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _))

/-- Adding a constant `c` on the right preserves ambient radio labelings on `s`. -/
theorem IsRadioLabelingOn.add_const {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) (c : ℕ) : IsRadioLabelingOn G s (fun v ↦ f v + c) := by
  intro u hu v hv hne
  have hrad := hf hu hv hne
  dsimp only; omega

/-- Adding a constant `c` on the left preserves ambient radio labelings on `s`. -/
theorem IsRadioLabelingOn.const_add {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) (c : ℕ) : IsRadioLabelingOn G s (fun v ↦ c + f v) := by
  intro u hu v hv hne
  have hrad := hf hu hv hne
  dsimp only; omega

/-- Subtracting a lower bound `c` valid across `s` preserves ambient radio labelings on `s`. -/
theorem IsRadioLabelingOn.sub_const {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) {c : ℕ} (hc : ∀ u ∈ s, c ≤ f u) :
    IsRadioLabelingOn G s (fun v ↦ f v - c) := by
  intro u hu v hv hne
  have hcu := hc u hu
  have hcv := hc v hv
  have hrad := hf hu hv hne
  dsimp only; omega

/-- Order-reversing reflection `v ↦ M - f v` under an upper bound `M` on `s` preserves ambient
radio labelings on `s`. -/
theorem IsRadioLabelingOn.const_sub {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) {M : ℕ} (hM : ∀ u ∈ s, f u ≤ M) :
    IsRadioLabelingOn G s (fun v ↦ M - f v) := by
  intro u hu v hv hne
  have hMu := hM u hu
  have hMv := hM v hv
  have hrad := hf hu hv hne
  dsimp only; omega

/-- Adding a constant `c` on the right preserves global radio labelings. -/
theorem IsDiamRadioLabeling.add_const {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) (c : ℕ) : IsDiamRadioLabeling G (fun v ↦ f v + c) := by
  rw [← isRadioLabelingOn_univ_iff] at hf ⊢
  exact hf.add_const c

/-- Adding a constant `c` on the left preserves global radio labelings. -/
theorem IsDiamRadioLabeling.const_add {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) (c : ℕ) : IsDiamRadioLabeling G (fun v ↦ c + f v) := by
  rw [← isRadioLabelingOn_univ_iff] at hf ⊢
  exact hf.const_add c

/-- Subtracting a global lower bound `c` preserves global radio labelings. -/
theorem IsDiamRadioLabeling.sub_const {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) {c : ℕ} (hc : ∀ u, c ≤ f u) :
    IsDiamRadioLabeling G (fun v ↦ f v - c) := by
  rw [← isRadioLabelingOn_univ_iff] at hf ⊢
  exact hf.sub_const fun u _ ↦ hc u

/-- Order-reversing reflection `v ↦ M - f v` under a global upper bound `M` preserves global radio
labelings. -/
theorem IsDiamRadioLabeling.const_sub {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) {M : ℕ} (hM : ∀ u, f u ≤ M) :
    IsDiamRadioLabeling G (fun v ↦ M - f v) := by
  rw [← isRadioLabelingOn_univ_iff] at hf ⊢
  exact hf.const_sub fun u _ ↦ hM u

private lemma iso_ediam_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G'.ediam = G.ediam := by
  rw [ediam_eq_iSup_iSup_edist, ediam_eq_iSup_iSup_edist, ← e.surjective.iSup_comp]
  refine iSup_congr fun u ↦ ?_
  rw [← e.surjective.iSup_comp]
  exact iSup_congr fun v ↦ e.edist_eq u v

private lemma iso_diam_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G'.diam = G.diam :=
  congrArg ENat.toNat (iso_ediam_eq e)

/-- Pullback/image invariance of ambient radio labelings along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isRadioLabelingOn_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (s : Set V) (f : W → ℕ) :
    IsRadioLabelingOn G s (f ∘ e) ↔ IsRadioLabelingOn G' (e '' s) f := by
  refine ⟨fun hf u' hu' v' hv' hne ↦ ?_, fun hf u hu v hv hne ↦ ?_⟩
  · rcases hu' with ⟨u, hu, rfl⟩
    rcases hv' with ⟨v, hv, rfl⟩
    rw [iso_diam_eq e, e.dist_eq]
    exact hf hu hv fun huv ↦ hne (congrArg e huv)
  · have hrad := hf (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv) (e.injective.ne hne)
    rw [iso_diam_eq e, e.dist_eq] at hrad
    exact hrad

/-- Pushforward invariance of ambient radio labelings along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isRadioLabelingOn_image_comp_symm_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (s : Set V) (f : V → ℕ) :
    IsRadioLabelingOn G' (e '' s) (f ∘ e.symm) ↔ IsRadioLabelingOn G s f := by
  rw [← Iso.isRadioLabelingOn_iff e s (f ∘ e.symm)]
  have hcomp : (f ∘ e.symm) ∘ e = f := funext fun v ↦ congrArg f (e.symm_apply_apply v)
  rw [hcomp]

/-- Preimage invariance of ambient radio labelings along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isRadioLabelingOn_preimage_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (t : Set W) (f : W → ℕ) :
    IsRadioLabelingOn G (e ⁻¹' t) (f ∘ e) ↔ IsRadioLabelingOn G' t f := by
  rw [Iso.isRadioLabelingOn_iff e, Set.image_preimage_eq _ e.surjective]

/-- Pullback invariance of global radio labelings along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isDiamRadioLabeling_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (f : W → ℕ) : IsDiamRadioLabeling G (f ∘ e) ↔ IsDiamRadioLabeling G' f := by
  rw [← isRadioLabelingOn_univ_iff, ← isRadioLabelingOn_univ_iff, Iso.isRadioLabelingOn_iff e,
    Set.image_univ_of_surjective e.surjective]

/-- Pushforward invariance of global radio labelings along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isDiamRadioLabeling_comp_symm_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (f : V → ℕ) : IsDiamRadioLabeling G' (f ∘ e.symm) ↔ IsDiamRadioLabeling G f := by
  rw [← Iso.isDiamRadioLabeling_iff e (f ∘ e.symm)]
  have hcomp : (f ∘ e.symm) ∘ e = f := funext fun v ↦ congrArg f (e.symm_apply_apply v)
  rw [hcomp]

/-- Whenever `G` has finite extended diameter `G.ediam ≠ ⊤` (which entails `G.Preconnected`), every
ambient radio labeling of `G` on `s` is injective on `s`. -/
theorem IsRadioLabelingOn.injOn {G : SimpleGraph V} {s : Set V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G s f) (hediam : G.ediam ≠ ⊤) : Set.InjOn f s := by
  intro u hu v hv hfeq
  by_contra hne
  have hdist : G.dist u v ≤ G.diam := G.dist_le_diam hediam
  have hrad := hf hu hv hne
  omega

/-- Whenever `G` has finite extended diameter `G.ediam ≠ ⊤` (which entails `G.Preconnected`), every
global radio labeling of `G` is injective. -/
theorem IsDiamRadioLabeling.injective {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) (hediam : G.ediam ≠ ⊤) : Function.Injective f := by
  rw [← Set.injOn_univ]
  exact (hf.isRadioLabelingOn Set.univ).injOn hediam

/-- On a finite preconnected graph, every ambient radio labeling on `s` is injective on `s`. -/
theorem IsRadioLabelingOn.injOn_of_preconnected [Finite V] {G : SimpleGraph V} {s : Set V}
    {f : V → ℕ} (hf : IsRadioLabelingOn G s f) (hG : G.Preconnected) : Set.InjOn f s := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact fun x _ y _ _ ↦ Subsingleton.elim x y
  · exact hf.injOn (G.connected_iff_ediam_ne_top.mp ⟨hG⟩)

/-- On a finite preconnected graph, every global radio labeling is injective. -/
theorem IsDiamRadioLabeling.injective_of_preconnected [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) (hG : G.Preconnected) : Function.Injective f := by
  rw [← Set.injOn_univ]
  exact (hf.isRadioLabelingOn Set.univ).injOn_of_preconnected hG

/-- On a finite connected graph, every ambient radio labeling on `s` is injective on `s`. -/
theorem IsRadioLabelingOn.injOn_of_connected [Finite V] {G : SimpleGraph V} {s : Set V}
    {f : V → ℕ} (hf : IsRadioLabelingOn G s f) (hG : G.Connected) : Set.InjOn f s :=
  hf.injOn_of_preconnected hG.preconnected

/-- On a finite connected graph, every global radio labeling is injective. -/
theorem IsDiamRadioLabeling.injective_of_connected [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) (hG : G.Connected) : Function.Injective f :=
  hf.injective_of_preconnected hG.preconnected

end Predicates

/-! ### 2. Labeling Extrema and Spans -/

section FinsetSpan

variable {V : Type*}

/-- Minimum value of `f : V → ℕ` on a finite set `s : Finset V`, defaulting to `0` when `s = ∅`. -/
def finsetLabelingMin (s : Finset V) (f : V → ℕ) : ℕ :=
  if hs : s.Nonempty then s.inf' hs f else 0

/-- Maximum value of `f : V → ℕ` on a finite set `s : Finset V`, defaulting to `0` when `s = ∅`. -/
def finsetLabelingMax (s : Finset V) (f : V → ℕ) : ℕ :=
  if hs : s.Nonempty then s.sup' hs f else 0

/-- Span `max_s f - min_s f` of `f : V → ℕ` on `s : Finset V`, equal to `0` when `s = ∅`. -/
def finsetLabelingSpan (s : Finset V) (f : V → ℕ) : ℕ :=
  finsetLabelingMax s f - finsetLabelingMin s f

lemma finsetLabelingMin_def (s : Finset V) (f : V → ℕ) :
    finsetLabelingMin s f = if hs : s.Nonempty then s.inf' hs f else 0 := by rfl

lemma finsetLabelingMax_def (s : Finset V) (f : V → ℕ) :
    finsetLabelingMax s f = if hs : s.Nonempty then s.sup' hs f else 0 := by rfl

lemma finsetLabelingSpan_def (s : Finset V) (f : V → ℕ) :
    finsetLabelingSpan s f = finsetLabelingMax s f - finsetLabelingMin s f := by rfl

lemma finsetLabelingMin_eq_inf' {s : Finset V} (hs : s.Nonempty) (f : V → ℕ) :
    finsetLabelingMin s f = s.inf' hs f := by simp [finsetLabelingMin, hs]

lemma finsetLabelingMax_eq_sup' {s : Finset V} (hs : s.Nonempty) (f : V → ℕ) :
    finsetLabelingMax s f = s.sup' hs f := by simp [finsetLabelingMax, hs]

@[simp] lemma finsetLabelingMin_empty (f : V → ℕ) : finsetLabelingMin (∅ : Finset V) f = 0 := by
  simp [finsetLabelingMin]

@[simp] lemma finsetLabelingMax_empty (f : V → ℕ) : finsetLabelingMax (∅ : Finset V) f = 0 := by
  simp [finsetLabelingMax]

@[simp] lemma finsetLabelingSpan_empty (f : V → ℕ) : finsetLabelingSpan (∅ : Finset V) f = 0 := by
  simp [finsetLabelingSpan]

@[simp] lemma finsetLabelingMin_singleton (u : V) (f : V → ℕ) : finsetLabelingMin {u} f = f u := by
  simp [finsetLabelingMin]

@[simp] lemma finsetLabelingMax_singleton (u : V) (f : V → ℕ) : finsetLabelingMax {u} f = f u := by
  simp [finsetLabelingMax]

@[simp] lemma finsetLabelingSpan_singleton (u : V) (f : V → ℕ) : finsetLabelingSpan {u} f = 0 := by
  simp [finsetLabelingSpan]

/-- Every member of `s` has label at least `finsetLabelingMin s f`. -/
lemma finsetLabelingMin_le_apply {s : Finset V} {u : V} (hu : u ∈ s) (f : V → ℕ) :
    finsetLabelingMin s f ≤ f u := by
  rw [finsetLabelingMin_eq_inf' ⟨u, hu⟩]; exact Finset.inf'_le f hu

/-- Every member of `s` has label at most `finsetLabelingMax s f`. -/
lemma apply_le_finsetLabelingMax {s : Finset V} {u : V} (hu : u ∈ s) (f : V → ℕ) :
    f u ≤ finsetLabelingMax s f := by
  rw [finsetLabelingMax_eq_sup' ⟨u, hu⟩]; exact Finset.le_sup' f hu

lemma finsetLabelingMin_le_finsetLabelingMax (s : Finset V) (f : V → ℕ) :
    finsetLabelingMin s f ≤ finsetLabelingMax s f := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu⟩ := hs
    exact (finsetLabelingMin_le_apply hu f).trans (apply_le_finsetLabelingMax hu f)
  · simp [finsetLabelingMin, finsetLabelingMax, hs]

/-- On a nonempty `Finset`, `finsetLabelingMin s f` is attained at some vertex in `s`. -/
theorem exists_mem_eq_finsetLabelingMin {s : Finset V} (hs : s.Nonempty) (f : V → ℕ) :
    ∃ u ∈ s, f u = finsetLabelingMin s f := by
  rw [finsetLabelingMin_eq_inf' hs]
  obtain ⟨u, hu, hfu⟩ := Finset.exists_mem_eq_inf' hs f
  exact ⟨u, hu, hfu.symm⟩

/-- On a nonempty `Finset`, `finsetLabelingMax s f` is attained at some vertex in `s`. -/
theorem exists_mem_eq_finsetLabelingMax {s : Finset V} (hs : s.Nonempty) (f : V → ℕ) :
    ∃ u ∈ s, f u = finsetLabelingMax s f := by
  rw [finsetLabelingMax_eq_sup' hs]
  obtain ⟨u, hu, hfu⟩ := Finset.exists_mem_eq_sup' hs f
  exact ⟨u, hu, hfu.symm⟩

lemma sub_le_finsetLabelingSpan {s : Finset V} {u v : V} (hu : u ∈ s) (hv : v ∈ s) (f : V → ℕ) :
    f v - f u ≤ finsetLabelingSpan s f := by
  have hmin := finsetLabelingMin_le_apply hu f
  have hmax := apply_le_finsetLabelingMax hv f
  rw [finsetLabelingSpan_def]; omega

lemma natAbs_sub_le_finsetLabelingSpan {s : Finset V} {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    (f : V → ℕ) : Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ finsetLabelingSpan s f := by
  have h1 := sub_le_finsetLabelingSpan hu hv f
  have h2 := sub_le_finsetLabelingSpan hv hu f
  omega

/-- Monotonicity of `finsetLabelingSpan` under `Finset` inclusion. -/
theorem finsetLabelingSpan_mono {s t : Finset V} (hst : s ⊆ t) (f : V → ℕ) :
    finsetLabelingSpan s f ≤ finsetLabelingSpan t f := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu, hmin⟩ := exists_mem_eq_finsetLabelingMin hs f
    obtain ⟨v, hv, hmax⟩ := exists_mem_eq_finsetLabelingMax hs f
    rw [finsetLabelingSpan_def, ← hmax, ← hmin]
    exact sub_le_finsetLabelingSpan (hst hu) (hst hv) f
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetLabelingSpan_empty]
    exact Nat.zero_le _

/-- Subtracting `finsetLabelingMin s f` normalizes the minimum label on `s` to `0`. -/
theorem finsetLabelingMin_sub_min (s : Finset V) (f : V → ℕ) :
    finsetLabelingMin s (fun v ↦ f v - finsetLabelingMin s f) = 0 := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu, hfu⟩ := exists_mem_eq_finsetLabelingMin hs f
    have hle := finsetLabelingMin_le_apply hu (fun v ↦ f v - finsetLabelingMin s f)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetLabelingMin_empty]

/-- Subtracting `finsetLabelingMin s f` normalizes the maximum label on `s` to
`finsetLabelingSpan s f`. -/
theorem finsetLabelingMax_sub_min (s : Finset V) (f : V → ℕ) :
    finsetLabelingMax s (fun v ↦ f v - finsetLabelingMin s f) = finsetLabelingSpan s f := by
  by_cases hs : s.Nonempty
  · obtain ⟨w, hw, hfw⟩ := exists_mem_eq_finsetLabelingMin hs f
    obtain ⟨v, hv, hfv⟩ := exists_mem_eq_finsetLabelingMax hs f
    apply le_antisymm
    · rw [finsetLabelingMax_eq_sup' hs]
      refine Finset.sup'_le hs _ fun u hu ↦ ?_
      rw [← hfw]
      exact sub_le_finsetLabelingSpan hw hu f
    · have hle := apply_le_finsetLabelingMax hv (fun x ↦ f x - finsetLabelingMin s f)
      rw [finsetLabelingSpan_def, ← hfv]
      exact hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetLabelingMax_empty, finsetLabelingSpan_empty]

/-- Subtracting `finsetLabelingMin s f` preserves `finsetLabelingSpan s f`. -/
theorem finsetLabelingSpan_sub_min (s : Finset V) (f : V → ℕ) :
    finsetLabelingSpan s (fun v ↦ f v - finsetLabelingMin s f) = finsetLabelingSpan s f := by
  rw [finsetLabelingSpan_def, finsetLabelingMax_sub_min, finsetLabelingMin_sub_min, Nat.sub_zero]

/-- On a nonempty `s : Finset V`, reversing labels via `M - f v` maps the minimum to
`M - finsetLabelingMax s f`. -/
theorem finsetLabelingMin_const_sub {s : Finset V} (hs : s.Nonempty) (M : ℕ) (f : V → ℕ) :
    finsetLabelingMin s (fun v ↦ M - f v) = M - finsetLabelingMax s f := by
  obtain ⟨v, hv, hfv⟩ := exists_mem_eq_finsetLabelingMax hs f
  apply le_antisymm
  · have hle := finsetLabelingMin_le_apply hv (fun x ↦ M - f x)
    omega
  · rw [finsetLabelingMin_eq_inf' hs]
    refine Finset.le_inf' hs _ fun u hu ↦ ?_
    have hle := apply_le_finsetLabelingMax hu f
    omega

/-- On a nonempty `s : Finset V`, reversing labels via `M - f v` maps the maximum to
`M - finsetLabelingMin s f`. -/
theorem finsetLabelingMax_const_sub {s : Finset V} (hs : s.Nonempty) (M : ℕ) (f : V → ℕ) :
    finsetLabelingMax s (fun v ↦ M - f v) = M - finsetLabelingMin s f := by
  obtain ⟨u, hu, hfu⟩ := exists_mem_eq_finsetLabelingMin hs f
  apply le_antisymm
  · rw [finsetLabelingMax_eq_sup' hs]
    refine Finset.sup'_le hs _ fun w hw ↦ ?_
    have hle := finsetLabelingMin_le_apply hw f
    omega
  · have hle := apply_le_finsetLabelingMax hu (fun x ↦ M - f x)
    omega

/-- Under an upper bound `M` on `s : Finset V`, reversing labels via `M - f v` preserves
`finsetLabelingSpan s f`. -/
theorem finsetLabelingSpan_const_sub {s : Finset V} {f : V → ℕ} {M : ℕ}
    (hM : ∀ u ∈ s, f u ≤ M) :
    finsetLabelingSpan s (fun v ↦ M - f v) = finsetLabelingSpan s f := by
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv, hfv⟩ := exists_mem_eq_finsetLabelingMax hs f
    have hMv : finsetLabelingMax s f ≤ M := hfv ▸ hM v hv
    have hminle := finsetLabelingMin_le_finsetLabelingMax s f
    rw [finsetLabelingSpan_def, finsetLabelingMax_const_sub hs M f,
      finsetLabelingMin_const_sub hs M f, finsetLabelingSpan_def]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetLabelingSpan_empty, finsetLabelingSpan_empty]

end FinsetSpan

section SetSpan

variable {V W : Type*}

/-- Minimum value of `f : V → ℕ` on a subset `s : Set V` of a finite type, defaulting to `0` on
`∅`. -/
noncomputable def setLabelingMin [Finite V] (s : Set V) (f : V → ℕ) : ℕ :=
  finsetLabelingMin s.toFinite.toFinset f

/-- Maximum value of `f : V → ℕ` on a subset `s : Set V` of a finite type, defaulting to `0` on
`∅`. -/
noncomputable def setLabelingMax [Finite V] (s : Set V) (f : V → ℕ) : ℕ :=
  finsetLabelingMax s.toFinite.toFinset f

/-- Span `setLabelingMax s f - setLabelingMin s f` of `f : V → ℕ` on `s : Set V` (`0` on `∅`). -/
noncomputable def setLabelingSpan [Finite V] (s : Set V) (f : V → ℕ) : ℕ :=
  setLabelingMax s f - setLabelingMin s f

lemma setLabelingMin_def [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingMin s f = finsetLabelingMin s.toFinite.toFinset f := by rfl

lemma setLabelingMax_def [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingMax s f = finsetLabelingMax s.toFinite.toFinset f := by rfl

lemma setLabelingSpan_def [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingSpan s f = setLabelingMax s f - setLabelingMin s f := by rfl

lemma setLabelingSpan_eq_finsetLabelingSpan_toFinset [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingSpan s f = finsetLabelingSpan s.toFinite.toFinset f := by rfl

@[simp] lemma setLabelingMin_empty [Finite V] (f : V → ℕ) : setLabelingMin (∅ : Set V) f = 0 := by
  simp [setLabelingMin]

@[simp] lemma setLabelingMax_empty [Finite V] (f : V → ℕ) : setLabelingMax (∅ : Set V) f = 0 := by
  simp [setLabelingMax]

@[simp] lemma setLabelingSpan_empty [Finite V] (f : V → ℕ) :
    setLabelingSpan (∅ : Set V) f = 0 := by simp [setLabelingSpan]

@[simp] lemma setLabelingMin_singleton [Finite V] (u : V) (f : V → ℕ) :
    setLabelingMin ({u} : Set V) f = f u := by simp [setLabelingMin]

@[simp] lemma setLabelingMax_singleton [Finite V] (u : V) (f : V → ℕ) :
    setLabelingMax ({u} : Set V) f = f u := by simp [setLabelingMax]

@[simp] lemma setLabelingSpan_singleton [Finite V] (u : V) (f : V → ℕ) :
    setLabelingSpan ({u} : Set V) f = 0 := by simp [setLabelingSpan]

@[simp] lemma setLabelingMin_coe_finset [Finite V] (s : Finset V) (f : V → ℕ) :
    setLabelingMin (s : Set V) f = finsetLabelingMin s f := by simp [setLabelingMin]

@[simp] lemma setLabelingMax_coe_finset [Finite V] (s : Finset V) (f : V → ℕ) :
    setLabelingMax (s : Set V) f = finsetLabelingMax s f := by simp [setLabelingMax]

@[simp] lemma setLabelingSpan_coe_finset [Finite V] (s : Finset V) (f : V → ℕ) :
    setLabelingSpan (s : Set V) f = finsetLabelingSpan s f := by
  simp [setLabelingSpan, finsetLabelingSpan]

/-- Every vertex `u ∈ s` satisfies `setLabelingMin s f ≤ f u`. -/
lemma setLabelingMin_le_apply [Finite V] {s : Set V} {u : V} (hu : u ∈ s) (f : V → ℕ) :
    setLabelingMin s f ≤ f u :=
  finsetLabelingMin_le_apply (s.toFinite.mem_toFinset.mpr hu) f

/-- Every vertex `u ∈ s` satisfies `f u ≤ setLabelingMax s f`. -/
lemma apply_le_setLabelingMax [Finite V] {s : Set V} {u : V} (hu : u ∈ s) (f : V → ℕ) :
    f u ≤ setLabelingMax s f :=
  apply_le_finsetLabelingMax (s.toFinite.mem_toFinset.mpr hu) f

lemma setLabelingMin_le_setLabelingMax [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingMin s f ≤ setLabelingMax s f :=
  finsetLabelingMin_le_finsetLabelingMax _ f

/-- On a nonempty subset `s : Set V`, `setLabelingMin s f` is attained at some vertex in `s`. -/
theorem exists_mem_eq_setLabelingMin [Finite V] {s : Set V} (hs : s.Nonempty) (f : V → ℕ) :
    ∃ u ∈ s, f u = setLabelingMin s f := by
  obtain ⟨u, hu, hfu⟩ := exists_mem_eq_finsetLabelingMin (s.toFinite.toFinset_nonempty.mpr hs) f
  exact ⟨u, s.toFinite.mem_toFinset.mp hu, hfu⟩

/-- On a nonempty subset `s : Set V`, `setLabelingMax s f` is attained at some vertex in `s`. -/
theorem exists_mem_eq_setLabelingMax [Finite V] {s : Set V} (hs : s.Nonempty) (f : V → ℕ) :
    ∃ u ∈ s, f u = setLabelingMax s f := by
  obtain ⟨u, hu, hfu⟩ := exists_mem_eq_finsetLabelingMax (s.toFinite.toFinset_nonempty.mpr hs) f
  exact ⟨u, s.toFinite.mem_toFinset.mp hu, hfu⟩

/-- For any `u, v ∈ s`, `f v - f u ≤ setLabelingSpan s f`. -/
lemma sub_le_setLabelingSpan [Finite V] {s : Set V} {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    (f : V → ℕ) : f v - f u ≤ setLabelingSpan s f :=
  sub_le_finsetLabelingSpan (s.toFinite.mem_toFinset.mpr hu) (s.toFinite.mem_toFinset.mpr hv) f

/-- For any `u, v ∈ s`, `|(f u : ℤ) - (f v : ℤ)| ≤ setLabelingSpan s f`. -/
lemma natAbs_sub_le_setLabelingSpan [Finite V] {s : Set V} {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    (f : V → ℕ) : Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ setLabelingSpan s f :=
  natAbs_sub_le_finsetLabelingSpan (s.toFinite.mem_toFinset.mpr hu)
    (s.toFinite.mem_toFinset.mpr hv) f

/-- Monotonicity of `setLabelingSpan` under subset inclusion. -/
theorem setLabelingSpan_mono [Finite V] {s t : Set V} (hst : s ⊆ t) (f : V → ℕ) :
    setLabelingSpan s f ≤ setLabelingSpan t f :=
  finsetLabelingSpan_mono (Set.Finite.toFinset_subset_toFinset.mpr hst) f

/-- Subtracting `setLabelingMin s f` normalizes the minimum label on `s` to `0`. -/
theorem setLabelingMin_sub_min [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingMin s (fun v ↦ f v - setLabelingMin s f) = 0 :=
  finsetLabelingMin_sub_min _ f

/-- Subtracting `setLabelingMin s f` normalizes the maximum label on `s` to
`setLabelingSpan s f`. -/
theorem setLabelingMax_sub_min [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingMax s (fun v ↦ f v - setLabelingMin s f) = setLabelingSpan s f :=
  finsetLabelingMax_sub_min _ f

/-- Subtracting `setLabelingMin s f` preserves `setLabelingSpan s f`. -/
theorem setLabelingSpan_sub_min [Finite V] (s : Set V) (f : V → ℕ) :
    setLabelingSpan s (fun v ↦ f v - setLabelingMin s f) = setLabelingSpan s f :=
  finsetLabelingSpan_sub_min _ f

/-- On a nonempty `s : Set V`, reversing labels via `M - f v` maps the minimum to
`M - setLabelingMax s f`. -/
theorem setLabelingMin_const_sub [Finite V] {s : Set V} (hs : s.Nonempty) (M : ℕ) (f : V → ℕ) :
    setLabelingMin s (fun v ↦ M - f v) = M - setLabelingMax s f :=
  finsetLabelingMin_const_sub (s.toFinite.toFinset_nonempty.mpr hs) M f

/-- On a nonempty `s : Set V`, reversing labels via `M - f v` maps the maximum to
`M - setLabelingMin s f`. -/
theorem setLabelingMax_const_sub [Finite V] {s : Set V} (hs : s.Nonempty) (M : ℕ) (f : V → ℕ) :
    setLabelingMax s (fun v ↦ M - f v) = M - setLabelingMin s f :=
  finsetLabelingMax_const_sub (s.toFinite.toFinset_nonempty.mpr hs) M f

/-- Under an upper bound `M` on `s : Set V`, reversing labels via `M - f v` preserves
`setLabelingSpan s f`. -/
theorem setLabelingSpan_const_sub [Finite V] {s : Set V} {f : V → ℕ} {M : ℕ}
    (hM : ∀ u ∈ s, f u ≤ M) :
    setLabelingSpan s (fun v ↦ M - f v) = setLabelingSpan s f :=
  finsetLabelingSpan_const_sub fun u hu ↦ hM u (s.toFinite.mem_toFinset.mp hu)

/-- Invariance of `setLabelingMin` under image along an equivalence. -/
lemma setLabelingMin_image_equiv [Finite V] [Finite W] (e : V ≃ W) (s : Set V) (f : W → ℕ) :
    setLabelingMin (e '' s) f = setLabelingMin s (f ∘ e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · apply le_antisymm
    · obtain ⟨u, hu, hfu⟩ := exists_mem_eq_setLabelingMin hs (f ∘ e)
      rw [← hfu]; exact setLabelingMin_le_apply (Set.mem_image_of_mem e hu) f
    · obtain ⟨w, hw, hfw⟩ := exists_mem_eq_setLabelingMin (hs.image e) f
      rcases hw with ⟨u, hu, rfl⟩
      rw [← hfw]; exact setLabelingMin_le_apply hu (f ∘ e)

/-- Invariance of `setLabelingMax` under image along an equivalence. -/
lemma setLabelingMax_image_equiv [Finite V] [Finite W] (e : V ≃ W) (s : Set V) (f : W → ℕ) :
    setLabelingMax (e '' s) f = setLabelingMax s (f ∘ e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · apply le_antisymm
    · obtain ⟨w, hw, hfw⟩ := exists_mem_eq_setLabelingMax (hs.image e) f
      rcases hw with ⟨u, hu, rfl⟩
      rw [← hfw]; exact apply_le_setLabelingMax hu (f ∘ e)
    · obtain ⟨u, hu, hfu⟩ := exists_mem_eq_setLabelingMax hs (f ∘ e)
      rw [← hfu]; exact apply_le_setLabelingMax (Set.mem_image_of_mem e hu) f

/-- Invariance of `setLabelingSpan` under image along an equivalence. -/
lemma setLabelingSpan_image_equiv [Finite V] [Finite W] (e : V ≃ W) (s : Set V) (f : W → ℕ) :
    setLabelingSpan (e '' s) f = setLabelingSpan s (f ∘ e) := by
  rw [setLabelingSpan_def, setLabelingSpan_def, setLabelingMax_image_equiv,
    setLabelingMin_image_equiv]

end SetSpan

section GlobalSpan

variable {V : Type*} [Fintype V]

/-- Global minimum label of `f : V → ℕ` on a finite vertex type (`0` if `IsEmpty V`). -/
def labelingMin (f : V → ℕ) : ℕ := finsetLabelingMin Finset.univ f

/-- Global maximum label of `f : V → ℕ` on a finite vertex type (`0` if `IsEmpty V`). -/
def labelingMax (f : V → ℕ) : ℕ := finsetLabelingMax Finset.univ f

/-- Global span `labelingMax f - labelingMin f` of `f : V → ℕ` on a finite vertex type. -/
def labelingSpan (f : V → ℕ) : ℕ := labelingMax f - labelingMin f

lemma labelingMin_def (f : V → ℕ) : labelingMin f = finsetLabelingMin Finset.univ f := by rfl

lemma labelingMax_def (f : V → ℕ) : labelingMax f = finsetLabelingMax Finset.univ f := by rfl

lemma labelingSpan_def (f : V → ℕ) : labelingSpan f = labelingMax f - labelingMin f := by rfl

@[simp] lemma finsetLabelingMin_univ (f : V → ℕ) :
    finsetLabelingMin (Finset.univ : Finset V) f = labelingMin f := by rfl

@[simp] lemma finsetLabelingMax_univ (f : V → ℕ) :
    finsetLabelingMax (Finset.univ : Finset V) f = labelingMax f := by rfl

@[simp] lemma finsetLabelingSpan_univ (f : V → ℕ) :
    finsetLabelingSpan (Finset.univ : Finset V) f = labelingSpan f := by rfl

@[simp] lemma setLabelingMin_univ (f : V → ℕ) :
    setLabelingMin (Set.univ : Set V) f = labelingMin f := by
  rw [← Finset.coe_univ, setLabelingMin_coe_finset, finsetLabelingMin_univ]

@[simp] lemma setLabelingMax_univ (f : V → ℕ) :
    setLabelingMax (Set.univ : Set V) f = labelingMax f := by
  rw [← Finset.coe_univ, setLabelingMax_coe_finset, finsetLabelingMax_univ]

@[simp] lemma setLabelingSpan_univ (f : V → ℕ) :
    setLabelingSpan (Set.univ : Set V) f = labelingSpan f := by
  rw [← Finset.coe_univ, setLabelingSpan_coe_finset, finsetLabelingSpan_univ]

@[simp] lemma labelingMin_of_isEmpty [IsEmpty V] (f : V → ℕ) : labelingMin f = 0 := by
  rw [labelingMin_def, Finset.univ_eq_empty, finsetLabelingMin_empty]

@[simp] lemma labelingMax_of_isEmpty [IsEmpty V] (f : V → ℕ) : labelingMax f = 0 := by
  rw [labelingMax_def, Finset.univ_eq_empty, finsetLabelingMax_empty]

@[simp] lemma labelingSpan_of_subsingleton [Subsingleton V] (f : V → ℕ) : labelingSpan f = 0 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [labelingSpan_def]
  · obtain ⟨u⟩ := hNE
    have huniv : (Finset.univ : Finset V) = {u} := by
      ext x; simp [Subsingleton.elim x u]
    rw [← finsetLabelingSpan_univ, huniv, finsetLabelingSpan_singleton]

lemma labelingMin_le_apply (f : V → ℕ) (u : V) : labelingMin f ≤ f u :=
  finsetLabelingMin_le_apply (Finset.mem_univ u) f

lemma apply_le_labelingMax (f : V → ℕ) (u : V) : f u ≤ labelingMax f :=
  apply_le_finsetLabelingMax (Finset.mem_univ u) f

lemma labelingMin_le_labelingMax (f : V → ℕ) : labelingMin f ≤ labelingMax f :=
  finsetLabelingMin_le_finsetLabelingMax Finset.univ f

/-- On a nonempty finite type, `labelingMin f` is attained at some vertex. -/
theorem exists_eq_labelingMin [Nonempty V] (f : V → ℕ) : ∃ u : V, f u = labelingMin f := by
  obtain ⟨u, -, hfu⟩ := exists_mem_eq_finsetLabelingMin Finset.univ_nonempty f
  exact ⟨u, hfu⟩

/-- On a nonempty finite type, `labelingMax f` is attained at some vertex. -/
theorem exists_eq_labelingMax [Nonempty V] (f : V → ℕ) : ∃ u : V, f u = labelingMax f := by
  obtain ⟨u, -, hfu⟩ := exists_mem_eq_finsetLabelingMax Finset.univ_nonempty f
  exact ⟨u, hfu⟩

lemma sub_le_labelingSpan (f : V → ℕ) (u v : V) : f v - f u ≤ labelingSpan f :=
  sub_le_finsetLabelingSpan (Finset.mem_univ u) (Finset.mem_univ v) f

lemma natAbs_sub_le_labelingSpan (f : V → ℕ) (u v : V) :
    Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ labelingSpan f :=
  natAbs_sub_le_finsetLabelingSpan (Finset.mem_univ u) (Finset.mem_univ v) f

/-- Subtracting `labelingMin f` normalizes the global minimum label to `0`. -/
theorem labelingMin_sub_min (f : V → ℕ) :
    labelingMin (fun v ↦ f v - labelingMin f) = 0 :=
  finsetLabelingMin_sub_min Finset.univ f

/-- Subtracting `labelingMin f` normalizes the global maximum label to `labelingSpan f`. -/
theorem labelingMax_sub_min (f : V → ℕ) :
    labelingMax (fun v ↦ f v - labelingMin f) = labelingSpan f :=
  finsetLabelingMax_sub_min Finset.univ f

/-- Subtracting `labelingMin f` preserves `labelingSpan f`. -/
theorem labelingSpan_sub_min (f : V → ℕ) :
    labelingSpan (fun v ↦ f v - labelingMin f) = labelingSpan f :=
  finsetLabelingSpan_sub_min Finset.univ f

/-- Reversing labels via `M - f v` under a global upper bound `M` preserves `labelingSpan f`. -/
theorem labelingSpan_const_sub {f : V → ℕ} {M : ℕ} (hM : ∀ u, f u ≤ M) :
    labelingSpan (fun v ↦ M - f v) = labelingSpan f :=
  finsetLabelingSpan_const_sub fun u _ ↦ hM u

end GlobalSpan

/-! ### 3. Induced Strictly Increasing Enumeration and Telescoping Identity -/

section SortedEnumeration

variable {V : Type*}

/-- Given a `Finset` `s` on which `f : V → ℕ` is injective, `radioOrderEquiv s f hinj` is the
unique bijection `Fin s.card ≃ {x // x ∈ s}` enumerating `s` in strictly `f`-increasing order. -/
noncomputable def radioOrderEquiv (s : Finset V) (f : V → ℕ) (hinj : Set.InjOn f ↑s) :
    Fin s.card ≃ {x // x ∈ s} :=
  ((s.image f).orderIsoOfFin (s.card_image_of_injOn hinj)).toEquiv.trans <|
    (Equiv.subtypeEquivRight fun _ ↦ s.mem_image).trans <|
      (Equiv.Set.imageOfInjOn f (s : Set V) hinj).symm.trans <|
        Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe

private lemma f_radioOrderEquiv_eq_orderEmbOfFin (s : Finset V) (f : V → ℕ)
    (hinj : Set.InjOn f ↑s) (i : Fin s.card) :
    f (radioOrderEquiv s f hinj i) =
      (s.image f).orderEmbOfFin (s.card_image_of_injOn hinj) i := by
  let y := (s.image f).orderIsoOfFin (s.card_image_of_injOn hinj) i
  have hy : y.1 ∈ f '' (s : Set V) := s.mem_image.mp y.2
  let x := (Equiv.Set.imageOfInjOn f (s : Set V) hinj).symm ⟨y.1, hy⟩
  have hfx : (Equiv.Set.imageOfInjOn f (s : Set V) hinj x).1 = y.1 :=
    congrArg Subtype.val ((Equiv.Set.imageOfInjOn f (s : Set V) hinj).apply_symm_apply ⟨y.1, hy⟩)
  exact hfx

/-- Every vertex enumerated by `radioOrderEquiv s f hinj` belongs to `s`. -/
lemma radioOrderEquiv_mem (s : Finset V) (f : V → ℕ) (hinj : Set.InjOn f ↑s) (i : Fin s.card) :
    (radioOrderEquiv s f hinj i : V) ∈ s :=
  (radioOrderEquiv s f hinj i).2

/-- The enumeration `radioOrderEquiv s f hinj` places the labels of `s` in strictly increasing
order. -/
theorem strictMono_radioOrderEquiv (s : Finset V) (f : V → ℕ) (hinj : Set.InjOn f ↑s) :
    StrictMono (fun i : Fin s.card ↦ f (radioOrderEquiv s f hinj i)) := by
  intro i j hij
  dsimp only
  rw [f_radioOrderEquiv_eq_orderEmbOfFin s f hinj i,
    f_radioOrderEquiv_eq_orderEmbOfFin s f hinj j]
  exact ((s.image f).orderEmbOfFin (s.card_image_of_injOn hinj)).strictMono hij

/-- Uniqueness of the strictly `f`-increasing enumeration: any equivalence
`e : Fin s.card ≃ {x // x ∈ s}` with `StrictMono (fun i ↦ f (e i))` equals
`radioOrderEquiv s f hinj`. -/
theorem radioOrderEquiv_unique (s : Finset V) (f : V → ℕ) (hinj : Set.InjOn f ↑s)
    (e : Fin s.card ≃ {x // x ∈ s}) (hmono : StrictMono (fun i : Fin s.card ↦ f (e i))) :
    e = radioOrderEquiv s f hinj := by
  have hfe : (fun i : Fin s.card ↦ f (e i)) =
      (s.image f).orderEmbOfFin (s.card_image_of_injOn hinj) :=
    Finset.orderEmbOfFin_unique (s.card_image_of_injOn hinj)
      (fun i ↦ Finset.mem_image_of_mem f (e i).2) hmono
  ext i
  apply hinj (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (radioOrderEquiv s f hinj i).2)
  rw [f_radioOrderEquiv_eq_orderEmbOfFin s f hinj i]
  exact congrFun hfe i

/-- Ordered-index radio separation along `radioOrderEquiv`: for `i < j`, the jump from `v_i` to
`v_j` is at least `G.diam + 1 - G.dist v_i v_j`. -/
theorem radioOrderEquiv_le_sub_of_lt {G : SimpleGraph V} {s : Finset V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G ↑s f) (hinj : Set.InjOn f ↑s) {i j : Fin s.card} (hij : i < j) :
    G.diam + 1 - G.dist (radioOrderEquiv s f hinj i) (radioOrderEquiv s f hinj j) ≤
      f (radioOrderEquiv s f hinj j) - f (radioOrderEquiv s f hinj i) := by
  have hne_sub : radioOrderEquiv s f hinj i ≠ radioOrderEquiv s f hinj j :=
    (radioOrderEquiv s f hinj).injective.ne hij.ne
  have hne : (radioOrderEquiv s f hinj i : V) ≠ (radioOrderEquiv s f hinj j : V) :=
    Subtype.coe_ne_coe.mpr hne_sub
  exact hf.le_sub_of_le (Finset.mem_coe.mpr (radioOrderEquiv_mem s f hinj i))
    (Finset.mem_coe.mpr (radioOrderEquiv_mem s f hinj j)) hne
    (strictMono_radioOrderEquiv s f hinj hij).le

/-- Single-step radio separation between consecutive vertices `v_r` and `v_{r + 1}` in
`radioOrderEquiv`. -/
theorem radioOrderEquiv_step {G : SimpleGraph V} {s : Finset V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G ↑s f) (hinj : Set.InjOn f ↑s) {r : ℕ} (hr : r + 1 < s.card) :
    G.diam + 1 - G.dist (radioOrderEquiv s f hinj ⟨r, by omega⟩)
        (radioOrderEquiv s f hinj ⟨r + 1, hr⟩) ≤
      f (radioOrderEquiv s f hinj ⟨r + 1, hr⟩) -
        f (radioOrderEquiv s f hinj ⟨r, by omega⟩) :=
  radioOrderEquiv_le_sub_of_lt hf hinj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))

/-- Two-step radio separation between `v_r` and `v_{r + 2}` in `radioOrderEquiv`. -/
theorem radioOrderEquiv_two_step {G : SimpleGraph V} {s : Finset V} {f : V → ℕ}
    (hf : IsRadioLabelingOn G ↑s f) (hinj : Set.InjOn f ↑s) {r : ℕ} (hr : r + 2 < s.card) :
    G.diam + 1 - G.dist (radioOrderEquiv s f hinj ⟨r, by omega⟩)
        (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) ≤
      f (radioOrderEquiv s f hinj ⟨r + 2, hr⟩) -
        f (radioOrderEquiv s f hinj ⟨r, by omega⟩) :=
  radioOrderEquiv_le_sub_of_lt hf hinj (Fin.mk_lt_mk.mpr (by omega))

/-- On a nonempty `Finset` `s`, the initial vertex `v_0` of `radioOrderEquiv` attains
`finsetLabelingMin s f`. -/
theorem f_radioOrderEquiv_zero_eq_finsetLabelingMin {s : Finset V} (hs : s.Nonempty)
    (f : V → ℕ) (hinj : Set.InjOn f ↑s) :
    f (radioOrderEquiv s f hinj ⟨0, Finset.card_pos.mpr hs⟩) = finsetLabelingMin s f := by
  apply le_antisymm
  · rw [finsetLabelingMin_eq_inf' hs]
    refine Finset.le_inf' hs f fun x hx ↦ ?_
    let j := (radioOrderEquiv s f hinj).symm ⟨x, hx⟩
    have hj : (radioOrderEquiv s f hinj j : V) = x :=
      congrArg Subtype.val ((radioOrderEquiv s f hinj).apply_symm_apply ⟨x, hx⟩)
    rw [← hj]
    exact (strictMono_radioOrderEquiv s f hinj).monotone (Nat.zero_le j.val)
  · exact finsetLabelingMin_le_apply (radioOrderEquiv_mem s f hinj _) f

/-- On a nonempty `Finset` `s`, the final vertex `v_{|s| - 1}` of `radioOrderEquiv` attains
`finsetLabelingMax s f`. -/
theorem f_radioOrderEquiv_last_eq_finsetLabelingMax {s : Finset V} (hs : s.Nonempty)
    (f : V → ℕ) (hinj : Set.InjOn f ↑s) :
    f (radioOrderEquiv s f hinj
        ⟨s.card - 1, Nat.sub_lt (Finset.card_pos.mpr hs) Nat.zero_lt_one⟩) =
      finsetLabelingMax s f := by
  apply le_antisymm
  · exact apply_le_finsetLabelingMax (radioOrderEquiv_mem s f hinj _) f
  · rw [finsetLabelingMax_eq_sup' hs]
    refine Finset.sup'_le hs f fun x hx ↦ ?_
    let j := (radioOrderEquiv s f hinj).symm ⟨x, hx⟩
    have hj : (radioOrderEquiv s f hinj j : V) = x :=
      congrArg Subtype.val ((radioOrderEquiv s f hinj).apply_symm_apply ⟨x, hx⟩)
    have hjle : j ≤ ⟨s.card - 1, Nat.sub_lt (Finset.card_pos.mpr hs) Nat.zero_lt_one⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2)
    rw [← hj]
    exact (strictMono_radioOrderEquiv s f hinj).monotone hjle

private lemma le_of_monotone_on (g : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, g i ≤ g (i + 1)) → g 0 ≤ g k
  | 0, _ => le_rfl
  | k + 1, hmono =>
    (le_of_monotone_on g k fun i hi ↦ hmono i (by omega)).trans (hmono k (Nat.lt_succ_self k))

private lemma sum_range_sub_of_monotone_on (g : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, g i ≤ g (i + 1)) →
      ∑ i ∈ Finset.range k, (g (i + 1) - g i) = g k - g 0
  | 0, _ => by simp
  | k + 1, hmono => by
    rw [Finset.sum_range_succ, sum_range_sub_of_monotone_on g k fun i hi ↦ hmono i (by omega)]
    have h0k : g 0 ≤ g k := le_of_monotone_on g k fun i hi ↦ hmono i (by omega)
    have hk1 : g k ≤ g (k + 1) := hmono k (Nat.lt_succ_self k)
    omega

/-- **Telescoping span identity**: on a nonempty `Finset` `s` on which `f` is injective, the span
`finsetLabelingSpan s f` equals the sum of consecutive label differences along
`radioOrderEquiv s f hinj`. -/
theorem finsetLabelingSpan_eq_sum_radioOrderEquiv_sub {s : Finset V} (hs : s.Nonempty)
    (f : V → ℕ) (hinj : Set.InjOn f ↑s) :
    finsetLabelingSpan s f =
      ∑ r : Fin (s.card - 1),
        (f (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩) -
          f (radioOrderEquiv s f hinj ⟨r.val, by omega⟩)) := by
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  let g : ℕ → ℕ := fun i ↦ if hi : i < s.card then f (radioOrderEquiv s f hinj ⟨i, hi⟩) else 0
  have hmono : ∀ i < s.card - 1, g i ≤ g (i + 1) := by
    intro i hi
    have hi0 : i < s.card := by omega
    have hi1 : i + 1 < s.card := by omega
    simp only [g, hi0, hi1, ↓reduceDIte]
    exact (strictMono_radioOrderEquiv s f hinj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).le
  have hsum :
      ∑ r : Fin (s.card - 1),
          (f (radioOrderEquiv s f hinj ⟨r.val + 1, by omega⟩) -
            f (radioOrderEquiv s f hinj ⟨r.val, by omega⟩)) =
        ∑ i ∈ Finset.range (s.card - 1), (g (i + 1) - g i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i) (s.card - 1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr0 : r.val < s.card := by omega
    have hr1 : r.val + 1 < s.card := by omega
    simp only [g, hr0, hr1, ↓reduceDIte]
  rw [hsum, sum_range_sub_of_monotone_on g (s.card - 1) hmono]
  have hlast : s.card - 1 < s.card := Nat.sub_lt hpos Nat.zero_lt_one
  simp only [g, hlast, hpos, ↓reduceDIte, f_radioOrderEquiv_last_eq_finsetLabelingMax hs f hinj,
    f_radioOrderEquiv_zero_eq_finsetLabelingMin hs f hinj, finsetLabelingSpan_def]

end SortedEnumeration

/-! ### 4. Ambient Subset, Subgraph, and Global Radio Numbers -/

section RadioNumbers

variable {V W : Type*}

/-- Every finite simple graph `G` admits a global radio labeling `f : V → ℕ`, constructed explicitly
by scaling an enumeration of `V` by `G.diam + 1`. -/
theorem exists_isDiamRadioLabeling [Finite V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsDiamRadioLabeling G f := by
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ (G.diam + 1) * (e v).val, isDiamRadioLabeling_iff_le.mpr ?_⟩
  intro u v hne hle
  have hene : (e u).val ≠ (e v).val := fun h ↦ hne (e.injective (Fin.ext h))
  have hlt : (e u).val < (e v).val := by
    rcases lt_or_gt_of_ne hene with h | h
    · exact h
    · exfalso
      have : (G.diam + 1) * (e v).val < (G.diam + 1) * (e u).val :=
        Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)
      omega
  calc G.diam + 1 - G.dist u v
    _ ≤ G.diam + 1 := Nat.sub_le _ _
    _ = (G.diam + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (G.diam + 1) * ((e v).val - (e u).val) := Nat.mul_le_mul_left _ (by omega)
    _ = (G.diam + 1) * (e v).val - (G.diam + 1) * (e u).val := Nat.mul_sub_left_distrib _ _ _

/-- Every subset `s` of a finite simple graph `G` admits an ambient radio labeling on `s`. -/
theorem exists_isRadioLabelingOn [Finite V] (G : SimpleGraph V) (s : Set V) :
    ∃ f : V → ℕ, IsRadioLabelingOn G s f := by
  obtain ⟨f, hf⟩ := exists_isDiamRadioLabeling G
  exact ⟨f, hf.isRadioLabelingOn s⟩

/-- The **subset ambient radio number** $\mathrm{rn}_G(s)$ of a subset `s : Set V` in a finite
graph `G` is the minimum span `setLabelingSpan s f` over all ambient radio labelings `f` of `G` on
`s`. -/
noncomputable def subsetRadioNumber [Finite V] (G : SimpleGraph V) (s : Set V) : ℕ :=
  sInf (setLabelingSpan s '' {f : V → ℕ | IsRadioLabelingOn G s f})

/-- The **subgraph ambient radio number** $\mathrm{rn}_G(H)$ of a subgraph `H : G.Subgraph` in a
finite graph `G` is `subsetRadioNumber G H.verts`. -/
noncomputable def subgraphAmbientRadioNumber [Finite V] (G : SimpleGraph V)
    (H : G.Subgraph) : ℕ :=
  subsetRadioNumber G H.verts

/-- The **global radio number** $\mathrm{rn}(G)$ of a finite graph `G` is the minimum global span
`labelingSpan f` over all global radio labelings `f` of `G`. -/
noncomputable def diamRadioNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (labelingSpan '' {f : V → ℕ | IsDiamRadioLabeling G f})

lemma subsetRadioNumber_def [Finite V] (G : SimpleGraph V) (s : Set V) :
    subsetRadioNumber G s =
      sInf (setLabelingSpan s '' {f : V → ℕ | IsRadioLabelingOn G s f}) := by rfl

lemma subgraphAmbientRadioNumber_def [Finite V] (G : SimpleGraph V) (H : G.Subgraph) :
    subgraphAmbientRadioNumber G H = subsetRadioNumber G H.verts := by rfl

lemma diamRadioNumber_def [Fintype V] (G : SimpleGraph V) :
    diamRadioNumber G = sInf (labelingSpan '' {f : V → ℕ | IsDiamRadioLabeling G f}) := by rfl

/-- Every ambient radio labeling `f` on `s` has span at least `subsetRadioNumber G s`. -/
theorem subsetRadioNumber_le_setLabelingSpan [Finite V] {G : SimpleGraph V} {s : Set V}
    {f : V → ℕ} (hf : IsRadioLabelingOn G s f) :
    subsetRadioNumber G s ≤ setLabelingSpan s f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

@[simp] theorem subsetRadioNumber_empty [Finite V] (G : SimpleGraph V) :
    subsetRadioNumber G ∅ = 0 :=
  Nat.eq_zero_of_le_zero <|
    (subsetRadioNumber_le_setLabelingSpan (isRadioLabelingOn_empty G fun _ ↦ 0)).trans_eq
      (setLabelingSpan_empty _)

@[simp] theorem subsetRadioNumber_singleton [Finite V] (G : SimpleGraph V) (u : V) :
    subsetRadioNumber G {u} = 0 :=
  Nat.eq_zero_of_le_zero <|
    (subsetRadioNumber_le_setLabelingSpan (isRadioLabelingOn_singleton G u fun _ ↦ 0)).trans_eq
      (setLabelingSpan_singleton u _)

/-- Normalized attainment of `subsetRadioNumber G s`: there exists an ambient radio labeling `f` of
`G` on `s` realizing `setLabelingSpan s f = subsetRadioNumber G s` with `setLabelingMin s f = 0`
and `setLabelingMax s f = subsetRadioNumber G s`. -/
theorem exists_isRadioLabelingOn_eq_subsetRadioNumber [Finite V] (G : SimpleGraph V) (s : Set V) :
    ∃ f : V → ℕ, IsRadioLabelingOn G s f ∧ setLabelingSpan s f = subsetRadioNumber G s ∧
      setLabelingMin s f = 0 ∧ setLabelingMax s f = subsetRadioNumber G s := by
  have hne : (setLabelingSpan s '' {f : V → ℕ | IsRadioLabelingOn G s f}).Nonempty := by
    obtain ⟨f₀, hf₀⟩ := exists_isRadioLabelingOn G s
    exact ⟨setLabelingSpan s f₀, f₀, hf₀, rfl⟩
  obtain ⟨f, hf, hspan⟩ := Nat.sInf_mem hne
  refine ⟨fun v ↦ f v - setLabelingMin s f,
    hf.sub_const fun u hu ↦ setLabelingMin_le_apply hu f,
    (setLabelingSpan_sub_min s f).trans hspan,
    setLabelingMin_sub_min s f,
    (setLabelingMax_sub_min s f).trans hspan⟩

/-- `subsetRadioNumber G s ≤ k` iff `G` admits an ambient radio labeling on `s` of span `≤ k`. -/
theorem subsetRadioNumber_le_iff [Finite V] {G : SimpleGraph V} {s : Set V} {k : ℕ} :
    subsetRadioNumber G s ≤ k ↔
      ∃ f : V → ℕ, IsRadioLabelingOn G s f ∧ setLabelingSpan s f ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨f, hf, hfk⟩ ↦ (subsetRadioNumber_le_setLabelingSpan hf).trans hfk⟩
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isRadioLabelingOn_eq_subsetRadioNumber G s
  exact ⟨f, hf, hspan.trans_le hle⟩

/-- `k ≤ subsetRadioNumber G s` iff every ambient radio labeling of `G` on `s` has span `≥ k`. -/
theorem le_subsetRadioNumber_iff [Finite V] {G : SimpleGraph V} {s : Set V} {k : ℕ} :
    k ≤ subsetRadioNumber G s ↔
      ∀ f : V → ℕ, IsRadioLabelingOn G s f → k ≤ setLabelingSpan s f := by
  refine ⟨fun hle f hf ↦ hle.trans (subsetRadioNumber_le_setLabelingSpan hf), fun hall ↦ ?_⟩
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isRadioLabelingOn_eq_subsetRadioNumber G s
  exact (hall f hf).trans_eq hspan

/-- Subset monotonicity of the ambient radio number: if `s ⊆ t`, then
`subsetRadioNumber G s ≤ subsetRadioNumber G t`. -/
theorem subsetRadioNumber_mono [Finite V] {G : SimpleGraph V} {s t : Set V} (hst : s ⊆ t) :
    subsetRadioNumber G s ≤ subsetRadioNumber G t := by
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isRadioLabelingOn_eq_subsetRadioNumber G t
  exact (subsetRadioNumber_le_setLabelingSpan (hf.mono hst)).trans
    ((setLabelingSpan_mono hst f).trans_eq hspan)

/-- Every ambient radio labeling on `H.verts` has span at least
`subgraphAmbientRadioNumber G H`. -/
theorem subgraphAmbientRadioNumber_le_setLabelingSpan [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} {f : V → ℕ} (hf : IsRadioLabelingOn G H.verts f) :
    subgraphAmbientRadioNumber G H ≤ setLabelingSpan H.verts f :=
  subsetRadioNumber_le_setLabelingSpan hf

/-- Normalized attainment of `subgraphAmbientRadioNumber G H` on `H.verts`. -/
theorem exists_isRadioLabelingOn_eq_subgraphAmbientRadioNumber [Finite V] (G : SimpleGraph V)
    (H : G.Subgraph) :
    ∃ f : V → ℕ, IsRadioLabelingOn G H.verts f ∧
      setLabelingSpan H.verts f = subgraphAmbientRadioNumber G H ∧
      setLabelingMin H.verts f = 0 ∧
      setLabelingMax H.verts f = subgraphAmbientRadioNumber G H :=
  exists_isRadioLabelingOn_eq_subsetRadioNumber G H.verts

/-- Upper-bound characterization of `subgraphAmbientRadioNumber G H`. -/
theorem subgraphAmbientRadioNumber_le_iff [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {k : ℕ} :
    subgraphAmbientRadioNumber G H ≤ k ↔
      ∃ f : V → ℕ, IsRadioLabelingOn G H.verts f ∧ setLabelingSpan H.verts f ≤ k :=
  subsetRadioNumber_le_iff

/-- Lower-bound characterization of `subgraphAmbientRadioNumber G H`. -/
theorem le_subgraphAmbientRadioNumber_iff [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {k : ℕ} :
    k ≤ subgraphAmbientRadioNumber G H ↔
      ∀ f : V → ℕ, IsRadioLabelingOn G H.verts f → k ≤ setLabelingSpan H.verts f :=
  le_subsetRadioNumber_iff

/-- Subgraph monotonicity of `subgraphAmbientRadioNumber`: if `H₁ ≤ H₂`, then
`subgraphAmbientRadioNumber G H₁ ≤ subgraphAmbientRadioNumber G H₂`. -/
theorem subgraphAmbientRadioNumber_mono [Finite V] {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (h : H₁ ≤ H₂) : subgraphAmbientRadioNumber G H₁ ≤ subgraphAmbientRadioNumber G H₂ :=
  subsetRadioNumber_mono (Subgraph.verts_mono h)

/-- The global radio number `diamRadioNumber G` coincides with `subsetRadioNumber G Set.univ`. -/
theorem diamRadioNumber_eq_subsetRadioNumber_univ [Fintype V] (G : SimpleGraph V) :
    diamRadioNumber G = subsetRadioNumber G Set.univ := by
  rw [diamRadioNumber_def, subsetRadioNumber_def]
  congr 1; ext n; simp [isRadioLabelingOn_univ_iff]

/-- Every subset ambient radio number is bounded above by the global radio number. -/
theorem subsetRadioNumber_le_diamRadioNumber [Fintype V] (G : SimpleGraph V) (s : Set V) :
    subsetRadioNumber G s ≤ diamRadioNumber G := by
  rw [diamRadioNumber_eq_subsetRadioNumber_univ G]
  exact subsetRadioNumber_mono (Set.subset_univ s)

/-- Every subgraph ambient radio number is bounded above by the global radio number. -/
theorem subgraphAmbientRadioNumber_le_diamRadioNumber [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) : subgraphAmbientRadioNumber G H ≤ diamRadioNumber G :=
  subsetRadioNumber_le_diamRadioNumber G H.verts

/-- Every global radio labeling `f` of `G` has span at least `diamRadioNumber G`. -/
theorem diamRadioNumber_le_labelingSpan [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDiamRadioLabeling G f) : diamRadioNumber G ≤ labelingSpan f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

@[simp] theorem diamRadioNumber_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    diamRadioNumber G = 0 :=
  Nat.eq_zero_of_le_zero <|
    (diamRadioNumber_le_labelingSpan (isDiamRadioLabeling_of_subsingleton G fun _ ↦ 0)).trans_eq
      (labelingSpan_of_subsingleton _)

/-- Normalized attainment of `diamRadioNumber G`: there exists a global radio labeling `f` of `G`
realizing `labelingSpan f = diamRadioNumber G` with `labelingMin f = 0` and
`labelingMax f = diamRadioNumber G`. -/
theorem exists_isDiamRadioLabeling_eq_diamRadioNumber [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsDiamRadioLabeling G f ∧ labelingSpan f = diamRadioNumber G ∧
      labelingMin f = 0 ∧ labelingMax f = diamRadioNumber G := by
  have hne : (labelingSpan '' {f : V → ℕ | IsDiamRadioLabeling G f}).Nonempty := by
    obtain ⟨f₀, hf₀⟩ := exists_isDiamRadioLabeling G
    exact ⟨labelingSpan f₀, f₀, hf₀, rfl⟩
  obtain ⟨f, hf, hspan⟩ := Nat.sInf_mem hne
  refine ⟨fun v ↦ f v - labelingMin f,
    hf.sub_const fun u ↦ labelingMin_le_apply f u,
    (labelingSpan_sub_min f).trans hspan,
    labelingMin_sub_min f,
    (labelingMax_sub_min f).trans hspan⟩

/-- `diamRadioNumber G ≤ k` iff `G` admits a global radio labeling of span at most `k`. -/
theorem diamRadioNumber_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    diamRadioNumber G ≤ k ↔ ∃ f : V → ℕ, IsDiamRadioLabeling G f ∧ labelingSpan f ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨f, hf, hfk⟩ ↦ (diamRadioNumber_le_labelingSpan hf).trans hfk⟩
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isDiamRadioLabeling_eq_diamRadioNumber G
  exact ⟨f, hf, hspan.trans_le hle⟩

/-- `k ≤ diamRadioNumber G` iff every global radio labeling of `G` has span at least `k`. -/
theorem le_diamRadioNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ diamRadioNumber G ↔ ∀ f : V → ℕ, IsDiamRadioLabeling G f → k ≤ labelingSpan f := by
  refine ⟨fun hle f hf ↦ hle.trans (diamRadioNumber_le_labelingSpan hf), fun hall ↦ ?_⟩
  obtain ⟨f, hf, hspan, -, -⟩ := exists_isDiamRadioLabeling_eq_diamRadioNumber G
  exact (hall f hf).trans_eq hspan

/-- Isomorphism invariance of `subsetRadioNumber` under image along `e : G ≃g G'`. -/
theorem Iso.subsetRadioNumber_image [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (s : Set V) :
    subsetRadioNumber G' (e '' s) = subsetRadioNumber G s := by
  apply le_antisymm
  · obtain ⟨f, hf, hspan, -, -⟩ := exists_isRadioLabelingOn_eq_subsetRadioNumber G s
    have hf' : IsRadioLabelingOn G' (e '' s) (f ∘ e.symm) :=
      (Iso.isRadioLabelingOn_image_comp_symm_iff e s f).mpr hf
    have hcomp : (f ∘ e.symm) ∘ e.toEquiv = f := funext fun v ↦ congrArg f (e.symm_apply_apply v)
    calc subsetRadioNumber G' (e '' s)
      _ ≤ setLabelingSpan (e '' s) (f ∘ e.symm) := subsetRadioNumber_le_setLabelingSpan hf'
      _ = setLabelingSpan s ((f ∘ e.symm) ∘ e.toEquiv) :=
          setLabelingSpan_image_equiv e.toEquiv s (f ∘ e.symm)
      _ = subsetRadioNumber G s := by rw [hcomp, hspan]
  · obtain ⟨g, hg, hspan, -, -⟩ := exists_isRadioLabelingOn_eq_subsetRadioNumber G' (e '' s)
    have hg' : IsRadioLabelingOn G s (g ∘ e) := (Iso.isRadioLabelingOn_iff e s g).mpr hg
    calc subsetRadioNumber G s
      _ ≤ setLabelingSpan s (g ∘ e) := subsetRadioNumber_le_setLabelingSpan hg'
      _ = setLabelingSpan (e '' s) g := (setLabelingSpan_image_equiv e.toEquiv s g).symm
      _ = subsetRadioNumber G' (e '' s) := hspan

/-- Isomorphism invariance of the global radio number: `e : G ≃g G'` implies
`diamRadioNumber G = diamRadioNumber G'`. -/
theorem Iso.diamRadioNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : diamRadioNumber G = diamRadioNumber G' := by
  rw [diamRadioNumber_eq_subsetRadioNumber_univ G, diamRadioNumber_eq_subsetRadioNumber_univ G',
    ← Iso.subsetRadioNumber_image e Set.univ, Set.image_univ_of_surjective e.surjective]

end RadioNumbers

/-! ### 5. Concrete Positive and Negative Witnesses on $K_2$ -/

section Witnesses

/-- On $K_2$, the coordinate valuation `Fin.val : Fin 2 → ℕ` is a valid global radio labeling. -/
theorem isDiamRadioLabeling_top_fin_two_val :
    IsDiamRadioLabeling (⊤ : SimpleGraph (Fin 2)) Fin.val := by
  refine isDiamRadioLabeling_iff_le.mpr fun u v hne hle ↦ ?_
  rw [diam_top, dist_top_of_ne hne]
  have huv : u.val ≠ v.val := Fin.val_ne_of_ne hne
  omega

/-- On $K_2$, the constant-zero map fails the radio separation condition between `0` and `1`. -/
theorem not_isDiamRadioLabeling_top_fin_two_zero :
    ¬ IsDiamRadioLabeling (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) := by
  intro hf
  have h := hf (u := 0) (v := 1) (by decide)
  rw [diam_top, dist_top_of_ne (by decide)] at h
  dsimp only at h; omega

/-- Exact radio number of $K_2$: `diamRadioNumber (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem diamRadioNumber_top_fin_two : diamRadioNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  apply le_antisymm
  · refine (diamRadioNumber_le_labelingSpan isDiamRadioLabeling_top_fin_two_val).trans ?_
    have hmax : labelingMax (Fin.val : Fin 2 → ℕ) ≤ 1 := by
      rw [labelingMax_def, finsetLabelingMax_eq_sup' Finset.univ_nonempty]
      exact Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by omega
    rw [labelingSpan_def]; omega
  · refine le_diamRadioNumber_iff.mpr fun f hf ↦ ?_
    have hrad := hf (u := 0) (v := 1) (by decide)
    rw [diam_top, dist_top_of_ne (by decide)] at hrad
    have hle := natAbs_sub_le_labelingSpan f 0 1
    omega

end Witnesses

end PaperLib.SimpleGraph
