module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Fiberwise Proper Sets, Upper Hemicontinuity, and Fine Approximation

This module develops the general point-set and metric topology of subsets `K ⊆ T × X` fibered over
a parameter space `T` via the first projection `Prod.fst : T × X → T`, together with set-valued
maps `F : T → Set X` and fiberwise uniform approximation controlled by positive error functions
`ε : T → ℝ`.

## Main declarations

* `ProperFiber.fiberSlice`, `ProperFiber.fiberGraph`, `ProperFiber.fiberRestrict`: fiberwise slices
  `K_t = {x : X | (t, x) ∈ K}`, total graphs `{(t, x) : T × X | x ∈ F t}`, and base restrictions
  `K ∩ (S ×ˢ Set.univ)`.
* `ProperFiber.IsProperOver`: closed subsets `K ⊆ T × X` whose restricted first projection
  `K → T` is a proper continuous map (`IsProperMap`).
* `ProperFiber.upperHemicontinuousAt_iff_open`, `ProperFiber.upperHemicontinuous_iff_open`:
  open-neighborhood characterization of `UpperHemicontinuousAt` and `UpperHemicontinuous`.
* `ProperFiber.isProperMap_fst_fiberGraph_iff`: for arbitrary topological spaces `T` and `X`, the
  first projection on `fiberGraph F` is proper if and only if every fiber `F t` is compact and `F`
  is upper hemicontinuous.
* `ProperFiber.isClosed_fiberGraph_of_upperHemicontinuous`,
  `ProperFiber.isProperOver_fiberGraph_iff`,
  `ProperFiber.isProperOver_iff_compact_fibers_and_upperHemicontinuous`: closedness of
  compact-valued upper hemicontinuous graphs in `T × X` for Hausdorff `X` and the resulting
  characterization of `IsProperOver`.
* `ProperFiber.isProperOver_iff_isCompact_preimage`, `ProperFiber.isProperOver_iff_isCompact`:
  characterizations of `IsProperOver` via compact preimages over compactly coherent Hausdorff bases
  (including locally compact Hausdorff spaces) and over compact Hausdorff bases.
* `ProperFiber.ApproximatesOnFibers`: fiberwise fine `C⁰` approximation
  `dist (g (t, x)) (f (t, x)) < ε t` along `K ⊆ T × X`, with symmetry, monotonicity, triangle
  inequality, and compact-supremum characterization.
-/

@[expose] public section

namespace ProperFiber

open Filter Set Topology

section SlicesAndGraphs

variable {T X : Type*}

/-- The fiber `K_t = {x : X | (t, x) ∈ K}` of a subset `K ⊆ T × X` over `t : T`. -/
def fiberSlice (K : Set (T × X)) (t : T) : Set X :=
  Prod.mk t ⁻¹' K

/-- Definitional unfolding of `fiberSlice`. -/
theorem fiberSlice_def (K : Set (T × X)) (t : T) :
    fiberSlice K t = Prod.mk t ⁻¹' K :=
  rfl

@[simp]
theorem mem_fiberSlice_iff {K : Set (T × X)} {t : T} {x : X} :
    x ∈ fiberSlice K t ↔ (t, x) ∈ K :=
  Iff.rfl

@[simp]
theorem fiberSlice_empty (t : T) :
    fiberSlice (∅ : Set (T × X)) t = ∅ :=
  rfl

@[simp]
theorem fiberSlice_univ (t : T) :
    fiberSlice (Set.univ : Set (T × X)) t = Set.univ :=
  rfl

@[simp]
theorem fiberSlice_union (K₁ K₂ : Set (T × X)) (t : T) :
    fiberSlice (K₁ ∪ K₂) t = fiberSlice K₁ t ∪ fiberSlice K₂ t :=
  rfl

@[simp]
theorem fiberSlice_inter (K₁ K₂ : Set (T × X)) (t : T) :
    fiberSlice (K₁ ∩ K₂) t = fiberSlice K₁ t ∩ fiberSlice K₂ t :=
  rfl

theorem fiberSlice_mono {K₁ K₂ : Set (T × X)} (h : K₁ ⊆ K₂) (t : T) :
    fiberSlice K₁ t ⊆ fiberSlice K₂ t :=
  fun _ hx ↦ h hx

@[simp]
theorem fiberSlice_prod_of_mem {S : Set T} {L : Set X} {t : T} (ht : t ∈ S) :
    fiberSlice (S ×ˢ L) t = L := by
  ext x
  simp [fiberSlice, ht]

@[simp]
theorem fiberSlice_prod_of_notMem {S : Set T} {L : Set X} {t : T} (ht : t ∉ S) :
    fiberSlice (S ×ˢ L) t = ∅ := by
  ext x
  simp [fiberSlice, ht]

/-- The total graph `{(t, x) : T × X | x ∈ F t}` of a set-valued map `F : T → Set X`. -/
def fiberGraph (F : T → Set X) : Set (T × X) :=
  {p : T × X | p.2 ∈ F p.1}

/-- Definitional unfolding of `fiberGraph`. -/
theorem fiberGraph_def (F : T → Set X) :
    fiberGraph F = {p : T × X | p.2 ∈ F p.1} :=
  rfl

@[simp]
theorem mem_fiberGraph_iff {F : T → Set X} {p : T × X} :
    p ∈ fiberGraph F ↔ p.2 ∈ F p.1 :=
  Iff.rfl

@[simp]
theorem fiberSlice_fiberGraph (F : T → Set X) (t : T) :
    fiberSlice (fiberGraph F) t = F t :=
  rfl

@[simp]
theorem fiberGraph_fiberSlice (K : Set (T × X)) :
    fiberGraph (fiberSlice K) = K := by
  ext ⟨t, x⟩
  rfl

theorem fiberGraph_mono {F₁ F₂ : T → Set X} (h : ∀ t, F₁ t ⊆ F₂ t) :
    fiberGraph F₁ ⊆ fiberGraph F₂ :=
  fun p hp ↦ h p.1 hp

@[simp]
theorem fiberGraph_const (L : Set X) :
    fiberGraph (fun _ : T ↦ L) = Set.univ ×ˢ L := by
  ext ⟨t, x⟩
  simp [fiberGraph]

/-- Restriction `K ∩ (S ×ˢ Set.univ)` of a subset `K ⊆ T × X` over a base subset `S ⊆ T`. -/
def fiberRestrict (K : Set (T × X)) (S : Set T) : Set (T × X) :=
  K ∩ (S ×ˢ Set.univ)

/-- Definitional unfolding of `fiberRestrict`. -/
theorem fiberRestrict_def (K : Set (T × X)) (S : Set T) :
    fiberRestrict K S = K ∩ (S ×ˢ Set.univ) :=
  rfl

@[simp]
theorem mem_fiberRestrict_iff {K : Set (T × X)} {S : Set T} {p : T × X} :
    p ∈ fiberRestrict K S ↔ p ∈ K ∧ p.1 ∈ S := by
  simp [fiberRestrict]

theorem fiberRestrict_subset (K : Set (T × X)) (S : Set T) :
    fiberRestrict K S ⊆ K :=
  inter_subset_left

@[simp]
theorem fiberSlice_fiberRestrict_of_mem {K : Set (T × X)} {S : Set T} {t : T} (ht : t ∈ S) :
    fiberSlice (fiberRestrict K S) t = fiberSlice K t := by
  ext x
  simp [fiberRestrict, ht]

@[simp]
theorem fiberSlice_fiberRestrict_of_notMem {K : Set (T × X)} {S : Set T} {t : T} (ht : t ∉ S) :
    fiberSlice (fiberRestrict K S) t = ∅ := by
  ext x
  simp [fiberRestrict, ht]

end SlicesAndGraphs

section ProperOverAndHemicontinuity

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

/-- Open-neighborhood characterization of `UpperHemicontinuousAt`. -/
theorem upperHemicontinuousAt_iff_open {F : T → Set X} {t₀ : T} :
    UpperHemicontinuousAt F t₀ ↔
      ∀ U : Set X, IsOpen U → F t₀ ⊆ U → ∀ᶠ t in 𝓝 t₀, F t ⊆ U := by
  rw [upperHemicontinuousAt_iff]
  constructor
  · intro h U hU hsub
    exact (h U (hU.mem_nhdsSet.mpr hsub)).mono fun _ ht ↦ subset_of_mem_nhdsSet ht
  · intro h V hV
    rcases mem_nhdsSet_iff_exists.mp hV with ⟨U, hU, hFU, hUV⟩
    exact (h U hU hFU).mono fun _ ht ↦ Filter.mem_of_superset (hU.mem_nhdsSet.mpr ht) hUV

/-- Open-neighborhood characterization of `UpperHemicontinuous`. -/
theorem upperHemicontinuous_iff_open {F : T → Set X} :
    UpperHemicontinuous F ↔
      ∀ (t₀ : T) (U : Set X), IsOpen U → F t₀ ⊆ U → ∀ᶠ t in 𝓝 t₀, F t ⊆ U := by
  simp_rw [upperHemicontinuous_iff, upperHemicontinuousAt_iff_open]

/-- A subset `K ⊆ T × X` is *proper over `T`* if `K` is closed in `T × X` and the restricted first
projection `K → T` is a proper map. -/
def IsProperOver (K : Set (T × X)) : Prop :=
  IsClosed K ∧ IsProperMap (fun p : K ↦ p.1.1)

/-- Definitional unfolding of `IsProperOver`. -/
theorem isProperOver_def (K : Set (T × X)) :
    IsProperOver K ↔ IsClosed K ∧ IsProperMap (fun p : K ↦ p.1.1) :=
  Iff.rfl

theorem IsProperOver.isClosed {K : Set (T × X)} (hK : IsProperOver K) :
    IsClosed K :=
  hK.1

theorem IsProperOver.isProperMap {K : Set (T × X)} (hK : IsProperOver K) :
    IsProperMap (fun p : K ↦ p.1.1) :=
  hK.2

private lemma tube_open_of_compact_fiber {K : Set X} (hK : IsCompact K) {t₀ : T}
    {W : Set (T × X)} (hW : IsOpen W) (hsub : ∀ x ∈ K, (t₀, x) ∈ W) :
    ∃ (U : Set T) (V : Set X), IsOpen U ∧ t₀ ∈ U ∧ IsOpen V ∧ K ⊆ V ∧ U ×ˢ V ⊆ W := by
  have hpoint : ∀ x ∈ K, ∃ U : Set T, ∃ V : Set X,
      IsOpen U ∧ t₀ ∈ U ∧ IsOpen V ∧ x ∈ V ∧ U ×ˢ V ⊆ W := by
    intro x hx
    rcases isOpen_prod_iff.mp hW t₀ x (hsub x hx) with ⟨U, V, hU, hV, htU, hxV, hUV⟩
    exact ⟨U, V, hU, htU, hV, hxV, hUV⟩
  choose! U V hU htU hV hxV hUV using hpoint
  rcases hK.elim_nhds_subcover V (fun x hx ↦ (hV x hx).mem_nhds (hxV x hx)) with ⟨s, hsK, hcov⟩
  refine ⟨⋂ x ∈ s, U x, ⋃ x ∈ s, V x,
    isOpen_biInter_finset fun x hx ↦ hU x (hsK x hx),
    mem_iInter₂.mpr fun x hx ↦ htU x (hsK x hx),
    isOpen_biUnion fun x hx ↦ hV x (hsK x hx), hcov, ?_⟩
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rcases mem_iUnion₂.mp hy with ⟨x, hxs, hyV⟩
  exact hUV x (hsK x hxs) ⟨mem_iInter₂.mp ht x hxs, hyV⟩

private lemma t2_sep_compact_point [T2Space X] {K : Set X} (hK : IsCompact K) {x₀ : X}
    (hx₀ : x₀ ∉ K) :
    ∃ (U V : Set X), IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ x₀ ∈ V ∧ Disjoint U V := by
  have hsep : ∀ y ∈ K, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ x₀ ∈ V ∧ Disjoint U V := by
    intro y hy
    exact t2_separation fun h ↦ hx₀ (h ▸ hy)
  choose! U V hU hV hyU hxV hdisj using hsep
  rcases hK.elim_nhds_subcover U (fun y hy ↦ (hU y hy).mem_nhds (hyU y hy)) with ⟨s, hsK, hcov⟩
  refine ⟨⋃ y ∈ s, U y, ⋂ y ∈ s, V y,
    isOpen_biUnion fun y hy ↦ hU y (hsK y hy),
    isOpen_biInter_finset fun y hy ↦ hV y (hsK y hy), hcov,
    mem_iInter₂.mpr fun y hy ↦ hxV y (hsK y hy), ?_⟩
  rw [Set.disjoint_left]
  intro z hzU hzV
  rcases mem_iUnion₂.mp hzU with ⟨y, hys, hzy⟩
  exact Set.disjoint_left.mp (hdisj y (hsK y hys)) hzy (mem_iInter₂.mp hzV y hys)

/-- For any topological spaces `T` and `X` and any multifunction `F : T → Set X`, the restricted
first projection `fiberGraph F → T` is proper if and only if every fiber `F t` is compact and `F`
is upper hemicontinuous. -/
theorem isProperMap_fst_fiberGraph_iff {F : T → Set X} :
    IsProperMap (fun p : fiberGraph F ↦ p.1.1) ↔
      (∀ t : T, IsCompact (F t)) ∧ UpperHemicontinuous F := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers, upperHemicontinuous_iff_open]
  let π : fiberGraph F → T := fun p ↦ p.1.1
  have hcont : Continuous π := continuous_fst.comp continuous_subtype_val
  constructor
  · rintro ⟨-, hclosed, hfib⟩
    refine ⟨fun t ↦ ?_, fun t₀ U hU hFU ↦ ?_⟩
    · have himg : F t = (fun p : fiberGraph F ↦ p.1.2) '' (π ⁻¹' {t}) := by
        ext x
        constructor
        · intro hx
          exact ⟨⟨(t, x), hx⟩, rfl, rfl⟩
        · rintro ⟨⟨⟨t', x'⟩, hx'⟩, hpt, rfl⟩
          change t' = t at hpt
          subst hpt
          exact hx'
      rw [himg]
      exact (hfib t).image (continuous_snd.comp continuous_subtype_val)
    · let C : Set (fiberGraph F) := {p : fiberGraph F | p.1.2 ∉ U}
      have hC_closed : IsClosed C :=
        hU.isClosed_compl.preimage (continuous_snd.comp continuous_subtype_val)
      have hπC_closed : IsClosed (π '' C) := hclosed C hC_closed
      have ht₀ : t₀ ∉ π '' C := by
        rintro ⟨⟨⟨t', x⟩, hxF⟩, hxU, hpt⟩
        change t' = t₀ at hpt
        subst hpt
        exact hxU (hFU hxF)
      have hnhds : (π '' C)ᶜ ∈ 𝓝 t₀ := hπC_closed.isOpen_compl.mem_nhds ht₀
      refine Filter.Eventually.mono hnhds fun t ht x hxF ↦ ?_
      by_contra hxU
      exact ht ⟨⟨(t, x), hxF⟩, hxU, rfl⟩
  · rintro ⟨hcomp, huhc⟩
    refine ⟨hcont, ?_, fun t ↦ ?_⟩
    · intro C hC
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t₀ ht₀
      rcases isClosed_induced_iff.mp hC with ⟨A, hA_closed, rfl⟩
      have hW_open : IsOpen Aᶜ := hA_closed.isOpen_compl
      have hsub : ∀ x ∈ F t₀, (t₀, x) ∈ Aᶜ := by
        intro x hxF hxA
        exact ht₀ ⟨⟨(t₀, x), hxF⟩, hxA, rfl⟩
      rcases tube_open_of_compact_fiber (hcomp t₀) hW_open hsub with
        ⟨U, V, hU, htU, hV, hFV, hUV⟩
      filter_upwards [hU.mem_nhds htU, huhc t₀ V hV hFV] with t htU' htV hp
      rcases hp with ⟨⟨⟨t', x⟩, hxF⟩, hxA, hpt⟩
      change t' = t at hpt
      subst hpt
      exact hUV ⟨htU', htV hxF⟩ hxA
    · let emb : F t → fiberGraph F := fun x ↦ ⟨(t, x.1), x.2⟩
      have hemb_cont : Continuous emb :=
        Continuous.subtype_mk (Continuous.prodMk_right t |>.comp continuous_subtype_val) _
      have hrange : Set.range emb = π ⁻¹' {t} := by
        ext ⟨⟨t', x⟩, hx⟩
        simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, π, emb]
        constructor
        · rintro ⟨⟨y, _⟩, h⟩
          exact congrArg (fun q : fiberGraph F ↦ q.1.1) h.symm
        · intro h
          subst h
          exact ⟨⟨x, hx⟩, rfl⟩
      rw [← hrange]
      have hcomp_img : IsCompact (emb '' (Set.univ : Set (F t))) := by
        have hF_univ : IsCompact (Set.univ : Set (F t)) :=
          isCompact_iff_isCompact_univ.mp (hcomp t)
        exact hF_univ.image hemb_cont
      simpa [Set.image_univ] using hcomp_img

/-- If `X` is Hausdorff and `F : T → Set X` is an upper hemicontinuous compact-valued map, then
`fiberGraph F` is closed in `T × X`. -/
theorem isClosed_fiberGraph_of_upperHemicontinuous [T2Space X] {F : T → Set X}
    (hcomp : ∀ t : T, IsCompact (F t)) (huhc : UpperHemicontinuous F) :
    IsClosed (fiberGraph F) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨t₀, x₀⟩ hx₀
  change x₀ ∉ F t₀ at hx₀
  rcases t2_sep_compact_point (hcomp t₀) hx₀ with ⟨U, V, hU, hV, hFU, hxV, hdisj⟩
  have hnhdsT : ∀ᶠ t in 𝓝 t₀, F t ⊆ U :=
    (upperHemicontinuous_iff_open.mp huhc) t₀ U hU hFU
  have hprod : (∀ᶠ p : T × X in 𝓝 (t₀, x₀), F p.1 ⊆ U ∧ p.2 ∈ V) := by
    rw [nhds_prod_eq]
    exact hnhdsT.prod_mk (hV.mem_nhds hxV)
  refine hprod.mono fun ⟨t, x⟩ ⟨hFt, hxV'⟩ hxF ↦ ?_
  exact Set.disjoint_left.mp hdisj (hFt hxF) hxV'

/-- Over a Hausdorff fiber `X`, `fiberGraph F` is proper over `T` if and only if every fiber `F t`
is compact and `F` is upper hemicontinuous. -/
theorem isProperOver_fiberGraph_iff [T2Space X] {F : T → Set X} :
    IsProperOver (fiberGraph F) ↔
      (∀ t : T, IsCompact (F t)) ∧ UpperHemicontinuous F := by
  rw [isProperOver_def, isProperMap_fst_fiberGraph_iff]
  exact ⟨fun h ↦ h.2, fun ⟨hc, hu⟩ ↦ ⟨isClosed_fiberGraph_of_upperHemicontinuous hc hu, hc, hu⟩⟩

/-- Over a Hausdorff fiber `X`, a subset `K ⊆ T × X` is proper over `T` if and only if all of its
fibers `fiberSlice K t` are compact and `fiberSlice K` is upper hemicontinuous. -/
theorem isProperOver_iff_compact_fibers_and_upperHemicontinuous [T2Space X] {K : Set (T × X)} :
    IsProperOver K ↔
      (∀ t : T, IsCompact (fiberSlice K t)) ∧ UpperHemicontinuous (fiberSlice K) := by
  conv_lhs => rw [← fiberGraph_fiberSlice K]
  exact isProperOver_fiberGraph_iff

theorem IsProperOver.isCompact_fiberSlice {K : Set (T × X)} (hK : IsProperOver K) (t : T) :
    IsCompact (fiberSlice K t) := by
  have hG : IsProperMap (fun p : fiberGraph (fiberSlice K) ↦ p.1.1) := by
    rw [fiberGraph_fiberSlice]
    exact hK.2
  exact (isProperMap_fst_fiberGraph_iff.mp hG).1 t

theorem IsProperOver.upperHemicontinuous_fiberSlice {K : Set (T × X)} (hK : IsProperOver K) :
    UpperHemicontinuous (fiberSlice K) := by
  have hG : IsProperMap (fun p : fiberGraph (fiberSlice K) ↦ p.1.1) := by
    rw [fiberGraph_fiberSlice]
    exact hK.2
  exact (isProperMap_fst_fiberGraph_iff.mp hG).2

/-- For any compact base set `C ⊆ T`, the restriction of a proper subset `K ⊆ T × X` over `C` is
compact. -/
theorem IsProperOver.isCompact_fiberRestrict {K : Set (T × X)} (hK : IsProperOver K)
    {C : Set T} (hC : IsCompact C) :
    IsCompact (fiberRestrict K C) := by
  let π : K → T := fun p ↦ p.1.1
  have hpre : IsCompact (π ⁻¹' C) := hK.2.isCompact_preimage hC
  have himg : Subtype.val '' (π ⁻¹' C) = fiberRestrict K C := by
    ext ⟨t, x⟩
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      mem_fiberRestrict_iff, π]
    tauto
  rw [← himg]
  exact hpre.image continuous_subtype_val

/-- Over a compactly coherent Hausdorff base `T` (in particular any locally compact Hausdorff
space), `K ⊆ T × X` is proper over `T` if and only if `K` is closed and `K ∩ (C ×ˢ Set.univ)` is
compact for every compact `C ⊆ T`. -/
theorem isProperOver_iff_isCompact_preimage [T2Space T] [CompactlyCoherentSpace T]
    {K : Set (T × X)} :
    IsProperOver K ↔
      IsClosed K ∧ ∀ C : Set T, IsCompact C → IsCompact (fiberRestrict K C) := by
  rw [isProperOver_def, isProperMap_iff_isCompact_preimage]
  let π : K → T := fun p ↦ p.1.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  refine and_congr_right fun hK_closed ↦ ?_
  rw [and_iff_right hπ]
  constructor
  · intro h C hC
    have himg : Subtype.val '' (π ⁻¹' C) = fiberRestrict K C := by
      ext ⟨t, x⟩
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, mem_fiberRestrict_iff, π]
      tauto
    rw [← himg]
    exact (h hC).image continuous_subtype_val
  · intro h C hC
    have hpre_eq : π ⁻¹' C = Subtype.val ⁻¹' (fiberRestrict K C) := by
      ext ⟨⟨t, x⟩, hx⟩
      simp [fiberRestrict, π]
    rw [hpre_eq]
    refine hK_closed.isClosedEmbedding_subtypeVal.isInducing.isCompact_preimage' (h C hC) ?_
    rw [Subtype.range_coe]
    exact fiberRestrict_subset K C

/-- Over a compact Hausdorff base `T` and Hausdorff fiber `X`, `K ⊆ T × X` is proper over `T` if and
only if `K` is compact. -/
theorem isProperOver_iff_isCompact [CompactSpace T] [T2Space T] [T2Space X] {K : Set (T × X)} :
    IsProperOver K ↔ IsCompact K := by
  constructor
  · intro hK
    simpa [fiberRestrict] using hK.isCompact_fiberRestrict isCompact_univ
  · intro hK
    have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
    refine ⟨hK.isClosed, isProperMap_iff_isCompact_preimage.mpr
      ⟨continuous_fst.comp continuous_subtype_val, fun C hC ↦
        hK_univ.of_isClosed_subset
          (hC.isClosed.preimage (continuous_fst.comp continuous_subtype_val))
          (subset_univ _)⟩⟩

@[simp]
theorem isProperOver_empty : IsProperOver (∅ : Set (T × X)) := by
  refine ⟨isClosed_empty, ?_⟩
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_fst.comp continuous_subtype_val, fun s _ ↦ ?_, fun t ↦ ?_⟩
  · convert isClosed_empty
    ext y
    simp
  · convert isCompact_empty
    ext p
    exact False.elim p.2

theorem IsProperOver.union [T2Space X] {K₁ K₂ : Set (T × X)} (h₁ : IsProperOver K₁)
    (h₂ : IsProperOver K₂) :
    IsProperOver (K₁ ∪ K₂) := by
  rw [isProperOver_iff_compact_fibers_and_upperHemicontinuous] at h₁ h₂ ⊢
  refine ⟨fun t ↦ (h₁.1 t).union (h₂.1 t), ?_⟩
  rw [upperHemicontinuous_iff_open]
  intro t₀ U hU hsub
  have hsub₁ : fiberSlice K₁ t₀ ⊆ U := (fiberSlice_mono Set.subset_union_left t₀).trans hsub
  have hsub₂ : fiberSlice K₂ t₀ ⊆ U := (fiberSlice_mono Set.subset_union_right t₀).trans hsub
  filter_upwards [(upperHemicontinuous_iff_open.mp h₁.2) t₀ U hU hsub₁,
    (upperHemicontinuous_iff_open.mp h₂.2) t₀ U hU hsub₂] with t ht₁ ht₂
  exact Set.union_subset ht₁ ht₂

theorem IsProperOver.inter_isClosed {K L : Set (T × X)} (hK : IsProperOver K) (hL : IsClosed L) :
    IsProperOver (K ∩ L) := by
  refine ⟨hK.1.inter hL, ?_⟩
  let C : Set K := (Subtype.val : K → T × X) ⁻¹' L
  have hC : IsClosed C := hL.preimage continuous_subtype_val
  have hrest : IsProperMap (fun x : C ↦ x.1.1.1) := hK.2.restrict hC
  let e : ↥(K ∩ L) ≃ₜ C :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun q ↦ ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk fun p ↦ p.2.1).subtype_mk fun p ↦ p.2.2
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun q ↦ ⟨q.1.2, q.2⟩ }
  exact hrest.comp e.isProperMap

theorem isProperOver_prod [T2Space X] {C : Set T} {L : Set X} (hC : IsClosed C)
    (hL : IsCompact L) :
    IsProperOver (C ×ˢ L) := by
  rw [isProperOver_iff_compact_fibers_and_upperHemicontinuous]
  refine ⟨fun t ↦ ?_, ?_⟩
  · by_cases ht : t ∈ C
    · simpa [ht] using hL
    · simp [ht]
  · rw [upperHemicontinuous_iff_open]
    intro t₀ U hU hsub
    by_cases ht₀ : t₀ ∈ C
    · simp only [fiberSlice_prod_of_mem ht₀] at hsub
      refine Filter.Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ C
      · simpa [ht] using hsub
      · simp [ht]
    · have hnhds : Cᶜ ∈ 𝓝 t₀ := hC.isOpen_compl.mem_nhds ht₀
      refine Filter.Eventually.mono hnhds fun t ht ↦ ?_
      simp [show t ∉ C from ht]

/-- The projection `Prod.fst '' K` of a proper subset `K ⊆ T × X` is closed in `T`. -/
theorem IsProperOver.isClosed_image_fst {K : Set (T × X)} (hK : IsProperOver K) :
    IsClosed (Prod.fst '' K) := by
  have heq : Prod.fst '' K = Set.range (fun p : K ↦ p.1.1) := by
    ext t
    simp [Subtype.exists]
  rw [heq]
  exact hK.2.isClosed_range

/-- The locus `{t : T | fiberSlice K t = ∅}` where a proper subset `K ⊆ T × X` has empty fiber is
open in `T`. -/
theorem IsProperOver.isOpen_setOf_fiberSlice_eq_empty {K : Set (T × X)} (hK : IsProperOver K) :
    IsOpen {t : T | fiberSlice K t = ∅} := by
  have heq : {t : T | fiberSlice K t = ∅} = (Prod.fst '' K)ᶜ := by
    ext t
    simp [Set.eq_empty_iff_forall_notMem, fiberSlice]
  rw [heq]
  exact hK.isClosed_image_fst.isOpen_compl

end ProperOverAndHemicontinuity

section FineApproximation

variable {T X Y : Type*}

/-- Fiberwise fine `C⁰` approximation on `K ⊆ T × X`: `dist (g (t, x)) (f (t, x)) < ε t` for every
`t : T` and `x ∈ fiberSlice K t`. -/
def ApproximatesOnFibers [PseudoMetricSpace Y] (K : Set (T × X)) (f g : T × X → Y)
    (ε : T → ℝ) : Prop :=
  ∀ (t : T), ∀ x ∈ fiberSlice K t, dist (g (t, x)) (f (t, x)) < ε t

/-- Definitional unfolding of `ApproximatesOnFibers`. -/
theorem approximatesOnFibers_def [PseudoMetricSpace Y] (K : Set (T × X)) (f g : T × X → Y)
    (ε : T → ℝ) :
    ApproximatesOnFibers K f g ε ↔
      ∀ (t : T), ∀ x ∈ fiberSlice K t, dist (g (t, x)) (f (t, x)) < ε t :=
  Iff.rfl

theorem ApproximatesOnFibers.symm [PseudoMetricSpace Y] {K : Set (T × X)} {f g : T × X → Y}
    {ε : T → ℝ} (h : ApproximatesOnFibers K f g ε) :
    ApproximatesOnFibers K g f ε :=
  fun t x hx ↦ by simpa [dist_comm] using h t x hx

theorem ApproximatesOnFibers.refl_of_pos [PseudoMetricSpace Y] (K : Set (T × X)) (f : T × X → Y)
    {ε : T → ℝ} (hε : ∀ t, 0 < ε t) :
    ApproximatesOnFibers K f f ε :=
  fun t _ _ ↦ by simpa using hε t

theorem ApproximatesOnFibers.mono_set [PseudoMetricSpace Y] {K₁ K₂ : Set (T × X)}
    (hK : K₁ ⊆ K₂) {f g : T × X → Y} {ε : T → ℝ} (h : ApproximatesOnFibers K₂ f g ε) :
    ApproximatesOnFibers K₁ f g ε :=
  fun t x hx ↦ h t x (hK hx)

theorem ApproximatesOnFibers.mono_eps [PseudoMetricSpace Y] {K : Set (T × X)} {f g : T × X → Y}
    {ε₁ ε₂ : T → ℝ} (h : ApproximatesOnFibers K f g ε₁) (hε : ∀ t, ε₁ t ≤ ε₂ t) :
    ApproximatesOnFibers K f g ε₂ :=
  fun t x hx ↦ (h t x hx).trans_le (hε t)

theorem ApproximatesOnFibers.trans_add [PseudoMetricSpace Y] {K : Set (T × X)}
    {f g h : T × X → Y} {ε₁ ε₂ : T → ℝ}
    (h₁ : ApproximatesOnFibers K f g ε₁) (h₂ : ApproximatesOnFibers K g h ε₂) :
    ApproximatesOnFibers K f h (fun t ↦ ε₁ t + ε₂ t) := by
  intro t x hx
  calc
    dist (h (t, x)) (f (t, x)) ≤ dist (h (t, x)) (g (t, x)) + dist (g (t, x)) (f (t, x)) :=
      dist_triangle _ _ _
    _ < ε₂ t + ε₁ t := add_lt_add (h₂ t x hx) (h₁ t x hx)
    _ = ε₁ t + ε₂ t := add_comm _ _

/-- On a compact fiber `fiberSlice K t` where `x ↦ f (t, x)` and `x ↦ g (t, x)` are continuous and
`0 < ε t`, strict pointwise approximation `< ε t` is equivalent to uniform separation from `ε t` by
a nonnegative bound `c < ε t`. -/
theorem approximatesOnFibers_iff_exists_bound_lt [TopologicalSpace X] [PseudoMetricSpace Y]
    {K : Set (T × X)} (hK : ∀ t, IsCompact (fiberSlice K t)) {f g : T × X → Y}
    (hf : ∀ t, ContinuousOn (fun x ↦ f (t, x)) (fiberSlice K t))
    (hg : ∀ t, ContinuousOn (fun x ↦ g (t, x)) (fiberSlice K t))
    {ε : T → ℝ} (hε : ∀ t, 0 < ε t) :
    ApproximatesOnFibers K f g ε ↔
      ∀ t : T, ∃ c : ℝ, 0 ≤ c ∧ c < ε t ∧ ∀ x ∈ fiberSlice K t, dist (g (t, x)) (f (t, x)) ≤ c := by
  constructor
  · intro h t
    rcases (fiberSlice K t).eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, le_rfl, hε t, fun x hx ↦ ?_⟩
      rw [hempty] at hx
      exact False.elim hx
    · have hcont_dist : ContinuousOn (fun x ↦ dist (g (t, x)) (f (t, x))) (fiberSlice K t) :=
        continuous_dist.comp_continuousOn ((hg t).prodMk (hf t))
      rcases (hK t).exists_isMaxOn hne hcont_dist with ⟨x₀, hx₀, hmax⟩
      exact ⟨dist (g (t, x₀)) (f (t, x₀)), dist_nonneg, h t x₀ hx₀, fun x hx ↦ hmax hx⟩
  · intro h t x hx
    rcases h t with ⟨c, _, hcε, hle⟩
    exact (hle x hx).trans_lt hcε

end FineApproximation

end ProperFiber
