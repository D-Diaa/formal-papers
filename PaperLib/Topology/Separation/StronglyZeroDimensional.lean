module

public import PaperLib.Topology.Algebra.Group.ExtremallyDisconnected
public import PaperLib.Topology.Connected.UltrafilterTree
public import PaperLib.Topology.Separation.PSpace
public import PaperLib.Topology.Separation.ZEmbedded
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Strongly Zero-Dimensional Spaces, Extremal Disconnectedness, and $C^*$-Embeddings

This module develops strongly zero-dimensional topological spaces
(`TopologicalSpace.IsStronglyZeroDimensional`), their relation to zero-dimensionality and
extremal disconnectedness, permanence of extremal disconnectedness under dense embeddings and
Stone--Čech compactifications (building on `IsOpen.extremallyDisconnected` from
`PaperLib.Topology.Algebra.Group.ExtremallyDisconnected`), inheritance of strong
zero-dimensionality along $C^*$-embedded subsets (`TopologicalSpace.IsCStarEmbedded`, from
`PaperLib.Topology.Separation.ZEmbedded`), and examples and non-examples.

1. **Strongly zero-dimensional spaces (`TopologicalSpace.IsStronglyZeroDimensional`)**: spaces in
   which any two disjoint real zero sets are separated by a clopen subset, discrete permanence,
   zero-dimensionality for Tychonoff (and completely regular) spaces, and homeomorphism invariance.
2. **Extremal disconnectedness (Engelking Thm. 6.2.25) and Stone--Čech transfer**: every
   extremally disconnected space is strongly zero-dimensional; dense-inducing and dense-embedding
   domains inherit extremal disconnectedness; for Tychonoff spaces,
   `ExtremallyDisconnected X ↔ ExtremallyDisconnected (StoneCech X)`; and `StoneCech ℕ` is both
   extremally disconnected and strongly zero-dimensional.
3. **$C^*$-embedded subsets (`TopologicalSpace.IsCStarEmbedded`)**: closed-normal and `StoneCech`
   range $C^*$-embeddings, heredity of strong zero-dimensionality along $C^*$-embeddings, and
   the Stone--Čech characterization of strong zero-dimensionality.
4. **Examples and non-examples**: `Bool` and `ℤ` are strongly zero-dimensional, whereas
   `ℝ` (and more generally any nontrivial preconnected Tychonoff space) is not.

## Main declarations

- `TopologicalSpace.IsStronglyZeroDimensional`, `TopologicalSpace.isStronglyZeroDimensional_iff`,
  `TopologicalSpace.isStronglyZeroDimensional_iff_forall_zeroSet`,
  `TopologicalSpace.IsStronglyZeroDimensional.of_discreteTopology`,
  `TopologicalSpace.IsStronglyZeroDimensional.zeroDimensionalSpace_of_completelyRegularSpace`,
  `TopologicalSpace.IsStronglyZeroDimensional.zeroDimensionalSpace`,
  `Homeomorph.isStronglyZeroDimensional_iff`: strongly zero-dimensional spaces and basic API.
- `TopologicalSpace.IsStronglyZeroDimensional.of_extremallyDisconnected`,
  `IsDenseInducing.extremallyDisconnected_domain`,
  `IsDenseEmbedding.extremallyDisconnected_domain`,
  `TopologicalSpace.extremallyDisconnected_stoneCech_iff`,
  `StoneCech.extremallyDisconnected_nat`, `StoneCech.isStronglyZeroDimensional_nat`:
  extremal disconnectedness transfer and Stone--Čech corollaries.
- `TopologicalSpace.IsCStarEmbedded.of_isClosed`,
  `TopologicalSpace.isCStarEmbedded_range_stoneCechUnit`,
  `TopologicalSpace.IsCStarEmbedded.isStronglyZeroDimensional`,
  `TopologicalSpace.IsStronglyZeroDimensional.stoneCech`,
  `TopologicalSpace.IsStronglyZeroDimensional.of_compactSpace_zeroDimensionalSpace`,
  `TopologicalSpace.isStronglyZeroDimensional_stoneCech_iff`,
  `TopologicalSpace.isStronglyZeroDimensional_iff_zeroDimensionalSpace_stoneCech`:
  $C^*$-embeddings, heredity, and the Stone--Čech characterization of strong
  zero-dimensionality.
- `TopologicalSpace.not_isStronglyZeroDimensional_of_preconnectedSpace`,
  `Bool.isStronglyZeroDimensional`, `Int.isStronglyZeroDimensional`,
  `Real.not_isStronglyZeroDimensional`: examples and non-examples.
-/

open Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Strongly zero-dimensional spaces -/

namespace TopologicalSpace

section StronglyZeroDimensional

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space $X$ is *strongly zero-dimensional* if any two disjoint zero sets
$Z_1, Z_2 \in \mathcal{Z}(X)$ are separated by a clopen subset $U \subseteq X$ with
$Z_1 \subseteq U$ and $\mathrm{Disjoint}\,U\,Z_2$. -/
public class IsStronglyZeroDimensional : Prop where
  /-- Disjoint zero sets in $X$ can be separated by a clopen subset. -/
  exists_isClopen_of_disjoint_zeroSets :
    ∀ ⦃Z₁ Z₂ : Set X⦄, Z₁ ∈ zeroSets X → Z₂ ∈ zeroSets X → Disjoint Z₁ Z₂ →
      ∃ U : Set X, IsClopen U ∧ Z₁ ⊆ U ∧ Disjoint U Z₂

/-- Equivalence characterization of `TopologicalSpace.IsStronglyZeroDimensional`. -/
public theorem isStronglyZeroDimensional_iff :
    IsStronglyZeroDimensional X ↔
      ∀ ⦃Z₁ Z₂ : Set X⦄, Z₁ ∈ zeroSets X → Z₂ ∈ zeroSets X → Disjoint Z₁ Z₂ →
        ∃ U : Set X, IsClopen U ∧ Z₁ ⊆ U ∧ Disjoint U Z₂ :=
  ⟨fun h ↦ h.exists_isClopen_of_disjoint_zeroSets, fun h ↦ ⟨h⟩⟩

/-- Function-level characterization of `TopologicalSpace.IsStronglyZeroDimensional`: any two
continuous real-valued functions with disjoint zero sets have their zero sets separated by a
clopen subset. -/
public theorem isStronglyZeroDimensional_iff_forall_zeroSet :
    IsStronglyZeroDimensional X ↔
      ∀ f g : C(X, ℝ), Disjoint f.zeroSet g.zeroSet →
        ∃ U : Set X, IsClopen U ∧ f.zeroSet ⊆ U ∧ Disjoint U g.zeroSet := by
  rw [isStronglyZeroDimensional_iff]
  refine ⟨fun h f g hdisj ↦ h ⟨f, rfl⟩ ⟨g, rfl⟩ hdisj, fun h Z₁ Z₂ hZ₁ hZ₂ hdisj ↦ ?_⟩
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff.mp hZ₁
  obtain ⟨g, rfl⟩ := mem_zeroSets_iff.mp hZ₂
  exact h f g hdisj

/-- Every discrete topological space is strongly zero-dimensional. -/
public instance IsStronglyZeroDimensional.of_discreteTopology [DiscreteTopology X] :
    IsStronglyZeroDimensional X where
  exists_isClopen_of_disjoint_zeroSets Z₁ _ _ _ hdisj :=
    ⟨Z₁, isClopen_discrete Z₁, Subset.rfl, hdisj⟩

/-- Every completely regular strongly zero-dimensional space is zero-dimensional. -/
public theorem IsStronglyZeroDimensional.zeroDimensionalSpace_of_completelyRegularSpace
    [CompletelyRegularSpace X] [IsStronglyZeroDimensional X] : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen) fun x U hxU hU ↦ ?_
  obtain ⟨f, hfc, hfx, hfU⟩ :=
    CompletelyRegularSpace.completely_regular x Uᶜ hU.isClosed_compl (notMem_compl_iff.mpr hxU)
  let g₁ : C(X, ℝ) := ⟨fun y ↦ (f y : ℝ), continuous_subtype_val.comp hfc⟩
  let g₂ : C(X, ℝ) := ⟨fun y ↦ 1 - (f y : ℝ), continuous_const.sub g₁.continuous⟩
  have hdisj : Disjoint g₁.zeroSet g₂.zeroSet := Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    rw [ContinuousMap.mem_zeroSet_iff] at hy₁ hy₂
    have hy1 : (f y : ℝ) = 0 := hy₁
    have hy2 : 1 - (f y : ℝ) = 0 := hy₂
    linarith
  obtain ⟨V, hVc, hg₁V, hVg₂⟩ :=
    IsStronglyZeroDimensional.exists_isClopen_of_disjoint_zeroSets ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ hdisj
  have hxV : x ∈ V := hg₁V (ContinuousMap.mem_zeroSet_iff.mpr (congrArg Subtype.val hfx))
  have hVU : V ⊆ U := fun y hyV ↦ by
    by_contra hyU
    have hf1 : (f y : ℝ) = 1 := congrArg Subtype.val (hfU hyU)
    exact Set.disjoint_left.mp hVg₂ hyV (ContinuousMap.mem_zeroSet_iff.mpr (by
      change 1 - (f y : ℝ) = 0; rw [hf1, sub_self]))
  exact ⟨V, hVc, hxV, hVU⟩

/-- Every Tychonoff ($T_{3\frac{1}{2}}$) strongly zero-dimensional space is zero-dimensional. -/
public theorem IsStronglyZeroDimensional.zeroDimensionalSpace [T35Space X]
    [IsStronglyZeroDimensional X] : ZeroDimensionalSpace X :=
  IsStronglyZeroDimensional.zeroDimensionalSpace_of_completelyRegularSpace

end StronglyZeroDimensional

end TopologicalSpace

private lemma isStronglyZeroDimensional_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : TopologicalSpace.IsStronglyZeroDimensional X) :
    TopologicalSpace.IsStronglyZeroDimensional Y := by
  refine ⟨fun Z₁ Z₂ hZ₁ hZ₂ hdisj ↦ ?_⟩
  obtain ⟨f₁, rfl⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ₁
  obtain ⟨f₂, rfl⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ₂
  let g₁ : C(X, ℝ) := f₁.comp ⟨e, e.continuous⟩
  let g₂ : C(X, ℝ) := f₂.comp ⟨e, e.continuous⟩
  have hdisj' : Disjoint g₁.zeroSet g₂.zeroSet := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp hdisj hx₁ hx₂
  obtain ⟨U, hUc, hg₁U, hUg₂⟩ :=
    hX.exists_isClopen_of_disjoint_zeroSets ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ hdisj'
  refine ⟨e.symm ⁻¹' U, hUc.preimage e.symm.continuous, fun y hy₁ ↦ ?_,
    Set.disjoint_left.mpr fun y hyU hy₂ ↦ ?_⟩
  · refine hg₁U ?_
    rw [ContinuousMap.mem_zeroSet_iff] at hy₁ ⊢
    change f₁ (e (e.symm y)) = 0
    simpa using hy₁
  · refine Set.disjoint_left.mp hUg₂ hyU ?_
    rw [ContinuousMap.mem_zeroSet_iff] at hy₂ ⊢
    change f₂ (e (e.symm y)) = 0
    simpa using hy₂

/-- Homeomorphisms preserve strong zero-dimensionality. -/
public theorem Homeomorph.isStronglyZeroDimensional_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsStronglyZeroDimensional X ↔ TopologicalSpace.IsStronglyZeroDimensional Y :=
  ⟨isStronglyZeroDimensional_of_homeomorph e, isStronglyZeroDimensional_of_homeomorph e.symm⟩

/-! ### 2. Extremal disconnectedness and Stone--Čech transfer -/

namespace TopologicalSpace

/-- Every extremally disconnected topological space is strongly zero-dimensional. -/
public instance IsStronglyZeroDimensional.of_extremallyDisconnected {X : Type*}
    [TopologicalSpace X] [ExtremallyDisconnected X] : IsStronglyZeroDimensional X where
  exists_isClopen_of_disjoint_zeroSets Z₁ Z₂ hZ₁ hZ₂ hdisj := by
    obtain ⟨f₁, rfl⟩ := mem_zeroSets_iff.mp hZ₁
    obtain ⟨f₂, rfl⟩ := mem_zeroSets_iff.mp hZ₂
    let V₁ : Set X := {x : X | |f₁ x| < |f₂ x|}
    let V₂ : Set X := {x : X | |f₂ x| < |f₁ x|}
    have hV₁ : IsOpen V₁ := isOpen_lt f₁.continuous.abs f₂.continuous.abs
    have hV₂ : IsOpen V₂ := isOpen_lt f₂.continuous.abs f₁.continuous.abs
    have hVdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun x h₁ h₂ ↦
      lt_asymm (show |f₁ x| < |f₂ x| from h₁) (show |f₂ x| < |f₁ x| from h₂)
    have hcl_sub : closure V₁ ⊆ V₂ᶜ :=
      closure_minimal hVdisj.subset_compl_right hV₂.isClosed_compl
    refine ⟨closure V₁, ⟨isClosed_closure, ExtremallyDisconnected.open_closure V₁ hV₁⟩,
      fun x hx₁ ↦ subset_closure ?_, Set.disjoint_left.mpr fun x hx_cl hx₂ ↦ ?_⟩
    · have hx_ne : f₂ x ≠ 0 := fun h0 ↦
        Set.disjoint_left.mp hdisj hx₁ (ContinuousMap.mem_zeroSet_iff.mpr h0)
      change |f₁ x| < |f₂ x|
      rw [ContinuousMap.mem_zeroSet_iff.mp hx₁, abs_zero]
      exact abs_pos.mpr hx_ne
    · have hx_ne : f₁ x ≠ 0 := fun h0 ↦
        Set.disjoint_left.mp hdisj (ContinuousMap.mem_zeroSet_iff.mpr h0) hx₂
      have hxV₂ : x ∈ V₂ := by
        change |f₂ x| < |f₁ x|
        rw [ContinuousMap.mem_zeroSet_iff.mp hx₂, abs_zero]
        exact abs_pos.mpr hx_ne
      exact (hcl_sub hx_cl) hxV₂

end TopologicalSpace

/-- If $e : X \to Y$ is dense inducing and $Y$ is extremally disconnected, then $X$ is
extremally disconnected. -/
public theorem IsDenseInducing.extremallyDisconnected_domain {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ExtremallyDisconnected Y] {e : X → Y} (he : IsDenseInducing e) :
    ExtremallyDisconnected X where
  open_closure U hU := by
    obtain ⟨W, hW, rfl⟩ := he.isInducing.isOpen_iff.mp hU
    have hcl_eq : closure (e ⁻¹' W) = e ⁻¹' closure W := by
      refine Subset.antisymm (closure_minimal (fun x hx ↦ subset_closure hx)
        (isClosed_closure.preimage he.continuous)) fun x hx ↦ mem_closure_iff.mpr fun O hO hxO ↦ ?_
      obtain ⟨V, hV, rfl⟩ := he.isInducing.isOpen_iff.mp hO
      obtain ⟨y, hyV, hyW⟩ := mem_closure_iff.mp hx V hV hxO
      obtain ⟨_, ⟨⟨hx'V, hx'W⟩, x', rfl⟩⟩ :=
        he.dense.inter_open_nonempty (V ∩ W) (hV.inter hW) ⟨y, hyV, hyW⟩
      exact ⟨x', hx'V, hx'W⟩
    rw [hcl_eq]
    exact (ExtremallyDisconnected.open_closure W hW).preimage he.continuous

/-- If $e : X \to Y$ is a dense topological embedding and $Y$ is extremally disconnected, then $X$
is extremally disconnected. -/
public theorem IsDenseEmbedding.extremallyDisconnected_domain {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ExtremallyDisconnected Y] {e : X → Y} (he : IsDenseEmbedding e) :
    ExtremallyDisconnected X :=
  he.isDenseInducing.extremallyDisconnected_domain

namespace TopologicalSpace

/-- A Tychonoff ($T_{3\frac{1}{2}}$) space $X$ is extremally disconnected if and only if its
Stone--Čech compactification `StoneCech X` is extremally disconnected. -/
public theorem extremallyDisconnected_stoneCech_iff {X : Type*} [TopologicalSpace X]
    [T35Space X] :
    ExtremallyDisconnected X ↔ ExtremallyDisconnected (StoneCech X) :=
  ⟨fun _ ↦ extremallyDisconnected_stoneCech X,
    fun _ ↦ isDenseEmbedding_stoneCechUnit.extremallyDisconnected_domain⟩

end TopologicalSpace

namespace StoneCech

/-- The Stone--Čech compactification $\beta\mathbb{N}$ of the discrete natural numbers is
extremally disconnected. -/
public theorem extremallyDisconnected_nat : ExtremallyDisconnected (StoneCech ℕ) :=
  have : ExtremallyDisconnected ℕ := ⟨fun _ _ ↦ isOpen_discrete _⟩
  TopologicalSpace.extremallyDisconnected_stoneCech ℕ

/-- The Stone--Čech compactification $\beta\mathbb{N}$ is strongly zero-dimensional. -/
public theorem isStronglyZeroDimensional_nat :
    TopologicalSpace.IsStronglyZeroDimensional (StoneCech ℕ) :=
  have := extremallyDisconnected_nat
  TopologicalSpace.IsStronglyZeroDimensional.of_extremallyDisconnected

end StoneCech

/-! ### 3. $C^*$-embedded subsets and inheritance of strong zero-dimensionality -/

namespace TopologicalSpace

section CStarEmbedded

variable {X : Type*} [TopologicalSpace X]

/-- Every closed subset of a normal topological space is $C^*$-embedded. -/
public theorem IsCStarEmbedded.of_isClosed [NormalSpace X] {s : Set X} (hs : IsClosed s) :
    IsCStarEmbedded s :=
  hs.isCStarEmbedded

private lemma exists_continuous_zero_one_of_disjoint_zeroSets {Y : Type*} [TopologicalSpace Y]
    {Z₁ Z₂ : Set Y} (hZ₁ : Z₁ ∈ zeroSets Y) (hZ₂ : Z₂ ∈ zeroSets Y) (hdisj : Disjoint Z₁ Z₂) :
    ∃ h : C(Y, ℝ), (∀ y, h y ∈ Set.Icc (0 : ℝ) 1) ∧ EqOn h 0 Z₁ ∧ EqOn h 1 Z₂ := by
  obtain ⟨f₁, rfl⟩ := mem_zeroSets_iff.mp hZ₁
  obtain ⟨f₂, rfl⟩ := mem_zeroSets_iff.mp hZ₂
  have hpos : ∀ y : Y, 0 < |f₁ y| + |f₂ y| := fun y ↦ by
    refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) fun hsum ↦ ?_
    have hsum' : |f₁ y| + |f₂ y| = 0 := hsum.symm
    have h1 : f₁ y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (f₁ y), abs_nonneg (f₂ y)])
    have h2 : f₂ y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (f₁ y), abs_nonneg (f₂ y)])
    exact Set.disjoint_left.mp hdisj (ContinuousMap.mem_zeroSet_iff.mpr h1)
      (ContinuousMap.mem_zeroSet_iff.mpr h2)
  let h : C(Y, ℝ) :=
    ⟨fun y ↦ |f₁ y| / (|f₁ y| + |f₂ y|),
      f₁.continuous.abs.div (f₁.continuous.abs.add f₂.continuous.abs) fun y ↦ (hpos y).ne'⟩
  refine ⟨h, fun y ↦ ⟨div_nonneg (abs_nonneg _) (hpos y).le,
    (div_le_one (hpos y)).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩, fun y hy₁ ↦ ?_,
    fun y hy₂ ↦ ?_⟩
  · have hf₁ : f₁ y = 0 := ContinuousMap.mem_zeroSet_iff.mp hy₁
    simp [h, hf₁]
  · have hf₂ : f₂ y = 0 := ContinuousMap.mem_zeroSet_iff.mp hy₂
    have hf₁_ne : f₁ y ≠ 0 := fun h0 ↦
      Set.disjoint_left.mp hdisj (ContinuousMap.mem_zeroSet_iff.mpr h0) hy₂
    change |f₁ y| / (|f₁ y| + |f₂ y|) = 1
    rw [hf₂, abs_zero, add_zero, div_self (abs_ne_zero.mpr hf₁_ne)]

/-- Every $C^*$-embedded subset of a strongly zero-dimensional space is strongly
zero-dimensional in the subspace topology. -/
public theorem IsCStarEmbedded.isStronglyZeroDimensional [IsStronglyZeroDimensional X]
    {s : Set X} (hs : IsCStarEmbedded s) : IsStronglyZeroDimensional s := by
  rw [isStronglyZeroDimensional_iff]
  intro Z₁ Z₂ hZ₁ hZ₂ hdisj
  obtain ⟨h, hh_Icc, hh0, hh1⟩ := exists_continuous_zero_one_of_disjoint_zeroSets hZ₁ hZ₂ hdisj
  let hB : s →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup h h.continuous 1 fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hh_Icc y).1], (hh_Icc y).2⟩
  obtain ⟨g, hg⟩ := (isCStarEmbedded_iff.mp hs) hB
  let H : C(X, ℝ) := g.toContinuousMap
  have hH : ∀ y : s, H y.1 = h y := fun y ↦ DFunLike.congr_fun hg y
  let F₁ : C(X, ℝ) :=
    ⟨fun x ↦ max (H x - 1 / 3) 0, (H.continuous.sub continuous_const).max continuous_const⟩
  let F₂ : C(X, ℝ) :=
    ⟨fun x ↦ max (2 / 3 - H x) 0, (continuous_const.sub H.continuous).max continuous_const⟩
  have hdisjF : Disjoint F₁.zeroSet F₂.zeroSet := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [ContinuousMap.mem_zeroSet_iff] at hx₁ hx₂
    change max (H x - 1 / 3) 0 = 0 at hx₁
    change max (2 / 3 - H x) 0 = 0 at hx₂
    have hle1 : H x ≤ 1 / 3 := sub_nonpos.mp (max_eq_right_iff.mp hx₁)
    have hle2 : 2 / 3 ≤ H x := sub_nonpos.mp (max_eq_right_iff.mp hx₂)
    linarith
  obtain ⟨W, hWc, hF₁W, hWF₂⟩ :=
    IsStronglyZeroDimensional.exists_isClopen_of_disjoint_zeroSets ⟨F₁, rfl⟩ ⟨F₂, rfl⟩ hdisjF
  refine ⟨((↑) : s → X) ⁻¹' W, hWc.preimage continuous_subtype_val, fun y hy₁ ↦ ?_,
    Set.disjoint_left.mpr fun y hyU hy₂ ↦ ?_⟩
  · refine hF₁W ?_
    rw [ContinuousMap.mem_zeroSet_iff]
    change max (H y.1 - 1 / 3) 0 = 0
    rw [hH y, hh0 hy₁]
    norm_num
  · refine Set.disjoint_left.mp hWF₂ hyU ?_
    rw [ContinuousMap.mem_zeroSet_iff]
    change max (2 / 3 - H y.1) 0 = 0
    rw [hH y, hh1 hy₂]
    norm_num

end CStarEmbedded

/-- In any topological space $X$, the embedded image `Set.range stoneCechUnit` is $C^*$-embedded
in `StoneCech X`. -/
public theorem isCStarEmbedded_range_stoneCechUnit (X : Type*) [TopologicalSpace X] :
    IsCStarEmbedded (Set.range (stoneCechUnit : X → StoneCech X)) := by
  rw [isCStarEmbedded_iff]
  intro f
  let g : X →ᵇ ℝ := f.compContinuous
    ⟨fun x ↦ ⟨stoneCechUnit x, x, rfl⟩, continuous_stoneCechUnit.subtype_mk _⟩
  let G : C(StoneCech X, ℝ) := BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X g
  refine ⟨BoundedContinuousFunction.mkOfCompact G, ?_⟩
  ext ⟨_, x, rfl⟩
  exact BoundedContinuousFunction.stoneCechContinuousMapRingEquiv_apply_stoneCechUnit g x

/-- If $X$ is strongly zero-dimensional, then its Stone--Čech compactification `StoneCech X` is
strongly zero-dimensional. -/
public theorem IsStronglyZeroDimensional.stoneCech {X : Type*} [TopologicalSpace X]
    [IsStronglyZeroDimensional X] : IsStronglyZeroDimensional (StoneCech X) := by
  rw [isStronglyZeroDimensional_iff]
  intro Z₁ Z₂ hZ₁ hZ₂ hdisj
  obtain ⟨H, _, hH0, hH1⟩ := exists_continuous_zero_one_of_disjoint_zeroSets hZ₁ hZ₂ hdisj
  let A₁ : C(X, ℝ) :=
    ⟨fun x ↦ max (H (stoneCechUnit x) - 1 / 3) 0,
      ((H.continuous.comp continuous_stoneCechUnit).sub continuous_const).max continuous_const⟩
  let A₂ : C(X, ℝ) :=
    ⟨fun x ↦ max (2 / 3 - H (stoneCechUnit x)) 0,
      (continuous_const.sub (H.continuous.comp continuous_stoneCechUnit)).max continuous_const⟩
  have hdisjA : Disjoint A₁.zeroSet A₂.zeroSet := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [ContinuousMap.mem_zeroSet_iff] at hx₁ hx₂
    change max (H (stoneCechUnit x) - 1 / 3) 0 = 0 at hx₁
    change max (2 / 3 - H (stoneCechUnit x)) 0 = 0 at hx₂
    have hle1 : H (stoneCechUnit x) ≤ 1 / 3 := sub_nonpos.mp (max_eq_right_iff.mp hx₁)
    have hle2 : 2 / 3 ≤ H (stoneCechUnit x) := sub_nonpos.mp (max_eq_right_iff.mp hx₂)
    linarith
  obtain ⟨K, hKc, hA₁K, hKA₂⟩ :=
    IsStronglyZeroDimensional.exists_isClopen_of_disjoint_zeroSets ⟨A₁, rfl⟩ ⟨A₂, rfl⟩ hdisjA
  refine ⟨stoneCechClopen hKc, isClopen_stoneCechClopen hKc, fun p hp₁ ↦ ?_,
    Set.disjoint_left.mpr fun p hpU hp₂ ↦ ?_⟩
  · by_contra hpU
    let O : Set (StoneCech X) := {q | H q < 1 / 3}
    have hOo : IsOpen O := isOpen_lt H.continuous continuous_const
    have hpO : p ∈ O := by change H p < 1 / 3; rw [hH0 hp₁]; norm_num
    obtain ⟨_, ⟨⟨hxO, hxUc⟩, x, rfl⟩⟩ :=
      denseRange_stoneCechUnit.inter_open_nonempty (O ∩ (stoneCechClopen hKc)ᶜ)
        (hOo.inter (isClopen_stoneCechClopen hKc).compl.isOpen) ⟨p, hpO, hpU⟩
    have hxA₁ : x ∈ A₁.zeroSet := by
      rw [ContinuousMap.mem_zeroSet_iff]
      change max (H (stoneCechUnit x) - 1 / 3) 0 = 0
      exact max_eq_right (sub_nonpos.mpr (le_of_lt hxO))
    exact hxUc ((stoneCechUnit_mem_stoneCechClopen_iff hKc).mpr (hA₁K hxA₁))
  · let O : Set (StoneCech X) := {q | 2 / 3 < H q}
    have hOo : IsOpen O := isOpen_lt continuous_const H.continuous
    have hpO : p ∈ O := by change 2 / 3 < H p; rw [hH1 hp₂]; norm_num
    obtain ⟨_, ⟨⟨hxO, hxU⟩, x, rfl⟩⟩ :=
      denseRange_stoneCechUnit.inter_open_nonempty (O ∩ stoneCechClopen hKc)
        (hOo.inter (isClopen_stoneCechClopen hKc).isOpen) ⟨p, hpO, hpU⟩
    have hxA₂ : x ∈ A₂.zeroSet := by
      rw [ContinuousMap.mem_zeroSet_iff]
      change max (2 / 3 - H (stoneCechUnit x)) 0 = 0
      exact max_eq_right (sub_nonpos.mpr (le_of_lt hxO))
    exact Set.disjoint_left.mp hKA₂ ((stoneCechUnit_mem_stoneCechClopen_iff hKc).mp hxU) hxA₂

/-- Every compact zero-dimensional topological space is strongly zero-dimensional. -/
public theorem IsStronglyZeroDimensional.of_compactSpace_zeroDimensionalSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X] :
    IsStronglyZeroDimensional X where
  exists_isClopen_of_disjoint_zeroSets _ _ hZ₁ hZ₂ hdisj :=
    let ⟨U, hUc, hZU, hUsub⟩ := exists_clopen_of_closed_subset_open
      (isClosed_of_mem_zeroSets hZ₁) (isClosed_of_mem_zeroSets hZ₂).isOpen_compl
      hdisj.subset_compl_right
    ⟨U, hUc, hZU, subset_compl_iff_disjoint_right.mp hUsub⟩

/-- A Tychonoff ($T_{3\frac{1}{2}}$) space $X$ is strongly zero-dimensional if and only if its
Stone--Čech compactification `StoneCech X` is strongly zero-dimensional. -/
public theorem isStronglyZeroDimensional_stoneCech_iff {X : Type*} [TopologicalSpace X]
    [T35Space X] :
    IsStronglyZeroDimensional X ↔ IsStronglyZeroDimensional (StoneCech X) := by
  refine ⟨fun _ ↦ IsStronglyZeroDimensional.stoneCech, fun _ ↦ ?_⟩
  have hsub : IsStronglyZeroDimensional (Set.range (stoneCechUnit : X → StoneCech X)) :=
    (isCStarEmbedded_range_stoneCechUnit X).isStronglyZeroDimensional
  exact (Homeomorph.isStronglyZeroDimensional_iff
    isEmbedding_stoneCechUnit.toHomeomorph).mpr hsub

/-- A Tychonoff ($T_{3\frac{1}{2}}$) space $X$ is strongly zero-dimensional if and only if its
Stone--Čech compactification `StoneCech X` is zero-dimensional. -/
public theorem isStronglyZeroDimensional_iff_zeroDimensionalSpace_stoneCech {X : Type*}
    [TopologicalSpace X] [T35Space X] :
    IsStronglyZeroDimensional X ↔ ZeroDimensionalSpace (StoneCech X) := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  refine isStronglyZeroDimensional_stoneCech_iff.trans ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact IsStronglyZeroDimensional.zeroDimensionalSpace
  · exact IsStronglyZeroDimensional.of_compactSpace_zeroDimensionalSpace

/-! ### 4. Examples and non-examples -/

/-- No nontrivial preconnected Tychonoff ($T_{3\frac{1}{2}}$) space is strongly
zero-dimensional. -/
public theorem not_isStronglyZeroDimensional_of_preconnectedSpace {X : Type*}
    [TopologicalSpace X] [T35Space X] [PreconnectedSpace X] [Nontrivial X] :
    ¬ IsStronglyZeroDimensional X := by
  intro h
  have : ZeroDimensionalSpace X := IsStronglyZeroDimensional.zeroDimensionalSpace
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, hUc, hxU, hUy⟩ :=
    exists_isClopen_mem_of_isOpen (isClosed_singleton (x := y)).isOpen_compl hxy
  rcases isClopen_iff.mp hUc with rfl | rfl
  · exact hxU
  · exact hUy (Set.mem_univ y) rfl

end TopologicalSpace

/-- The discrete two-point space `Bool` is strongly zero-dimensional. -/
public theorem Bool.isStronglyZeroDimensional :
    TopologicalSpace.IsStronglyZeroDimensional Bool :=
  inferInstance

/-- The discrete space `ℤ` is strongly zero-dimensional. -/
public theorem Int.isStronglyZeroDimensional : TopologicalSpace.IsStronglyZeroDimensional ℤ :=
  inferInstance

/-- The Euclidean real line $\mathbb{R}$ is not strongly zero-dimensional. -/
public theorem Real.not_isStronglyZeroDimensional :
    ¬ TopologicalSpace.IsStronglyZeroDimensional ℝ :=
  TopologicalSpace.not_isStronglyZeroDimensional_of_preconnectedSpace
