/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.SplitInterval
public import PaperLib.Topology.Homeomorph.Homogeneous

/-!
# Alexandroff's Double Arrow Space and Countable Dense Homogeneity

Under standard Lean axioms, this module introduces countable dense homogeneity
(`PaperLib.TopologicalSpace.IsCountableDenseHomogeneous`), proves topological homogeneity of
paratopological groups (`PaperLib.TopologicalSpace.isTopologicallyHomogeneous_of_continuousAdd`),
constructs Alexandroff's double arrow space
$\mathbb{A} = ((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\})$
(`PaperLib.TopologicalSpace.DoubleArrow`) as the closed order-convex interval
$[\langle 0, 1\rangle, \langle 1, 0\rangle]$ inside `_root_.TopologicalSpace.SplitInterval`,
establishes its compact Hausdorff, order-topological, first-countable, and separable properties,
and constructs explicit order isomorphisms and homeomorphisms from basic clopen intervals onto
$\mathbb{A}$.

## Main definitions

- `PaperLib.TopologicalSpace.IsCountableDenseHomogeneous`: countable dense homogeneity of a
  topological space.
- `PaperLib.TopologicalSpace.doubleArrowBottom`, `PaperLib.TopologicalSpace.doubleArrowTop`:
  endpoints $\langle 0, 1\rangle < \langle 1, 0\rangle$ of $\mathbb{A}$ inside
  `SplitInterval`.
- `PaperLib.TopologicalSpace.DoubleArrow`, `PaperLib.TopologicalSpace.DoubleArrow.mkLeft`,
  `PaperLib.TopologicalSpace.DoubleArrow.mkRight`, `PaperLib.TopologicalSpace.DoubleArrow.pi`,
  `PaperLib.TopologicalSpace.DoubleArrow.side`: Alexandroff's double arrow space $\mathbb{A}$ and
  its sheet constructors and coordinate projections.
- `PaperLib.TopologicalSpace.DoubleArrow.clopenInterval`,
  `PaperLib.TopologicalSpace.DoubleArrow.orderIsoClopenInterval`,
  `PaperLib.TopologicalSpace.DoubleArrow.homeomorphClopenInterval`: basic clopen intervals
  $[\langle a, 1\rangle, \langle b, 0\rangle]$ ($0 \le a < b \le 1$) and affine order-isomorphisms
  and homeomorphisms onto $\mathbb{A}$.

## Main results

- `PaperLib.TopologicalSpace.isTopologicallyHomogeneous_of_continuousAdd`: every
  paratopological group is topologically homogeneous via right translations.
- `PaperLib.Homeomorph.isCountableDenseHomogeneous`,
  `PaperLib.Homeomorph.isCountableDenseHomogeneous_iff`,
  `PaperLib.TopologicalSpace.IsCountableDenseHomogeneous.of_subsingleton`,
  `PaperLib.TopologicalSpace.not_isCountableDenseHomogeneous_Icc_zero_one`: topological invariance,
  subsingleton case, and failure on $[0, 1]$ for countable dense homogeneity.
- `PaperLib.TopologicalSpace.DoubleArrow.isClosedEmbedding_toSplitInterval`,
  `PaperLib.TopologicalSpace.DoubleArrow.instCompactSpace`,
  `PaperLib.TopologicalSpace.DoubleArrow.instT2Space`,
  `PaperLib.TopologicalSpace.DoubleArrow.instOrderTopology`,
  `PaperLib.TopologicalSpace.DoubleArrow.instFirstCountableTopology`,
  `PaperLib.TopologicalSpace.DoubleArrow.instSeparableSpace`,
  `PaperLib.TopologicalSpace.DoubleArrow.continuous_pi`: order and topological structure of
  $\mathbb{A}$.
- `PaperLib.TopologicalSpace.DoubleArrow.isClopen_clopenInterval`,
  `PaperLib.TopologicalSpace.DoubleArrow.nonempty_clopenInterval`,
  `PaperLib.TopologicalSpace.DoubleArrow.exists_rat_clopenInterval_subset`: basic clopen intervals
  form a clopen basis of $\mathbb{A}$ with rational witnesses.

## References

- Ralph Bennett, *Countable dense homogeneous spaces*, Fundamenta Mathematicae **74** (1972),
  no. 3, 189–194, `doi:10.4064/fm-74-3-189-194`.
- Ryszard Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, Berlin, 1989, `ISBN 3-88538-006-4` (`MR1039321`, `Zbl 0684.54001`).
-/

public section

open Filter Set Topology

namespace PaperLib

open _root_.TopologicalSpace (IsTopologicallyHomogeneous SplitInterval SeparableSpace generateFrom
  isOpen_generateFrom_of_mem)

/-! ### Topological Homogeneity and Countable Dense Homogeneity -/

namespace TopologicalSpace

section Homogeneity

/-- Any additive group with jointly continuous addition (a paratopological group, such as
`TopologicalSpace.SorgenfreyLine`) is topologically homogeneous via right translations. -/
theorem isTopologicallyHomogeneous_of_continuousAdd (X : Type*) [AddGroup X]
    [TopologicalSpace X] [ContinuousAdd X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y := by
    refine ⟨{
      toFun := fun z ↦ z + (-x + y)
      invFun := fun z ↦ z + (-y + x)
      left_inv := fun z ↦ by simp [add_assoc]
      right_inv := fun z ↦ by simp [add_assoc]
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.add continuous_const
    }, ?_⟩
    simp

/-- A separable topological space $X$ is *countable dense homogeneous* if any two countable dense
subsets of $X$ are mapped onto one another by an autohomeomorphism of $X$. -/
@[expose] def IsCountableDenseHomogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  SeparableSpace X ∧ ∀ D₁ D₂ : Set X,
    D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ → ∃ h : X ≃ₜ X, h '' D₁ = D₂

/-- Definitional unfolding of `IsCountableDenseHomogeneous`. -/
lemma isCountableDenseHomogeneous_def (X : Type*) [TopologicalSpace X] :
    IsCountableDenseHomogeneous X = (SeparableSpace X ∧ ∀ D₁ D₂ : Set X,
      D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ → ∃ h : X ≃ₜ X, h '' D₁ = D₂) := rfl

/-- Characterization of `IsCountableDenseHomogeneous`. -/
lemma isCountableDenseHomogeneous_iff {X : Type*} [TopologicalSpace X] :
    IsCountableDenseHomogeneous X ↔ SeparableSpace X ∧ ∀ D₁ D₂ : Set X,
      D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ → ∃ h : X ≃ₜ X, h '' D₁ = D₂ := Iff.rfl

/-- Every countable dense homogeneous space is separable. -/
theorem IsCountableDenseHomogeneous.separableSpace {X : Type*} [TopologicalSpace X]
    (h : IsCountableDenseHomogeneous X) : SeparableSpace X := h.1

/-- Any two countable dense subsets of a countable dense homogeneous space are carried onto one
another by a self-homeomorphism. -/
theorem IsCountableDenseHomogeneous.exists_homeomorph_image_eq {X : Type*} [TopologicalSpace X]
    (h : IsCountableDenseHomogeneous X) {D₁ D₂ : Set X}
    (hD₁c : D₁.Countable) (hD₁d : Dense D₁) (hD₂c : D₂.Countable) (hD₂d : Dense D₂) :
    ∃ f : X ≃ₜ X, f '' D₁ = D₂ :=
  h.2 D₁ D₂ hD₁c hD₁d hD₂c hD₂d

/-- Every subsingleton topological space is countable dense homogeneous. -/
theorem IsCountableDenseHomogeneous.of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] : IsCountableDenseHomogeneous X := by
  refine ⟨inferInstance, fun D₁ D₂ _ hD₁d _ hD₂d ↦ ⟨Homeomorph.refl X, ?_⟩⟩
  rcases isEmpty_or_nonempty X with hE | hNE
  · simp [Set.eq_empty_of_isEmpty D₁, Set.eq_empty_of_isEmpty D₂]
  · obtain ⟨x, hx₁⟩ := hD₁d.nonempty
    obtain ⟨y, hy₂⟩ := hD₂d.nonempty
    have hU₁ : D₁ = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim x z ▸ hx₁
    have hU₂ : D₂ = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy₂
    simp [hU₁, hU₂]

end Homogeneity

end TopologicalSpace

namespace Homeomorph

/-- Countable dense homogeneity is preserved by homeomorphisms. -/
theorem isCountableDenseHomogeneous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : TopologicalSpace.IsCountableDenseHomogeneous X) :
    TopologicalSpace.IsCountableDenseHomogeneous Y := by
  have : _root_.TopologicalSpace.SeparableSpace X := hX.separableSpace
  refine ⟨e.surjective.denseRange.separableSpace e.continuous, fun E₁ E₂ hE₁c hE₁d hE₂c hE₂d ↦ ?_⟩
  have hpre₁ : Dense (e ⁻¹' E₁) :=
    e.isInducing.dense_iff.mpr fun x ↦ by rw [e.image_preimage]; exact hE₁d (e x)
  have hpre₂ : Dense (e ⁻¹' E₂) :=
    e.isInducing.dense_iff.mpr fun x ↦ by rw [e.image_preimage]; exact hE₂d (e x)
  obtain ⟨f, hf⟩ := hX.exists_homeomorph_image_eq
    (hE₁c.preimage e.injective) hpre₁ (hE₂c.preimage e.injective) hpre₂
  refine ⟨e.homeoCongr f, ?_⟩
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hxE₁, rfl⟩
    have hxpre : e.symm x ∈ e ⁻¹' E₁ := by change e (e.symm x) ∈ E₁; simpa using hxE₁
    have hmem : f (e.symm x) ∈ e ⁻¹' E₂ := hf ▸ ⟨e.symm x, hxpre, rfl⟩
    simpa [Homeomorph.homeoCongr_apply_apply] using hmem
  · intro hyE₂
    have hmem : e.symm y ∈ e ⁻¹' E₂ := by simpa using hyE₂
    rw [← hf] at hmem
    rcases hmem with ⟨z, hz, hfz⟩
    refine ⟨e z, hz, ?_⟩
    simp [Homeomorph.homeoCongr_apply_apply, hfz]

/-- Homeomorphic topological spaces are countable dense homogeneous together. -/
theorem isCountableDenseHomogeneous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    TopologicalSpace.IsCountableDenseHomogeneous X ↔
      TopologicalSpace.IsCountableDenseHomogeneous Y :=
  ⟨isCountableDenseHomogeneous e, isCountableDenseHomogeneous e.symm⟩

end Homeomorph

namespace TopologicalSpace

/-- The compact unit interval `Set.Icc (0 : ℝ) 1` is not countable dense homogeneous: every
autohomeomorphism preserves the endpoint set `{0, 1}`, so a countable dense set containing `0`
cannot be mapped onto a countable dense set disjoint from `{0, 1}`. -/
theorem not_isCountableDenseHomogeneous_Icc_zero_one :
    ¬ IsCountableDenseHomogeneous (Set.Icc (0 : ℝ) 1) := by
  intro hcdh
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let qToIcc : ℚ → Set.Icc (0 : ℝ) 1 := fun q ↦ ⟨max 0 (min 1 (q : ℝ)),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let D₂ : Set (Set.Icc (0 : ℝ) 1) := {z : Set.Icc (0 : ℝ) 1 | ∃ q : ℚ,
    (0 : ℝ) < q ∧ (q : ℝ) < 1 ∧ (z : ℝ) = q}
  have hD₂_cnt : D₂.Countable := by
    have hsub : D₂ ⊆ Set.range qToIcc := by
      rintro z ⟨q, hq0, hq1, hzq⟩
      refine ⟨q, Subtype.ext ?_⟩
      simp [qToIcc, hzq, hq0.le, hq1.le]
    exact (Set.countable_range qToIcc).mono hsub
  have hD₂_dense : Dense D₂ := by
    rw [dense_iff_inter_open]
    rintro W hWo ⟨y, hyW⟩
    rcases isOpen_induced_iff.mp hWo with ⟨U, hUo, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo (y : ℝ) hyW
    let a := max (0 : ℝ) ((y : ℝ) - ε / 2)
    let b := min (1 : ℝ) ((y : ℝ) + ε / 2)
    have hab : a < b :=
      lt_min (max_lt zero_lt_one (by linarith [y.2.2]))
        (max_lt (by linarith [y.2.1]) (by linarith))
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    have hq0 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hqa
    have hq1 : (q : ℝ) < 1 := hqb.trans_le (min_le_left _ _)
    let z : Set.Icc (0 : ℝ) 1 := ⟨q, hq0.le, hq1.le⟩
    refine ⟨z, hball ?_, ⟨q, hq0, hq1, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (y : ℝ) - ε / 2 < q := (le_max_right _ _).trans_lt hqa
    have h2 : (q : ℝ) < (y : ℝ) + ε / 2 := hqb.trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h, hh⟩ := hcdh.exists_homeomorph_image_eq (hD₂_cnt.insert x₀)
    (hD₂_dense.mono (Set.subset_insert _ _)) hD₂_cnt hD₂_dense
  have hh0_mem : h x₀ ∈ D₂ := hh ▸ Set.mem_image_of_mem h (Set.mem_insert x₀ D₂)
  rcases hh0_mem with ⟨q, hq0, hq1, hq_eq⟩
  let inc : Set.Ioc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t ↦ ⟨t.1, Set.Ioc_subset_Icc_self t.2⟩
  have hrange_inc : Set.range inc = ({x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) := by
    ext y
    exact ⟨fun ⟨t, ht⟩ h0 ↦ t.2.1.ne' (congrArg Subtype.val (ht.trans h0)), fun hy0 ↦
      ⟨⟨y.1, lt_of_le_of_ne y.2.1 fun h0 ↦ hy0 (Subtype.ext h0.symm), y.2.2⟩, rfl⟩⟩
  have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have hS_pre : IsPreconnected ({x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    hrange_inc ▸ isPreconnected_range (continuous_subtype_val.subtype_mk _)
  have himg : h '' ({x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) = {h x₀}ᶜ := by
    ext z
    refine ⟨fun ⟨y, hy0, hyz⟩ hzh ↦ hy0 (h.injective (hyz.trans hzh)), fun hzh ↦
      ⟨h.symm z, fun hy0 ↦ hzh (by simpa using congrArg h hy0), h.apply_symm_apply z⟩⟩
  have hT_pre : IsPreconnected (Subtype.val '' ({h x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1))) :=
    himg ▸ (hS_pre.image h h.continuous.continuousOn).image Subtype.val
      continuous_subtype_val.continuousOn
  have h0_mem : (0 : ℝ) ∈ Subtype.val '' ({h x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    ⟨x₀, fun h0 ↦ by have := congrArg Subtype.val h0; linarith [show (x₀ : ℝ) = 0 from rfl], rfl⟩
  have h1_mem : (1 : ℝ) ∈ Subtype.val '' ({h x₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    ⟨x₁, fun h1 ↦ by have := congrArg Subtype.val h1; linarith [show (x₁ : ℝ) = 1 from rfl], rfl⟩
  rcases hT_pre.Icc_subset h0_mem h1_mem ⟨hq0.le, hq1.le⟩ with ⟨y, hy_ne, hy_val⟩
  exact hy_ne (Subtype.ext (hy_val.trans hq_eq.symm))

/-! ### Alexandroff's Double Arrow Space $\mathbb{A}$ -/

section DoubleArrowSpace

/-- Lower endpoint $\langle 0, 1\rangle$ of the double arrow space inside `SplitInterval`. -/
@[expose] noncomputable def doubleArrowBottom : SplitInterval :=
  SplitInterval.mk 0 true

lemma doubleArrowBottom_def : doubleArrowBottom = SplitInterval.mk 0 true := rfl

/-- Upper endpoint $\langle 1, 0\rangle$ of the double arrow space inside `SplitInterval`. -/
@[expose] noncomputable def doubleArrowTop : SplitInterval :=
  SplitInterval.mk 1 false

lemma doubleArrowTop_def : doubleArrowTop = SplitInterval.mk 1 false := rfl

/-- Strict order inequality $\langle 0, 1\rangle < \langle 1, 0\rangle$ between the endpoints of
`DoubleArrow` in `SplitInterval`. -/
lemma doubleArrowBottom_lt_top : doubleArrowBottom < doubleArrowTop :=
  SplitInterval.lt_iff.mpr (.inl zero_lt_one)

/-- Alexandroff's *double arrow space* $\mathbb{A} = ((0, 1] \times \{0\}) \cup
([0, 1) \times \{1\})$, realized as the closed order-convex interval
$[\langle 0, 1\rangle, \langle 1, 0\rangle]$ inside `_root_.TopologicalSpace.SplitInterval`. -/
@[ext]
structure DoubleArrow where
  /-- Underlying point in `_root_.TopologicalSpace.SplitInterval`. -/
  toSplitInterval : SplitInterval
  /-- Lower bound $\langle 0, 1\rangle \le p$. -/
  bottom_le : doubleArrowBottom ≤ toSplitInterval
  /-- Upper bound $p \le \langle 1, 0\rangle$. -/
  le_top : toSplitInterval ≤ doubleArrowTop

namespace DoubleArrow

/-- The inclusion `DoubleArrow.toSplitInterval` is injective. -/
lemma toSplitInterval_injective : Function.Injective toSplitInterval :=
  fun _ _ h ↦ DoubleArrow.ext h

noncomputable instance instLinearOrder : LinearOrder DoubleArrow :=
  LinearOrder.lift' toSplitInterval toSplitInterval_injective

lemma toSplitInterval_le_toSplitInterval {p q : DoubleArrow} :
    p.toSplitInterval ≤ q.toSplitInterval ↔ p ≤ q := Iff.rfl

lemma toSplitInterval_lt_toSplitInterval {p q : DoubleArrow} :
    p.toSplitInterval < q.toSplitInterval ↔ p < q := Iff.rfl

noncomputable instance instTopologicalSpace : TopologicalSpace DoubleArrow :=
  _root_.TopologicalSpace.induced toSplitInterval inferInstance

/-- The inclusion `DoubleArrow.toSplitInterval` is a topological embedding. -/
theorem isEmbedding_toSplitInterval : Topology.IsEmbedding toSplitInterval :=
  ⟨⟨rfl⟩, toSplitInterval_injective⟩

/-- The image of `DoubleArrow.toSplitInterval` is `[doubleArrowBottom, doubleArrowTop]`. -/
theorem range_toSplitInterval :
    Set.range toSplitInterval = Set.Icc doubleArrowBottom doubleArrowTop := by
  ext s
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨p.bottom_le, p.le_top⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨s, h1, h2⟩, rfl⟩⟩

/-- The inclusion `DoubleArrow.toSplitInterval` is a closed topological embedding. -/
theorem isClosedEmbedding_toSplitInterval : Topology.IsClosedEmbedding toSplitInterval :=
  ⟨isEmbedding_toSplitInterval, range_toSplitInterval ▸ isClosed_Icc⟩

instance instCompactSpace : CompactSpace DoubleArrow :=
  isClosedEmbedding_toSplitInterval.compactSpace

instance instT2Space : T2Space DoubleArrow :=
  isEmbedding_toSplitInterval.t2Space

instance instOrderClosedTopology : OrderClosedTopology DoubleArrow where
  isClosed_le' := by
    have hpre : {p : DoubleArrow × DoubleArrow | p.1 ≤ p.2} =
        (fun p : DoubleArrow × DoubleArrow ↦ (p.1.toSplitInterval, p.2.toSplitInterval)) ⁻¹'
          {q : SplitInterval × SplitInterval | q.1 ≤ q.2} := rfl
    rw [hpre]
    exact isClosed_le (isEmbedding_toSplitInterval.continuous.comp continuous_fst)
      (isEmbedding_toSplitInterval.continuous.comp continuous_snd)

instance instOrderTopology : OrderTopology DoubleArrow where
  topology_eq_generate_intervals := by
    change _root_.TopologicalSpace.induced toSplitInterval
      (generateFrom {s | ∃ a : SplitInterval, s = Set.Ioi a ∨ s = Set.Iio a}) =
      generateFrom {s | ∃ a : DoubleArrow, s = Set.Ioi a ∨ s = Set.Iio a}
    rw [induced_generateFrom_eq]
    apply le_antisymm
    · apply le_generateFrom
      intro t ht
      rw [Set.mem_ofPred_eq] at ht
      rcases ht with ⟨q, rfl | rfl⟩
      · exact isOpen_generateFrom_of_mem
          ⟨Set.Ioi q.toSplitInterval, ⟨q.toSplitInterval, Or.inl rfl⟩, rfl⟩
      · exact isOpen_generateFrom_of_mem
          ⟨Set.Iio q.toSplitInterval, ⟨q.toSplitInterval, Or.inr rfl⟩, rfl⟩
    · apply le_generateFrom
      intro t ht
      rw [Set.mem_image] at ht
      rcases ht with ⟨_, ⟨a, rfl | rfl⟩, rfl⟩
      · by_cases ha_bot : a < doubleArrowBottom
        · have heq : toSplitInterval ⁻¹' Set.Ioi a = Set.univ := by
            ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ ha_bot.trans_le p.bottom_le⟩
          rw [heq]; exact @isOpen_univ _ (generateFrom _)
        · push Not at ha_bot
          by_cases ha_top : doubleArrowTop ≤ a
          · have heq : toSplitInterval ⁻¹' Set.Ioi a = ∅ := by
              ext p
              exact ⟨fun h ↦ lt_irrefl doubleArrowTop (ha_top.trans_lt (h.trans_le p.le_top)),
                False.elim⟩
            rw [heq]; exact @isOpen_empty _ (generateFrom _)
          · push Not at ha_top
            let q : DoubleArrow := ⟨a, ha_bot, ha_top.le⟩
            have heq : toSplitInterval ⁻¹' Set.Ioi a = Set.Ioi q := rfl
            rw [heq]
            exact isOpen_generateFrom_of_mem ⟨q, Or.inl rfl⟩
      · by_cases ha_top : doubleArrowTop < a
        · have heq : toSplitInterval ⁻¹' Set.Iio a = Set.univ := by
            ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ p.le_top.trans_lt ha_top⟩
          rw [heq]; exact @isOpen_univ _ (generateFrom _)
        · push Not at ha_top
          by_cases ha_bot : a ≤ doubleArrowBottom
          · have heq : toSplitInterval ⁻¹' Set.Iio a = ∅ := by
              ext p
              exact ⟨fun h ↦ lt_irrefl _ ((h.trans_le ha_bot).trans_le p.bottom_le),
                False.elim⟩
            rw [heq]; exact @isOpen_empty _ (generateFrom _)
          · push Not at ha_bot
            let q : DoubleArrow := ⟨a, ha_bot.le, ha_top⟩
            have heq : toSplitInterval ⁻¹' Set.Iio a = Set.Iio q := rfl
            rw [heq]
            exact isOpen_generateFrom_of_mem ⟨q, Or.inr rfl⟩

/-- Construct a point $\langle t, 0\rangle \in \mathbb{A}_0 = (0, 1] \times \{0\}$. -/
@[expose] noncomputable def mkLeft (t : Set.Ioc (0 : ℝ) 1) : DoubleArrow where
  toSplitInterval := SplitInterval.mk ⟨t.1, t.2.1.le, t.2.2⟩ false
  bottom_le := SplitInterval.le_iff.mpr (.inl (show (0 : ℝ) < t.1 from t.2.1))
  le_top := SplitInterval.le_iff.mpr (by
    rcases lt_or_eq_of_le t.2.2 with hlt | heq
    · exact .inl (show t.1 < (1 : ℝ) from hlt)
    · exact .inr ⟨Subtype.ext heq, le_rfl⟩)

/-- Construct a point $\langle t, 1\rangle \in \mathbb{A}_1 = [0, 1) \times \{1\}$. -/
@[expose] noncomputable def mkRight (t : Set.Ico (0 : ℝ) 1) : DoubleArrow where
  toSplitInterval := SplitInterval.mk ⟨t.1, t.2.1, t.2.2.le⟩ true
  bottom_le := SplitInterval.le_iff.mpr (by
    rcases lt_or_eq_of_le t.2.1 with hlt | heq
    · exact .inl (show (0 : ℝ) < t.1 from hlt)
    · exact .inr ⟨Subtype.ext (show (0 : ℝ) = t.1 from heq), le_rfl⟩)
  le_top := SplitInterval.le_iff.mpr (.inl (show t.1 < (1 : ℝ) from t.2.2))

/-- First-coordinate projection $\pi : \mathbb{A} \to [0, 1]$. -/
@[expose] noncomputable def pi (p : DoubleArrow) : Set.Icc (0 : ℝ) 1 :=
  p.toSplitInterval.coord

/-- Sheet projection $\mathbb{A} \to \mathrm{Bool}$ (`false` for $\mathbb{A}_0$, `true` for
$\mathbb{A}_1$). -/
@[expose] def side (p : DoubleArrow) : Bool :=
  p.toSplitInterval.side

@[simp, grind =] lemma pi_mkLeft (t : Set.Ioc (0 : ℝ) 1) :
    (mkLeft t).pi = ⟨t.1, t.2.1.le, t.2.2⟩ := rfl

@[simp, grind =] lemma side_mkLeft (t : Set.Ioc (0 : ℝ) 1) : (mkLeft t).side = false := rfl

@[simp, grind =] lemma pi_mkRight (t : Set.Ico (0 : ℝ) 1) :
    (mkRight t).pi = ⟨t.1, t.2.1, t.2.2.le⟩ := rfl

@[simp, grind =] lemma side_mkRight (t : Set.Ico (0 : ℝ) 1) : (mkRight t).side = true := rfl

/-- Extensionality for `DoubleArrow` in terms of `pi` and `side`. -/
theorem ext_pi_side {p q : DoubleArrow} (h₁ : p.pi = q.pi) (h₂ : p.side = q.side) : p = q :=
  DoubleArrow.ext (SplitInterval.ext h₁ h₂)

/-- Lexicographic order characterization on `DoubleArrow` in terms of `pi` and `side`. -/
@[grind =]
theorem le_iff {p q : DoubleArrow} :
    p ≤ q ↔ p.pi < q.pi ∨ p.pi = q.pi ∧ p.side ≤ q.side :=
  SplitInterval.le_iff

/-- Strict lexicographic order characterization on `DoubleArrow` in terms of `pi` and `side`. -/
@[grind =]
theorem lt_iff {p q : DoubleArrow} :
    p < q ↔ p.pi < q.pi ∨ p.pi = q.pi ∧ p.side < q.side :=
  SplitInterval.lt_iff

/-- Bottom element $\langle 0, 1\rangle$ of $\mathbb{A}$. -/
@[expose] noncomputable def bot : DoubleArrow :=
  mkRight ⟨0, le_rfl, zero_lt_one⟩

/-- Top element $\langle 1, 0\rangle$ of $\mathbb{A}$. -/
@[expose] noncomputable def top : DoubleArrow :=
  mkLeft ⟨1, zero_lt_one, le_rfl⟩

noncomputable instance instBoundedOrder : BoundedOrder DoubleArrow where
  bot := bot
  top := top
  bot_le p := p.bottom_le
  le_top p := p.le_top

lemma bot_eq_mkRight : (⊥ : DoubleArrow) = mkRight ⟨0, le_rfl, zero_lt_one⟩ := rfl

lemma top_eq_mkLeft : (⊤ : DoubleArrow) = mkLeft ⟨1, zero_lt_one, le_rfl⟩ := rfl

noncomputable instance instInhabited : Inhabited DoubleArrow := ⟨⊥⟩

instance instNontrivial : Nontrivial DoubleArrow :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg (fun p : DoubleArrow ↦ (p.pi : ℝ)) h)⟩⟩

/-- Every point $p \in \mathbb{A}$ is either `mkLeft` ($p.\mathrm{side} = \mathrm{false}$, so
$0 < \pi(p)$) or `mkRight` ($p.\mathrm{side} = \mathrm{true}$, so $\pi(p) < 1$). -/
theorem eq_mkLeft_or_mkRight (p : DoubleArrow) :
    (∃ t : Set.Ioc (0 : ℝ) 1, p = mkLeft t) ∨ (∃ t : Set.Ico (0 : ℝ) 1, p = mkRight t) := by
  cases hside : p.side
  · refine Or.inl ⟨⟨p.pi.1, ?_, p.pi.2.2⟩, ext_pi_side rfl hside⟩
    by_contra hle
    have h0 : p.pi = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) p.pi.2.1)
    have hbot : doubleArrowBottom ≤ p.toSplitInterval := p.bottom_le
    rcases SplitInterval.lt_iff.mp (lt_of_le_of_ne hbot (fun h ↦ by
      have : p.side = true := congrArg SplitInterval.side h.symm
      rw [hside] at this; cases this)) with hlt | ⟨_, hs⟩
    · have hlt' : (0 : Set.Icc (0 : ℝ) 1) < p.pi := hlt
      rw [h0] at hlt'
      exact lt_irrefl _ hlt'
    · change true < p.side at hs
      rw [hside] at hs
      cases hs
  · refine Or.inr ⟨⟨p.pi.1, p.pi.2.1, ?_⟩, ext_pi_side rfl hside⟩
    by_contra hle
    have h1 : p.pi = 1 := Subtype.ext (le_antisymm p.pi.2.2 (not_lt.mp hle))
    have htop : p.toSplitInterval ≤ doubleArrowTop := p.le_top
    rcases SplitInterval.lt_iff.mp (lt_of_le_of_ne htop (fun h ↦ by
      have : p.side = false := congrArg SplitInterval.side h
      rw [hside] at this; cases this)) with hlt | ⟨_, hs⟩
    · have hlt' : p.pi < (1 : Set.Icc (0 : ℝ) 1) := hlt
      rw [h1] at hlt'
      exact lt_irrefl _ hlt'
    · change p.side < false at hs
      rw [hside] at hs
      cases hs

/-- For every $t \in (0, 1]$, the initial segment $(-\infty, \langle t, 0\rangle]$ is clopen in
$\mathbb{A}$. -/
theorem isClopen_Iic_false (t : Set.Ioc (0 : ℝ) 1) : IsClopen (Set.Iic (mkLeft t)) := by
  have hpre : toSplitInterval ⁻¹'
      Set.Iic (SplitInterval.mk ⟨t.1, t.2.1.le, t.2.2⟩ false) = Set.Iic (mkLeft t) := by
    ext p; rfl
  rw [← hpre]
  exact (SplitInterval.isClopen_Iic_false _).preimage isEmbedding_toSplitInterval.continuous

/-- For every $t \in [0, 1)$, the final segment $[\langle t, 1\rangle, +\infty)$ is clopen in
$\mathbb{A}$. -/
theorem isClopen_Ici_true (t : Set.Ico (0 : ℝ) 1) : IsClopen (Set.Ici (mkRight t)) := by
  have hpre : toSplitInterval ⁻¹'
      Set.Ici (SplitInterval.mk ⟨t.1, t.2.1, t.2.2.le⟩ true) = Set.Ici (mkRight t) := by
    ext p; rfl
  rw [← hpre]
  exact (SplitInterval.isClopen_Ici_true _).preimage isEmbedding_toSplitInterval.continuous

/-- $\mathbb{A}$ is first-countable (`FirstCountableTopology DoubleArrow`). -/
instance instFirstCountableTopology : FirstCountableTopology DoubleArrow where
  nhds_generated_countable p := by
    rcases eq_mkLeft_or_mkRight p with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · let a : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦
        ⟨max (t.1 / 2) (t.1 - 1 / ((n + 1 : ℕ) : ℝ)),
          lt_max_of_lt_left (half_pos t.2.1),
          max_le (by linarith [t.2.2]) (by
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            linarith [t.2.2])⟩
      refine ⟨Set.range fun n : ℕ ↦ Set.Ioc (mkLeft (a n)) (mkLeft t), Set.countable_range _, ?_⟩
      apply le_antisymm
      · refine Filter.le_generate_iff.mpr ?_
        rintro _ ⟨n, rfl⟩
        have hlt : mkLeft (a n) < mkLeft t := lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
          change max (t.1 / 2) (t.1 - 1 / ((n + 1 : ℕ) : ℝ)) < t.1
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          exact max_lt (half_lt_self t.2.1) (by linarith))))
        have heq_set : Set.Ioc (mkLeft (a n)) (mkLeft t) =
            Set.Ioi (mkLeft (a n)) ∩ Set.Iic (mkLeft t) := by
          ext z; exact Iff.rfl
        dsimp only
        rw [heq_set]
        exact (isOpen_Ioi.inter (isClopen_Iic_false t).2).mem_nhds
          (show mkLeft (a n) < mkLeft t ∧ mkLeft t ≤ mkLeft t from ⟨hlt, le_rfl⟩)
      · intro U hU
        have hbot : mkLeft t ≠ ⊥ := by
          intro h
          have hs : (mkLeft t).side = (⊥ : DoubleArrow).side := congrArg side h
          rw [side_mkLeft, bot_eq_mkRight, side_mkRight] at hs
          cases hs
        obtain ⟨u, hup, huU⟩ :=
          exists_Ioc_subset_of_mem_nhds hU ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
        have hupi : (u.pi : ℝ) < t.1 := by
          rcases lt_iff.mp hup with hlt | ⟨_, hs⟩
          · exact hlt
          · rw [side_mkLeft] at hs
            cases hsu : u.side <;> rw [hsu] at hs <;> cases hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hupi)
        refine Filter.mem_generate_iff.mpr ⟨{Set.Ioc (mkLeft (a n)) (mkLeft t)},
          Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _, fun z hz ↦ ?_⟩
        rw [Set.sInter_singleton] at hz
        refine huU ⟨lt_trans (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))) hz.1, hz.2⟩
        change (u.pi : ℝ) < max (t.1 / 2) (t.1 - 1 / ((n + 1 : ℕ) : ℝ))
        refine lt_max_of_lt_right ?_
        push_cast at *
        linarith
    · let b : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
        ⟨min ((t.1 + 1) / 2) (t.1 + 1 / ((n + 1 : ℕ) : ℝ)),
          le_min (by linarith [show (0 : ℝ) ≤ t.1 from t.2.1]) (by
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            linarith [show (0 : ℝ) ≤ t.1 from t.2.1]),
          min_lt_iff.mpr (.inl (by
            have ht1 : t.1 < (1 : ℝ) := t.2.2
            linarith))⟩
      refine ⟨Set.range fun n : ℕ ↦ Set.Ico (mkRight t) (mkRight (b n)), Set.countable_range _, ?_⟩
      apply le_antisymm
      · refine Filter.le_generate_iff.mpr ?_
        rintro _ ⟨n, rfl⟩
        have hlt : mkRight t < mkRight (b n) := lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
          change t.1 < min ((t.1 + 1) / 2) (t.1 + 1 / ((n + 1 : ℕ) : ℝ))
          have ht1 : t.1 < (1 : ℝ) := t.2.2
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          exact lt_min (by linarith) (by linarith))))
        have heq_set : Set.Ico (mkRight t) (mkRight (b n)) =
            Set.Ici (mkRight t) ∩ Set.Iio (mkRight (b n)) := by
          ext z; exact Iff.rfl
        dsimp only
        rw [heq_set]
        exact ((isClopen_Ici_true t).2.inter isOpen_Iio).mem_nhds
          (show mkRight t ≤ mkRight t ∧ mkRight t < mkRight (b n) from ⟨le_rfl, hlt⟩)
      · intro U hU
        have htop : mkRight t ≠ ⊤ := by
          intro h
          have hs : (mkRight t).side = (⊤ : DoubleArrow).side := congrArg side h
          rw [side_mkRight, top_eq_mkLeft, side_mkLeft] at hs
          cases hs
        obtain ⟨v, hpv, hvU⟩ :=
          exists_Ico_subset_of_mem_nhds hU ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
        have hpvi : t.1 < (v.pi : ℝ) := by
          rcases lt_iff.mp hpv with hlt | ⟨_, hs⟩
          · exact hlt
          · rw [side_mkRight] at hs
            cases hsv : v.side <;> rw [hsv] at hs <;> cases hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hpvi)
        refine Filter.mem_generate_iff.mpr ⟨{Set.Ico (mkRight t) (mkRight (b n))},
          Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _, fun z hz ↦ ?_⟩
        rw [Set.sInter_singleton] at hz
        refine hvU ⟨hz.1, lt_trans hz.2 (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_)))⟩
        change min ((t.1 + 1) / 2) (t.1 + 1 / ((n + 1 : ℕ) : ℝ)) < (v.pi : ℝ)
        refine min_lt_iff.mpr (.inr ?_)
        push_cast at *
        linarith

/-- The projection $\pi : \mathbb{A} \to [0, 1]$ is continuous. -/
theorem continuous_pi : Continuous pi := by
  have h1 : Continuous (fun p : SplitInterval ↦ p.coord) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    rw [continuousAt_iff_ultrafilter]
    intro ℱ hℱ
    have hreal : Tendsto (fun q : SplitInterval ↦ (q.coord : ℝ)) ℱ (𝓝 (p.coord : ℝ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlo : ∀ᶠ q : SplitInterval in ℱ, (p.coord : ℝ) - ε < (q.coord : ℝ) := by
        by_cases hp0 : (p.coord : ℝ) - ε < 0
        · exact Eventually.of_forall fun q ↦ hp0.trans_le q.coord.2.1
        · push Not at hp0
          have hp01 : (p.coord : ℝ) - ε ≤ 1 := by linarith [p.coord.2.2]
          let u := SplitInterval.mk ⟨(p.coord : ℝ) - ε, hp0, hp01⟩ true
          have hup : u < p := SplitInterval.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
            change (p.coord : ℝ) - ε < (p.coord : ℝ)
            linarith)))
          filter_upwards [hℱ (isOpen_Ioi.mem_nhds hup)] with q hq
          rcases SplitInterval.lt_iff.mp hq with hlt | ⟨_, hs⟩
          · exact hlt
          · have hu : u.side = true := rfl
            rw [hu] at hs
            cases hqs : q.side <;> rw [hqs] at hs <;> cases hs
      have hhi : ∀ᶠ q : SplitInterval in ℱ, (q.coord : ℝ) < (p.coord : ℝ) + ε := by
        by_cases hp1 : 1 < (p.coord : ℝ) + ε
        · exact Eventually.of_forall fun q ↦ q.coord.2.2.trans_lt hp1
        · push Not at hp1
          have hp10 : 0 ≤ (p.coord : ℝ) + ε := by linarith [p.coord.2.1]
          let v := SplitInterval.mk ⟨(p.coord : ℝ) + ε, hp10, hp1⟩ false
          have hpv : p < v := SplitInterval.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
            change (p.coord : ℝ) < (p.coord : ℝ) + ε
            linarith)))
          filter_upwards [hℱ (isOpen_Iio.mem_nhds hpv)] with q hq
          rcases SplitInterval.lt_iff.mp hq with hlt | ⟨_, hs⟩
          · exact hlt
          · have hv : v.side = false := rfl
            rw [hv] at hs
            cases hqs : q.side <;> rw [hqs] at hs <;> cases hs
      filter_upwards [hlo, hhi] with q hq1 hq2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact tendsto_subtype_rng.mpr hreal
  exact h1.comp isEmbedding_toSplitInterval.continuous

/-- Canonical clopen interval $[\langle a, 1\rangle, \langle b, 0\rangle]$ in $\mathbb{A}$ for
$0 \le a < b \le 1$. -/
@[expose] noncomputable def clopenInterval (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Set DoubleArrow :=
  Set.Icc (mkRight ⟨a, ha, hab.trans_le hb⟩) (mkLeft ⟨b, ha.trans_lt hab, hb⟩)

lemma clopenInterval_def (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    clopenInterval a b ha hab hb =
      Set.Icc (mkRight ⟨a, ha, hab.trans_le hb⟩) (mkLeft ⟨b, ha.trans_lt hab, hb⟩) := rfl

/-- Endpoint comparison $\langle a, 1\rangle < \langle b, 0\rangle$ for $0 \le a < b \le 1$. -/
theorem mkRight_lt_mkLeft {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    mkRight ⟨a, ha, hab.trans_le hb⟩ < mkLeft ⟨b, ha.trans_lt hab, hb⟩ :=
  lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hab))

/-- Every basic interval $[\langle a, 1\rangle, \langle b, 0\rangle]$ ($0 \le a < b \le 1$) is
clopen in $\mathbb{A}$. -/
theorem isClopen_clopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsClopen (clopenInterval a b ha hab hb) := by
  rw [clopenInterval, ← Set.Ici_inter_Iic]
  exact (isClopen_Ici_true _).inter (isClopen_Iic_false _)

/-- Every basic interval $[\langle a, 1\rangle, \langle b, 0\rangle]$ ($0 \le a < b \le 1$) is
nonempty. -/
theorem nonempty_clopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (clopenInterval a b ha hab hb).Nonempty :=
  ⟨mkRight ⟨a, ha, hab.trans_le hb⟩, Set.left_mem_Icc.mpr (mkRight_lt_mkLeft ha hab hb).le⟩

/-- Every nonempty open subset of $\mathbb{A}$ contains a basic clopen interval
$[\langle a, 1\rangle, \langle b, 0\rangle]$ with rational endpoints $a < b$. -/
theorem exists_rat_clopenInterval_subset {U : Set DoubleArrow} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (q r : ℚ) (hq : (0 : ℝ) ≤ q) (hqr : (q : ℝ) < r) (hr : (r : ℝ) ≤ 1),
      clopenInterval q r hq hqr hr ⊆ U := by
  obtain ⟨p, hpU⟩ := hne
  rcases eq_mkLeft_or_mkRight p with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · by_cases hbot : mkLeft t = ⊥
    · exfalso
      have : (mkLeft t).side = (⊥ : DoubleArrow).side := congrArg side hbot
      rw [side_mkLeft, bot_eq_mkRight, side_mkRight] at this
      cases this
    · obtain ⟨u, hup, huU⟩ :=
        exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hpU) ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
      have hupi : (u.pi : ℝ) < t.1 := by
        rcases lt_iff.mp hup with hlt | ⟨_, hs⟩
        · exact hlt
        · rw [side_mkLeft] at hs
          cases hsu : u.side <;> rw [hsu] at hs <;> cases hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hupi
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hq2 (show (0 : ℝ) < t.1 from t.2.1))
      have hr0 : (0 : ℝ) ≤ r := (le_max_right (q : ℝ) (0 : ℝ)).trans hr1.le
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hr2
      have hs1' : (s : ℝ) ≤ 1 := hs2.le.trans t.2.2
      refine ⟨r, s, hr0, hs1, hs1', fun z hz ↦ huU ⟨?_, ?_⟩⟩
      · refine lt_of_lt_of_le (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))) hz.1
        change (u.pi : ℝ) < (r : ℝ)
        have hqr : (q : ℝ) < (r : ℝ) := (le_max_left (q : ℝ) (0 : ℝ)).trans_lt hr1
        exact hq1.trans hqr
      · exact hz.2.trans (le_iff.mpr (.inl (Subtype.coe_lt_coe.mp hs2)))
  · by_cases htop : mkRight t = ⊤
    · exfalso
      have : (mkRight t).side = (⊤ : DoubleArrow).side := congrArg side htop
      rw [side_mkRight, top_eq_mkLeft, side_mkLeft] at this
      cases this
    · obtain ⟨v, hpv, hvU⟩ :=
        exists_Ico_subset_of_mem_nhds (hU.mem_nhds hpU) ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
      have hpvi : t.1 < (v.pi : ℝ) := by
        rcases lt_iff.mp hpv with hlt | ⟨_, hs⟩
        · exact hlt
        · rw [side_mkRight] at hs
          cases hsv : v.side <;> rw [hsv] at hs <;> cases hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hpvi (show t.1 < (1 : ℝ) from t.2.2))
      have hq1_lt : (q : ℝ) < 1 := hq2.trans_le (min_le_right (v.pi : ℝ) (1 : ℝ))
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq1
      have hr0 : (0 : ℝ) ≤ r := t.2.1.trans hr1.le
      refine ⟨r, q, hr0, hr2, hq1_lt.le, fun z hz ↦ hvU ⟨?_, ?_⟩⟩
      · exact ((lt_iff.mpr (.inl (show ((mkRight t).pi : ℝ) <
          ((mkRight ⟨r, hr0, hr2.trans hq1_lt⟩).pi : ℝ) from hr1))).trans_le hz.1).le
      · refine lt_of_le_of_lt hz.2 (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_)))
        change (q : ℝ) < (v.pi : ℝ)
        exact hq2.trans_le (min_le_left (v.pi : ℝ) (1 : ℝ))

/-- $\mathbb{A}$ is separable (`SeparableSpace DoubleArrow`). -/
instance instSeparableSpace : SeparableSpace DoubleArrow := by
  classical
  let f : ℚ → DoubleArrow := fun q ↦
    if h : (0 : ℝ) < q ∧ (q : ℝ) ≤ 1 then mkLeft ⟨q, h.1, h.2⟩ else ⊤
  refine ⟨⟨Set.range f, Set.countable_range f, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨q, r, hq, hqr, hr, hsub⟩ := exists_rat_clopenInterval_subset hU hne
  have hrpos : (0 : ℝ) < r := hq.trans_lt hqr
  refine ⟨mkLeft ⟨r, hrpos, hr⟩, hsub (Set.right_mem_Icc.mpr (mkRight_lt_mkLeft hq hqr hr).le),
    ⟨r, ?_⟩⟩
  simp only [f, hrpos, hr, and_self, ↓reduceDIte]

private lemma doubleArrow_side_le_of_le_of_pi_eq {p q : DoubleArrow}
    (hle : p ≤ q) (hpi : (p.pi : ℝ) = q.pi) : p.side ≤ q.side := by
  rcases le_iff.mp hle with hlt | ⟨_, hs⟩
  · exact absurd (Subtype.coe_lt_coe.mpr hlt) (not_lt.mpr hpi.ge)
  · exact hs

/-- Order isomorphism between any nonempty clopen interval
$[\langle a, 1\rangle, \langle b, 0\rangle]$ ($0 \le a < b \le 1$) and $\mathbb{A}$, given by
affine rescaling $t \mapsto (t - a) / (b - a)$. -/
noncomputable def orderIsoClopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    clopenInterval a b ha hab hb ≃o DoubleArrow := by
  have hba : 0 < b - a := sub_pos.mpr hab
  -- Step 1: Bound the first coordinate of points in `[⟨a, 1⟩, ⟨b, 0⟩]`.
  have hcoord : ∀ z : clopenInterval a b ha hab hb, a ≤ (z.1.pi : ℝ) ∧ (z.1.pi : ℝ) ≤ b := by
    intro z
    refine ⟨?_, ?_⟩
    · rcases le_iff.mp z.2.1 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact (congrArg Subtype.val heq).le
    · rcases le_iff.mp z.2.2 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact (congrArg Subtype.val heq).le
  -- Step 2: Forward affine map into `DoubleArrow`.
  let fwdSplit : clopenInterval a b ha hab hb → SplitInterval := fun z ↦
    SplitInterval.mk ⟨((z.1.pi : ℝ) - a) / (b - a),
      div_nonneg (sub_nonneg.mpr (hcoord z).1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right (hcoord z).2 a)⟩ z.1.side
  have hfwd_bot : ∀ z, doubleArrowBottom ≤ fwdSplit z := by
    intro z
    rw [doubleArrowBottom, SplitInterval.le_iff]
    rcases lt_or_eq_of_le (hcoord z).1 with hlt | heq
    · exact .inl (Subtype.coe_lt_coe.mp (div_pos (sub_pos.mpr hlt) hba))
    · refine .inr ⟨Subtype.ext (by
        change (0 : ℝ) = ((z.1.pi : ℝ) - a) / (b - a)
        rw [← heq]; ring), ?_⟩
      simpa [fwdSplit] using doubleArrow_side_le_of_le_of_pi_eq z.2.1 heq
  have hfwd_top : ∀ z, fwdSplit z ≤ doubleArrowTop := by
    intro z
    rw [doubleArrowTop, SplitInterval.le_iff]
    rcases lt_or_eq_of_le (hcoord z).2 with hlt | heq
    · exact .inl (Subtype.coe_lt_coe.mp ((div_lt_one hba).mpr (sub_lt_sub_right hlt a)))
    · refine .inr ⟨Subtype.ext (by
        change ((z.1.pi : ℝ) - a) / (b - a) = (1 : ℝ)
        rw [heq, div_self hba.ne']), ?_⟩
      simpa [fwdSplit] using doubleArrow_side_le_of_le_of_pi_eq z.2.2 heq
  -- Step 3: Inverse affine map into `[⟨a, 1⟩, ⟨b, 0⟩]`.
  let invDA : DoubleArrow → DoubleArrow := fun w ↦
    { toSplitInterval := SplitInterval.mk ⟨a + (w.pi : ℝ) * (b - a),
        by nlinarith [w.pi.2.1], by nlinarith [w.pi.2.2]⟩ w.side
      bottom_le := SplitInterval.le_iff.mpr (by
        have hnonneg : 0 ≤ a + (w.pi : ℝ) * (b - a) := by nlinarith [w.pi.2.1]
        rcases lt_or_eq_of_le hnonneg with hlt | heq
        · exact .inl (Subtype.coe_lt_coe.mp (show (0 : ℝ) < a + (w.pi : ℝ) * (b - a) from hlt))
        · refine .inr ⟨Subtype.ext heq, ?_⟩
          have hw0 : (w.pi : ℝ) = 0 := by
            have hprod : (w.pi : ℝ) * (b - a) = 0 := by nlinarith [w.pi.2.1]
            exact (mul_eq_zero.mp hprod).resolve_right hba.ne'
          simpa [doubleArrowBottom, bot_eq_mkRight] using
            doubleArrow_side_le_of_le_of_pi_eq (_root_.bot_le : ⊥ ≤ w) hw0.symm)
      le_top := SplitInterval.le_iff.mpr (by
        have hle1 : a + (w.pi : ℝ) * (b - a) ≤ 1 := by nlinarith [w.pi.2.2]
        rcases lt_or_eq_of_le hle1 with hlt | heq
        · exact .inl (Subtype.coe_lt_coe.mp (show a + (w.pi : ℝ) * (b - a) < (1 : ℝ) from hlt))
        · refine .inr ⟨Subtype.ext heq, ?_⟩
          have hw1 : (w.pi : ℝ) = 1 := by
            have hprod : (1 - (w.pi : ℝ)) * (b - a) = 0 := by nlinarith [w.pi.2.2]
            linarith [(mul_eq_zero.mp hprod).resolve_right hba.ne']
          simpa [doubleArrowTop, top_eq_mkLeft] using
            doubleArrow_side_le_of_le_of_pi_eq (_root_.le_top : w ≤ ⊤) hw1) }
  have hinv_mem : ∀ w : DoubleArrow, invDA w ∈ clopenInterval a b ha hab hb := by
    intro w
    refine ⟨le_iff.mpr ?_, le_iff.mpr ?_⟩
    · rcases lt_or_eq_of_le w.pi.2.1 with hlt | heq
      · refine .inl (Subtype.coe_lt_coe.mp ?_)
        change a < a + (w.pi : ℝ) * (b - a)
        nlinarith
      · refine .inr ⟨Subtype.ext (by
          change a = a + (w.pi : ℝ) * (b - a)
          rw [← heq]; ring), ?_⟩
        change true ≤ w.side
        simpa [bot_eq_mkRight] using
          doubleArrow_side_le_of_le_of_pi_eq (_root_.bot_le : ⊥ ≤ w) heq
    · rcases lt_or_eq_of_le w.pi.2.2 with hlt | heq
      · refine .inl (Subtype.coe_lt_coe.mp ?_)
        change a + (w.pi : ℝ) * (b - a) < b
        nlinarith
      · refine .inr ⟨Subtype.ext (by
          change a + (w.pi : ℝ) * (b - a) = b
          rw [heq]; ring), ?_⟩
        change w.side ≤ false
        simpa [top_eq_mkLeft] using
          doubleArrow_side_le_of_le_of_pi_eq (_root_.le_top : w ≤ ⊤) heq
  -- Step 4: Assemble the order isomorphism.
  refine {
    toFun := fun z ↦ ⟨fwdSplit z, hfwd_bot z, hfwd_top z⟩
    invFun := fun w ↦ ⟨invDA w, hinv_mem w⟩
    left_inv := fun z ↦ by
      ext
      · change a + (((z.1.pi : ℝ) - a) / (b - a)) * (b - a) = (z.1.pi : ℝ)
        rw [div_mul_cancel₀ _ hba.ne']
        ring
      · rfl
    right_inv := fun w ↦ by
      ext
      · change (a + (w.pi : ℝ) * (b - a) - a) / (b - a) = (w.pi : ℝ)
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hba.ne']
      · rfl
    map_rel_iff' := fun {z₁ z₂} ↦ by
      change (⟨fwdSplit z₁, hfwd_bot z₁, hfwd_top z₁⟩ : DoubleArrow) ≤
        ⟨fwdSplit z₂, hfwd_bot z₂, hfwd_top z₂⟩ ↔ z₁ ≤ z₂
      rw [le_iff, ← Subtype.coe_le_coe, le_iff]
      simp only [pi, fwdSplit, SplitInterval.coord_mk, side, SplitInterval.side_mk,
        Subtype.mk_lt_mk, Subtype.coe_lt_coe, Subtype.ext_iff,
        div_lt_div_iff_of_pos_right hba, sub_lt_sub_iff_right, div_left_inj₀ hba.ne', sub_left_inj]
  }

/-- Homeomorphism between any nonempty clopen interval $[\langle a, 1\rangle, \langle b, 0\rangle]$
($0 \le a < b \le 1$) and $\mathbb{A}$. -/
noncomputable def homeomorphClopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    clopenInterval a b ha hab hb ≃ₜ DoubleArrow := by
  let e := orderIsoClopenInterval ha hab hb
  have hcont_inv_val : Continuous (fun w : DoubleArrow ↦ (e.symm w).1) := by
    rw [OrderTopology.continuous_iff]
    intro u
    refine ⟨?_, ?_⟩
    · by_cases hlo : u < mkRight ⟨a, ha, hab.trans_le hb⟩
      · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Ioi u = Set.univ := by
          ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ hlo.trans_le (e.symm w).2.1⟩
        rw [hpre]; exact isOpen_univ
      · push Not at hlo
        by_cases hhi : mkLeft ⟨b, ha.trans_lt hab, hb⟩ ≤ u
        · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Ioi u = ∅ := by
            ext w
            refine ⟨fun h ↦ lt_irrefl _ (hhi.trans_lt (lt_of_lt_of_le h ?_)), False.elim⟩
            exact (e.symm w).2.2
          rw [hpre]; exact isOpen_empty
        · push Not at hhi
          let z : clopenInterval a b ha hab hb := ⟨u, hlo, hhi.le⟩
          have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Ioi u = Set.Ioi (e z) := by
            ext w
            simp only [Set.mem_preimage, Set.mem_Ioi]
            exact ⟨fun h ↦ by have h1 := e.lt_iff_lt.mpr (show z < e.symm w from h); simpa using h1,
              fun h ↦ by rw [← e.apply_symm_apply w] at h; exact e.lt_iff_lt.mp h⟩
          rw [hpre]; exact isOpen_Ioi
    · by_cases hhi : mkLeft ⟨b, ha.trans_lt hab, hb⟩ < u
      · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Iio u = Set.univ := by
          ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ (e.symm w).2.2.trans_lt hhi⟩
        rw [hpre]; exact isOpen_univ
      · push Not at hhi
        by_cases hlo : u ≤ mkRight ⟨a, ha, hab.trans_le hb⟩
        · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Iio u = ∅ := by
            ext w
            exact ⟨fun h ↦ lt_irrefl u (lt_of_le_of_lt (hlo.trans (e.symm w).2.1) h), False.elim⟩
          rw [hpre]; exact isOpen_empty
        · push Not at hlo
          let z : clopenInterval a b ha hab hb := ⟨u, hlo.le, hhi⟩
          have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Iio u = Set.Iio (e z) := by
            ext w
            simp only [Set.mem_preimage, Set.mem_Iio]
            change (e.symm w).1 < z.1 ↔ w < e z
            exact e.symm_apply_lt
          rw [hpre]; exact isOpen_Iio
  refine {
    toEquiv := e.toEquiv
    continuous_toFun := ?_
    continuous_invFun := hcont_inv_val.subtype_mk _
  }
  rw [OrderTopology.continuous_iff]
  intro w
  refine ⟨?_, ?_⟩
  · have hpre : e.toFun ⁻¹' Set.Ioi w = Subtype.val ⁻¹' Set.Ioi (e.symm w).1 := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, OrderIso.toFun_eq_coe, ← e.symm_apply_lt]
      rfl
    rw [hpre]
    exact isOpen_Ioi.preimage continuous_subtype_val
  · have hpre : e.toFun ⁻¹' Set.Iio w = Subtype.val ⁻¹' Set.Iio (e.symm w).1 := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, OrderIso.toFun_eq_coe, ← e.lt_symm_apply]
      rfl
    rw [hpre]
    exact isOpen_Iio.preimage continuous_subtype_val

end DoubleArrow

end DoubleArrowSpace

end TopologicalSpace

end PaperLib
