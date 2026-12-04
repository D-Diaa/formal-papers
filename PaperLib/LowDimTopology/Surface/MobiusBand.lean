module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Covering.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Quotient

/-!
# The Compact Möbius Band as a Smooth Manifold with Boundary

This module constructs the compact Möbius band `PaperLib.LowDimTopology.MobiusBand` as the
quotient of the closed infinite strip
`PaperLib.LowDimTopology.MobiusStrip = Set.Icc (0 : ℝ) 1 × ℝ` by the free and properly
discontinuous glide reflection action `PaperLib.LowDimTopology.glideAct` of `ℤ`:
`k • (u, v) = (u, v + k)` for even `k`, and `(1 - u, v + k)` for odd `k`.

We establish its quotient, open-quotient, and covering-map properties (`IsCoveringMap`), prove
compactness, Hausdorffness, path-connectedness, and second-countability, equip it with an explicit
smooth atlas of half-space charts (`ChartedSpace (EuclideanHalfSpace 2) MobiusBand` and
`IsManifold (𝓡∂ 2) n MobiusBand` for all `n : ℕ∞ω`), characterize its boundary and interior,
construct a homeomorphism `(𝓡∂ 2).boundary MobiusBand ≃ₜ Circle`, define its period-`1` core
circle, and supply positive and negative non-vacuity witnesses.

## Main declarations

* `PaperLib.LowDimTopology.MobiusStrip`, `PaperLib.LowDimTopology.glideAct`,
  `PaperLib.LowDimTopology.glideSetoid`: the infinite strip `[0, 1] × ℝ`, the glide reflection
  action of `ℤ`, and the induced equivalence relation.
* `PaperLib.LowDimTopology.MobiusBand`, `PaperLib.LowDimTopology.MobiusBand.proj`,
  `PaperLib.LowDimTopology.MobiusBand.lift`, `PaperLib.LowDimTopology.MobiusBand.ind`: the
  quotient Möbius band and its universal quotient API.
* `PaperLib.LowDimTopology.MobiusBand.isQuotientMap_proj`,
  `PaperLib.LowDimTopology.MobiusBand.isOpenQuotientMap_proj`,
  `PaperLib.LowDimTopology.MobiusBand.isOpenMap_proj`,
  `PaperLib.LowDimTopology.MobiusBand.isCoveringMap_proj`,
  `PaperLib.LowDimTopology.MobiusBand.instCompactSpace`,
  `PaperLib.LowDimTopology.MobiusBand.instT2Space`,
  `PaperLib.LowDimTopology.MobiusBand.instPathConnectedSpace`,
  `PaperLib.LowDimTopology.MobiusBand.instConnectedSpace`,
  `PaperLib.LowDimTopology.MobiusBand.instSecondCountableTopology`: covering and topological
  properties.
* `PaperLib.LowDimTopology.MobiusBand.stripChartFalse`,
  `PaperLib.LowDimTopology.MobiusBand.stripChartTrue`,
  `PaperLib.LowDimTopology.MobiusBand.instChartedSpace`,
  `PaperLib.LowDimTopology.MobiusBand.instIsManifold`: explicit half-space atlas and `C^n`
  (`n : ℕ∞ω`, including `∞`) manifold-with-boundary structure.
* `PaperLib.LowDimTopology.MobiusBand.isInteriorPoint_iff`,
  `PaperLib.LowDimTopology.MobiusBand.isBoundaryPoint_iff`,
  `PaperLib.LowDimTopology.MobiusBand.boundaryPoint`,
  `PaperLib.LowDimTopology.MobiusBand.core`,
  `PaperLib.LowDimTopology.MobiusBand.boundaryHomeomorphCircle`: interior/boundary
  characterization, core circle, and boundary homeomorphism with `Circle`.
* `PaperLib.LowDimTopology.MobiusBand.instNontrivial`,
  `PaperLib.LowDimTopology.MobiusBand.not_boundarylessManifold`,
  `PaperLib.LowDimTopology.MobiusBand.proj_zero_zero_eq_one_one`,
  `PaperLib.LowDimTopology.MobiusBand.proj_zero_zero_ne_zero_one`: positive and negative witnesses.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  Springer, 2012, DOI `10.1007/978-1-4419-9982-5`.
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

noncomputable section

open Function Set Topology
open scoped Manifold ContDiff

namespace PaperLib.LowDimTopology

/-! ### 1. Infinite Strip and Glide Reflection Action -/

/-- The closed infinite strip `[0, 1] × ℝ`, serving as the universal covering space of the
compact Möbius band. -/
abbrev MobiusStrip : Type :=
  Set.Icc (0 : ℝ) 1 × ℝ

private lemma one_sub_mem_unitIcc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 - u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩

/-- The glide reflection action of `ℤ` on the infinite strip `[0, 1] × ℝ`, sending
`(u, v)` to `(u, v + k)` for even `k` and `(1 - u, v + k)` for odd `k`. -/
def glideAct (k : ℤ) (p : MobiusStrip) : MobiusStrip :=
  (⟨if Even k then (p.1 : ℝ) else 1 - (p.1 : ℝ), by
      split_ifs
      · exact p.1.2
      · exact one_sub_mem_unitIcc p.1.2⟩,
    p.2 + k)

/-- Definitional unfolding of `PaperLib.LowDimTopology.glideAct`. -/
theorem glideAct_def (k : ℤ) (p : MobiusStrip) :
    glideAct k p =
      (⟨if Even k then (p.1 : ℝ) else 1 - (p.1 : ℝ), by
          split_ifs
          · exact p.1.2
          · exact one_sub_mem_unitIcc p.1.2⟩,
        p.2 + k) := by
  rfl

/-- First coordinate of `glideAct k p` in `ℝ`. -/
@[simp, grind =]
theorem glideAct_fst_val (k : ℤ) (p : MobiusStrip) :
    ((glideAct k p).1 : ℝ) = if Even k then (p.1 : ℝ) else 1 - (p.1 : ℝ) := by
  rfl

/-- Second coordinate of `glideAct k p`. -/
@[simp, grind =]
theorem glideAct_snd (k : ℤ) (p : MobiusStrip) :
    (glideAct k p).2 = p.2 + k := by
  rfl

/-- The integer `0` acts trivially under `glideAct`. -/
@[simp, grind =]
theorem glideAct_zero (p : MobiusStrip) : glideAct 0 p = p := by
  apply Prod.ext
  · apply Subtype.ext
    simp
  · simp

/-- Composition law for the glide reflection action `glideAct`. -/
theorem glideAct_add (k₁ k₂ : ℤ) (p : MobiusStrip) :
    glideAct (k₁ + k₂) p = glideAct k₁ (glideAct k₂ p) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [glideAct_fst_val, Int.even_add]
    by_cases h₁ : Even k₁ <;> by_cases h₂ : Even k₂ <;> simp [h₁, h₂]
  · simp only [glideAct_snd, Int.cast_add]
    ring

/-- Left cancellation for `glideAct`. -/
@[simp, grind =]
theorem glideAct_neg_glideAct (k : ℤ) (p : MobiusStrip) :
    glideAct (-k) (glideAct k p) = p := by
  rw [← glideAct_add, neg_add_cancel, glideAct_zero]

/-- Right cancellation for `glideAct`. -/
@[simp, grind =]
theorem glideAct_glideAct_neg (k : ℤ) (p : MobiusStrip) :
    glideAct k (glideAct (-k) p) = p := by
  rw [← glideAct_add, add_neg_cancel, glideAct_zero]

/-- Each glide reflection `glideAct k` is injective. -/
theorem glideAct_injective (k : ℤ) : Function.Injective (glideAct k) :=
  Function.LeftInverse.injective (glideAct_neg_glideAct k)

/-- Each glide reflection `glideAct k` is bijective. -/
theorem glideAct_bijective (k : ℤ) : Function.Bijective (glideAct k) :=
  ⟨glideAct_injective k, Function.RightInverse.surjective (glideAct_glideAct_neg k)⟩

/-- The glide reflection action of `ℤ` on `MobiusStrip` is free. -/
theorem glideAct_eq_iff (k₁ k₂ : ℤ) (p : MobiusStrip) :
    glideAct k₁ p = glideAct k₂ p ↔ k₁ = k₂ := by
  constructor
  · intro h
    have hsnd : p.2 + (k₁ : ℝ) = p.2 + (k₂ : ℝ) := congrArg Prod.snd h
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := add_left_cancel hsnd
    exact Int.cast_injective hcast
  · rintro rfl
    rfl

/-- Each glide reflection `glideAct k` is continuous. -/
@[continuity, fun_prop]
theorem glideAct_continuous (k : ℤ) : Continuous (glideAct k) := by
  have hfst : Continuous fun p : MobiusStrip ↦ (glideAct k p).1 := by
    by_cases hk : Even k
    · have hsub : (fun p : MobiusStrip ↦ (glideAct k p).1) = fun p ↦ p.1 := by
        ext p
        simp [glideAct_fst_val, hk]
      rw [hsub]
      exact continuous_fst
    · have hsub : (fun p : MobiusStrip ↦ (glideAct k p).1) =
          fun p ↦ ⟨1 - (p.1 : ℝ), one_sub_mem_unitIcc p.1.2⟩ := by
        ext p
        simp [glideAct_fst_val, hk]
      rw [hsub]
      exact Continuous.subtype_mk
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _
  exact Continuous.prodMk hfst (continuous_snd.add continuous_const)

/-- Each glide reflection `glideAct k` packaged as a self-homeomorphism of `MobiusStrip`. -/
@[expose] def glideHomeomorph (k : ℤ) : MobiusStrip ≃ₜ MobiusStrip where
  toFun := glideAct k
  invFun := glideAct (-k)
  left_inv := glideAct_neg_glideAct k
  right_inv := glideAct_glideAct_neg k
  continuous_toFun := glideAct_continuous k
  continuous_invFun := glideAct_continuous (-k)

/-- Evaluation of `glideHomeomorph k`. -/
@[simp, grind =]
theorem glideHomeomorph_apply (k : ℤ) (p : MobiusStrip) :
    glideHomeomorph k p = glideAct k p := by
  rfl

/-- Inverse of `glideHomeomorph k`. -/
@[simp, grind =]
theorem glideHomeomorph_symm (k : ℤ) :
    (glideHomeomorph k).symm = glideHomeomorph (-k) := by
  ext p <;> rfl

/-- The glide reflection orbit equivalence relation on `MobiusStrip`. -/
@[expose] def glideSetoid : Setoid MobiusStrip where
  r a b := ∃ k : ℤ, glideAct k a = b
  iseqv :=
    { refl := fun a ↦ ⟨0, glideAct_zero a⟩
      symm := fun ⟨k, hk⟩ ↦ ⟨-k, by rw [← hk, glideAct_neg_glideAct]⟩
      trans := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₂ + k₁, by rw [glideAct_add, hk₁, hk₂]⟩ }

/-- Definitional characterization of `glideSetoid`. -/
theorem glideSetoid_def (a b : MobiusStrip) :
    glideSetoid.r a b ↔ ∃ k : ℤ, glideAct k a = b := by
  rfl

/-- Equivalence in `glideSetoid` means belonging to the same `ℤ`-orbit under `glideAct`. -/
@[simp, grind =]
theorem glideSetoid_r (a b : MobiusStrip) :
    glideSetoid.r a b ↔ ∃ k : ℤ, glideAct k a = b := by
  rfl

/-! ### 2. Quotient Carrier, Covering Map, and Topological Properties -/

/-- The compact Möbius band, defined as the quotient of `[0, 1] × ℝ` by `glideSetoid`. -/
@[expose] def MobiusBand : Type :=
  Quotient glideSetoid

/-- Definitional unfolding of `MobiusBand`. -/
theorem mobiusBand_def : MobiusBand = Quotient glideSetoid := by
  rfl

namespace MobiusBand

/-- Quotient topology on `MobiusBand`. -/
instance instTopologicalSpace : TopologicalSpace MobiusBand :=
  inferInstanceAs (TopologicalSpace (Quotient glideSetoid))

/-- Canonical quotient projection from the infinite strip `MobiusStrip` onto `MobiusBand`. -/
@[expose] def proj (p : MobiusStrip) : MobiusBand :=
  Quotient.mk glideSetoid p

/-- The quotient projection `MobiusBand.proj` is surjective. -/
theorem proj_surjective : Function.Surjective proj :=
  Quotient.mk_surjective

/-- Fiber equivalence characterization for `MobiusBand.proj`. -/
theorem proj_eq_proj_iff (a b : MobiusStrip) :
    proj a = proj b ↔ ∃ k : ℤ, glideAct k a = b :=
  Quotient.eq.trans (glideSetoid_r a b)

/-- `MobiusBand.proj` is invariant under the glide reflection action `glideAct`. -/
@[simp, grind =]
theorem proj_glideAct (k : ℤ) (p : MobiusStrip) :
    proj (glideAct k p) = proj p :=
  Quotient.sound ⟨-k, glideAct_neg_glideAct k p⟩

/-- Universal property of `MobiusBand` as a quotient by the `ℤ`-glide action. -/
@[expose] def lift {α : Sort*} (f : MobiusStrip → α)
    (hf : ∀ k : ℤ, ∀ p : MobiusStrip, f (glideAct k p) = f p) : MobiusBand → α :=
  Quotient.lift f fun a b ⟨k, hk⟩ ↦ by rw [← hk, hf k a]

/-- Evaluation of `MobiusBand.lift` on a projected strip point. -/
@[simp, grind =]
theorem lift_proj {α : Sort*} (f : MobiusStrip → α)
    (hf : ∀ k : ℤ, ∀ p : MobiusStrip, f (glideAct k p) = f p) (p : MobiusStrip) :
    lift f hf (proj p) = f p := by
  rfl

/-- Induction principle for `MobiusBand` via `MobiusBand.proj`. -/
theorem ind {P : MobiusBand → Prop} (h : ∀ p : MobiusStrip, P (proj p)) (x : MobiusBand) :
    P x :=
  Quotient.ind h x

/-- `MobiusBand.proj` is continuous. -/
@[continuity, fun_prop]
theorem continuous_proj : Continuous proj :=
  continuous_quot_mk

/-- `MobiusBand.proj` is a topological quotient map. -/
theorem isQuotientMap_proj : Topology.IsQuotientMap proj :=
  isQuotientMap_quot_mk

private lemma isOpenQuotient_and_isCovering_proj :
    IsOpenQuotientMap proj ∧ IsCoveringMap proj := by
  let instAct : AddAction ℤ MobiusStrip :=
    { vadd := glideAct
      zero_vadd := glideAct_zero
      add_vadd := glideAct_add }
  have hcov : IsAddQuotientCoveringMap proj ℤ := by
    refine
      { toIsQuotientMap := isQuotientMap_proj
        continuous_const_vadd := fun k ↦ glideAct_continuous k
        apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ ?_
        disjoint := fun e ↦ ?_ }
    · rw [proj_eq_proj_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨-k, glideAct_neg_glideAct k e₁⟩
      · rintro ⟨k, rfl⟩
        exact ⟨-k, glideAct_neg_glideAct k e₂⟩
    · refine ⟨(Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Set.Ioo (e.2 - 1 / 2) (e.2 + 1 / 2),
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith, by linarith⟩, ?_⟩
      rintro k ⟨y, ⟨p, hp, rfl⟩, hy⟩
      have hp2 : e.2 - 1 / 2 < p.2 ∧ p.2 < e.2 + 1 / 2 := hp.2
      have hy2 : e.2 - 1 / 2 < p.2 + (k : ℝ) ∧ p.2 + (k : ℝ) < e.2 + 1 / 2 := hy.2
      have hk1 : k < 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      have hk2 : -1 < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      omega
  exact ⟨hcov.isOpenQuotientMap, hcov.isCoveringMap⟩

/-- `MobiusBand.proj` is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap proj :=
  isOpenQuotient_and_isCovering_proj.1

/-- `MobiusBand.proj` is an open map. -/
theorem isOpenMap_proj : IsOpenMap proj :=
  isOpenQuotientMap_proj.isOpenMap

/-- `MobiusBand.proj : MobiusStrip → MobiusBand` is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap proj :=
  isOpenQuotient_and_isCovering_proj.2

/-- `MobiusBand` is second-countable as an open quotient of the second-countable strip. -/
instance instSecondCountableTopology : SecondCountableTopology MobiusBand :=
  isOpenQuotientMap_proj.secondCountableTopology

/-- `MobiusBand` is compact as the continuous image of `[0, 1] × [0, 1]`. -/
instance instCompactSpace : CompactSpace MobiusBand := by
  refine isCompact_univ_iff.mp ?_
  let K : Set MobiusStrip := (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have himg : proj '' K = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    induction x using ind with
    | h p =>
      let k : ℤ := -⌊p.2⌋
      refine ⟨glideAct k p, ⟨trivial, ?_⟩, proj_glideAct k p⟩
      have hfl : (⌊p.2⌋ : ℝ) ≤ p.2 := Int.floor_le p.2
      have hlt : p.2 < (⌊p.2⌋ : ℝ) + 1 := Int.lt_floor_add_one p.2
      simp only [glideAct_snd, k, Int.cast_neg, Set.mem_Icc]
      constructor <;> linarith
  rw [← himg]
  exact hK.image continuous_proj

/-- `MobiusBand` is Hausdorff, proved by finite orbit separation on `[0, 1] × ℝ`. -/
instance instT2Space : T2Space MobiusBand := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  have hne : ∀ k : ℤ, glideAct k a ≠ b := by
    intro k hk
    exact hxy (by rw [← proj_glideAct k a, hk])
  let S : Finset ℤ := Finset.Icc (⌊b.2 - a.2⌋ - 1) (⌈b.2 - a.2⌉ + 1)
  have hsep : ∀ k : ℤ, ∃ U V : Set MobiusStrip,
      IsOpen U ∧ IsOpen V ∧ glideAct k a ∈ U ∧ b ∈ V ∧ Disjoint U V :=
    fun k ↦ t2_separation (hne k)
  choose U V hUo hVo haU hbV hUV using hsep
  let U₀ : Set MobiusStrip :=
    ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Set.Ioo (a.2 - 1 / 4) (a.2 + 1 / 4)) ∩
      ⋂ k ∈ S, (glideAct k) ⁻¹' U k
  let V₀ : Set MobiusStrip :=
    ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Set.Ioo (b.2 - 1 / 4) (b.2 + 1 / 4)) ∩
      ⋂ k ∈ S, V k
  have hU₀_open : IsOpen U₀ :=
    (isOpen_univ.prod isOpen_Ioo).inter
      (isOpen_biInter_finset fun k _ ↦ (hUo k).preimage (glideAct_continuous k))
  have hV₀_open : IsOpen V₀ :=
    (isOpen_univ.prod isOpen_Ioo).inter (isOpen_biInter_finset fun k _ ↦ hVo k)
  have haU₀ : a ∈ U₀ := by
    refine ⟨⟨trivial, by linarith, by linarith⟩, ?_⟩
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro k _
    exact haU k
  have hbV₀ : b ∈ V₀ := by
    refine ⟨⟨trivial, by linarith, by linarith⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro k _
    exact hbV k
  refine ⟨proj '' U₀, proj '' V₀, isOpenMap_proj _ hU₀_open, isOpenMap_proj _ hV₀_open,
    ⟨a, haU₀, rfl⟩, ⟨b, hbV₀, rfl⟩, Set.disjoint_iff.mpr ?_⟩
  rintro z ⟨⟨p, hp, rfl⟩, q, hq, hpq⟩
  obtain ⟨k, hk⟩ := (proj_eq_proj_iff p q).mp hpq.symm
  by_cases hkS : k ∈ S
  · have hpUk : glideAct k p ∈ U k :=
      Set.mem_iInter₂.mp hp.2 k hkS
    have hqVk : q ∈ V k :=
      Set.mem_iInter₂.mp hq.2 k hkS
    rw [hk] at hpUk
    exact Set.disjoint_iff.mp (hUV k) ⟨hpUk, hqVk⟩
  · have hp2 : a.2 - 1 / 4 < p.2 ∧ p.2 < a.2 + 1 / 4 := hp.1.2
    have hq2 : b.2 - 1 / 4 < q.2 ∧ q.2 < b.2 + 1 / 4 := hq.1.2
    have hqk : q.2 = p.2 + (k : ℝ) := by rw [← hk, glideAct_snd]
    have : b.2 - a.2 - 1 / 2 < (k : ℝ) := by linarith
    have : (k : ℝ) < b.2 - a.2 + 1 / 2 := by linarith
    have hk_ge : ⌊b.2 - a.2⌋ - 1 ≤ k := by
      have h1 : ((⌊b.2 - a.2⌋ - 1 : ℤ) : ℝ) < (k : ℝ) := by
        push_cast
        linarith [Int.floor_le (b.2 - a.2)]
      exact (Int.cast_lt.mp h1).le
    have hk_le : k ≤ ⌈b.2 - a.2⌉ + 1 := by
      have h2 : (k : ℝ) < ((⌈b.2 - a.2⌉ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.le_ceil (b.2 - a.2)]
      exact (Int.cast_lt.mp h2).le
    exact hkS (Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩)

/-- `MobiusBand` is path-connected as a continuous quotient of `[0, 1] × ℝ`. -/
instance instPathConnectedSpace : PathConnectedSpace MobiusBand := by
  have hIcc : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have hStrip : PathConnectedSpace MobiusStrip := inferInstance
  refine
    { nonempty := ⟨proj (⟨0, le_rfl, zero_le_one⟩, 0)⟩
      joined := fun x y ↦ ?_ }
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  exact (hStrip.joined a b).map continuous_proj

/-- `MobiusBand` is connected. -/
instance instConnectedSpace : ConnectedSpace MobiusBand :=
  PathConnectedSpace.connectedSpace

/-! ### 3. Smooth Manifold-with-Boundary Structure -/

private def stripDomain (b : Bool) (v₀ : ℝ) : Set MobiusStrip :=
  {p : MobiusStrip |
    (if b then 1 / 3 < (p.1 : ℝ) else (p.1 : ℝ) < 2 / 3) ∧
      p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)}

private lemma isOpen_stripDomain (b : Bool) (v₀ : ℝ) : IsOpen (stripDomain b v₀) := by
  have hf : Continuous fun p : MobiusStrip ↦ (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : MobiusStrip ↦ p.2 := continuous_snd
  cases b
  · exact (isOpen_Iio.preimage hf).inter (isOpen_Ioo.preimage hs)
  · exact (isOpen_Ioi.preimage hf).inter (isOpen_Ioo.preimage hs)

private lemma injOn_proj_stripDomain (b : Bool) (v₀ : ℝ) :
    Set.InjOn proj (stripDomain b v₀) := by
  intro p hp q hq hpq
  obtain ⟨k, hk⟩ := (proj_eq_proj_iff p q).mp hpq
  have hp2 : p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3) := hp.2
  have hq2 : p.2 + (k : ℝ) ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3) := by
    simpa [← hk] using hq.2
  have hk0 : k = 0 := by
    have hk1 : k < 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hp2.1, hq2.2])
    have hk2 : -1 < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hp2.2, hq2.1])
    omega
  subst hk0
  simpa using hk

private def stripToHalf (b : Bool) (p : MobiusStrip) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 ![if b then 1 - (p.1 : ℝ) else (p.1 : ℝ), p.2], by
    cases b <;> simp [p.1.2.1, p.1.2.2]⟩

private lemma continuous_stripToHalf (b : Bool) : Continuous (stripToHalf b) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · cases b
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  · exact continuous_snd

private def halfToStrip (b : Bool) (y : EuclideanHalfSpace 2) : MobiusStrip :=
  (⟨if b then max (1 - y.1 0) 0 else min (y.1 0) 1, by
      cases b
      · exact ⟨le_min y.2 zero_le_one, min_le_right _ _⟩
      · exact ⟨le_max_right _ _, max_le (sub_le_self 1 y.2) zero_le_one⟩⟩,
    y.1 1)

private lemma continuous_halfToStrip (b : Bool) : Continuous (halfToStrip b) := by
  have hy0 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hy1 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  refine Continuous.prodMk ?_ hy1
  refine Continuous.subtype_mk ?_ _
  cases b
  · exact hy0.min continuous_const
  · exact (continuous_const.sub hy0).max continuous_const

private def halfTarget (v₀ : ℝ) : Set (EuclideanHalfSpace 2) :=
  {y | y.1 0 < 2 / 3 ∧ y.1 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)}

private lemma isOpen_halfTarget (v₀ : ℝ) : IsOpen (halfTarget v₀) := by
  have hy0 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hy1 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  exact (isOpen_Iio.preimage hy0).inter (isOpen_Ioo.preimage hy1)

private lemma stripToHalf_mem_halfTarget {b : Bool} {v₀ : ℝ} {p : MobiusStrip}
    (hp : p ∈ stripDomain b v₀) : stripToHalf b p ∈ halfTarget v₀ := by
  cases b <;> simp only [stripDomain, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hp
  · refine ⟨?_, ?_⟩
    · simpa [stripToHalf] using hp.1
    · simpa [stripToHalf] using hp.2
  · refine ⟨?_, ?_⟩
    · change 1 - (p.1 : ℝ) < 2 / 3
      linarith [hp.1]
    · simpa [stripToHalf] using hp.2

private lemma halfToStrip_mem_stripDomain {b : Bool} {v₀ : ℝ} {y : EuclideanHalfSpace 2}
    (hy : y ∈ halfTarget v₀) : halfToStrip b y ∈ stripDomain b v₀ := by
  have hy0 : y.1 0 < 2 / 3 := hy.1
  cases b <;> simp only [stripDomain, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
  · refine ⟨?_, hy.2⟩
    change min (y.1 0) 1 < 2 / 3
    rw [min_eq_left (by linarith)]
    exact hy0
  · refine ⟨?_, hy.2⟩
    change 1 / 3 < max (1 - y.1 0) 0
    rw [max_eq_left (by linarith)]
    linarith

private lemma halfToStrip_stripToHalf {b : Bool} (p : MobiusStrip) :
    halfToStrip b (stripToHalf b p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    cases b
    · change min (p.1 : ℝ) 1 = (p.1 : ℝ)
      exact min_eq_left p.1.2.2
    · change max (1 - (1 - (p.1 : ℝ))) 0 = (p.1 : ℝ)
      rw [sub_sub_cancel]
      exact max_eq_left p.1.2.1
  · rfl

private lemma stripToHalf_halfToStrip {b : Bool} {v₀ : ℝ} {y : EuclideanHalfSpace 2}
    (hy : y ∈ halfTarget v₀) : stripToHalf b (halfToStrip b y) = y := by
  have hy0 : y.1 0 < 2 / 3 := hy.1
  apply Subtype.ext
  ext i
  fin_cases i
  · cases b
    · change min (y.1 0) 1 = y.1 0
      exact min_eq_left (by linarith)
    · change 1 - max (1 - y.1 0) 0 = y.1 0
      rw [max_eq_left (by linarith)]
      ring
  · rfl

private def stripChartFun (b : Bool) (v₀ : ℝ) (x : MobiusBand) : EuclideanHalfSpace 2 := by
  classical
  exact if hx : ∃ p ∈ stripDomain b v₀, proj p = x then stripToHalf b hx.choose else 0

private def mkStripChart (b : Bool) (v₀ : ℝ) :
    OpenPartialHomeomorph MobiusBand (EuclideanHalfSpace 2) where
  source := proj '' stripDomain b v₀
  target := halfTarget v₀
  toFun := stripChartFun b v₀
  invFun y := proj (halfToStrip b y)
  map_source' := by
    classical
    rintro x ⟨p, hp, rfl⟩
    have hx : ∃ q ∈ stripDomain b v₀, proj q = proj p := ⟨p, hp, rfl⟩
    simpa [stripChartFun, hx] using stripToHalf_mem_halfTarget hx.choose_spec.1
  map_target' y hy := ⟨halfToStrip b y, halfToStrip_mem_stripDomain hy, rfl⟩
  left_inv' := by
    classical
    rintro x ⟨p, hp, rfl⟩
    have hx : ∃ q ∈ stripDomain b v₀, proj q = proj p := ⟨p, hp, rfl⟩
    simp only [stripChartFun, hx, ↓reduceDIte]
    rw [halfToStrip_stripToHalf, hx.choose_spec.2]
  right_inv' := by
    classical
    intro y hy
    have hmem : halfToStrip b y ∈ stripDomain b v₀ := halfToStrip_mem_stripDomain hy
    have hx : ∃ q ∈ stripDomain b v₀, proj q = proj (halfToStrip b y) := ⟨_, hmem, rfl⟩
    simp only [stripChartFun, hx, ↓reduceDIte]
    have hq : hx.choose = halfToStrip b y :=
      injOn_proj_stripDomain b v₀ hx.choose_spec.1 hmem hx.choose_spec.2
    rw [hq, stripToHalf_halfToStrip hy]
  open_source := isOpenMap_proj _ (isOpen_stripDomain b v₀)
  open_target := isOpen_halfTarget v₀
  continuousOn_toFun := by
    classical
    rw [continuousOn_open_iff (isOpenMap_proj _ (isOpen_stripDomain b v₀))]
    intro U hU
    have heq :
        (proj '' stripDomain b v₀) ∩ (stripChartFun b v₀) ⁻¹' U =
          proj '' (stripDomain b v₀ ∩ (stripToHalf b) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hxU⟩
        have hx : ∃ q ∈ stripDomain b v₀, proj q = proj p := ⟨p, hp, rfl⟩
        have hq : hx.choose = p :=
          injOn_proj_stripDomain b v₀ hx.choose_spec.1 hp hx.choose_spec.2
        simp only [Set.mem_preimage, stripChartFun, hx, ↓reduceDIte, hq] at hxU
        exact ⟨p, ⟨hp, hxU⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpU⟩, rfl⟩
        have hx : ∃ q ∈ stripDomain b v₀, proj q = proj p := ⟨p, hp, rfl⟩
        have hq : hx.choose = p :=
          injOn_proj_stripDomain b v₀ hx.choose_spec.1 hp hx.choose_spec.2
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        simpa [Set.mem_preimage, stripChartFun, hx, hq] using hpU
    rw [heq]
    exact isOpenMap_proj _
      ((isOpen_stripDomain b v₀).inter (hU.preimage (continuous_stripToHalf b)))
  continuousOn_invFun := (continuous_proj.comp (continuous_halfToStrip b)).continuousOn

private lemma mkStripChart_apply {b : Bool} {v₀ : ℝ} {p : MobiusStrip}
    (hp : p ∈ stripDomain b v₀) :
    mkStripChart b v₀ (proj p) = stripToHalf b p := by
  classical
  have hx : ∃ q ∈ stripDomain b v₀, proj q = proj p := ⟨p, hp, rfl⟩
  have hq : hx.choose = p :=
    injOn_proj_stripDomain b v₀ hx.choose_spec.1 hp hx.choose_spec.2
  change stripChartFun b v₀ (proj p) = _
  simp only [stripChartFun, hx, ↓reduceDIte, hq]

/-- Half-space coordinate chart on the Möbius band covering the neighborhood of `u < 2/3` and
`v ∈ (v₀ - 1/3, v₀ + 1/3)`. -/
def stripChartFalse (v₀ : ℝ) : OpenPartialHomeomorph MobiusBand (EuclideanHalfSpace 2) :=
  mkStripChart false v₀

/-- Half-space coordinate chart on the Möbius band covering the neighborhood of `1/3 < u` and
`v ∈ (v₀ - 1/3, v₀ + 1/3)`. -/
def stripChartTrue (v₀ : ℝ) : OpenPartialHomeomorph MobiusBand (EuclideanHalfSpace 2) :=
  mkStripChart true v₀

/-- Source set of `stripChartFalse v₀`. -/
theorem stripChartFalse_source (v₀ : ℝ) :
    (stripChartFalse v₀).source =
      proj '' {p : MobiusStrip |
        (p.1 : ℝ) < 2 / 3 ∧ p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} := by
  rfl

/-- Target set of `stripChartFalse v₀`. -/
theorem stripChartFalse_target (v₀ : ℝ) :
    (stripChartFalse v₀).target =
      {y : EuclideanHalfSpace 2 |
        y.1 0 < 2 / 3 ∧ y.1 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} := by
  rfl

/-- Source and target characterization of `stripChartFalse v₀`. -/
theorem stripChartFalse_eq (v₀ : ℝ) :
    (stripChartFalse v₀).source =
      proj '' {p : MobiusStrip |
        (p.1 : ℝ) < 2 / 3 ∧ p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} ∧
    (stripChartFalse v₀).target =
      {y : EuclideanHalfSpace 2 |
        y.1 0 < 2 / 3 ∧ y.1 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} :=
  ⟨stripChartFalse_source v₀, stripChartFalse_target v₀⟩

/-- Evaluation of `stripChartFalse v₀` on a strip point in its domain. -/
theorem stripChartFalse_apply {v₀ : ℝ} {p : MobiusStrip}
    (hu : (p.1 : ℝ) < 2 / 3) (hv : p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)) :
    stripChartFalse v₀ (proj p) =
      ⟨WithLp.toLp 2 ![(p.1 : ℝ), p.2], by simpa using p.1.2.1⟩ :=
  mkStripChart_apply (b := false) (v₀ := v₀) ⟨hu, hv⟩

/-- Inverse evaluation of `stripChartFalse v₀`. -/
@[simp, grind =]
theorem stripChartFalse_symm_apply (v₀ : ℝ) (y : EuclideanHalfSpace 2) :
    (stripChartFalse v₀).symm y =
      proj (⟨min (y.1 0) 1, ⟨le_min y.2 zero_le_one, min_le_right _ _⟩⟩, y.1 1) := by
  rfl

/-- Source set of `stripChartTrue v₀`. -/
theorem stripChartTrue_source (v₀ : ℝ) :
    (stripChartTrue v₀).source =
      proj '' {p : MobiusStrip |
        1 / 3 < (p.1 : ℝ) ∧ p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} := by
  rfl

/-- Target set of `stripChartTrue v₀`. -/
theorem stripChartTrue_target (v₀ : ℝ) :
    (stripChartTrue v₀).target =
      {y : EuclideanHalfSpace 2 |
        y.1 0 < 2 / 3 ∧ y.1 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} := by
  rfl

/-- Source and target characterization of `stripChartTrue v₀`. -/
theorem stripChartTrue_eq (v₀ : ℝ) :
    (stripChartTrue v₀).source =
      proj '' {p : MobiusStrip |
        1 / 3 < (p.1 : ℝ) ∧ p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} ∧
    (stripChartTrue v₀).target =
      {y : EuclideanHalfSpace 2 |
        y.1 0 < 2 / 3 ∧ y.1 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} :=
  ⟨stripChartTrue_source v₀, stripChartTrue_target v₀⟩

/-- Evaluation of `stripChartTrue v₀` on a strip point in its domain. -/
theorem stripChartTrue_apply {v₀ : ℝ} {p : MobiusStrip}
    (hu : 1 / 3 < (p.1 : ℝ)) (hv : p.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)) :
    stripChartTrue v₀ (proj p) =
      ⟨WithLp.toLp 2 ![1 - (p.1 : ℝ), p.2], by simpa using sub_nonneg.mpr p.1.2.2⟩ :=
  mkStripChart_apply (b := true) (v₀ := v₀) ⟨hu, hv⟩

/-- Inverse evaluation of `stripChartTrue v₀`. -/
@[simp, grind =]
theorem stripChartTrue_symm_apply (v₀ : ℝ) (y : EuclideanHalfSpace 2) :
    (stripChartTrue v₀).symm y =
      proj (⟨max (1 - y.1 0) 0, ⟨le_max_right _ _, max_le (sub_le_self 1 y.2) zero_le_one⟩⟩,
        y.1 1) := by
  rfl

/-- Explicit `ChartedSpace (EuclideanHalfSpace 2) MobiusBand` structure from the two-sided strip
atlas `{stripChartFalse v₀, stripChartTrue v₀}`. -/
instance instChartedSpace : ChartedSpace (EuclideanHalfSpace 2) MobiusBand where
  atlas := {e | ∃ v₀ : ℝ, e = stripChartFalse v₀ ∨ e = stripChartTrue v₀}
  chartAt x :=
    let p := (proj_surjective x).choose
    if (p.1 : ℝ) < 2 / 3 then stripChartFalse p.2 else stripChartTrue p.2
  mem_chart_source x := by
    let p := (proj_surjective x).choose
    have hp : proj p = x := (proj_surjective x).choose_spec
    change x ∈ (if (p.1 : ℝ) < 2 / 3 then stripChartFalse p.2 else stripChartTrue p.2).source
    split_ifs with hu
    · rw [stripChartFalse_source]
      exact ⟨p, ⟨hu, by constructor <;> linarith⟩, hp⟩
    · rw [stripChartTrue_source]
      exact ⟨p, ⟨by linarith, by constructor <;> linarith⟩, hp⟩
  chart_mem_atlas x := by
    let p := (proj_surjective x).choose
    change (if (p.1 : ℝ) < 2 / 3 then stripChartFalse p.2 else stripChartTrue p.2) ∈
      {e | ∃ v₀ : ℝ, e = stripChartFalse v₀ ∨ e = stripChartTrue v₀}
    split_ifs with hu
    · exact ⟨p.2, Or.inl rfl⟩
    · exact ⟨p.2, Or.inr rfl⟩

/-- Every `stripChartFalse v₀` belongs to the `ChartedSpace` atlas of `MobiusBand`. -/
theorem stripChartFalse_mem_atlas (v₀ : ℝ) :
    stripChartFalse v₀ ∈ atlas (EuclideanHalfSpace 2) MobiusBand := by
  change stripChartFalse v₀ ∈ {e | ∃ v₁ : ℝ, e = stripChartFalse v₁ ∨ e = stripChartTrue v₁}
  exact ⟨v₀, Or.inl rfl⟩

/-- Every `stripChartTrue v₀` belongs to the `ChartedSpace` atlas of `MobiusBand`. -/
theorem stripChartTrue_mem_atlas (v₀ : ℝ) :
    stripChartTrue v₀ ∈ atlas (EuclideanHalfSpace 2) MobiusBand := by
  change stripChartTrue v₀ ∈ {e | ∃ v₁ : ℝ, e = stripChartFalse v₁ ∨ e = stripChartTrue v₁}
  exact ⟨v₀, Or.inr rfl⟩

private lemma contDiffOn_mkStripChart_trans (b₁ b₂ : Bool) (v₁ v₂ : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n
      ((𝓡∂ 2) ∘ ((mkStripChart b₁ v₁).symm ≫ₕ mkStripChart b₂ v₂) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((mkStripChart b₁ v₁).symm ≫ₕ mkStripChart b₂ v₂).source ∩
        Set.range (𝓡∂ 2)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (𝓡∂ 2).symm ⁻¹' ((mkStripChart b₁ v₁).symm ≫ₕ mkStripChart b₂ v₂).source ∩
      Set.range (𝓡∂ 2)
  change ContDiffOn ℝ n _ S
  apply contDiffOn_of_locally_contDiffOn
  rintro z ⟨hz_src, hz_rng⟩
  have hz0 : 0 ≤ z 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hz_rng
  have hy₀_mem : ((𝓡∂ 2).symm z : EuclideanHalfSpace 2) ∈ (mkStripChart b₁ v₁).target :=
    hz_src.1
  have hx₀_mem : (mkStripChart b₁ v₁).symm ((𝓡∂ 2).symm z) ∈ (mkStripChart b₂ v₂).source :=
    hz_src.2
  have hy₀_eq : (𝓡∂ 2).symm z = ⟨z, hz0⟩ :=
    modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0
  change proj (halfToStrip b₁ ((𝓡∂ 2).symm z)) ∈ proj '' stripDomain b₂ v₂ at hx₀_mem
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := hx₀_mem
  obtain ⟨k, hk⟩ := (proj_eq_proj_iff (halfToStrip b₁ ((𝓡∂ 2).symm z)) q₀).mp hq₀_eq.symm
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | w 1 + (k : ℝ) ∈ Set.Ioo (v₂ - 1 / 3) (v₂ + 1 / 3)}
  have hV_open : IsOpen V :=
    isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 1).add continuous_const)
  have hzV : z ∈ V := by
    have hq₀2 : (glideAct k (halfToStrip b₁ ((𝓡∂ 2).symm z))).2 ∈
        Set.Ioo (v₂ - 1 / 3) (v₂ + 1 / 3) := by
      simpa [hk] using hq₀.2
    simpa [V, hy₀_eq, halfToStrip] using hq₀2
  refine ⟨V, hV_open, hzV, ?_⟩
  let aff : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    if (b₁ = b₂ ↔ Even k) then fun w ↦ WithLp.toLp 2 ![w 0, w 1 + k]
    else fun w ↦ WithLp.toLp 2 ![1 - w 0, w 1 + k]
  have haff : ContDiff ℝ n aff := by
    by_cases hOr : (b₁ = b₂ ↔ Even k)
    · simp only [aff, hOr, ↓reduceIte]
      refine contDiff_piLp' 2 fun i ↦ ?_
      fin_cases i
      · exact contDiff_piLp_apply 2
      · exact (contDiff_piLp_apply 2).add contDiff_const
    · simp only [aff, hOr, ↓reduceIte]
      refine contDiff_piLp' 2 fun i ↦ ?_
      fin_cases i
      · exact contDiff_const.sub (contDiff_piLp_apply 2)
      · exact (contDiff_piLp_apply 2).add contDiff_const
  refine haff.contDiffOn.congr_mono ?_ (Set.subset_univ _)
  rintro w ⟨⟨hw_src, hw_rng⟩, hwV⟩
  have hw0 : 0 ≤ w 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hw_rng
  have hy_mem : ((𝓡∂ 2).symm w : EuclideanHalfSpace 2) ∈ (mkStripChart b₁ v₁).target := hw_src.1
  have hx_mem : (mkStripChart b₁ v₁).symm ((𝓡∂ 2).symm w) ∈ (mkStripChart b₂ v₂).source :=
    hw_src.2
  have hy_eq : (𝓡∂ 2).symm w = ⟨w, hw0⟩ :=
    modelWithCornersEuclideanHalfSpace_symm_apply_of_le hw0
  change proj (halfToStrip b₁ ((𝓡∂ 2).symm w)) ∈ proj '' stripDomain b₂ v₂ at hx_mem
  obtain ⟨q, hq, hq_eq⟩ := hx_mem
  obtain ⟨k', hk'⟩ := (proj_eq_proj_iff (halfToStrip b₁ ((𝓡∂ 2).symm w)) q).mp hq_eq.symm
  have hk'_mem : w 1 + (k' : ℝ) ∈ Set.Ioo (v₂ - 1 / 3) (v₂ + 1 / 3) := by
    have hq2 : (glideAct k' (halfToStrip b₁ ((𝓡∂ 2).symm w))).2 ∈
        Set.Ioo (v₂ - 1 / 3) (v₂ + 1 / 3) := by
      simpa [hk'] using hq.2
    simpa [hy_eq, halfToStrip] using hq2
  have hk_mem : w 1 + (k : ℝ) ∈ Set.Ioo (v₂ - 1 / 3) (v₂ + 1 / 3) := hwV
  have hk'_eq : k' = k := by
    have hlt1 : k' - k < 1 :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hk'_mem.2, hk_mem.1])
    have hlt2 : -1 < k' - k :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hk'_mem.1, hk_mem.2])
    omega
  rw [hk'_eq] at hk'
  have hlt_w0 : w 0 < 2 / 3 := by
    simpa [hy_eq, mkStripChart, halfTarget] using hy_mem.1
  have htrans_eval :
      ((𝓡∂ 2) ∘ ((mkStripChart b₁ v₁).symm ≫ₕ mkStripChart b₂ v₂) ∘ (𝓡∂ 2).symm) w =
        (stripToHalf b₂ (glideAct k (halfToStrip b₁ ⟨w, hw0⟩))).1 := by
    simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply, hy_eq,
      modelWithCornersEuclideanHalfSpace_apply]
    change ((mkStripChart b₂ v₂) (proj (halfToStrip b₁ ⟨w, hw0⟩))).1 = _
    have hproj_eq : proj (halfToStrip b₁ ⟨w, hw0⟩) = proj q := by
      rw [← hk', hy_eq, proj_glideAct]
    rw [hproj_eq, mkStripChart_apply hq, ← hk', hy_eq]
  rw [htrans_eval]
  have hw_le : w 0 ≤ 1 := by linarith
  have hw_sub : 0 ≤ 1 - w 0 := by linarith
  ext i
  fin_cases i
  · cases b₁ <;> cases b₂ <;> by_cases hev : Even k <;>
      simp [aff, hev, stripToHalf, halfToStrip, glideAct_fst_val,
        min_eq_left hw_le, max_eq_left hw_sub]
  · cases b₁ <;> cases b₂ <;> by_cases hev : Even k <;>
      simp [aff, hev, stripToHalf, halfToStrip, glideAct_snd]

/-- `MobiusBand` is a `C^n` manifold with boundary modelled on `EuclideanHalfSpace 2`
for every regularity `n : ℕ∞ω` (in particular smooth `∞` and analytic `ω`). -/
instance instIsManifold {n : ℕ∞ω} : IsManifold (𝓡∂ 2) n MobiusBand := by
  refine isManifold_of_contDiffOn (𝓡∂ 2) n MobiusBand fun e e' he he' ↦ ?_
  change e ∈ {e | ∃ v₀ : ℝ, e = stripChartFalse v₀ ∨ e = stripChartTrue v₀} at he
  change e' ∈ {e | ∃ v₀ : ℝ, e = stripChartFalse v₀ ∨ e = stripChartTrue v₀} at he'
  obtain ⟨v₁, rfl | rfl⟩ := he <;> obtain ⟨v₂, rfl | rfl⟩ := he'
  · exact contDiffOn_mkStripChart_trans false false v₁ v₂
  · exact contDiffOn_mkStripChart_trans false true v₁ v₂
  · exact contDiffOn_mkStripChart_trans true false v₁ v₂
  · exact contDiffOn_mkStripChart_trans true true v₁ v₂

/-! ### 4. Interior, Boundary Circle, Core Circle, and Witnesses -/

private lemma interior_halfTarget_extend (b : Bool) (v₀ : ℝ) :
    interior ((mkStripChart b v₀).extend (𝓡∂ 2)).target =
      {y : EuclideanSpace ℝ (Fin 2) |
        0 < y 0 ∧ y 0 < 2 / 3 ∧ y 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} := by
  have htgt : ((mkStripChart b v₀).extend (𝓡∂ 2)).target =
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} ∩
        {y : EuclideanSpace ℝ (Fin 2) |
          y 0 < 2 / 3 ∧ y 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} := by
    ext y
    simp only [OpenPartialHomeomorph.extend_target, Set.mem_inter_iff, Set.mem_preimage,
      range_modelWithCornersEuclideanHalfSpace, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy_tgt, hy0⟩
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy0] at hy_tgt
      exact ⟨hy0, hy_tgt⟩
    · rintro ⟨hy0, hy_u⟩
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy0]
      exact ⟨hy_u, hy0⟩
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) |
      y 0 < 2 / 3 ∧ y 1 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)} :=
    (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  rw [htgt, interior_inter, interior_halfSpace, hopen.interior_eq]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- A point of `MobiusBand` is an interior point if and only if it is represented by `(u, v)`
with `u ∈ (0, 1)`. -/
theorem isInteriorPoint_iff (x : MobiusBand) :
    (𝓡∂ 2).IsInteriorPoint x ↔
      ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∃ (hu : u ∈ Set.Icc (0 : ℝ) 1) (v : ℝ),
        x = proj (⟨u, hu⟩, v) := by
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := proj_surjective x
    by_cases hu : (p.1 : ℝ) < 2 / 3
    · have he := stripChartFalse_mem_atlas p.2
      have hsrc : proj p ∈ (stripChartFalse p.2).source :=
        ⟨p, ⟨hu, by constructor <;> linarith⟩, rfl⟩
      have hx' := ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hsrc).mp hx
      change (mkStripChart false p.2).extend (𝓡∂ 2) (proj p) ∈
        interior ((mkStripChart false p.2).extend (𝓡∂ 2)).target at hx'
      rw [interior_halfTarget_extend] at hx'
      have heval : ((mkStripChart false p.2).extend (𝓡∂ 2) (proj p)) 0 = (p.1 : ℝ) := by
        change ((stripChartFalse p.2 (proj p) : EuclideanHalfSpace 2).1) 0 = _
        rw [stripChartFalse_apply hu ⟨by linarith, by linarith⟩]
        rfl
      have hpos : (0 : ℝ) < (p.1 : ℝ) := by
        rw [← heval]
        exact hx'.1
      exact ⟨(p.1 : ℝ), ⟨hpos, by linarith [p.1.2.2]⟩, p.1.2, p.2,
        congrArg proj (Prod.ext (Subtype.eta _ _) rfl)⟩
    · have hu' : 1 / 3 < (p.1 : ℝ) := by linarith
      have he := stripChartTrue_mem_atlas p.2
      have hsrc : proj p ∈ (stripChartTrue p.2).source :=
        ⟨p, ⟨hu', by constructor <;> linarith⟩, rfl⟩
      have hx' := ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hsrc).mp hx
      change (mkStripChart true p.2).extend (𝓡∂ 2) (proj p) ∈
        interior ((mkStripChart true p.2).extend (𝓡∂ 2)).target at hx'
      rw [interior_halfTarget_extend] at hx'
      have heval : ((mkStripChart true p.2).extend (𝓡∂ 2) (proj p)) 0 = 1 - (p.1 : ℝ) := by
        change ((stripChartTrue p.2 (proj p) : EuclideanHalfSpace 2).1) 0 = _
        rw [stripChartTrue_apply hu' ⟨by linarith, by linarith⟩]
        rfl
      have hpos : (0 : ℝ) < 1 - (p.1 : ℝ) := by
        rw [← heval]
        exact hx'.1
      exact ⟨(p.1 : ℝ), ⟨by linarith [p.1.2.1], by linarith⟩, p.1.2, p.2,
        congrArg proj (Prod.ext (Subtype.eta _ _) rfl)⟩
  · rintro ⟨u, huIoo, huIcc, v, rfl⟩
    let p : MobiusStrip := (⟨u, huIcc⟩, v)
    by_cases hu : u < 2 / 3
    · have he := stripChartFalse_mem_atlas v
      have hsrc : proj p ∈ (stripChartFalse v).source :=
        ⟨p, ⟨hu, by constructor <;> linarith⟩, rfl⟩
      rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hsrc]
      change (mkStripChart false v).extend (𝓡∂ 2) (proj p) ∈
        interior ((mkStripChart false v).extend (𝓡∂ 2)).target
      rw [interior_halfTarget_extend]
      have heval : (mkStripChart false v).extend (𝓡∂ 2) (proj p) =
          WithLp.toLp 2 ![u, v] := by
        change (stripChartFalse v (proj p) : EuclideanHalfSpace 2).1 = _
        rw [stripChartFalse_apply hu ⟨by linarith, by linarith⟩]
      rw [heval]
      have h0 : (WithLp.toLp 2 ![u, v]) 0 = u := rfl
      have h1 : (WithLp.toLp 2 ![u, v]) 1 = v := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; exact huIoo.1
      · rw [h0]; exact hu
      · rw [h1]; constructor <;> linarith
    · have hu' : 1 / 3 < u := by linarith
      have he := stripChartTrue_mem_atlas v
      have hsrc : proj p ∈ (stripChartTrue v).source :=
        ⟨p, ⟨hu', by constructor <;> linarith⟩, rfl⟩
      rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hsrc]
      change (mkStripChart true v).extend (𝓡∂ 2) (proj p) ∈
        interior ((mkStripChart true v).extend (𝓡∂ 2)).target
      rw [interior_halfTarget_extend]
      have heval : (mkStripChart true v).extend (𝓡∂ 2) (proj p) =
          WithLp.toLp 2 ![1 - u, v] := by
        change (stripChartTrue v (proj p) : EuclideanHalfSpace 2).1 = _
        rw [stripChartTrue_apply hu' ⟨by linarith, by linarith⟩]
      rw [heval]
      have h0 : (WithLp.toLp 2 ![1 - u, v]) 0 = 1 - u := rfl
      have h1 : (WithLp.toLp 2 ![1 - u, v]) 1 = v := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; linarith [huIoo.2]
      · rw [h0]; linarith
      · rw [h1]; constructor <;> linarith

/-- A point of `MobiusBand` is a boundary point if and only if it is represented by `(0, v)`
for some `v : ℝ`. -/
theorem isBoundaryPoint_iff (x : MobiusBand) :
    (𝓡∂ 2).IsBoundaryPoint x ↔
      ∃ v : ℝ, x = proj (⟨0, le_rfl, zero_le_one⟩, v) := by
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff]
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := proj_surjective x
    rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc p.1.2 with hp0 | hp1 | hpIoo
    · exact ⟨p.2, congrArg proj (Prod.ext (Subtype.ext hp0) rfl)⟩
    · refine ⟨p.2 - 1, ?_⟩
      rw [← proj_glideAct (-1) p]
      refine congrArg proj (Prod.ext (Subtype.ext ?_) ?_)
      · simp [hp1]
      · simp; ring
    · exfalso
      exact hx ⟨(p.1 : ℝ), hpIoo, p.1.2, p.2, congrArg proj (Prod.ext (Subtype.eta _ _) rfl)⟩
  · rintro ⟨v, rfl⟩ ⟨u, huIoo, huIcc, w, hEq⟩
    obtain ⟨k, hk⟩ := (proj_eq_proj_iff (⟨0, le_rfl, zero_le_one⟩, v) (⟨u, huIcc⟩, w)).mp hEq
    have hfst : u = if Even k then (0 : ℝ) else 1 - (0 : ℝ) := by
      have := congrArg (fun q : MobiusStrip ↦ (q.1 : ℝ)) hk
      simpa [glideAct_fst_val] using this.symm
    split_ifs at hfst <;> linarith [huIoo.1, huIoo.2]

/-- Equivalently, `x` is a boundary point of `MobiusBand` if and only if `x = proj (u, v)` with
`u = 0` or `u = 1`. -/
theorem isBoundaryPoint_iff_zero_or_one (x : MobiusBand) :
    (𝓡∂ 2).IsBoundaryPoint x ↔
      ∃ p : MobiusStrip, x = proj p ∧ ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) := by
  rw [isBoundaryPoint_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(⟨0, le_rfl, zero_le_one⟩, v), rfl, Or.inl rfl⟩
  · rintro ⟨p, rfl, hp0 | hp1⟩
    · exact ⟨p.2, congrArg proj (Prod.ext (Subtype.ext hp0) rfl)⟩
    · refine ⟨p.2 - 1, ?_⟩
      rw [← proj_glideAct (-1) p]
      refine congrArg proj (Prod.ext (Subtype.ext ?_) ?_)
      · simp [hp1]
      · simp; ring

/-- The manifold interior `(𝓡∂ 2).interior MobiusBand` is open. -/
theorem isOpen_interior : IsOpen ((𝓡∂ 2).interior MobiusBand) :=
  (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)

/-- The manifold boundary `(𝓡∂ 2).boundary MobiusBand` is closed. -/
theorem isClosed_boundary : IsClosed ((𝓡∂ 2).boundary MobiusBand) :=
  (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)

/-- Canonical boundary parametrization `ℝ → MobiusBand` sending `t ↦ proj (0, t)`. -/
def boundaryPoint (t : ℝ) : MobiusBand :=
  proj (⟨0, le_rfl, zero_le_one⟩, t)

/-- Definitional unfolding of `MobiusBand.boundaryPoint`. -/
theorem boundaryPoint_def (t : ℝ) :
    boundaryPoint t = proj (⟨0, le_rfl, zero_le_one⟩, t) := by
  rfl

/-- Every `boundaryPoint t` lies in `(𝓡∂ 2).boundary MobiusBand`. -/
theorem isBoundaryPoint_boundaryPoint (t : ℝ) :
    (𝓡∂ 2).IsBoundaryPoint (boundaryPoint t) :=
  (isBoundaryPoint_iff _).mpr ⟨t, boundaryPoint_def t⟩

/-- `boundaryPoint` is periodic with period `2`. -/
@[simp, grind =]
theorem boundaryPoint_add_two (t : ℝ) : boundaryPoint (t + 2) = boundaryPoint t := by
  have h : (⟨0, le_rfl, zero_le_one⟩, t + 2) =
      glideAct 2 (⟨0, le_rfl, zero_le_one⟩, t) := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  rw [boundaryPoint_def, boundaryPoint_def, h, proj_glideAct]

/-- `boundaryPoint` is continuous. -/
@[continuity, fun_prop]
theorem continuous_boundaryPoint : Continuous boundaryPoint := by
  have h : boundaryPoint = fun t ↦ proj (⟨0, le_rfl, zero_le_one⟩, t) := by
    ext t
    exact boundaryPoint_def t
  rw [h]
  exact continuous_proj.comp (continuous_const.prodMk continuous_id)

/-- Two parameters give the same boundary point if and only if they differ by an even integer. -/
theorem boundaryPoint_eq_iff (t₁ t₂ : ℝ) :
    boundaryPoint t₁ = boundaryPoint t₂ ↔ ∃ m : ℤ, t₁ + 2 * m = t₂ := by
  constructor
  · intro h
    rw [boundaryPoint_def, boundaryPoint_def, proj_eq_proj_iff] at h
    obtain ⟨k, hk⟩ := h
    have hfst : (if Even k then (0 : ℝ) else 1 - 0) = 0 := by
      have := congrArg (fun q : MobiusStrip ↦ (q.1 : ℝ)) hk
      simpa [glideAct_fst_val] using this
    have hk_even : Even k := by
      by_contra hodd
      simp [hodd] at hfst
    obtain ⟨m, rfl⟩ := hk_even
    refine ⟨m, ?_⟩
    have hsnd := congrArg Prod.snd hk
    simp only [glideAct_snd, Int.cast_add] at hsnd
    linarith
  · rintro ⟨m, rfl⟩
    have h : (⟨0, le_rfl, zero_le_one⟩, t₁ + 2 * (m : ℝ)) =
        glideAct (2 * m) (⟨0, le_rfl, zero_le_one⟩, t₁) := by
      apply Prod.ext
      · apply Subtype.ext
        simp
      · simp
    rw [boundaryPoint_def, boundaryPoint_def, h, proj_glideAct]

/-- The core circle parametrization `ℝ → MobiusBand` sending `t ↦ proj (1/2, t)`. -/
def core (t : ℝ) : MobiusBand :=
  proj (⟨1 / 2, by norm_num, by norm_num⟩, t)

/-- Definitional unfolding of `MobiusBand.core`. -/
theorem core_def (t : ℝ) :
    core t = proj (⟨1 / 2, by norm_num, by norm_num⟩, t) := by
  rfl

/-- The core circle parametrization `MobiusBand.core` is continuous. -/
@[continuity, fun_prop]
theorem core_continuous : Continuous core := by
  have h : core = fun t ↦ proj (⟨1 / 2, by norm_num, by norm_num⟩, t) := by
    ext t
    exact core_def t
  rw [h]
  exact continuous_proj.comp (continuous_const.prodMk continuous_id)

/-- The core circle has period `1`: `core (t + 1) = core t`. -/
@[simp, grind =]
theorem core_add_one (t : ℝ) : core (t + 1) = core t := by
  have h : (⟨1 / 2, by norm_num, by norm_num⟩, t + 1) =
      glideAct 1 (⟨1 / 2, by norm_num, by norm_num⟩, t) := by
    apply Prod.ext
    · apply Subtype.ext
      simp; norm_num
    · simp
  rw [core_def, core_def, h, proj_glideAct]

/-- `MobiusBand.core` is `1`-periodic. -/
theorem core_periodic : Function.Periodic core 1 :=
  core_add_one

/-- Every point on the core circle lies in the manifold interior of `MobiusBand`. -/
theorem isInteriorPoint_core (t : ℝ) : (𝓡∂ 2).IsInteriorPoint (core t) :=
  (isInteriorPoint_iff _).mpr ⟨1 / 2, by norm_num, by norm_num, t, core_def t⟩

private def boundaryAddCircleMap : AddCircle (2 : ℝ) → (𝓡∂ 2).boundary MobiusBand :=
  fun θ ↦ Quotient.liftOn' θ
    (fun t : ℝ ↦ (⟨boundaryPoint t, isBoundaryPoint_boundaryPoint t⟩ :
      (𝓡∂ 2).boundary MobiusBand))
    fun a b hab ↦ by
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
      obtain ⟨m, hm⟩ := hab
      apply Subtype.ext
      rw [boundaryPoint_eq_iff]
      refine ⟨m, ?_⟩
      have hm' : (m : ℝ) * 2 = -a + b := by simpa [zsmul_eq_mul] using hm
      linarith

private lemma continuous_boundaryAddCircleMap : Continuous boundaryAddCircleMap :=
  continuous_coinduced_dom.mpr (continuous_boundaryPoint.subtype_mk isBoundaryPoint_boundaryPoint)

private lemma bijective_boundaryAddCircleMap : Function.Bijective boundaryAddCircleMap := by
  constructor
  · intro x₁ x₂ hx
    induction x₁ using QuotientAddGroup.induction_on with | _ t₁ =>
    induction x₂ using QuotientAddGroup.induction_on with | _ t₂ =>
    have hpt : boundaryPoint t₁ = boundaryPoint t₂ := congrArg Subtype.val hx
    obtain ⟨m, hm⟩ := (boundaryPoint_eq_iff t₁ t₂).mp hpt
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul]
    linarith
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := (isBoundaryPoint_iff x).mp hx
    exact ⟨(v : AddCircle (2 : ℝ)), rfl⟩

private def circleToBoundaryEquiv : Circle ≃ (𝓡∂ 2).boundary MobiusBand :=
  (AddCircle.homeomorphCircle (by norm_num : (2 : ℝ) ≠ 0)).symm.toEquiv.trans
    (Equiv.ofBijective boundaryAddCircleMap bijective_boundaryAddCircleMap)

/-- Homeomorphism `(𝓡∂ 2).boundary MobiusBand ≃ₜ Circle`, identifying the unique boundary
component of the compact Möbius band (of period `2` along the strip edge) with `Circle`. -/
def boundaryHomeomorphCircle : (𝓡∂ 2).boundary MobiusBand ≃ₜ Circle :=
  (Continuous.homeoOfEquivCompactToT2 (f := circleToBoundaryEquiv) <| by
    refine continuous_boundaryAddCircleMap.comp
      (AddCircle.homeomorphCircle (by norm_num : (2 : ℝ) ≠ 0)).symm.continuous).symm

/-- `boundaryHomeomorphCircle` sends `boundaryPoint t` to `Circle.exp (π * t)`. -/
@[simp, grind =]
theorem boundaryHomeomorphCircle_boundaryPoint (t : ℝ) :
    boundaryHomeomorphCircle ⟨boundaryPoint t, isBoundaryPoint_boundaryPoint t⟩ =
      Circle.exp (Real.pi * t) := by
  have hsymm : boundaryHomeomorphCircle.symm (Circle.exp (Real.pi * t)) =
      ⟨boundaryPoint t, isBoundaryPoint_boundaryPoint t⟩ := by
    have hcirc : AddCircle.homeomorphCircle (by norm_num : (2 : ℝ) ≠ 0) (t : AddCircle (2 : ℝ)) =
        Circle.exp (Real.pi * t) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      ring
    change circleToBoundaryEquiv (Circle.exp (Real.pi * t)) = _
    simp only [circleToBoundaryEquiv, Equiv.trans_apply, Homeomorph.coe_toEquiv,
      ← hcirc, Homeomorph.symm_apply_apply]
    rfl
  exact (Equiv.eq_symm_apply _).mp hsymm.symm

/-- Characterization of `boundaryHomeomorphCircle` on boundary points `boundaryPoint t`. -/
theorem boundaryHomeomorphCircle_eq (t : ℝ) :
    boundaryHomeomorphCircle ⟨boundaryPoint t, isBoundaryPoint_boundaryPoint t⟩ =
      Circle.exp (Real.pi * t) :=
  boundaryHomeomorphCircle_boundaryPoint t

/-- The inverse of `boundaryHomeomorphCircle` sends `Circle.exp (π * t)` to `boundaryPoint t`. -/
@[simp, grind =]
theorem boundaryHomeomorphCircle_symm_exp_pi_mul (t : ℝ) :
    boundaryHomeomorphCircle.symm (Circle.exp (Real.pi * t)) =
      ⟨boundaryPoint t, isBoundaryPoint_boundaryPoint t⟩ := by
  rw [← boundaryHomeomorphCircle_boundaryPoint t, Homeomorph.symm_apply_apply]

/-- The boundary of `MobiusBand` is compact. -/
theorem isCompact_boundary : IsCompact ((𝓡∂ 2).boundary MobiusBand) :=
  isClosed_boundary.isCompact

/-- The boundary of `MobiusBand` is path-connected (and hence a single circle component). -/
theorem isPathConnected_boundary : IsPathConnected ((𝓡∂ 2).boundary MobiusBand) := by
  let g : Circle → MobiusBand := fun z ↦ (boundaryHomeomorphCircle.symm z : MobiusBand)
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp boundaryHomeomorphCircle.symm.continuous
  have hg_range : Set.range g = (𝓡∂ 2).boundary MobiusBand := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (boundaryHomeomorphCircle.symm z).2
    · intro hx
      exact ⟨boundaryHomeomorphCircle ⟨x, hx⟩, by simp [g]⟩
  rw [← hg_range]
  have _ : PathConnectedSpace Circle := inferInstance
  exact isPathConnected_range hg_cont

/-- The boundary of `MobiusBand` is connected. -/
theorem isConnected_boundary : IsConnected ((𝓡∂ 2).boundary MobiusBand) :=
  isPathConnected_boundary.isConnected

/-- The manifold interior of `MobiusBand` is path-connected. -/
theorem isPathConnected_interior : IsPathConnected ((𝓡∂ 2).interior MobiusBand) := by
  let g : Set.Ioo (0 : ℝ) 1 × ℝ → MobiusBand :=
    fun q ↦ proj (⟨q.1.1, Set.Ioo_subset_Icc_self q.1.2⟩, q.2)
  have hg_cont : Continuous g :=
    continuous_proj.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd)
  have hg_range : Set.range g = (𝓡∂ 2).interior MobiusBand := by
    ext x
    constructor
    · rintro ⟨⟨⟨u, hu⟩, v⟩, rfl⟩
      exact (isInteriorPoint_iff _).mpr ⟨u, hu, Set.Ioo_subset_Icc_self hu, v, rfl⟩
    · intro hx
      obtain ⟨u, huIoo, huIcc, v, rfl⟩ := (isInteriorPoint_iff x).mp hx
      exact ⟨(⟨u, huIoo⟩, v), rfl⟩
  have hIoo : PathConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩)
  have _ : PathConnectedSpace (Set.Ioo (0 : ℝ) 1 × ℝ) := inferInstance
  rw [← hg_range]
  exact isPathConnected_range hg_cont

/-- The manifold interior of `MobiusBand` is connected. -/
theorem isConnected_interior : IsConnected ((𝓡∂ 2).interior MobiusBand) :=
  isPathConnected_interior.isConnected

/-! #### Positive and Negative Non-Vacuity Witnesses -/

/-- `MobiusBand` has at least two distinct points. -/
instance instNontrivial : Nontrivial MobiusBand :=
  ⟨⟨boundaryPoint 0, core 0, fun h ↦ by
    have hb : (𝓡∂ 2).IsBoundaryPoint (core 0) := h ▸ isBoundaryPoint_boundaryPoint 0
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (core 0)).mp
      (isInteriorPoint_core 0) hb⟩⟩

/-- Positive witness: `proj (0, 0)` is a boundary point of `MobiusBand`. -/
theorem isBoundaryPoint_zero_zero :
    (𝓡∂ 2).IsBoundaryPoint (proj (⟨0, le_rfl, zero_le_one⟩, 0)) :=
  isBoundaryPoint_boundaryPoint 0

/-- Positive witness: `proj (1/2, 0)` is an interior point of `MobiusBand`. -/
theorem isInteriorPoint_core_zero :
    (𝓡∂ 2).IsInteriorPoint (proj (⟨1 / 2, by norm_num, by norm_num⟩, 0)) :=
  isInteriorPoint_core 0

/-- Negative witness: `MobiusBand` is not a boundaryless manifold. -/
theorem not_boundarylessManifold : ¬ BoundarylessManifold (𝓡∂ 2) MobiusBand := by
  intro h
  have hempty : (𝓡∂ 2).boundary MobiusBand = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hmem : boundaryPoint 0 ∈ (𝓡∂ 2).boundary MobiusBand := isBoundaryPoint_boundaryPoint 0
  rw [hempty] at hmem
  exact hmem

/-- Twist identification witness: `(0, 0)` and `(1, 1)` project to the same point in
`MobiusBand`. -/
theorem proj_zero_zero_eq_one_one :
    proj (⟨0, le_rfl, zero_le_one⟩, 0) =
      proj (⟨1, zero_le_one, le_rfl⟩, 1) := by
  rw [proj_eq_proj_iff]
  refine ⟨1, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    simp [glideAct_fst_val]
  · simp [glideAct_snd]

/-- Negative double-period witness: `(0, 0)` and `(0, 1)` project to distinct boundary points
of `MobiusBand`, reflecting the orientation-reversing twist of period `2` on the boundary. -/
theorem proj_zero_zero_ne_zero_one :
    proj (⟨0, le_rfl, zero_le_one⟩, 0) ≠
      proj (⟨0, le_rfl, zero_le_one⟩, 1) := by
  intro h
  obtain ⟨m, hm⟩ := (boundaryPoint_eq_iff 0 1).mp h
  have h1 : (2 : ℝ) * (m : ℝ) = 1 := by linarith
  have h2 : (2 : ℤ) * m = 1 := by exact_mod_cast h1
  omega

end MobiusBand

end PaperLib.LowDimTopology
