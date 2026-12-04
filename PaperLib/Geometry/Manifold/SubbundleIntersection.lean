module

public import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Semicontinuity and Constant-Rank Intersections of Smooth Subbundles

Let `𝕜 → 𝕜'` be a normed field extension with `IsRCLikeNormedField 𝕜'`, let `B` be a charted
space over a `𝕜`-model `IB`, and let `F` be a normed space over `𝕜'` (assumed finite-dimensional
for the semicontinuity and sum-frame results) with a compatible `𝕜`-normed space structure
(`IsScalarTower 𝕜 𝕜' F`). A `C^n` local frame of a family of `𝕜'`-subspaces
`V : B → Submodule 𝕜' F` of the trivial bundle `Bundle.Trivial B F` on a set `U ⊆ B`
(`Manifold.IsTrivialSubbundleFrameOn`) is an indexed family of `C^n` maps `X i : B → F` whose values
at every `x ∈ U` are `𝕜'`-linearly independent and span `V x`. Over an open set `U`, this is
equivalent to `TauCeti.IsSubbundleFrameOn F V X U` together with `C^n` section regularity in
`TotalSpace F (Bundle.Trivial B F)`, so a family admitting `C^n` local frames of fixed finite size
near every point satisfies `TauCeti.HasLocalContMDiffSubbundleFrames` and therefore carries a
canonical `C^n` subbundle structure
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`).

This module establishes three general results for families of subspaces and operators:

1. **Semicontinuity of sum and intersection ranks**: for two subspace families `V₁, V₂` admitting
   continuous local frames near `x₀`, `x ↦ finrank 𝕜' (V₁ x ⊔ V₂ x)` is lower semicontinuous at
   `x₀` (`Manifold.eventually_finrank_sup_ge`) and `x ↦ finrank 𝕜' (V₁ x ⊓ V₂ x)` is upper
   semicontinuous at `x₀` (`Manifold.eventually_finrank_inf_le`); in particular, trivial
   intersection `V₁ x₀ ⊓ V₂ x₀ = ⊥` is an open condition (`Manifold.eventually_inf_eq_bot`).
2. **Smooth kernel frames extending a central basis**: if `Φ : B → G →L[𝕜'] F` is `C^n` on an open
   set `U₀` and `LinearMap.ker (Φ x).toLinearMap` has constant dimension `r` on `U₀`, then any
   basis `v₀ : Fin r → G` of `ker (Φ x₀)` extends to a `C^n` local frame `w : Fin r → B → G` of
   `ker (Φ x)` on an open neighborhood `U ⊆ U₀` of `x₀` with `w k x₀ = v₀ k`
   (`ContMDiffOn.exists_ker_frame_extending`). Choosing a complement `C₀` of `ker (Φ x₀)` in `G`
   and a `C^n` left inverse `L x` of `(Φ x)|_{C₀}` near `x₀`, the explicit projection formula
   `w k x = v₀ k - L x (Φ x (v₀ k))` simultaneously annihilates `Φ x`, agrees with `v₀ k` at `x₀`,
   and stays linearly independent.
3. **Constant-rank intersections and sums of smooth subbundles**: applying the kernel engine to the
   difference operator `(c₁, c₂) ↦ ∑ i, c₁ i • X₁ i x - ∑ j, c₂ j • X₂ j x` on frame coordinates
   extends any basis of `V₁ x₀ ⊓ V₂ x₀` to a `C^n` local frame of `x ↦ V₁ x ⊓ V₂ x`
   (`Manifold.IsTrivialSubbundleFrameOn.exists_inf_frame_extending`), proving that the intersection
   of two `C^n` subbundles of `Bundle.Trivial B F` of constant intersection rank `r` is a `C^n`
   subbundle (`Manifold.hasLocalContMDiffSubbundleFrames_inf_of_finrank_eq`), and dually for
   constant-rank sums (`Manifold.IsTrivialSubbundleFrameOn.exists_sup_frame`,
   `Manifold.hasLocalContMDiffSubbundleFrames_sup_of_finrank_eq`). Concrete rank-2 and rank-1
   subbundles over `ℝ` in `Fin 3 → ℂ` and `Fin 2 → ℂ` witness both nontrivial constant-rank
   intersection and failure of constant rank when intersection dimension jumps at `0`.

## Main declarations

* `Manifold.IsTrivialSubbundleFrameOn`, `Manifold.isTrivialSubbundleFrameOn_iff`,
  `Manifold.isTrivialSubbundleFrameOn_iff_isSubbundleFrameOn`,
  `Manifold.hasLocalContMDiffSubbundleFrames_trivial_iff`: `C^n` local frames on
  `Bundle.Trivial B F` and equivalence with `TauCeti.IsSubbundleFrameOn` /
  `TauCeti.HasLocalContMDiffSubbundleFrames`.
* `Manifold.eventually_finrank_sup_ge`, `Manifold.eventually_finrank_inf_le`,
  `Manifold.eventually_inf_eq_bot`,
  `Manifold.IsTrivialSubbundleFrameOn.exists_isOpen_inf_eq_bot`:
  lower semicontinuity of sum dimension, upper semicontinuity of intersection dimension, and
  openness of trivial intersection.
* `ContMDiffOn.exists_ker_frame_extending`: `C^n` local kernel frames of a constant-nullity
  operator family extending an arbitrary basis of the central kernel.
* `Manifold.IsTrivialSubbundleFrameOn.exists_inf_frame_extending`,
  `Manifold.IsTrivialSubbundleFrameOn.exists_sup_frame`,
  `Manifold.hasLocalContMDiffSubbundleFrames_inf_of_finrank_eq`,
  `Manifold.hasLocalContMDiffSubbundleFrames_sup_of_finrank_eq`: `C^n` local frames and subbundle
  structures for constant-rank intersections and sums.
* `Manifold.constantRankInfPlane₁`, `Manifold.constantRankInfPlane₂`,
  `Manifold.hasLocalContMDiffSubbundleFrames_constantRankInfPlane_inf`,
  `Manifold.jumpingRankInfLine₁`, `Manifold.jumpingRankInfLine₂`,
  `Manifold.not_hasLocalSubbundleFrames_jumpingRankInfLine_inf`: positive and negative witnesses.
-/

public section

noncomputable section

open Set Filter Function Bundle Topology Module TauCeti
open scoped Manifold ContDiff

namespace Manifold

/-! ### Smooth local frames in a trivial vector bundle -/

section TrivialSubbundleFrame

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB)
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] (n : ℕ∞ω)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module 𝕜' F]
  {ι : Type*}

/-- An indexed family `X : ι → B → F` is a `C^n` local frame of a subspace family
`V : B → Submodule 𝕜' F` of the trivial bundle `B × F` on `U : Set B` if each `X i` is `C^n` over
`𝕜` on `U`, and at every `x ∈ U` the vectors `X i x` are `𝕜'`-linearly independent and span
`V x`. -/
structure IsTrivialSubbundleFrameOn (V : B → Submodule 𝕜' F) (X : ι → B → F) (U : Set B) :
    Prop where
  /-- Each frame vector `X i` is `C^n` over `𝕜` on `U`. -/
  contMDiffOn (i : ι) : ContMDiffOn IB 𝓘(𝕜, F) n (X i) U
  /-- At each point of `U`, the frame vectors are `𝕜'`-linearly independent. -/
  linearIndependent {x : B} (hx : x ∈ U) : LinearIndependent 𝕜' (fun i ↦ X i x)
  /-- At each point of `U`, the frame vectors span `V x` over `𝕜'`. -/
  span_eq {x : B} (hx : x ∈ U) : Submodule.span 𝕜' (range fun i ↦ X i x) = V x

variable {IB n}

/-- Unfolding characterization of `Manifold.IsTrivialSubbundleFrameOn`. -/
theorem isTrivialSubbundleFrameOn_iff {V : B → Submodule 𝕜' F} {X : ι → B → F} {U : Set B} :
    IsTrivialSubbundleFrameOn IB n V X U ↔
      (∀ i, ContMDiffOn IB 𝓘(𝕜, F) n (X i) U) ∧
        (∀ x ∈ U, LinearIndependent 𝕜' (fun i ↦ X i x)) ∧
        ∀ x ∈ U, Submodule.span 𝕜' (range fun i ↦ X i x) = V x :=
  ⟨fun h ↦ ⟨h.contMDiffOn, fun _ hx ↦ h.linearIndependent hx, fun _ hx ↦ h.span_eq hx⟩,
    fun ⟨hc, hli, hsp⟩ ↦ ⟨hc, fun hx ↦ hli _ hx, fun hx ↦ hsp _ hx⟩⟩

namespace IsTrivialSubbundleFrameOn

variable {V : B → Submodule 𝕜' F} {X : ι → B → F} {U U' : Set B}

/-- Restricting a `C^n` trivial-bundle local frame to a subset preserves the frame property. -/
theorem mono (hX : IsTrivialSubbundleFrameOn IB n V X U) (hU : U' ⊆ U) :
    IsTrivialSubbundleFrameOn IB n V X U' where
  contMDiffOn i := (hX.contMDiffOn i).mono hU
  linearIndependent hx := hX.linearIndependent (hU hx)
  span_eq hx := hX.span_eq (hU hx)

/-- Lowering the regularity exponent `m ≤ n` preserves `Manifold.IsTrivialSubbundleFrameOn`. -/
theorem of_le {m : ℕ∞ω} (hX : IsTrivialSubbundleFrameOn IB n V X U) (hmn : m ≤ n) :
    IsTrivialSubbundleFrameOn IB m V X U where
  contMDiffOn i := (hX.contMDiffOn i).of_le hmn
  linearIndependent := hX.linearIndependent
  span_eq := hX.span_eq

/-- Every member of a local frame on `U` takes values in `V x` at each `x ∈ U`. -/
theorem apply_mem (hX : IsTrivialSubbundleFrameOn IB n V X U) (i : ι) {x : B} (hx : x ∈ U) :
    X i x ∈ V x :=
  hX.span_eq hx ▸ Submodule.subset_span (mem_range_self i)

/-- Every subspace in a family admitting a local frame indexed by `ι` on `U` has dimension
`Fintype.card ι` on `U`. -/
theorem finrank_eq [StrongRankCondition 𝕜'] [Fintype ι]
    (hX : IsTrivialSubbundleFrameOn IB n V X U) {x : B} (hx : x ∈ U) :
    finrank 𝕜' (V x) = Fintype.card ι := by
  rw [← hX.span_eq hx]
  exact finrank_span_eq_card (hX.linearIndependent hx)

/-- Read as sections of `Bundle.Trivial B F`, a `C^n` trivial-bundle local frame gives a continuous
subbundle frame `TauCeti.IsSubbundleFrameOn`. -/
theorem isSubbundleFrameOn (hX : IsTrivialSubbundleFrameOn IB n V X U) :
    IsSubbundleFrameOn F (E := Bundle.Trivial B F) V X U where
  continuousOn i := by
    have hcont : ContinuousOn (fun x ↦ (x, X i x)) U :=
      continuousOn_id.prodMk (hX.contMDiffOn i).continuousOn
    exact (Bundle.Trivial.homeomorphProd B F).symm.continuous.comp_continuousOn hcont
  linearIndependent := hX.linearIndependent
  span_eq := hX.span_eq

/-- Over an open set `U`, each member of a `C^n` trivial-bundle local frame is a `C^n` section of
`Bundle.Trivial B F`. -/
theorem contMDiffOn_section (hX : IsTrivialSubbundleFrameOn IB n V X U) (hU : IsOpen U) (i : ι) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n
      (fun x ↦ TotalSpace.mk' F (E := Bundle.Trivial B F) x (X i x)) U := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization B F) := ⟨rfl⟩
  rw [(Bundle.Trivial.trivialization B F).contMDiffOn_section_iff hU (subset_univ U)]
  exact hX.contMDiffOn i

end IsTrivialSubbundleFrameOn

/-- Over an open set `U`, `Manifold.IsTrivialSubbundleFrameOn` is equivalent to
`TauCeti.IsSubbundleFrameOn` on `Bundle.Trivial B F` together with `C^n` section regularity. -/
theorem isTrivialSubbundleFrameOn_iff_isSubbundleFrameOn
    {V : B → Submodule 𝕜' F} {X : ι → B → F} {U : Set B} (hU : IsOpen U) :
    IsTrivialSubbundleFrameOn IB n V X U ↔
      IsSubbundleFrameOn F (E := Bundle.Trivial B F) V X U ∧
        ∀ i, ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n
          (fun x ↦ TotalSpace.mk' F (E := Bundle.Trivial B F) x (X i x)) U := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization B F) := ⟨rfl⟩
  refine ⟨fun hX ↦ ⟨hX.isSubbundleFrameOn, hX.contMDiffOn_section hU⟩, fun ⟨hX, hXn⟩ ↦ ?_⟩
  refine ⟨fun i ↦ ?_, hX.linearIndependent, hX.span_eq⟩
  exact ((Bundle.Trivial.trivialization B F).contMDiffOn_section_iff hU (subset_univ U)).mp (hXn i)

/-- A family of subspaces `V : B → Submodule 𝕜' F` of `Bundle.Trivial B F` satisfies
`TauCeti.HasLocalContMDiffSubbundleFrames` if and only if every point of `B` admits an open
neighborhood carrying a `Manifold.IsTrivialSubbundleFrameOn`. -/
theorem hasLocalContMDiffSubbundleFrames_trivial_iff {V : B → Submodule 𝕜' F} :
    HasLocalContMDiffSubbundleFrames IB n F ι (E := Bundle.Trivial B F) V ↔
      ∀ x, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
        ∃ X : ι → B → F, IsTrivialSubbundleFrameOn IB n V X U := by
  rw [hasLocalContMDiffSubbundleFrames_iff]
  refine forall_congr' fun x ↦ exists_congr fun U ↦ and_congr_right fun hU ↦
    and_congr_right fun _ ↦ exists_congr fun X ↦ ?_
  exact (isTrivialSubbundleFrameOn_iff_isSubbundleFrameOn hU).symm

end TrivialSubbundleFrame

/-! ### Semicontinuity of sum and intersection dimensions -/

section Semicontinuity

variable {𝕜' B F : Type*} [NontriviallyNormedField 𝕜'] [CompleteSpace 𝕜']
  [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜' F] [FiniteDimensional 𝕜' F]

/-- **Lower semicontinuity of sum dimension.** If `V₁, V₂ : B → Submodule 𝕜' F` have local frames
`X₁, X₂` indexed by finite types on a set `U₀ ∈ 𝓝 x₀` that are continuous at `x₀`, then
`finrank 𝕜' (V₁ x₀ ⊔ V₂ x₀) ≤ finrank 𝕜' (V₁ x ⊔ V₂ x)` for all `x` sufficiently close to `x₀`. -/
theorem eventually_finrank_sup_ge {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F} {X₁ : ι₁ → B → F} {X₂ : ι₂ → B → F} {U₀ : Set B} {x₀ : B}
    (hU₀ : U₀ ∈ 𝓝 x₀)
    (hX₁c : ∀ i, ContinuousAt (X₁ i) x₀) (hX₂c : ∀ j, ContinuousAt (X₂ j) x₀)
    (hspan₁ : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun i ↦ X₁ i x) = V₁ x)
    (hspan₂ : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun j ↦ X₂ j x) = V₂ x) :
    ∀ᶠ x in 𝓝 x₀, finrank 𝕜' (V₁ x₀ ⊔ V₂ x₀ : Submodule 𝕜' F) ≤
        finrank 𝕜' (V₁ x ⊔ V₂ x : Submodule 𝕜' F) := by
  have hx₀ : x₀ ∈ U₀ := mem_of_mem_nhds hU₀
  set Y : (ι₁ ⊕ ι₂) → B → F := Sum.elim X₁ X₂
  have hspanY : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun s ↦ Y s x) = V₁ x ⊔ V₂ x := fun x hx ↦ by
    have hr : (range fun s ↦ Y s x) = (range fun i ↦ X₁ i x) ∪ range fun j ↦ X₂ j x := by
      ext v; simp [Y]
    rw [hr, Submodule.span_union, hspan₁ x hx, hspan₂ x hx]
  obtain ⟨κ, a, ha_inj, hsp₀, hli₀⟩ := exists_linearIndependent' 𝕜' (fun s ↦ Y s x₀)
  have : Finite κ := Finite.of_injective a ha_inj
  cases nonempty_fintype κ
  have hcard : Fintype.card κ = finrank 𝕜' (V₁ x₀ ⊔ V₂ x₀ : Submodule 𝕜' F) := by
    rw [← hspanY x₀ hx₀, ← hsp₀, finrank_span_eq_card hli₀]
  have hcont : ContinuousAt (fun x k ↦ Y (a k) x) x₀ :=
    continuousAt_pi.mpr fun k ↦ (a k).recOn hX₁c hX₂c
  filter_upwards [hU₀, hcont.eventually hli₀.eventually] with x hx hli
  rw [← hcard, ← finrank_span_eq_card hli, ← hspanY x hx]
  exact Submodule.finrank_mono
    (Submodule.span_mono (range_comp_subset_range (fun k ↦ a k) (fun s ↦ Y s x)))

/-- **Upper semicontinuity of intersection dimension.** If `V₁, V₂ : B → Submodule 𝕜' F` admit
local frames `X₁, X₂` indexed by finite types on `U₀ ∈ 𝓝 x₀` whose members are continuous at `x₀`,
then `finrank 𝕜' (V₁ x ⊓ V₂ x) ≤ finrank 𝕜' (V₁ x₀ ⊓ V₂ x₀)` for all `x` near `x₀`. -/
theorem eventually_finrank_inf_le {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F} {X₁ : ι₁ → B → F} {X₂ : ι₂ → B → F} {U₀ : Set B} {x₀ : B}
    (hU₀ : U₀ ∈ 𝓝 x₀)
    (hX₁c : ∀ i, ContinuousAt (X₁ i) x₀) (hX₂c : ∀ j, ContinuousAt (X₂ j) x₀)
    (hli₁ : ∀ x ∈ U₀, LinearIndependent 𝕜' (fun i ↦ X₁ i x))
    (hli₂ : ∀ x ∈ U₀, LinearIndependent 𝕜' (fun j ↦ X₂ j x))
    (hspan₁ : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun i ↦ X₁ i x) = V₁ x)
    (hspan₂ : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun j ↦ X₂ j x) = V₂ x) :
    ∀ᶠ x in 𝓝 x₀, finrank 𝕜' (V₁ x ⊓ V₂ x : Submodule 𝕜' F) ≤
        finrank 𝕜' (V₁ x₀ ⊓ V₂ x₀ : Submodule 𝕜' F) := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  have hx₀ : x₀ ∈ U₀ := mem_of_mem_nhds hU₀
  have hd₁ : ∀ x ∈ U₀, finrank 𝕜' (V₁ x) = Fintype.card ι₁ := fun x hx ↦ by
    rw [← hspan₁ x hx, finrank_span_eq_card (hli₁ x hx)]
  have hd₂ : ∀ x ∈ U₀, finrank 𝕜' (V₂ x) = Fintype.card ι₂ := fun x hx ↦ by
    rw [← hspan₂ x hx, finrank_span_eq_card (hli₂ x hx)]
  filter_upwards [hU₀, eventually_finrank_sup_ge hU₀ hX₁c hX₂c hspan₁ hspan₂] with x hx hsup
  have hmod₀ := Submodule.finrank_sup_add_finrank_inf_eq (V₁ x₀) (V₂ x₀)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (V₁ x) (V₂ x)
  rw [hd₁ x₀ hx₀, hd₂ x₀ hx₀] at hmod₀; rw [hd₁ x hx, hd₂ x hx] at hmod; omega

/-- **Openness of trivial intersection.** If `V₁, V₂ : B → Submodule 𝕜' F` admit local frames on
`U₀ ∈ 𝓝 x₀` continuous at `x₀` and `V₁ x₀ ⊓ V₂ x₀ = ⊥`, then `V₁ x ⊓ V₂ x = ⊥` for all `x` near
`x₀`. -/
theorem eventually_inf_eq_bot {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F} {X₁ : ι₁ → B → F} {X₂ : ι₂ → B → F} {U₀ : Set B} {x₀ : B}
    (hU₀ : U₀ ∈ 𝓝 x₀)
    (hX₁c : ∀ i, ContinuousAt (X₁ i) x₀) (hX₂c : ∀ j, ContinuousAt (X₂ j) x₀)
    (hli₁ : ∀ x ∈ U₀, LinearIndependent 𝕜' (fun i ↦ X₁ i x))
    (hli₂ : ∀ x ∈ U₀, LinearIndependent 𝕜' (fun j ↦ X₂ j x))
    (hspan₁ : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun i ↦ X₁ i x) = V₁ x)
    (hspan₂ : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun j ↦ X₂ j x) = V₂ x)
    (hbot : V₁ x₀ ⊓ V₂ x₀ = ⊥) :
    ∀ᶠ x in 𝓝 x₀, V₁ x ⊓ V₂ x = ⊥ := by
  filter_upwards [eventually_finrank_inf_le hU₀ hX₁c hX₂c hli₁ hli₂ hspan₁ hspan₂] with x hx
  rw [hbot, finrank_bot, Nat.le_zero] at hx
  exact Submodule.finrank_eq_zero.mp hx

/-- Open-neighborhood form of `Manifold.eventually_inf_eq_bot` for two `C^n` trivial-bundle local
frames on an open set `U₀`. -/
theorem IsTrivialSubbundleFrameOn.exists_isOpen_inf_eq_bot
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
    [NormedSpace 𝕜 F] {n : ℕ∞ω} {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F} {X₁ : ι₁ → B → F} {X₂ : ι₂ → B → F} {U₀ : Set B}
    (hX₁ : IsTrivialSubbundleFrameOn IB n V₁ X₁ U₀)
    (hX₂ : IsTrivialSubbundleFrameOn IB n V₂ X₂ U₀)
    (hU₀ : IsOpen U₀) {x₀ : B} (hx₀ : x₀ ∈ U₀) (hbot : V₁ x₀ ⊓ V₂ x₀ = ⊥) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧ ∀ x ∈ U, V₁ x ⊓ V₂ x = ⊥ := by
  have hev := eventually_inf_eq_bot (hU₀.mem_nhds hx₀)
    (fun i ↦ (hX₁.contMDiffOn i).continuousOn.continuousAt (hU₀.mem_nhds hx₀))
    (fun j ↦ (hX₂.contMDiffOn j).continuousOn.continuousAt (hU₀.mem_nhds hx₀))
    (fun _ hx ↦ hX₁.linearIndependent hx) (fun _ hx ↦ hX₂.linearIndependent hx)
    (fun _ hx ↦ hX₁.span_eq hx) (fun _ hx ↦ hX₂.span_eq hx) hbot
  obtain ⟨W, hWbot, hW, hx₀W⟩ := eventually_nhds_iff.mp hev
  exact ⟨U₀ ∩ W, hU₀.inter hW, ⟨hx₀, hx₀W⟩, inter_subset_left, fun x hx ↦ hWbot x hx.2⟩

end Semicontinuity

end Manifold

/-! ### Smooth kernel frames of constant-rank operator families -/

namespace ContMDiffOn

section KernelFrame

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [IsRCLikeNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G]
  [IsScalarTower 𝕜 𝕜' G] [FiniteDimensional 𝕜' G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F]
  {n : ℕ∞ω}

/-- **Smooth kernel frames extending a central basis.** Let `Φ : B → G →L[𝕜'] F` be a `C^n` family
of continuous `𝕜'`-linear operators out of a finite-dimensional space `G` on an open set `U₀ ⊆ B`,
whose kernels `LinearMap.ker (Φ x).toLinearMap` have constant dimension `r` on `U₀`. Then any
`𝕜'`-linearly independent family `v₀ : Fin r → G` in `ker (Φ x₀)` extends to a `C^n` local frame
`w : Fin r → B → G` of `x ↦ LinearMap.ker (Φ x).toLinearMap` on an open neighborhood `U ⊆ U₀` of
`x₀` satisfying `w k x₀ = v₀ k` for every `k`. -/
theorem exists_ker_frame_extending {Φ : B → G →L[𝕜'] F} {U₀ : Set B} {r : ℕ}
    (hΦ : ContMDiffOn IB 𝓘(𝕜, G →L[𝕜'] F) n Φ U₀) (hU₀ : IsOpen U₀) {x₀ : B} (hx₀ : x₀ ∈ U₀)
    (hr : ∀ x ∈ U₀, finrank 𝕜' (LinearMap.ker (Φ x).toLinearMap) = r)
    {v₀ : Fin r → G} (hv₀_li : LinearIndependent 𝕜' v₀) (hv₀_ker : ∀ k, Φ x₀ (v₀ k) = 0) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧
      ∃ w : Fin r → B → G,
        (∀ k, ContMDiffOn IB 𝓘(𝕜, G) n (w k) U) ∧
        (∀ k, w k x₀ = v₀ k) ∧
        (∀ x ∈ U, LinearIndependent 𝕜' (fun k ↦ w k x)) ∧
        ∀ x ∈ U, Submodule.span 𝕜' (range fun k ↦ w k x) = LinearMap.ker (Φ x).toLinearMap := by
  let _ : RCLike 𝕜' := IsRCLikeNormedField.rclike 𝕜'
  let K₀ : Submodule 𝕜' G := LinearMap.ker (Φ x₀).toLinearMap
  obtain ⟨C₀, hK₀C₀⟩ := Submodule.exists_isCompl K₀
  -- Identify `C₀` with `Fin d → 𝕜'` so `𝕜`- and `𝕜'`-normed algebra instances are canonical.
  let d := finrank 𝕜' C₀
  let eC : C₀ ≃L[𝕜'] (Fin d → 𝕜') := (Module.finBasis 𝕜' C₀).equivFunL
  let ιC : (Fin d → 𝕜') →L[𝕜'] G := C₀.subtypeL.comp eC.symm.toContinuousLinearMap
  let A : B → (Fin d → 𝕜') →L[𝕜'] F := fun x ↦ (Φ x).comp ιC
  have hA : ContMDiffOn IB 𝓘(𝕜, (Fin d → 𝕜') →L[𝕜'] F) n A U₀ := fun x hx ↦
    (((ContinuousLinearMap.compL 𝕜' (Fin d → 𝕜') G F).flip ιC).restrictScalars 𝕜
      ).contDiff.comp_contMDiffWithinAt (hΦ x hx)
  have hA₀_inj : Injective (A x₀) := by
    intro c c' hcc'
    have hsub : Φ x₀ (ιC (c - c')) = 0 := by
      change A x₀ (c - c') = 0
      rw [map_sub, hcc', sub_self]
    have hcK : ιC (c - c') ∈ K₀ := LinearMap.mem_ker.mpr hsub
    have hc0 : ιC (c - c') ∈ K₀ ⊓ C₀ := ⟨hcK, (eC.symm (c - c')).2⟩
    rw [hK₀C₀.disjoint.eq_bot, Submodule.mem_bot] at hc0
    have hsymm : eC.symm (c - c') = 0 := Subtype.ext hc0
    exact sub_eq_zero.mp (eC.symm.injective (hsymm.trans (map_zero eC.symm).symm))
  obtain ⟨P, hP⟩ : (A x₀).HasLeftInverse := .of_injective_of_finiteDimensional_domain hA₀_inj
  -- Compress `A x` by `P` to get a `C^n` endomorphism family equal to `1` at `x₀`.
  let : NormedAlgebra 𝕜 ((Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜')) :=
    { Algebra.ofModule
        (fun a T S ↦ ContinuousLinearMap.ext fun v ↦ by simp)
        (fun a T S ↦ ContinuousLinearMap.ext fun v ↦ by simp) with
      norm_smul_le := norm_smul_le }
  let Q : B → (Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜') := fun x ↦ P ∘L A x
  have hQ : ContMDiffOn IB 𝓘(𝕜, (Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜')) n Q U₀ := fun x hx ↦
    ((ContinuousLinearMap.compL 𝕜' (Fin d → 𝕜') F (Fin d → 𝕜') P).restrictScalars 𝕜
      ).contDiff.comp_contMDiffWithinAt (hA x hx)
  have hQ₀ : Q x₀ = ((1 : ((Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜'))ˣ) :
      (Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜')) := ContinuousLinearMap.ext hP
  let U : Set B := U₀ ∩ Q ⁻¹' {T : (Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜') | IsUnit T}
  have hU : IsOpen U := hQ.continuousOn.isOpen_inter_preimage hU₀ Units.isOpen
  have hx₀U : x₀ ∈ U := ⟨hx₀, by rw [mem_preimage, hQ₀]; exact Units.isUnit 1⟩
  -- Smooth left inverse `L x = (Q x)⁻¹ ∘ P` on the open neighborhood `U`.
  let L : B → F →L[𝕜'] (Fin d → 𝕜') := fun x ↦ Ring.inverse (Q x) ∘L P
  have hL : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜'] (Fin d → 𝕜')) n L U := by
    intro x hx; obtain ⟨u, hu⟩ := hx.2
    have hinv : ContDiffAt 𝕜 n Ring.inverse (Q x) := hu ▸ contDiffAt_ringInverse 𝕜 u
    exact (((ContinuousLinearMap.compL 𝕜' F (Fin d → 𝕜') (Fin d → 𝕜')).flip P).restrictScalars 𝕜
      ).contDiff.comp_contMDiffWithinAt
      (hinv.comp_contMDiffWithinAt ((hQ x hx.1).mono inter_subset_left))
  have hLA : ∀ x ∈ U, LeftInverse (L x) (A x) := fun x hx c ↦ by
    simpa [L, Q] using congrArg (fun T : (Fin d → 𝕜') →L[𝕜'] (Fin d → 𝕜') ↦ T c)
      (Ring.inverse_mul_cancel (Q x) hx.2)
  -- Define the extended frame `w k x = v₀ k - ιC (L x (Φ x (v₀ k)))`.
  let w : Fin r → B → G := fun k x ↦ v₀ k - ιC (L x (Φ x (v₀ k)))
  have hw_smooth (k : Fin r) : ContMDiffOn IB 𝓘(𝕜, G) n (w k) U := by
    have hΦk : ContMDiffOn IB 𝓘(𝕜, F) n (fun x ↦ Φ x (v₀ k)) U := fun x hx ↦
      ((ContinuousLinearMap.apply 𝕜' F (v₀ k)).restrictScalars 𝕜
        ).contDiff.comp_contMDiffWithinAt ((hΦ x hx.1).mono inter_subset_left)
    have hLr : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] (Fin d → 𝕜')) n
        (fun x ↦ (L x).restrictScalars 𝕜) U := fun x hx ↦
      (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F (Fin d → 𝕜') 𝕜 𝕜
        ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt (hL x hx)
    have hc : ContMDiffOn IB 𝓘(𝕜, G) n (fun x ↦ ιC (L x (Φ x (v₀ k)))) U := fun x hx ↦
      (ιC.restrictScalars 𝕜).contDiff.comp_contMDiffWithinAt ((hLr.clm_apply hΦk) x hx)
    exact contMDiffOn_const.sub hc
  have hw_x₀ (k : Fin r) : w k x₀ = v₀ k := by simp [w, hv₀_ker k]
  -- On `U`, `A x` is injective and `range (A x) = range (Φ x)` by rank-nullity.
  have hrange_eq {x : B} (hx : x ∈ U) :
      LinearMap.range (A x).toLinearMap = LinearMap.range (Φ x).toLinearMap := by
    have hle : LinearMap.range (A x).toLinearMap ≤ LinearMap.range (Φ x).toLinearMap := by
      rintro _ ⟨c, rfl⟩; exact ⟨ιC c, rfl⟩
    have hfinG := LinearMap.finrank_range_add_finrank_ker (Φ x).toLinearMap
    have hfinC₀ := Submodule.finrank_add_eq_of_isCompl hK₀C₀
    have hfinA := LinearMap.finrank_range_add_finrank_ker (A x).toLinearMap
    have hfinFind : finrank 𝕜' (Fin d → 𝕜') = finrank 𝕜' C₀ := Module.finrank_fin_fun 𝕜'
    have hkerA : finrank 𝕜' (LinearMap.ker (A x).toLinearMap) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr (hLA x hx).injective)
    have : FiniteDimensional 𝕜' (LinearMap.range (Φ x).toLinearMap) :=
      Module.Finite.range (Φ x).toLinearMap
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hr₀ : finrank 𝕜' K₀ = r := hr x₀ hx₀
    have hrx : finrank 𝕜' (LinearMap.ker (Φ x).toLinearMap) = r := hr x hx.1
    omega
  have hw_ker {x : B} (hx : x ∈ U) (k : Fin r) : w k x ∈ LinearMap.ker (Φ x).toLinearMap := by
    obtain ⟨c, hc⟩ : Φ x (v₀ k) ∈ LinearMap.range (A x).toLinearMap :=
      hrange_eq hx ▸ LinearMap.mem_range_self _ (v₀ k)
    have hLc : L x (Φ x (v₀ k)) = c := hc ▸ hLA x hx c
    rw [LinearMap.mem_ker]; dsimp only [w, ContinuousLinearMap.coe_coe]
    rw [map_sub, hLc]; exact sub_eq_zero.mpr hc.symm
  -- Projecting onto `K₀` along `C₀` sends `w k x` to `v₀ k`, proving linear independence on `U`.
  have hw_li {x : B} (hx : x ∈ U) : LinearIndependent 𝕜' (fun k ↦ w k x) := by
    let πK := K₀.projection C₀ hK₀C₀
    have hπw : πK ∘ (fun k ↦ w k x) = v₀ := funext fun k ↦ by
      have hv₀K : v₀ k ∈ K₀ := LinearMap.mem_ker.mpr (hv₀_ker k)
      have hcC : ιC (L x (Φ x (v₀ k))) ∈ C₀ := (eC.symm (L x (Φ x (v₀ k)))).2
      simp only [Function.comp_apply, w, πK, map_sub,
        Submodule.projection_apply_of_mem_left hK₀C₀ hv₀K,
        Submodule.projection_apply_of_mem_right hK₀C₀ hcC, sub_zero]
    exact LinearIndependent.of_comp πK (hπw.symm ▸ hv₀_li)
  refine ⟨U, hU, hx₀U, inter_subset_left, w, hw_smooth, hw_x₀, fun _ hx ↦ hw_li hx,
    fun x hx ↦ Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (range_subset_iff.mpr (hw_ker hx))) ?_⟩
  rw [finrank_span_eq_card (hw_li hx), Fintype.card_fin, hr x hx.1]

end KernelFrame

end ContMDiffOn

/-! ### Constant-rank intersections and sums of smooth subbundles -/

namespace Manifold

section Intersection

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F]
  {n : ℕ∞ω}

/-- Helper converting a `C^n` local frame `X : ι → B → F` into the `C^n` synthesis operator family
`x ↦ (c ↦ ∑ i, c i • X i x)` in `(ι → 𝕜') →L[𝕜'] F`. -/
private lemma contMDiffOn_coordSynthesis {ι : Type*} [Fintype ι]
    {X : ι → B → F} {U : Set B} (hX : ∀ i, ContMDiffOn IB 𝓘(𝕜, F) n (X i) U) :
    ContMDiffOn IB 𝓘(𝕜, (ι → 𝕜') →L[𝕜'] F) n
      (fun x ↦ ∑ i : ι,
        (ContinuousLinearMap.proj (R := 𝕜') (φ := fun _ : ι ↦ 𝕜') i).smulRight (X i x)) U := by
  intro x hx
  refine contMDiffWithinAt_finsetSum fun i _ ↦ ?_
  exact ((ContinuousLinearMap.smulRightL 𝕜' (ι → 𝕜') F
    (ContinuousLinearMap.proj i)).restrictScalars 𝕜).contDiff.comp_contMDiffWithinAt
    (hX i x hx)

variable [IsRCLikeNormedField 𝕜']

/-- **Constant-rank intersection frame with basis extension.** Let `V₁, V₂ : B → Submodule 𝕜' F`
carry `C^n` local frames `X₁ : ι₁ → B → F` and `X₂ : ι₂ → B → F` on an open set `U₀ ⊆ B`, with
`ι₁, ι₂` finite, and assume `finrank 𝕜' (V₁ x ⊓ V₂ x) = r` for every `x ∈ U₀`. Then for every
`x₀ ∈ U₀` and every basis `z₀ : Fin r → F` of `V₁ x₀ ⊓ V₂ x₀` (`LinearIndependent 𝕜' z₀` and
`∀ k, z₀ k ∈ V₁ x₀ ⊓ V₂ x₀`), there exist an open neighborhood `U ⊆ U₀` of `x₀` and a `C^n` local
frame `Z : Fin r → B → F` of `x ↦ V₁ x ⊓ V₂ x` on `U` such that `Z k x₀ = z₀ k` for all `k`. -/
theorem IsTrivialSubbundleFrameOn.exists_inf_frame_extending
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F} {X₁ : ι₁ → B → F} {X₂ : ι₂ → B → F} {U₀ : Set B}
    (hX₁ : IsTrivialSubbundleFrameOn IB n V₁ X₁ U₀)
    (hX₂ : IsTrivialSubbundleFrameOn IB n V₂ X₂ U₀)
    (hU₀ : IsOpen U₀) {x₀ : B} (hx₀ : x₀ ∈ U₀) {r : ℕ}
    (hr : ∀ x ∈ U₀, finrank 𝕜' (V₁ x ⊓ V₂ x : Submodule 𝕜' F) = r)
    {z₀ : Fin r → F} (hz₀_li : LinearIndependent 𝕜' z₀)
    (hz₀_mem : ∀ k, z₀ k ∈ V₁ x₀ ⊓ V₂ x₀) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧
      ∃ Z : Fin r → B → F,
        IsTrivialSubbundleFrameOn IB n (fun x ↦ V₁ x ⊓ V₂ x) Z U ∧ ∀ k, Z k x₀ = z₀ k := by
  let _ : RCLike 𝕜' := IsRCLikeNormedField.rclike 𝕜'
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  let S₁ : B → (ι₁ → 𝕜') →L[𝕜'] F := fun x ↦
    ∑ i : ι₁, (ContinuousLinearMap.proj (R := 𝕜') (φ := fun _ : ι₁ ↦ 𝕜') i).smulRight (X₁ i x)
  let S₂ : B → (ι₂ → 𝕜') →L[𝕜'] F := fun x ↦
    ∑ j : ι₂, (ContinuousLinearMap.proj (R := 𝕜') (φ := fun _ : ι₂ ↦ 𝕜') j).smulRight (X₂ j x)
  have hS₁_apply (x : B) (c : ι₁ → 𝕜') : S₁ x c = ∑ i, c i • X₁ i x := by simp [S₁]
  have hS₂_apply (x : B) (c : ι₂ → 𝕜') : S₂ x c = ∑ j, c j • X₂ j x := by simp [S₂]
  have hS₁ : ContMDiffOn IB 𝓘(𝕜, (ι₁ → 𝕜') →L[𝕜'] F) n S₁ U₀ :=
    contMDiffOn_coordSynthesis hX₁.contMDiffOn
  have hS₂ : ContMDiffOn IB 𝓘(𝕜, (ι₂ → 𝕜') →L[𝕜'] F) n S₂ U₀ :=
    contMDiffOn_coordSynthesis hX₂.contMDiffOn
  let Φ : B → ((ι₁ → 𝕜') × (ι₂ → 𝕜')) →L[𝕜'] F := fun x ↦ (S₁ x).coprod (-S₂ x)
  have hΦ : ContMDiffOn IB 𝓘(𝕜, ((ι₁ → 𝕜') × (ι₂ → 𝕜')) →L[𝕜'] F) n Φ U₀ := by
    let coprodK : (((ι₁ → 𝕜') →L[𝕜'] F) × ((ι₂ → 𝕜') →L[𝕜'] F)) →L[𝕜]
        (((ι₁ → 𝕜') × (ι₂ → 𝕜')) →L[𝕜'] F) :=
      (ContinuousLinearMap.coprodEquivL (𝕜 := 𝕜') (E := ι₁ → 𝕜') (F := ι₂ → 𝕜') (G := F)
        𝕜').toContinuousLinearMap.restrictScalars 𝕜
    exact fun x hx ↦ coprodK.contDiff.comp_contMDiffWithinAt ((hS₁.prodMk_space hS₂.neg) x hx)
  have hΦ_apply (x : B) (p : (ι₁ → 𝕜') × (ι₂ → 𝕜')) : Φ x p = S₁ x p.1 - S₂ x p.2 := by
    simp [Φ, sub_eq_add_neg]
  have hS₁_inj {x : B} (hx : x ∈ U₀) : Injective (S₁ x) := fun c c' hcc' ↦
    linearIndependent_iff_injective_fintypeLinearCombination.mp (hX₁.linearIndependent hx)
      (by simpa [Fintype.linearCombination_apply, hS₁_apply] using hcc')
  have hS₂_inj {x : B} (hx : x ∈ U₀) : Injective (S₂ x) := fun c c' hcc' ↦
    linearIndependent_iff_injective_fintypeLinearCombination.mp (hX₂.linearIndependent hx)
      (by simpa [Fintype.linearCombination_apply, hS₂_apply] using hcc')
  have hS₁_range {x : B} (hx : x ∈ U₀) : LinearMap.range (S₁ x).toLinearMap = V₁ x := by
    have heq : (S₁ x).toLinearMap = Fintype.linearCombination 𝕜' (fun i ↦ X₁ i x) := by
      ext c; simp [hS₁_apply, Fintype.linearCombination_apply]
    rw [heq, Fintype.range_linearCombination, hX₁.span_eq hx]
  have hS₂_range {x : B} (hx : x ∈ U₀) : LinearMap.range (S₂ x).toLinearMap = V₂ x := by
    have heq : (S₂ x).toLinearMap = Fintype.linearCombination 𝕜' (fun j ↦ X₂ j x) := by
      ext c; simp [hS₂_apply, Fintype.linearCombination_apply]
    rw [heq, Fintype.range_linearCombination, hX₂.span_eq hx]
  -- Projecting `ker (Φ x)` to the first coordinate and applying `S₁ x` maps onto `V₁ x ⊓ V₂ x`.
  let projS₁ (x : B) : ((ι₁ → 𝕜') × (ι₂ → 𝕜')) →ₗ[𝕜'] F :=
    (S₁ x).toLinearMap.comp (LinearMap.fst 𝕜' (ι₁ → 𝕜') (ι₂ → 𝕜'))
  have hmap_ker {x : B} (hx : x ∈ U₀) :
      (LinearMap.ker (Φ x).toLinearMap).map (projS₁ x) = V₁ x ⊓ V₂ x := by
    ext v
    simp only [projS₁, Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      hΦ_apply, sub_eq_zero, LinearMap.comp_apply, LinearMap.fst_apply, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c₁, c₂⟩, h12, rfl⟩
      exact ⟨hS₁_range hx ▸ LinearMap.mem_range_self _ c₁,
        h12 ▸ hS₂_range hx ▸ LinearMap.mem_range_self _ c₂⟩
    · rintro ⟨hv₁, hv₂⟩
      rw [← hS₁_range hx] at hv₁; rw [← hS₂_range hx] at hv₂
      obtain ⟨c₁, rfl⟩ := hv₁; obtain ⟨c₂, hc₂⟩ := hv₂
      exact ⟨(c₁, c₂), hc₂.symm, rfl⟩
  have hinj_on_ker {x : B} (hx : x ∈ U₀) :
      Injective ((projS₁ x).comp (LinearMap.ker (Φ x).toLinearMap).subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨c₁, c₂⟩, hkerΦ⟩ hkerS₁
    change Φ x (c₁, c₂) = 0 at hkerΦ; change S₁ x c₁ = 0 at hkerS₁
    rw [hΦ_apply, sub_eq_zero] at hkerΦ
    have hc₁ : c₁ = 0 := hS₁_inj hx (by simpa using hkerS₁)
    have hc₂ : c₂ = 0 := hS₂_inj hx (by simpa [hc₁] using hkerΦ.symm)
    exact Subtype.ext (Prod.ext hc₁ hc₂)
  have hker_rank : ∀ x ∈ U₀, finrank 𝕜' (LinearMap.ker (Φ x).toLinearMap) = r := fun x hx ↦ by
    let fK := (projS₁ x).comp (LinearMap.ker (Φ x).toLinearMap).subtype
    have hrange_fK : LinearMap.range fK = V₁ x ⊓ V₂ x := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hmap_ker hx]
    rw [← hr x hx, ← hrange_fK]
    exact (LinearEquiv.ofInjective fK (hinj_on_ker hx)).finrank_eq
  -- Lift `z₀` to `v₀ : Fin r → (ι₁ → 𝕜') × (ι₂ → 𝕜')` in `ker (Φ x₀)`.
  have hz₀_sub (k : Fin r) : ∃ p : (ι₁ → 𝕜') × (ι₂ → 𝕜'), Φ x₀ p = 0 ∧ S₁ x₀ p.1 = z₀ k := by
    obtain ⟨p, hpker, hpz⟩ : z₀ k ∈ (LinearMap.ker (Φ x₀).toLinearMap).map (projS₁ x₀) :=
      hmap_ker hx₀ ▸ hz₀_mem k
    exact ⟨p, hpker, hpz⟩
  choose v₀ hv₀_ker hv₀_S₁ using hz₀_sub
  have hv₀_li : LinearIndependent 𝕜' v₀ := by
    have hcomp : projS₁ x₀ ∘ v₀ = z₀ := funext hv₀_S₁
    apply LinearIndependent.of_comp (projS₁ x₀)
    rwa [hcomp]
  obtain ⟨U, hU, hx₀U, hUU₀, w, hw_smooth, hw_x₀, hw_li, hw_span⟩ :=
    hΦ.exists_ker_frame_extending hU₀ hx₀ hker_rank hv₀_li hv₀_ker
  let Z : Fin r → B → F := fun k x ↦ S₁ x (w k x).1
  have hZ_smooth (k : Fin r) : ContMDiffOn IB 𝓘(𝕜, F) n (Z k) U := by
    have hS₁r : ContMDiffOn IB 𝓘(𝕜, (ι₁ → 𝕜') →L[𝕜] F) n (fun x ↦ (S₁ x).restrictScalars 𝕜) U :=
      fun x hx ↦ (ContinuousLinearMap.restrictScalarsIsometry 𝕜' (ι₁ → 𝕜') F 𝕜 𝕜
        ).toContinuousLinearMap.contDiff.comp_contMDiffWithinAt ((hS₁ x (hUU₀ hx)).mono hUU₀)
    have hw_fst : ContMDiffOn IB 𝓘(𝕜, ι₁ → 𝕜') n (fun x ↦ (w k x).1) U := fun x hx ↦
      ((ContinuousLinearMap.fst 𝕜' (ι₁ → 𝕜') (ι₂ → 𝕜')).restrictScalars 𝕜
        ).contDiff.comp_contMDiffWithinAt (hw_smooth k x hx)
    exact hS₁r.clm_apply hw_fst
  refine ⟨U, hU, hx₀U, hUU₀, Z, ⟨hZ_smooth, fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩,
    fun k ↦ by simp only [Z, hw_x₀ k, hv₀_S₁ k]⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hw_sum_ker : ∑ k, c k • w k x ∈ LinearMap.ker (Φ x).toLinearMap :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (hw_span x hx ▸ Submodule.subset_span (mem_range_self k))
    have hproj_zero : projS₁ x (∑ k, c k • w k x) = 0 := by
      simpa [projS₁, Z, map_sum, map_smul] using hc
    have hw_zero : (⟨∑ k, c k • w k x, hw_sum_ker⟩ : LinearMap.ker (Φ x).toLinearMap) = 0 :=
      hinj_on_ker (hUU₀ hx) (hproj_zero.trans (map_zero _).symm)
    exact Fintype.linearIndependent_iff.mp (hw_li x hx) c (congrArg Subtype.val hw_zero)
  · have hZeq : (fun k ↦ Z k x) = projS₁ x ∘ fun k ↦ w k x := rfl
    rw [hZeq, range_comp, ← Submodule.map_span, hw_span x hx, hmap_ker (hUU₀ hx)]

/-- **Constant-rank intersection of smooth subbundles of a trivial vector bundle.** If
`V₁, V₂ : B → Submodule 𝕜' F` satisfy `TauCeti.HasLocalContMDiffSubbundleFrames` over the trivial
bundle `Bundle.Trivial B F` with finite frame index types `ι₁, ι₂` and
`finrank 𝕜' (V₁ x ⊓ V₂ x) = r` for every `x : B`, then `x ↦ V₁ x ⊓ V₂ x` satisfies
`TauCeti.HasLocalContMDiffSubbundleFrames IB n F (Fin r)`, and hence carries a `C^n` vector
subbundle structure (`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). -/
theorem hasLocalContMDiffSubbundleFrames_inf_of_finrank_eq
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F}
    (hV₁ : HasLocalContMDiffSubbundleFrames IB n F ι₁ (E := Bundle.Trivial B F) V₁)
    (hV₂ : HasLocalContMDiffSubbundleFrames IB n F ι₂ (E := Bundle.Trivial B F) V₂)
    {r : ℕ} (hr : ∀ x, finrank 𝕜' (V₁ x ⊓ V₂ x : Submodule 𝕜' F) = r) :
    HasLocalContMDiffSubbundleFrames IB n F (Fin r)
      (E := Bundle.Trivial B F) (fun x ↦ V₁ x ⊓ V₂ x) := by
  rw [hasLocalContMDiffSubbundleFrames_trivial_iff] at hV₁ hV₂ ⊢
  intro x₀
  obtain ⟨U₁, hU₁, hx₀₁, X₁, hX₁⟩ := hV₁ x₀
  obtain ⟨U₂, hU₂, hx₀₂, X₂, hX₂⟩ := hV₂ x₀
  have hU₀ : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hx₀ : x₀ ∈ U₁ ∩ U₂ := ⟨hx₀₁, hx₀₂⟩
  have : FiniteDimensional 𝕜' (V₁ x₀ ⊓ V₂ x₀ : Submodule 𝕜' F) := by
    cases nonempty_fintype ι₁
    have hfg : (V₁ x₀).FG := by
      rw [← hX₁.span_eq hx₀₁]
      exact Submodule.fg_span (finite_range _)
    have : FiniteDimensional 𝕜' (V₁ x₀) := .of_fg hfg
    exact .of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  let β := Module.finBasisOfFinrankEq 𝕜' (V₁ x₀ ⊓ V₂ x₀ : Submodule 𝕜' F) (hr x₀)
  have hβ_li : LinearIndependent 𝕜' (fun k ↦ (β k : F)) :=
    β.linearIndependent.map' (V₁ x₀ ⊓ V₂ x₀).subtype (Submodule.ker_subtype _)
  obtain ⟨U, hU, hx₀U, _, Z, hZ, -⟩ :=
    (hX₁.mono inter_subset_left).exists_inf_frame_extending (hX₂.mono inter_subset_right)
      hU₀ hx₀ (fun x _ ↦ hr x) hβ_li (fun k ↦ (β k).2)
  exact ⟨U, hU, hx₀U, Z, hZ⟩

end Intersection

section Sum

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [IsRCLikeNormedField 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [FiniteDimensional 𝕜' F] {n : ℕ∞ω}

/-- **Constant-rank sum frame.** Let `V₁, V₂ : B → Submodule 𝕜' F` carry `C^n` local frames
`X₁ : ι₁ → B → F` and `X₂ : ι₂ → B → F` on an open set `U₀ ⊆ B` inside a finite-dimensional
ambient fibre `F`, and assume `finrank 𝕜' (V₁ x ⊔ V₂ x) = s` for every `x ∈ U₀`. Then near every
`x₀ ∈ U₀`, `x ↦ V₁ x ⊔ V₂ x` admits a `C^n` local frame of size `s` extracted directly from the
combined frame `Sum.elim X₁ X₂`. -/
theorem IsTrivialSubbundleFrameOn.exists_sup_frame
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F} {X₁ : ι₁ → B → F} {X₂ : ι₂ → B → F} {U₀ : Set B}
    (hX₁ : IsTrivialSubbundleFrameOn IB n V₁ X₁ U₀)
    (hX₂ : IsTrivialSubbundleFrameOn IB n V₂ X₂ U₀)
    (hU₀ : IsOpen U₀) {x₀ : B} (hx₀ : x₀ ∈ U₀) {s : ℕ}
    (hs : ∀ x ∈ U₀, finrank 𝕜' (V₁ x ⊔ V₂ x : Submodule 𝕜' F) = s) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧
      ∃ W : Fin s → B → F, IsTrivialSubbundleFrameOn IB n (fun x ↦ V₁ x ⊔ V₂ x) W U := by
  let _ : RCLike 𝕜' := IsRCLikeNormedField.rclike 𝕜'
  set Y : (ι₁ ⊕ ι₂) → B → F := Sum.elim X₁ X₂
  have hY_smooth : ∀ i, ContMDiffOn IB 𝓘(𝕜, F) n (Y i) U₀ := by
    rintro (i | j)
    · exact hX₁.contMDiffOn i
    · exact hX₂.contMDiffOn j
  have hspanY : ∀ x ∈ U₀, Submodule.span 𝕜' (range fun i ↦ Y i x) = V₁ x ⊔ V₂ x := by
    intro x hx
    have hr : (range fun i ↦ Y i x) = (range fun i ↦ X₁ i x) ∪ range fun j ↦ X₂ j x := by
      ext v
      simp [Y]
    rw [hr, Submodule.span_union, hX₁.span_eq hx, hX₂.span_eq hx]
  obtain ⟨κ, a, ha_inj, hsp₀, hli₀⟩ := exists_linearIndependent' 𝕜' (fun i ↦ Y i x₀)
  have : Finite κ := Finite.of_injective a ha_inj
  cases nonempty_fintype κ
  have hcard : Fintype.card κ = s := by
    rw [← hs x₀ hx₀, ← hspanY x₀ hx₀, ← hsp₀, finrank_span_eq_card hli₀]
  let e : Fin s ≃ κ := (finCongr hcard).symm.trans (Fintype.equivFin κ).symm
  let W : Fin s → B → F := fun k x ↦ Y (a (e k)) x
  have hWc : ContinuousOn (fun x k ↦ W k x) U₀ :=
    continuousOn_pi.mpr fun k ↦ (hY_smooth (a (e k))).continuousOn
  have hW_mem : ∀ x ∈ U₀, ∀ k, W k x ∈ (V₁ x ⊔ V₂ x : Submodule 𝕜' F) := fun x hx k ↦ by
    rw [← hspanY x hx]
    exact Submodule.subset_span (mem_range_self (a (e k)))
  have hW₀_li : LinearIndependent 𝕜' (fun k ↦ W k x₀) := hli₀.comp e e.injective
  obtain ⟨U, hUU₀, hU, hx₀U, hWU⟩ :=
    exists_isOpen_linearIndependent_span_range_eq hU₀ hWc hW_mem hs hx₀ hW₀_li
  refine ⟨U, hU, hx₀U, hUU₀, W, ⟨fun k ↦ (hY_smooth (a (e k))).mono hUU₀,
    fun {x} hx ↦ (hWU x hx).1, fun {x} hx ↦ (hWU x hx).2⟩⟩

/-- **Constant-rank sum of smooth subbundles of a trivial finite-rank vector bundle.** If
`V₁, V₂ : B → Submodule 𝕜' F` satisfy `TauCeti.HasLocalContMDiffSubbundleFrames` over
`Bundle.Trivial B F` with finite frame index types and `finrank 𝕜' (V₁ x ⊔ V₂ x) = s` for all `x`,
then `x ↦ V₁ x ⊔ V₂ x` satisfies `TauCeti.HasLocalContMDiffSubbundleFrames IB n F (Fin s)`. -/
theorem hasLocalContMDiffSubbundleFrames_sup_of_finrank_eq
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {V₁ V₂ : B → Submodule 𝕜' F}
    (hV₁ : HasLocalContMDiffSubbundleFrames IB n F ι₁ (E := Bundle.Trivial B F) V₁)
    (hV₂ : HasLocalContMDiffSubbundleFrames IB n F ι₂ (E := Bundle.Trivial B F) V₂)
    {s : ℕ} (hs : ∀ x, finrank 𝕜' (V₁ x ⊔ V₂ x : Submodule 𝕜' F) = s) :
    HasLocalContMDiffSubbundleFrames IB n F (Fin s)
      (E := Bundle.Trivial B F) (fun x ↦ V₁ x ⊔ V₂ x) := by
  rw [hasLocalContMDiffSubbundleFrames_trivial_iff] at hV₁ hV₂ ⊢
  intro x₀
  obtain ⟨U₁, hU₁, hx₀₁, X₁, hX₁⟩ := hV₁ x₀
  obtain ⟨U₂, hU₂, hx₀₂, X₂, hX₂⟩ := hV₂ x₀
  obtain ⟨U, hU, hx₀U, _, W, hW⟩ :=
    (hX₁.mono inter_subset_left).exists_sup_frame (hX₂.mono inter_subset_right)
      (hU₁.inter hU₂) ⟨hx₀₁, hx₀₂⟩ (fun x _ ↦ hs x)
  exact ⟨U, hU, hx₀U, W, hW⟩

end Sum

/-! ### Positive and negative concrete witnesses -/

section Witnesses

/-- Frame of the first moving rank-2 `C^∞` complex subbundle of `ℝ × (Fin 3 → ℂ)` over `ℝ`, given
at `t : ℝ` by `(1, t, 0)` and `(0, 0, 1)`. -/
def constantRankInfFrame₁ : Fin 2 → ℝ → Fin 3 → ℂ
  | 0, t => ![(1 : ℂ), (t : ℂ), 0]
  | 1, _ => ![(0 : ℂ), 0, 1]

/-- Frame of the second moving rank-2 `C^∞` complex subbundle of `ℝ × (Fin 3 → ℂ)` over `ℝ`, given
at `t : ℝ` by `(1, 0, t)` and `(0, 1, 0)`. -/
def constantRankInfFrame₂ : Fin 2 → ℝ → Fin 3 → ℂ
  | 0, t => ![(1 : ℂ), 0, (t : ℂ)]
  | 1, _ => ![(0 : ℂ), 1, 0]

@[simp] theorem constantRankInfFrame₁_zero (t : ℝ) :
    constantRankInfFrame₁ 0 t = ![(1 : ℂ), (t : ℂ), 0] := by rfl

@[simp] theorem constantRankInfFrame₁_one (t : ℝ) :
    constantRankInfFrame₁ 1 t = ![(0 : ℂ), 0, 1] := by rfl

@[simp] theorem constantRankInfFrame₂_zero (t : ℝ) :
    constantRankInfFrame₂ 0 t = ![(1 : ℂ), 0, (t : ℂ)] := by rfl

@[simp] theorem constantRankInfFrame₂_one (t : ℝ) :
    constantRankInfFrame₂ 1 t = ![(0 : ℂ), 1, 0] := by rfl

/-- First moving rank-2 `C^∞` complex subbundle `{(a, t a, b)}` of `ℝ × (Fin 3 → ℂ)`. -/
def constantRankInfPlane₁ (t : ℝ) : Submodule ℂ (Fin 3 → ℂ) :=
  Submodule.span ℂ (range fun i ↦ constantRankInfFrame₁ i t)

/-- Second moving rank-2 `C^∞` complex subbundle `{(a, b, t a)}` of `ℝ × (Fin 3 → ℂ)`. -/
def constantRankInfPlane₂ (t : ℝ) : Submodule ℂ (Fin 3 → ℂ) :=
  Submodule.span ℂ (range fun i ↦ constantRankInfFrame₂ i t)

private lemma contMDiff_ofReal_complex : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ ↦ (t : ℂ)) :=
  Complex.ofRealCLM.contDiff.contMDiff

/-- `Manifold.constantRankInfPlane₁` is a `C^∞` rank-2 complex subbundle of
`Bundle.Trivial ℝ (Fin 3 → ℂ)`. -/
theorem hasLocalContMDiffSubbundleFrames_constantRankInfPlane₁ :
    HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℝ) ∞ (Fin 3 → ℂ) (Fin 2)
      (E := Bundle.Trivial ℝ (Fin 3 → ℂ)) constantRankInfPlane₁ := by
  rw [hasLocalContMDiffSubbundleFrames_trivial_iff]
  refine fun x₀ ↦ ⟨univ, isOpen_univ, mem_univ x₀, constantRankInfFrame₁,
    ⟨?_, fun {_} _ ↦ ?_, fun {_} _ ↦ rfl⟩⟩
  · intro i; fin_cases i
    · refine (contMDiff_pi_module_iff.mpr fun j ↦ ?_).contMDiffOn
      fin_cases j
      · exact contMDiff_const
      · exact contMDiff_ofReal_complex
      · exact contMDiff_const
    · exact contMDiff_const.contMDiffOn
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun hc 0; have h2 := congrFun hc 2
    simp [Fin.sum_univ_two] at h0 h2
    fin_cases i <;> assumption

/-- `Manifold.constantRankInfPlane₂` is a `C^∞` rank-2 complex subbundle of
`Bundle.Trivial ℝ (Fin 3 → ℂ)`. -/
theorem hasLocalContMDiffSubbundleFrames_constantRankInfPlane₂ :
    HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℝ) ∞ (Fin 3 → ℂ) (Fin 2)
      (E := Bundle.Trivial ℝ (Fin 3 → ℂ)) constantRankInfPlane₂ := by
  rw [hasLocalContMDiffSubbundleFrames_trivial_iff]
  refine fun x₀ ↦ ⟨univ, isOpen_univ, mem_univ x₀, constantRankInfFrame₂,
    ⟨?_, fun {_} _ ↦ ?_, fun {_} _ ↦ rfl⟩⟩
  · intro i; fin_cases i
    · refine (contMDiff_pi_module_iff.mpr fun j ↦ ?_).contMDiffOn
      fin_cases j
      · exact contMDiff_const
      · exact contMDiff_const
      · exact contMDiff_ofReal_complex
    · exact contMDiff_const.contMDiffOn
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp [Fin.sum_univ_two] at h0 h1
    fin_cases i <;> assumption

/-- At every `t : ℝ`, `constantRankInfPlane₁ t ⊓ constantRankInfPlane₂ t` is spanned by
`![1, t, t]`. -/
theorem constantRankInfPlane_inf_eq_span (t : ℝ) :
    constantRankInfPlane₁ t ⊓ constantRankInfPlane₂ t =
      Submodule.span ℂ {![(1 : ℂ), (t : ℂ), (t : ℂ)]} := by
  apply le_antisymm
  · rintro v ⟨hv₁, hv₂⟩
    change v ∈ Submodule.span ℂ (range fun i ↦ constantRankInfFrame₁ i t) at hv₁
    change v ∈ Submodule.span ℂ (range fun i ↦ constantRankInfFrame₂ i t) at hv₂
    rw [← Fintype.range_linearCombination ℂ] at hv₁ hv₂
    obtain ⟨c, rfl⟩ := hv₁; obtain ⟨d, hd⟩ := hv₂
    have h0 := congrFun hd 0; have h2 := congrFun hd 2
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two] at h0 h2
    refine Submodule.mem_span_singleton.mpr ⟨c 0, ?_⟩
    ext j; fin_cases j
    · simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    · simp [Fintype.linearCombination_apply, Fin.sum_univ_two, mul_comm]
    · simp [Fintype.linearCombination_apply, Fin.sum_univ_two, ← h2, h0, mul_comm]
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · change ![(1 : ℂ), (t : ℂ), (t : ℂ)] ∈
        Submodule.span ℂ (range fun i ↦ constantRankInfFrame₁ i t)
      rw [← Fintype.range_linearCombination ℂ]
      exact ⟨![1, (t : ℂ)], by ext j; fin_cases j <;>
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]⟩
    · change ![(1 : ℂ), (t : ℂ), (t : ℂ)] ∈
        Submodule.span ℂ (range fun i ↦ constantRankInfFrame₂ i t)
      rw [← Fintype.range_linearCombination ℂ]
      exact ⟨![1, (t : ℂ)], by ext j; fin_cases j <;>
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]⟩

/-- The intersection `constantRankInfPlane₁ t ⊓ constantRankInfPlane₂ t` has constant complex
dimension `1` for all `t : ℝ`. -/
theorem finrank_constantRankInfPlane_inf (t : ℝ) :
    finrank ℂ
      (constantRankInfPlane₁ t ⊓ constantRankInfPlane₂ t : Submodule ℂ (Fin 3 → ℂ)) = 1 := by
  rw [constantRankInfPlane_inf_eq_span]
  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0

/-- **Positive witness**: `t ↦ constantRankInfPlane₁ t ⊓ constantRankInfPlane₂ t` is a genuine
`C^∞` rank-1 complex subbundle of `Bundle.Trivial ℝ (Fin 3 → ℂ)` with moving fibres. -/
theorem hasLocalContMDiffSubbundleFrames_constantRankInfPlane_inf :
    HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℝ) ∞ (Fin 3 → ℂ) (Fin 1)
      (E := Bundle.Trivial ℝ (Fin 3 → ℂ))
      (fun t ↦ constantRankInfPlane₁ t ⊓ constantRankInfPlane₂ t) :=
  hasLocalContMDiffSubbundleFrames_inf_of_finrank_eq
    hasLocalContMDiffSubbundleFrames_constantRankInfPlane₁
    hasLocalContMDiffSubbundleFrames_constantRankInfPlane₂ finrank_constantRankInfPlane_inf

/-- First rank-1 `C^∞` complex subbundle of `ℝ × (Fin 2 → ℂ)`, spanned at `t : ℝ` by `![1, 0]`. -/
def jumpingRankInfLine₁ (_t : ℝ) : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.span ℂ {![(1 : ℂ), 0]}

/-- Second rank-1 `C^∞` complex subbundle of `ℝ × (Fin 2 → ℂ)`, spanned at `t : ℝ` by `![1, t]`. -/
def jumpingRankInfLine₂ (t : ℝ) : Submodule ℂ (Fin 2 → ℂ) :=
  Submodule.span ℂ {![(1 : ℂ), (t : ℂ)]}

/-- `Manifold.jumpingRankInfLine₁` is a `C^∞` rank-1 complex subbundle of
`Bundle.Trivial ℝ (Fin 2 → ℂ)`. -/
theorem hasLocalContMDiffSubbundleFrames_jumpingRankInfLine₁ :
    HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℝ) ∞ (Fin 2 → ℂ) (Fin 1)
      (E := Bundle.Trivial ℝ (Fin 2 → ℂ)) jumpingRankInfLine₁ := by
  rw [hasLocalContMDiffSubbundleFrames_trivial_iff]
  exact fun x₀ ↦ ⟨univ, isOpen_univ, mem_univ x₀, fun _ _ ↦ ![(1 : ℂ), 0],
    ⟨fun _ ↦ contMDiff_const.contMDiffOn,
      fun {_} _ ↦ LinearIndependent.of_subsingleton 0 fun h ↦ by simpa using congrFun h 0,
      fun {_} _ ↦ by simp [jumpingRankInfLine₁]⟩⟩

/-- `Manifold.jumpingRankInfLine₂` is a `C^∞` rank-1 complex subbundle of
`Bundle.Trivial ℝ (Fin 2 → ℂ)`. -/
theorem hasLocalContMDiffSubbundleFrames_jumpingRankInfLine₂ :
    HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℝ) ∞ (Fin 2 → ℂ) (Fin 1)
      (E := Bundle.Trivial ℝ (Fin 2 → ℂ)) jumpingRankInfLine₂ := by
  rw [hasLocalContMDiffSubbundleFrames_trivial_iff]
  refine fun x₀ ↦ ⟨univ, isOpen_univ, mem_univ x₀, fun _ t ↦ ![(1 : ℂ), (t : ℂ)],
    ⟨fun _ ↦ (contMDiff_pi_module_iff.mpr fun j ↦ ?_).contMDiffOn,
      fun {_} _ ↦ LinearIndependent.of_subsingleton 0 fun h ↦ by simpa using congrFun h 0,
      fun {_} _ ↦ by simp [jumpingRankInfLine₂]⟩⟩
  fin_cases j
  · exact contMDiff_const
  · exact contMDiff_ofReal_complex

/-- At `t = 0`, `jumpingRankInfLine₁ 0 ⊓ jumpingRankInfLine₂ 0` has complex rank `1`. -/
theorem finrank_jumpingRankInfLine_inf_zero :
    finrank ℂ (jumpingRankInfLine₁ 0 ⊓ jumpingRankInfLine₂ 0 : Submodule ℂ (Fin 2 → ℂ)) = 1 := by
  have heq : jumpingRankInfLine₂ 0 = jumpingRankInfLine₁ 0 := by
    simp [jumpingRankInfLine₁, jumpingRankInfLine₂]
  rw [heq, inf_idem]
  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0

/-- For `t ≠ 0`, `jumpingRankInfLine₁ t` and `jumpingRankInfLine₂ t` intersect trivially. -/
theorem jumpingRankInfLine_inf_eq_bot_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    jumpingRankInfLine₁ t ⊓ jumpingRankInfLine₂ t = ⊥ := by
  rw [eq_bot_iff]; rintro v ⟨hv₁, hv₂⟩
  change v ∈ Submodule.span ℂ {![(1 : ℂ), 0]} at hv₁
  change v ∈ Submodule.span ℂ {![(1 : ℂ), (t : ℂ)]} at hv₂
  rw [Submodule.mem_span_singleton] at hv₁ hv₂
  obtain ⟨a, rfl⟩ := hv₁; obtain ⟨b, hb⟩ := hv₂
  have h0 := congrFun hb 0; have h1 := congrFun hb 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero] at h0 h1
  have hb0 : b = 0 := (mul_eq_zero.mp h1).resolve_right (Complex.ofReal_ne_zero.mpr ht)
  rw [← h0, hb0, zero_smul]; exact Submodule.zero_mem ⊥

/-- **Negative witness (sharpness of constant rank)**: the intersection
`t ↦ jumpingRankInfLine₁ t ⊓ jumpingRankInfLine₂ t` of two `C^∞` rank-1 complex subbundles over `ℝ`
admits no continuous local subbundle frames of any fixed finite rank `r`. -/
theorem not_hasLocalSubbundleFrames_jumpingRankInfLine_inf (r : ℕ) :
    ¬ HasLocalSubbundleFrames (Fin 2 → ℂ) (Fin r)
      (E := Bundle.Trivial ℝ (Fin 2 → ℂ))
      (fun t ↦ jumpingRankInfLine₁ t ⊓ jumpingRankInfLine₂ t) := by
  intro h
  have h0 := h.finrank_eq 0; have h1 := h.finrank_eq 1
  rw [finrank_jumpingRankInfLine_inf_zero, Fintype.card_fin] at h0
  rw [jumpingRankInfLine_inf_eq_bot_of_ne_zero one_ne_zero, finrank_bot, Fintype.card_fin] at h1
  omega

end Witnesses

end Manifold
