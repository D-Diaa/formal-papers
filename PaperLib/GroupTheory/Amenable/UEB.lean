module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Data.ZMod.Basic
public import TauCeti.GroupTheory.Amenable.Complex
public import TauCeti.GroupTheory.Amenable.FreeGroup
public import TauCeti.GroupTheory.Amenable.WeakStar

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Finite
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.Topology.Algebra.Group.UCB.CompRight
import TauCeti.Topology.Algebra.Group.UCB.Discrete

/-!
# Complex RUCB $C^*$-Algebra, UEB Topology, Samuel Compactification, and Topological Day Theorem

Functional-analytic and dynamical foundations on `TauCeti.ComplexUCB G` and `TauCeti.ComplexMean G`
for general topological groups `G`, following Pachl and Schneider–Thom: commutative unital
$C^*$-algebra `ComplexUCB G`, right-uniformly equicontinuous bounded sets (`ComplexUCB.IsRUEB`),
locally convex UEB topology (`ComplexUCB.uebTopology`), weak-$*$ compact state space `ComplexMean G`
and Samuel compactification `WeakDual.characterSpace ℂ (ComplexUCB G)`, extreme amenability
(`TauCeti.IsExtremelyAmenable`), and Schneider–Thom's Topological Day Theorem.

## Main declarations

- `TauCeti.isClosed_complexUCB`, `TauCeti.star_mem_complexUCB`,
  `TauCeti.ComplexUCB.instCommCStarAlgebra`, `TauCeti.ComplexUCB.rightTranslation`,
  `TauCeti.ComplexUCB.continuous_leftTranslation_apply`, `TauCeti.ComplexUCB.IsRUEB`,
  `TauCeti.ComplexUCB.pointwiseClosure`, `TauCeti.ComplexUCB.IsRUEB.subset`,
  `TauCeti.ComplexUCB.IsRUEB.union`, `TauCeti.ComplexUCB.IsRUEB.smul`,
  `TauCeti.ComplexUCB.IsRUEB.add`, `TauCeti.ComplexUCB.IsRUEB.convexHull`,
  `TauCeti.ComplexUCB.IsRUEB.closure_pointwise`, `TauCeti.ComplexUCB.IsRUEB.leftTranslation`,
  `TauCeti.ComplexUCB.IsRUEB.rightTranslation`
- `TauCeti.ComplexUCB.uebSeminorm`, `TauCeti.ComplexUCB.uebTopology`,
  `TauCeti.ComplexUCB.withSeminorms_uebTopology`,
  `TauCeti.ComplexUCB.locallyConvexSpace_uebTopology`,
  `TauCeti.ComplexUCB.normTopology_le_uebTopology`, `TauCeti.ComplexUCB.uebTopology_le_weakStar`
- `TauCeti.ComplexMean.toStrongDual`, `TauCeti.ComplexMean.toWeakDual`,
  `TauCeti.ComplexMean.instTopologicalSpace`, `TauCeti.Mean.complexMeanHomeomorph`,
  `TauCeti.ComplexMean.dirac`, `TauCeti.ComplexMean.smul`,
  `TauCeti.ComplexMean.isLeftInvariant_iff_forall_smul_eq`,
  `TauCeti.ComplexMean.subset_closure_convexHull_range_dirac`,
  `TauCeti.ComplexMean.closure_convexHull_range_dirac_eq`
- `TauCeti.ComplexUCB.diracCharacter`, `TauCeti.ComplexUCB.denseRange_diracCharacter`,
  `TauCeti.ComplexUCB.characterToComplexMean`,
  `TauCeti.ComplexUCB.isClosedEmbedding_characterToComplexMean`, `TauCeti.IsExtremelyAmenable`,
  `TauCeti.IsExtremelyAmenable.amenable`, `TauCeti.IsExtremelyAmenable.of_denseRange`,
  `TauCeti.Amenable.exists_finset_weights_dirac_uebSeminorm_lt`,
  `TauCeti.Amenable.exists_finset_weights_dirac_pos_on_uebSeminorm_lt`,
  `TauCeti.amenable_iff_forall_rueb_exists_uebSeminorm_lt`,
  `TauCeti.amenable_iff_forall_rueb_exists_convexHull_dirac`,
  `TauCeti.ComplexMean.tendsto_uebSeminorm_smul_sub_iff_of_dense`
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Function Set Topology
open scoped BoundedContinuousFunction ComplexOrder NNReal Pointwise

namespace TauCeti

section CStarAndTranslations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The subalgebra `complexUCB G` is norm-closed in `G →ᵇ ℂ`. -/
theorem isClosed_complexUCB : IsClosed (complexUCB G : Set (G →ᵇ ℂ)) := by
  refine isClosed_of_closure_subset fun f hf ↦ mem_complexUCB_iff.2 fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  filter_upwards [mem_complexUCB_iff.1 hg (ε / 3) (by positivity)] with u hu x
  simp only [← dist_eq_norm] at hu ⊢
  calc dist (f (u * x)) (f x)
      ≤ dist (f (u * x)) (g (u * x)) + dist (g (u * x)) (g x) + dist (g x) (f x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add
        ((BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hfg) (hu x))
        ((BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (by rwa [dist_comm]))
    _ = ε := by ring

/-- Pointwise complex conjugation preserves `complexUCB G`. -/
theorem star_mem_complexUCB {f : G →ᵇ ℂ} (hf : f ∈ complexUCB G) : star f ∈ complexUCB G := by
  rw [mem_complexUCB_iff] at hf ⊢
  exact fun ε hε ↦ (hf ε hε).mono fun u hu x ↦ by
    simpa only [BoundedContinuousFunction.star_apply, ← star_sub, norm_star] using hu x

/-- Right translation `x ↦ f (x * g)` preserves `complexUCB G`. -/
theorem compContinuous_mulRight_mem_complexUCB {f : G →ᵇ ℂ} (hf : f ∈ complexUCB G) (g : G) :
    f.compContinuous (ContinuousMap.mulRight g) ∈ complexUCB G := by
  rw [complexUCB_eq_ucbSubalgebra] at hf ⊢
  exact compContinuous_mulRight_mem_ucbSubalgebra hf g

namespace ComplexUCB

/-- `ComplexUCB G` is nontrivial since `1` and `0` disagree at `1 : G`. -/
instance instNontrivial : Nontrivial (ComplexUCB G) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun f : ComplexUCB G ↦ (f : G →ᵇ ℂ) 1) h)⟩⟩

/-- `ComplexUCB G` is a complex Banach space under the supremum norm. -/
instance instCompleteSpace : CompleteSpace (ComplexUCB G) := isClosed_complexUCB.completeSpace_coe

/-- Pointwise complex conjugation makes `ComplexUCB G` a `⋆`-ring. -/
instance instStarRing : StarRing (ComplexUCB G) where
  star f := ⟨star (f : G →ᵇ ℂ), star_mem_complexUCB f.2⟩
  star_involutive f := Subtype.ext (star_star (f : G →ᵇ ℂ))
  star_mul f g := Subtype.ext (star_mul (f : G →ᵇ ℂ) (g : G →ᵇ ℂ))
  star_add f g := Subtype.ext (star_add (f : G →ᵇ ℂ) (g : G →ᵇ ℂ))

@[simp, norm_cast]
theorem coe_star (f : ComplexUCB G) : ((star f : ComplexUCB G) : G →ᵇ ℂ) = star (f : G →ᵇ ℂ) := rfl
@[simp, grind =]
theorem star_apply (f : ComplexUCB G) (x : G) : (star f : G →ᵇ ℂ) x = star ((f : G →ᵇ ℂ) x) := rfl

/-- Pointwise complex conjugation on `ComplexUCB G` is conjugate-linear over `ℂ`. -/
instance instStarModule : StarModule ℂ (ComplexUCB G) where
  star_smul c f := Subtype.ext (star_smul c (f : G →ᵇ ℂ))

/-- Pointwise complex conjugation on `ComplexUCB G` is isometric for the supremum norm. -/
instance instNormedStarGroup : NormedStarGroup (ComplexUCB G) where
  norm_star_le f := (norm_star (f : G →ᵇ ℂ)).le

/-- `ComplexUCB G` satisfies the $C^*$-identity `‖star f * f‖ = ‖f‖ ^ 2`. -/
instance instCStarRing : CStarRing (ComplexUCB G) where
  norm_mul_self_le f := (CStarRing.norm_star_mul_self (x := (f : G →ᵇ ℂ))).symm.le

/-- `ComplexUCB G` is a unital complex $C^*$-algebra. -/
instance instCStarAlgebra : CStarAlgebra (ComplexUCB G) where

/-- `ComplexUCB G` is a commutative unital complex $C^*$-algebra. -/
instance instCommCStarAlgebra : CommCStarAlgebra (ComplexUCB G) where

example : (inferInstance : CommCStarAlgebra (ComplexUCB G)).toNormedCommRing =
    inferInstanceAs (NormedCommRing (ComplexUCB G)) := rfl
example : (inferInstance : CStarAlgebra (ComplexUCB G)).toNormedAlgebra =
    inferInstanceAs (NormedAlgebra ℂ (ComplexUCB G)) := rfl

@[simp] theorem star_ofReal (f : UCB G) : star (ofReal f) = ofReal f := ext fun _ ↦ by simp
@[simp] theorem re_star (f : ComplexUCB G) : re (star f) = re f := UCB.ext fun _ ↦ by simp
@[simp] theorem im_star (f : ComplexUCB G) : im (star f) = -im f := UCB.ext fun _ ↦ by simp

/-- Right translation `g ↦ R_g`, where `(R_g f)(x) = f (x * g)`, as a group homomorphism from `G`
to the complex linear isometry equivalences of `ComplexUCB G`. -/
def rightTranslation : G →* (ComplexUCB G ≃ₗᵢ[ℂ] ComplexUCB G) where
  toFun g := BoundedContinuousFunction.compContinuousₗᵢ (complexUCB G) (ContinuousMap.mulRight g)
    (ContinuousMap.mulRight g⁻¹) (by simp) (by simp)
    (fun _ hf ↦ compContinuous_mulRight_mem_complexUCB hf _)
    (fun _ hf ↦ compContinuous_mulRight_mem_complexUCB hf _)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

theorem coe_leftTranslation (g : G) (f : ComplexUCB G) :
    (leftTranslation g f : G →ᵇ ℂ) = (f : G →ᵇ ℂ).compContinuous (ContinuousMap.mulLeft g⁻¹) := by
  ext x; simp
theorem coe_rightTranslation (g : G) (f : ComplexUCB G) :
    (rightTranslation g f : G →ᵇ ℂ) = (f : G →ᵇ ℂ).compContinuous (ContinuousMap.mulRight g) :=
  BoundedContinuousFunction.compContinuousₗᵢ_apply ..
@[simp, grind =] theorem rightTranslation_apply (g : G) (f : ComplexUCB G) (x : G) :
    (rightTranslation g f : G →ᵇ ℂ) x = (f : G →ᵇ ℂ) (x * g) :=
  DFunLike.congr_fun (coe_rightTranslation g f) x
@[simp] theorem leftTranslation_apply_one (g : G) : leftTranslation g (1 : ComplexUCB G) = 1 :=
  ext fun _ ↦ by simp
@[simp] theorem leftTranslation_mul (g : G) (f₁ f₂ : ComplexUCB G) :
    leftTranslation g (f₁ * f₂) = leftTranslation g f₁ * leftTranslation g f₂ := ext fun _ ↦ by simp
@[simp] theorem leftTranslation_star (g : G) (f : ComplexUCB G) :
    leftTranslation g (star f) = star (leftTranslation g f) := ext fun _ ↦ by simp
@[simp] theorem rightTranslation_apply_one (g : G) : rightTranslation g (1 : ComplexUCB G) = 1 :=
  ext fun _ ↦ by simp
@[simp] theorem rightTranslation_mul (g : G) (f₁ f₂ : ComplexUCB G) :
    rightTranslation g (f₁ * f₂) = rightTranslation g f₁ * rightTranslation g f₂ :=
  ext fun _ ↦ by simp
@[simp] theorem rightTranslation_star (g : G) (f : ComplexUCB G) :
    rightTranslation g (star f) = star (rightTranslation g f) := ext fun _ ↦ by simp
@[simp] theorem re_rightTranslation (g : G) (f : ComplexUCB G) :
    re (rightTranslation g f) = UCB.rightTranslation g (re f) := UCB.ext fun _ ↦ by simp
@[simp] theorem im_rightTranslation (g : G) (f : ComplexUCB G) :
    im (rightTranslation g f) = UCB.rightTranslation g (im f) := UCB.ext fun _ ↦ by simp
@[simp] theorem rightTranslation_ofReal (g : G) (f : UCB G) :
    rightTranslation g (ofReal f) = ofReal (UCB.rightTranslation g f) := ext fun _ ↦ by simp

/-- Left and right translations of `ComplexUCB G` commute. -/
theorem commute_leftTranslation_rightTranslation (g h : G) :
    Commute (leftTranslation g) (rightTranslation h) := by ext; simp [mul_assoc]

/-- Left translates `L_u f` of `f : ComplexUCB G` converge to `f` in supremum norm as `u → 1`. -/
theorem tendsto_leftTranslation_apply_nhds_one (f : ComplexUCB G) :
    Tendsto (fun u : G ↦ leftTranslation u f) (𝓝 1) (𝓝 f) := by
  simp only [tendsto_subtype_rng, coe_leftTranslation]
  exact (mem_complexUCB_iff_tendsto.1 f.2).comp (by simpa using tendsto_inv (1 : G))

/-- For each fixed `f : ComplexUCB G`, the left-translation orbit `g ↦ L_g f` is norm-continuous. -/
theorem continuous_leftTranslation_apply (f : ComplexUCB G) :
    Continuous fun g : G ↦ leftTranslation g f := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  have h₁ : Tendsto (fun g : G ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa using (continuous_const_mul g₀⁻¹).tendsto g₀
  exact (((leftTranslation g₀).continuous.tendsto f).comp
    ((tendsto_leftTranslation_apply_nhds_one f).comp h₁)).congr fun g ↦ by ext; simp

/-! ### The RUEB bornology on `ComplexUCB G` -/

/-- A subset `H ⊆ ComplexUCB G` is *right-uniformly equicontinuous and bounded* (`IsRUEB`) if `H`
is norm-bounded and `f (u * x)` is uniformly close to `f x` across `f ∈ H` and `x ∈ G` near `1`. -/
def IsRUEB (H : Set (ComplexUCB G)) : Prop :=
  Bornology.IsBounded H ∧
    ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ f ∈ H, ∀ x : G, ‖(f : G →ᵇ ℂ) (u * x) - (f : G →ᵇ ℂ) x‖ < ε

theorem isRUEB_def (H : Set (ComplexUCB G)) :
    IsRUEB H = (Bornology.IsBounded H ∧
      ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ f ∈ H, ∀ x : G, ‖(f : G →ᵇ ℂ) (u * x) - (f : G →ᵇ ℂ) x‖ < ε) :=
  rfl
@[grind =] theorem isRUEB_iff {H : Set (ComplexUCB G)} :
    IsRUEB H ↔ Bornology.IsBounded H ∧
      ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ f ∈ H, ∀ x : G, ‖(f : G →ᵇ ℂ) (u * x) - (f : G →ᵇ ℂ) x‖ < ε :=
  Iff.rfl
theorem IsRUEB.isBounded {H : Set (ComplexUCB G)} (hH : IsRUEB H) : Bornology.IsBounded H := hH.1
theorem IsRUEB.eventually_norm_sub_lt {H : Set (ComplexUCB G)} (hH : IsRUEB H) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ f ∈ H, ∀ x : G, ‖(f : G →ᵇ ℂ) (u * x) - (f : G →ᵇ ℂ) x‖ < ε :=
  hH.2 ε hε

/-- Every RUEB set admits a nonnegative uniform supremum-norm bound. -/
theorem IsRUEB.exists_nonneg_norm_le {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ H, ‖f‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH.isBounded
  exact ⟨max C 0, le_max_right _ _, fun f hf ↦ (hC f hf).trans (le_max_left _ _)⟩

/-- Equivalence of `IsRUEB` with `x * y⁻¹ ∈ U → ‖f x - f y‖ ≤ ε` on a neighborhood of `1 : G`. -/
theorem isRUEB_iff_nhds_one_mul_inv {H : Set (ComplexUCB G)} :
    IsRUEB H ↔ Bornology.IsBounded H ∧ ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G),
      ∀ f ∈ H, ∀ x y : G, x * y⁻¹ ∈ U → ‖(f : G →ᵇ ℂ) x - (f : G →ᵇ ℂ) y‖ ≤ ε := by
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ⟨_, h ε hε, fun f hf x y hxy ↦ ?_⟩, fun h ε hε ↦ ?_⟩
  · exact (inv_mul_cancel_right x y ▸ hxy f hf y).le
  · obtain ⟨U, hU, hUspec⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [hU] with u hu f hf x
    exact (hUspec f hf (u * x) x (by rwa [mul_inv_cancel_right])).trans_lt (half_lt_self hε)

/-- Equivalence of `IsRUEB` with uniform norm equicontinuity of `u ↦ L_u f` at `1 : G`. -/
theorem isRUEB_iff_eventually_norm_leftTranslation_sub_lt {H : Set (ComplexUCB G)} :
    IsRUEB H ↔ Bornology.IsBounded H ∧
      ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ f ∈ H, ‖leftTranslation u f - f‖ < ε := by
  have hinv : Tendsto (fun u : G ↦ u⁻¹) (𝓝 1) (𝓝 1) := by simpa using tendsto_inv (1 : G)
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [hinv.eventually (h (ε / 2) (half_pos hε))] with u hu f hf
    rw [AddSubgroupClass.coe_norm]
    exact ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun x ↦ by
      simpa [-map_inv] using (hu f hf x).le).trans_lt (half_lt_self hε)
  · filter_upwards [hinv.eventually (h ε hε)] with u hu f hf x
    have hx := BoundedContinuousFunction.norm_coe_le_norm (leftTranslation u⁻¹ f - f : G →ᵇ ℂ) x
    exact (le_of_eq_of_le (by simp [-map_inv]) hx).trans_lt (hu f hf)

@[simp] theorem isRUEB_empty : IsRUEB (∅ : Set (ComplexUCB G)) :=
  ⟨Bornology.isBounded_empty, fun _ _ ↦ .of_forall fun _ _ hf ↦ False.elim hf⟩
@[simp] theorem isRUEB_singleton (f : ComplexUCB G) : IsRUEB ({f} : Set (ComplexUCB G)) :=
  ⟨Bornology.isBounded_singleton, fun ε hε ↦ (mem_complexUCB_iff.1 f.2 ε hε).mono fun _ hu _ hg x ↦
    mem_singleton_iff.1 hg ▸ hu x⟩

/-- Any subset of an RUEB set is RUEB. -/
theorem IsRUEB.subset {H₁ H₂ : Set (ComplexUCB G)} (hsub : H₁ ⊆ H₂) (hH₂ : IsRUEB H₂) :
    IsRUEB H₁ :=
  ⟨hH₂.1.subset hsub, fun ε hε ↦ (hH₂.2 ε hε).mono fun _ hu f hf ↦ hu f (hsub hf)⟩

/-- The union of two RUEB sets is RUEB. -/
theorem IsRUEB.union {H₁ H₂ : Set (ComplexUCB G)} (h₁ : IsRUEB H₁) (h₂ : IsRUEB H₂) :
    IsRUEB (H₁ ∪ H₂) := by
  refine ⟨h₁.1.union h₂.1, fun ε hε ↦ ?_⟩
  filter_upwards [h₁.2 ε hε, h₂.2 ε hε] with u hu₁ hu₂ f hf x
  exact hf.elim (fun h ↦ hu₁ f h x) (fun h ↦ hu₂ f h x)

@[simp] theorem isRUEB_union {H₁ H₂ : Set (ComplexUCB G)} :
    IsRUEB (H₁ ∪ H₂) ↔ IsRUEB H₁ ∧ IsRUEB H₂ :=
  ⟨fun h ↦ ⟨h.subset subset_union_left, h.subset subset_union_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.union h₂⟩

/-- Every finite subset of `ComplexUCB G` is RUEB. -/
theorem _root_.Set.Finite.isRUEB {H : Set (ComplexUCB G)} (hH : H.Finite) : IsRUEB H := by
  classical
  rw [← hH.coe_toFinset]
  exact Finset.induction_on hH.toFinset (by simp) fun a s _ ih ↦ by
    rw [Finset.coe_insert, Set.insert_eq]; exact (isRUEB_singleton a).union ih

/-- Scalar multiples of an RUEB set are RUEB. -/
theorem IsRUEB.smul {H : Set (ComplexUCB G)} (hH : IsRUEB H) (c : ℂ) : IsRUEB (c • H) := by
  refine ⟨hH.1.smul₀ c, fun ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · refine .of_forall ?_; rintro _ _ ⟨g, -, rfl⟩ _; simpa [hc] using hε
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    filter_upwards [hH.2 (ε / ‖c‖) (div_pos hε hcpos)] with u hu
    rintro _ ⟨g, hg, rfl⟩ x
    have hsub : ((c • g : ComplexUCB G) : G →ᵇ ℂ) (u * x) - ((c • g : ComplexUCB G) : G →ᵇ ℂ) x =
        c * ((g : G →ᵇ ℂ) (u * x) - (g : G →ᵇ ℂ) x) := by simp [mul_sub]
    rw [hsub, norm_mul]; exact (lt_div_iff₀' hcpos).1 (hu g hg x)

/-- Pointwise Minkowski sums of RUEB sets are RUEB. -/
theorem IsRUEB.add {H₁ H₂ : Set (ComplexUCB G)} (h₁ : IsRUEB H₁) (h₂ : IsRUEB H₂) :
    IsRUEB (H₁ + H₂) := by
  refine ⟨h₁.1.add h₂.1, fun ε hε ↦ ?_⟩
  filter_upwards [h₁.2 (ε / 2) (half_pos hε), h₂.2 (ε / 2) (half_pos hε)] with u hu₁ hu₂ f hf x
  rcases Set.mem_add.1 hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  have hrearr : ((f₁ + f₂ : ComplexUCB G) : G →ᵇ ℂ) (u * x) -
      ((f₁ + f₂ : ComplexUCB G) : G →ᵇ ℂ) x =
      ((f₁ : G →ᵇ ℂ) (u * x) - (f₁ : G →ᵇ ℂ) x) + ((f₂ : G →ᵇ ℂ) (u * x) - (f₂ : G →ᵇ ℂ) x) := by
    simp [add_sub_add_comm]
  rw [hrearr]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hu₁ f₁ hf₁ x) (hu₂ f₂ hf₂ x)).trans_eq
    (add_halves ε))

/-- The real convex hull of an RUEB set is RUEB. -/
theorem IsRUEB.convexHull {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    IsRUEB (_root_.convexHull ℝ H) := by
  obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
  have hball : _root_.convexHull ℝ H ⊆ Metric.closedBall 0 C :=
    convexHull_min (fun f hf ↦ by simpa using hC f hf) (convex_closedBall 0 C)
  refine ⟨Metric.isBounded_closedBall.subset hball, fun ε hε ↦ ?_⟩
  filter_upwards [hH.2 (ε / 2) (half_pos hε)] with u hu f hf x
  let S : Set (ComplexUCB G) :=
    {g : ComplexUCB G | ∀ y : G, ‖(g : G →ᵇ ℂ) (u * y) - (g : G →ᵇ ℂ) y‖ ≤ ε / 2}
  have hSconv : Convex ℝ S := fun g₁ hg₁ g₂ hg₂ a b ha hb hab y ↦ by
    have hlin : ((a • g₁ + b • g₂ : ComplexUCB G) : G →ᵇ ℂ) (u * y) -
        ((a • g₁ + b • g₂ : ComplexUCB G) : G →ᵇ ℂ) y =
        a • ((g₁ : G →ᵇ ℂ) (u * y) - (g₁ : G →ᵇ ℂ) y) +
          b • ((g₂ : G →ᵇ ℂ) (u * y) - (g₂ : G →ᵇ ℂ) y) := by simp [smul_sub, add_sub_add_comm]
    rw [hlin]
    exact (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith [hg₁ y, hg₂ y]
  have hsub : H ⊆ S := fun g hg y ↦ (hu g hg y).le
  exact (convexHull_min hsub hSconv hf x).trans_lt (half_lt_self hε)

/-- The pointwise closure of `H ⊆ ComplexUCB G` inside `ComplexUCB G`, consisting of elements whose
underlying function `G → ℂ` lies in the product-topology closure of `H`. -/
def pointwiseClosure (H : Set (ComplexUCB G)) : Set (ComplexUCB G) :=
  {f : ComplexUCB G |
    (⇑(f : G →ᵇ ℂ) : G → ℂ) ∈ closure ((fun g : ComplexUCB G ↦ (⇑(g : G →ᵇ ℂ) : G → ℂ)) '' H)}

theorem pointwiseClosure_def (H : Set (ComplexUCB G)) :
    pointwiseClosure H = {f : ComplexUCB G |
      (⇑(f : G →ᵇ ℂ) : G → ℂ) ∈ closure ((fun g : ComplexUCB G ↦ (⇑(g : G →ᵇ ℂ) : G → ℂ)) '' H)} :=
  rfl
@[simp, grind =] theorem mem_pointwiseClosure_iff {H : Set (ComplexUCB G)} {f : ComplexUCB G} :
    f ∈ pointwiseClosure H ↔
      (⇑(f : G →ᵇ ℂ) : G → ℂ) ∈ closure ((fun g : ComplexUCB G ↦ (⇑(g : G →ᵇ ℂ) : G → ℂ)) '' H) :=
  Iff.rfl

/-- The pointwise closure of an RUEB set in `ComplexUCB G` is again RUEB. -/
theorem IsRUEB.closure_pointwise {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    IsRUEB (pointwiseClosure H) := by
  obtain ⟨C, hC0, hC⟩ := hH.exists_nonneg_norm_le
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨C, fun f hf ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · rw [AddSubgroupClass.coe_norm]
    refine (BoundedContinuousFunction.norm_le hC0).2 fun x ↦ ?_
    have hcl : IsClosed {F : G → ℂ | ‖F x‖ ≤ C} :=
      isClosed_le (continuous_norm.comp (continuous_apply x)) continuous_const
    exact closure_minimal
      (by rintro _ ⟨g, hg, rfl⟩; exact ((g : G →ᵇ ℂ).norm_coe_le_norm x).trans (hC g hg)) hcl hf
  · filter_upwards [hH.2 (ε / 2) (half_pos hε)] with u hu f hf x
    have hcl : IsClosed {F : G → ℂ | ‖F (u * x) - F x‖ ≤ ε / 2} :=
      isClosed_le (continuous_norm.comp ((continuous_apply (u * x)).sub (continuous_apply x)))
        continuous_const
    exact (closure_minimal (by rintro _ ⟨g, hg, rfl⟩; exact (hu g hg x).le) hcl hf).trans_lt
      (half_lt_self hε)

/-- The supremum-norm closure of an RUEB set in `ComplexUCB G` is RUEB. -/
theorem IsRUEB.closure {H : Set (ComplexUCB G)} (hH : IsRUEB H) : IsRUEB (closure H) := by
  have hcont : Continuous (fun g : ComplexUCB G ↦ (⇑(g : G →ᵇ ℂ) : G → ℂ)) :=
    continuous_pi fun x ↦
      (BoundedContinuousFunction.evalCLM ℂ x).continuous.comp continuous_subtype_val
  exact hH.closure_pointwise.subset fun f hf ↦ image_closure_subset_closure_image hcont ⟨f, hf, rfl⟩

private theorem IsRUEB.image_of_norm_le {H : Set (ComplexUCB G)} (hH : IsRUEB H)
    (T : ComplexUCB G → ComplexUCB G) (hT_norm : ∀ f, ‖T f‖ ≤ ‖f‖)
    (hT_sub : ∀ f u x, ‖(T f : G →ᵇ ℂ) (u * x) - (T f : G →ᵇ ℂ) x‖ ≤
      ‖(f : G →ᵇ ℂ) (u * x) - (f : G →ᵇ ℂ) x‖) : IsRUEB (T '' H) := by
  obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩, fun ε hε ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact (hT_norm f).trans (hC f hf)
  · filter_upwards [hH.2 ε hε] with u hu
    rintro _ ⟨f, hf, rfl⟩ x; exact (hT_sub f u x).trans_lt (hu f hf x)

/-- Pointwise complex conjugation preserves RUEB sets. -/
theorem IsRUEB.star {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    IsRUEB ((Star.star : ComplexUCB G → ComplexUCB G) '' H) :=
  hH.image_of_norm_le _ (fun f ↦ (norm_star f).le) fun f u x ↦ by
    change ‖Star.star ((f : G →ᵇ ℂ) (u * x)) - Star.star ((f : G →ᵇ ℂ) x)‖ ≤ _
    rw [← star_sub, norm_star]

/-- Projecting an RUEB set to real parts preserves RUEB. -/
theorem IsRUEB.ofReal_re_image {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    IsRUEB ((fun f : ComplexUCB G ↦ ofReal (re f)) '' H) :=
  hH.image_of_norm_le _ (fun f ↦ by rw [norm_ofReal]; exact norm_re_le f) fun f u x ↦ by
    simp only [ofReal_apply, re_apply, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← sub_re]
    exact abs_re_le_norm _

/-- Projecting an RUEB set to imaginary parts preserves RUEB. -/
theorem IsRUEB.ofReal_im_image {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    IsRUEB ((fun f : ComplexUCB G ↦ ofReal (im f)) '' H) :=
  hH.image_of_norm_le _ (fun f ↦ by rw [norm_ofReal]; exact norm_im_le f) fun f u x ↦ by
    simp only [ofReal_apply, im_apply, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← sub_im]
    exact abs_im_le_norm _

/-- Left translation by any `g : G` preserves RUEB sets. -/
theorem IsRUEB.leftTranslation {H : Set (ComplexUCB G)} (hH : IsRUEB H) (g : G) :
    IsRUEB (leftTranslation g '' H) := by
  obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
  have hconj : Tendsto (fun u : G ↦ g⁻¹ * u * g) (𝓝 1) (𝓝 1) := by
    simpa using ((continuous_const_mul g⁻¹).mul_const g).tendsto (1 : G)
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨f, hf, rfl⟩; simpa using hC f hf⟩,
    fun ε hε ↦ ?_⟩
  filter_upwards [hconj.eventually (hH.2 ε hε)] with u hu
  rintro _ ⟨f, hf, rfl⟩ x; simpa [mul_assoc] using hu f hf (g⁻¹ * x)

/-- Right translation by any `g : G` preserves RUEB sets. -/
theorem IsRUEB.rightTranslation {H : Set (ComplexUCB G)} (hH : IsRUEB H) (g : G) :
    IsRUEB (rightTranslation g '' H) := by
  obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨f, hf, rfl⟩; simpa using hC f hf⟩,
    fun ε hε ↦ ?_⟩
  filter_upwards [hH.2 ε hε] with u hu
  rintro _ ⟨f, hf, rfl⟩ x; simpa [mul_assoc] using hu f hf (x * g)

/-! ### UEB seminorms and locally convex UEB topology on `StrongDual ℂ (ComplexUCB G)` -/

/-- Evaluation seminorm `μ ↦ ‖μ f‖` on `StrongDual ℂ (ComplexUCB G)` at `f : ComplexUCB G`. -/
def evalDualSeminorm (f : ComplexUCB G) : Seminorm ℂ (StrongDual ℂ (ComplexUCB G)) :=
  (normSeminorm ℂ ℂ).comp (ContinuousLinearMap.apply ℂ ℂ f).toLinearMap

@[simp] theorem evalDualSeminorm_apply (f : ComplexUCB G) (μ : StrongDual ℂ (ComplexUCB G)) :
    evalDualSeminorm f μ = ‖μ f‖ := rfl

private theorem bddAbove_image_evalDualSeminorm {H : Set (ComplexUCB G)} (hH : IsRUEB H) :
    BddAbove (evalDualSeminorm '' H) := by
  obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
  refine Seminorm.bddAbove_iff.2 ⟨fun μ ↦ ‖μ‖ * C, ?_⟩
  rintro _ ⟨q, ⟨f, hf, rfl⟩, rfl⟩ μ
  exact (μ.le_opNorm f).trans (mul_le_mul_of_nonneg_left (hC f hf) (norm_nonneg μ))

/-- The UEB seminorm `p_H(μ) = sup_{f ∈ H} ‖μ f‖` on `StrongDual ℂ (ComplexUCB G)` (`p_∅ = 0`). -/
def uebSeminorm (H : Set (ComplexUCB G)) : Seminorm ℂ (StrongDual ℂ (ComplexUCB G)) :=
  sSup (evalDualSeminorm '' H)
theorem uebSeminorm_def (H : Set (ComplexUCB G)) :
    uebSeminorm H = sSup (evalDualSeminorm '' H) := rfl
@[simp] theorem uebSeminorm_empty : uebSeminorm (∅ : Set (ComplexUCB G)) = 0 := by
  rw [uebSeminorm, Set.image_empty, Seminorm.sSup_empty]; rfl
private theorem bddAbove_range_norm_apply {H : Set (ComplexUCB G)} (hH : IsRUEB H)
    (μ : StrongDual ℂ (ComplexUCB G)) : BddAbove (range fun g : H ↦ ‖μ g.1‖) := by
  obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
  exact ⟨‖μ‖ * C, by
    rintro _ ⟨g, rfl⟩
    exact (μ.le_opNorm g.1).trans (mul_le_mul_of_nonneg_left (hC g.1 g.2) (norm_nonneg μ))⟩

/-- Pointwise evaluation of `uebSeminorm H` on an RUEB set `H` as an indexed supremum. -/
theorem uebSeminorm_apply {H : Set (ComplexUCB G)} (hH : IsRUEB H)
    (μ : StrongDual ℂ (ComplexUCB G)) : uebSeminorm H μ = ⨆ f : H, ‖μ f.1‖ := by
  by_cases hne : H.Nonempty
  · have : Nonempty H := hne.coe_sort
    have : Nonempty ↥(evalDualSeminorm '' H) := (hne.image evalDualSeminorm).coe_sort
    obtain ⟨C, _, hC⟩ := hH.exists_nonneg_norm_le
    rw [uebSeminorm, Seminorm.sSup_apply (bddAbove_image_evalDualSeminorm hH)]
    have hbdd₂ : BddAbove (range fun p : ↥(evalDualSeminorm '' H) ↦ p.1 μ) := ⟨‖μ‖ * C, by
      rintro _ ⟨⟨_, ⟨g, hg, rfl⟩⟩, rfl⟩
      exact (μ.le_opNorm g).trans (mul_le_mul_of_nonneg_left (hC g hg) (norm_nonneg μ))⟩
    refine le_antisymm (ciSup_le fun p ↦ ?_)
      (ciSup_le fun f ↦ le_ciSup hbdd₂ ⟨evalDualSeminorm f.1, ⟨f.1, f.2, rfl⟩⟩)
    rcases p.2 with ⟨f, hf, hfp⟩
    exact le_of_eq_of_le (by rw [← hfp]; rfl) (le_ciSup (bddAbove_range_norm_apply hH μ) ⟨f, hf⟩)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, uebSeminorm_empty]
    have : IsEmpty ↥(∅ : Set (ComplexUCB G)) := inferInstance
    simp

theorem apply_le_uebSeminorm {H : Set (ComplexUCB G)} (hH : IsRUEB H)
    (μ : StrongDual ℂ (ComplexUCB G)) {f : ComplexUCB G} (hf : f ∈ H) :
    ‖μ f‖ ≤ uebSeminorm H μ := by
  have : Nonempty H := ⟨⟨f, hf⟩⟩
  rw [uebSeminorm_apply hH]; exact le_ciSup (bddAbove_range_norm_apply hH μ) ⟨f, hf⟩

/-- Characterization of `uebSeminorm H μ ≤ r` (`0 ≤ r`) on an RUEB set `H`. -/
theorem uebSeminorm_le_iff {H : Set (ComplexUCB G)} (hH : IsRUEB H)
    {μ : StrongDual ℂ (ComplexUCB G)} {r : ℝ} (hr : 0 ≤ r) :
    uebSeminorm H μ ≤ r ↔ ∀ f ∈ H, ‖μ f‖ ≤ r := by
  refine ⟨fun h f hf ↦ (apply_le_uebSeminorm hH μ hf).trans h, fun h ↦ ?_⟩
  by_cases hne : H.Nonempty
  · have : Nonempty H := hne.coe_sort; rw [uebSeminorm_apply hH]; exact ciSup_le fun f ↦ h f.1 f.2
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, uebSeminorm_empty]; exact hr

theorem norm_apply_lt_of_uebSeminorm_lt {H : Set (ComplexUCB G)} (hH : IsRUEB H)
    {μ : StrongDual ℂ (ComplexUCB G)} {ε : ℝ} (h : uebSeminorm H μ < ε) {f : ComplexUCB G}
    (hf : f ∈ H) : ‖μ f‖ < ε := (apply_le_uebSeminorm hH μ hf).trans_lt h
@[simp] theorem uebSeminorm_singleton_apply (f : ComplexUCB G) (μ : StrongDual ℂ (ComplexUCB G)) :
    uebSeminorm {f} μ = ‖μ f‖ :=
  le_antisymm ((uebSeminorm_le_iff (isRUEB_singleton f) (norm_nonneg _)).2 fun g hg ↦ by
    rcases mem_singleton_iff.1 hg with rfl; exact le_rfl)
    (apply_le_uebSeminorm (isRUEB_singleton f) μ rfl)
theorem uebSeminorm_mono {H₁ H₂ : Set (ComplexUCB G)} (h₁ : IsRUEB H₁) (h₂ : IsRUEB H₂)
    (hsub : H₁ ⊆ H₂) : uebSeminorm H₁ ≤ uebSeminorm H₂ :=
  fun μ ↦ (uebSeminorm_le_iff h₁ (apply_nonneg _ _)).2 fun _ hf ↦
    apply_le_uebSeminorm h₂ μ (hsub hf)

/-- The UEB seminorm of a union of two RUEB sets is the supremum of their seminorms. -/
theorem uebSeminorm_union {H₁ H₂ : Set (ComplexUCB G)} (h₁ : IsRUEB H₁) (h₂ : IsRUEB H₂) :
    uebSeminorm (H₁ ∪ H₂) = uebSeminorm H₁ ⊔ uebSeminorm H₂ := by
  ext μ
  refine le_antisymm ?_ (sup_le (uebSeminorm_mono h₁ (h₁.union h₂) subset_union_left μ)
    (uebSeminorm_mono h₂ (h₁.union h₂) subset_union_right μ))
  exact (uebSeminorm_le_iff (h₁.union h₂) (apply_nonneg _ _)).2 fun f hf ↦ hf.elim
    (fun h ↦ (apply_le_uebSeminorm h₁ μ h).trans (le_max_left _ _))
    (fun h ↦ (apply_le_uebSeminorm h₂ μ h).trans (le_max_right _ _))

/-- Operator-norm bound `uebSeminorm H μ ≤ C * ‖μ‖` when `‖f‖ ≤ C` on `H` (`0 ≤ C`). -/
theorem uebSeminorm_le_mul_norm {H : Set (ComplexUCB G)} (hH : IsRUEB H) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f ∈ H, ‖f‖ ≤ C) (μ : StrongDual ℂ (ComplexUCB G)) : uebSeminorm H μ ≤ C * ‖μ‖ :=
  (uebSeminorm_le_iff hH (mul_nonneg hC0 (norm_nonneg μ))).2 fun f hf ↦
    (μ.le_opNorm f).trans ((mul_le_mul_of_nonneg_left (hC f hf) (norm_nonneg μ)).trans_eq
      (mul_comm _ _))

variable (G) in
/-- The family of UEB seminorms on `StrongDual ℂ (ComplexUCB G)` indexed by `{H // IsRUEB H}`. -/
def uebSeminormFamily :
    SeminormFamily ℂ (StrongDual ℂ (ComplexUCB G)) {H : Set (ComplexUCB G) // IsRUEB H} :=
  fun H ↦ uebSeminorm H.1
@[simp] theorem uebSeminormFamily_apply (H : {H : Set (ComplexUCB G) // IsRUEB H}) :
    uebSeminormFamily G H = uebSeminorm H.1 := rfl

variable (G) in
/-- The locally convex UEB topology `τ_UEB` on `StrongDual ℂ (ComplexUCB G)` of uniform
convergence on RUEB subsets of `ComplexUCB G`. -/
@[instance_reducible]
def uebTopology : TopologicalSpace (StrongDual ℂ (ComplexUCB G)) :=
  (uebSeminormFamily G).moduleFilterBasis.topology
theorem uebTopology_def : uebTopology G = (uebSeminormFamily G).moduleFilterBasis.topology := rfl

/-- `uebTopology G` is generated by `uebSeminormFamily G` (`WithSeminorms`). -/
theorem withSeminorms_uebTopology :
    @WithSeminorms ℂ (StrongDual ℂ (ComplexUCB G))
      {H : Set (ComplexUCB G) // IsRUEB H} _ _ _ (uebSeminormFamily G) (uebTopology G) :=
  @WithSeminorms.mk ℂ (StrongDual ℂ (ComplexUCB G))
    {H : Set (ComplexUCB G) // IsRUEB H} _ _ _ (uebSeminormFamily G) (uebTopology G) rfl

/-- `StrongDual ℂ (ComplexUCB G)` is a real locally convex space under `uebTopology G`. -/
theorem locallyConvexSpace_uebTopology :
    @LocallyConvexSpace ℝ (StrongDual ℂ (ComplexUCB G)) _ _ _ _ (uebTopology G) :=
  @WithSeminorms.toLocallyConvexSpace ℂ (StrongDual ℂ (ComplexUCB G))
    {H : Set (ComplexUCB G) // IsRUEB H} _ _ _ _ _ _ (uebTopology G) (uebSeminormFamily G)
    withSeminorms_uebTopology

/-- Filter convergence in `uebTopology G` is convergence to `0` under every UEB seminorm. -/
theorem tendsto_nhds_uebTopology_iff {ι : Type*} {l : Filter ι}
    {φ : ι → StrongDual ℂ (ComplexUCB G)} {μ : StrongDual ℂ (ComplexUCB G)} :
    Tendsto φ l (@nhds _ (uebTopology G) μ) ↔
      ∀ (H : Set (ComplexUCB G)), IsRUEB H → ∀ ε > 0, ∀ᶠ i in l, uebSeminorm H (φ i - μ) < ε := by
  rw [@WithSeminorms.tendsto_nhds ℂ (StrongDual ℂ (ComplexUCB G)) ι
    {H : Set (ComplexUCB G) // IsRUEB H} _ _ _ (uebTopology G) (uebSeminormFamily G)
    withSeminorms_uebTopology φ l μ]
  exact ⟨fun h H hH ↦ h ⟨H, hH⟩, fun h ⟨H, hH⟩ ↦ h H hH⟩

/-- The operator-norm topology on `StrongDual ℂ (ComplexUCB G)` is finer than `uebTopology G`. -/
theorem normTopology_le_uebTopology :
    (inferInstance : TopologicalSpace (StrongDual ℂ (ComplexUCB G))) ≤ uebTopology G := by
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ _)
    (withSeminorms_uebTopology (G := G)) LinearMap.id (Seminorm.IsBounded.of_real fun ⟨H, hH⟩ ↦ ?_)
  obtain ⟨C, hC0, hC⟩ := hH.exists_nonneg_norm_le
  exact ⟨{()}, C, fun μ ↦ by simpa using uebSeminorm_le_mul_norm hH hC0 hC μ⟩

/-- `StrongDual.toWeakDual` is continuous from `uebTopology G` to `WeakDual ℂ (ComplexUCB G)`. -/
theorem continuous_toWeakDual_uebTopology :
    @Continuous (StrongDual ℂ (ComplexUCB G)) (WeakDual ℂ (ComplexUCB G))
      (uebTopology G) inferInstance StrongDual.toWeakDual :=
  WithSeminorms.continuous_of_isBounded (withSeminorms_uebTopology (G := G))
    (LinearMap.weakBilin_withSeminorms (topDualPairing ℂ (ComplexUCB G)))
    StrongDual.toWeakDual.toLinearMap
    (Seminorm.IsBounded.of_real fun f ↦ ⟨{⟨{f}, isRUEB_singleton f⟩}, 1, fun μ ↦ by
      rw [Finset.sup_singleton, one_mul, uebSeminormFamily_apply, uebSeminorm_singleton_apply]
      exact le_rfl⟩)

/-- `uebTopology G` is finer than the weak-$*$ topology on `StrongDual ℂ (ComplexUCB G)`. -/
theorem uebTopology_le_weakStar :
    uebTopology G ≤ TopologicalSpace.induced
      (StrongDual.toWeakDual : StrongDual ℂ (ComplexUCB G) → WeakDual ℂ (ComplexUCB G))
      inferInstance :=
  continuous_iff_le_induced.1 continuous_toWeakDual_uebTopology

/-- `StrongDual ℂ (ComplexUCB G)` equipped with `uebTopology G` is Hausdorff (`T2Space`). -/
theorem t2Space_uebTopology : @T2Space (StrongDual ℂ (ComplexUCB G)) (uebTopology G) :=
  @T2Space.mk _ (uebTopology G) fun _ _ hne ↦ by
    obtain ⟨U, V, hU, hV, hμU, hνV, hdisj⟩ :=
      t2_separation (StrongDual.toWeakDual.injective.ne hne)
    exact ⟨StrongDual.toWeakDual ⁻¹' U, StrongDual.toWeakDual ⁻¹' V,
      (@continuous_def _ _ (uebTopology G) _ _).1 continuous_toWeakDual_uebTopology U hU,
      (@continuous_def _ _ (uebTopology G) _ _).1 continuous_toWeakDual_uebTopology V hV,
      hμU, hνV, hdisj.preimage StrongDual.toWeakDual⟩

/-- Isometric left representation of `G` on `StrongDual ℂ (ComplexUCB G)` given by
`(dualLeftAction g μ) f = μ (leftTranslation g⁻¹ f)`. -/
def dualLeftAction : G →* (StrongDual ℂ (ComplexUCB G) ≃ₗᵢ[ℂ] StrongDual ℂ (ComplexUCB G)) where
  toFun g :=
    { toFun := fun μ ↦ μ.comp (leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap
      invFun := fun μ ↦ μ.comp (leftTranslation g).toLinearIsometry.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearMap.comp_apply]
      right_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearMap.comp_apply]
      norm_map' := fun μ ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦ by
          simpa using μ.le_opNorm (leftTranslation g⁻¹ f))
        (μ.opNorm_le_bound (norm_nonneg _) fun f ↦ by
          have h := (μ.comp (leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap).le_opNorm
            (leftTranslation g f)
          have hcancel : leftTranslation g⁻¹ (leftTranslation g f) = f := by ext; simp
          simpa [ContinuousLinearMap.comp_apply, hcancel, -map_inv] using h) }
  map_one' := by ext; simp
  map_mul' g h := by ext μ f; simp [mul_inv_rev, map_mul]

@[simp, grind =]
theorem dualLeftAction_apply (g : G) (μ : StrongDual ℂ (ComplexUCB G)) (f : ComplexUCB G) :
    dualLeftAction g μ f = μ (leftTranslation g⁻¹ f) := rfl

end ComplexUCB

/-! ### State space `ComplexMean G`, Dirac states, dual `G`-action, and weak-$*$ density -/

namespace ComplexMean

/-- The continuous `ℂ`-linear functional in `StrongDual ℂ (ComplexUCB G)` underlying `M`. -/
def toStrongDual (M : ComplexMean G) : StrongDual ℂ (ComplexUCB G) := M.toContinuousLinearMap
theorem toStrongDual_def (M : ComplexMean G) : M.toStrongDual = M.toContinuousLinearMap := rfl
@[simp] theorem coe_toStrongDual (M : ComplexMean G) : ⇑M.toStrongDual = ⇑M :=
  M.coe_toContinuousLinearMap
@[simp] theorem norm_toStrongDual (M : ComplexMean G) : ‖M.toStrongDual‖ = 1 :=
  M.norm_toContinuousLinearMap
theorem toStrongDual_injective :
    Function.Injective (toStrongDual : ComplexMean G → StrongDual ℂ (ComplexUCB G)) :=
  fun _ _ h ↦ ext fun f ↦ by simpa using DFunLike.congr_fun h f

/-- Characterization of the functionals in `StrongDual ℂ (ComplexUCB G)` arising from states. -/
theorem mem_range_toStrongDual_iff {μ : StrongDual ℂ (ComplexUCB G)} :
    μ ∈ Set.range (toStrongDual : ComplexMean G → StrongDual ℂ (ComplexUCB G)) ↔
      (∀ f : UCB G, 0 ≤ f → 0 ≤ μ (ComplexUCB.ofReal f)) ∧ μ 1 = 1 := by
  refine ⟨?_, fun ⟨hpos, h₁⟩ ↦ ⟨⟨μ.toLinearMap, hpos, h₁⟩,
    ContinuousLinearMap.ext fun _ ↦ by rw [coe_toStrongDual]; rfl⟩⟩
  rintro ⟨M, rfl⟩; exact ⟨fun f hf ↦ by simpa using M.map_nonneg hf, by simp⟩

/-- The states on `ComplexUCB G` form a real-convex subset of `StrongDual ℂ (ComplexUCB G)`. -/
theorem convex_range_toStrongDual :
    Convex ℝ (Set.range (toStrongDual : ComplexMean G → StrongDual ℂ (ComplexUCB G))) := by
  intro μ hμ ν hν a b ha hb hab
  rw [mem_range_toStrongDual_iff] at hμ hν ⊢
  refine ⟨fun f hf ↦ ?_, by simp [hμ.2, hν.2, RCLike.real_smul_eq_coe_mul, ← Complex.ofReal_add,
    hab]⟩
  simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul]
  exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 ha) (hμ.1 f hf))
    (mul_nonneg (Complex.zero_le_real.2 hb) (hν.1 f hf))

/-- A complex mean on `ComplexUCB G` viewed in the weak-$*$ dual `WeakDual ℂ (ComplexUCB G)`. -/
def toWeakDual (M : ComplexMean G) : WeakDual ℂ (ComplexUCB G) :=
  StrongDual.toWeakDual M.toStrongDual
theorem toWeakDual_def (M : ComplexMean G) :
    M.toWeakDual = StrongDual.toWeakDual M.toStrongDual := rfl
@[simp, grind =] theorem toWeakDual_apply (M : ComplexMean G) (f : ComplexUCB G) :
    M.toWeakDual f = M f := by simp [toWeakDual, StrongDual.toWeakDual_apply]
@[simp] theorem toStrongDual_toWeakDual (M : ComplexMean G) :
    WeakDual.toStrongDual M.toWeakDual = M.toStrongDual := rfl
theorem toWeakDual_injective :
    Function.Injective (toWeakDual : ComplexMean G → WeakDual ℂ (ComplexUCB G)) :=
  StrongDual.toWeakDual.injective.comp toStrongDual_injective

/-- The weak-$*$ topology on `ComplexMean G`, induced from `WeakDual ℂ (ComplexUCB G)`. -/
instance instTopologicalSpace : TopologicalSpace (ComplexMean G) :=
  .induced toWeakDual inferInstance

theorem isEmbedding_toWeakDual :
    IsEmbedding (toWeakDual : ComplexMean G → WeakDual ℂ (ComplexUCB G)) :=
  ⟨⟨rfl⟩, toWeakDual_injective⟩
@[fun_prop] theorem continuous_toWeakDual :
    Continuous (toWeakDual : ComplexMean G → WeakDual ℂ (ComplexUCB G)) :=
  isEmbedding_toWeakDual.continuous

/-- Pointwise evaluation `M ↦ M f` on `ComplexMean G` is weak-$*$ continuous. -/
instance instContinuousEvalConst : ContinuousEvalConst (ComplexMean G) (ComplexUCB G) ℂ where
  continuous_eval_const f := by
    simpa only [Function.comp_def, toWeakDual_apply] using
      (WeakDual.eval_continuous f).comp continuous_toWeakDual

/-- `ComplexMean G` is a Hausdorff topological space under the weak-$*$ topology. -/
instance instT2Space : T2Space (ComplexMean G) := isEmbedding_toWeakDual.t2Space

/-- Weak-$*$ convergence in `ComplexMean G` is pointwise convergence at every function. -/
theorem tendsto_iff_forall_apply_tendsto {ι : Type*} {l : Filter ι} {Ms : ι → ComplexMean G}
    {M : ComplexMean G} :
    Tendsto Ms l (𝓝 M) ↔ ∀ f : ComplexUCB G, Tendsto (fun i ↦ Ms i f) l (𝓝 (M f)) := by
  rw [isEmbedding_toWeakDual.isInducing.tendsto_nhds_iff,
    tendsto_iff_forall_eval_tendsto_topDualPairing]
  exact forall_congr' fun f ↦ by simp only [Function.comp_def, ← toWeakDual_apply]; rfl

end ComplexMean

/-- Complexification `Mean.complexMeanEquiv` is a weak-$*$ homeomorphism
`Mean G ≃ₜ ComplexMean G`. -/
def Mean.complexMeanHomeomorph : Mean G ≃ₜ ComplexMean G where
  toEquiv := Mean.complexMeanEquiv
  continuous_toFun := by
    refine ComplexMean.isEmbedding_toWeakDual.continuous_iff.2
      (WeakDual.continuous_of_continuous_eval fun f ↦ ?_)
    have hre : Continuous fun m : Mean G ↦ (m (ComplexUCB.re f) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_eval_const (ComplexUCB.re f))
    have him : Continuous fun m : Mean G ↦ (m (ComplexUCB.im f) : ℂ) * I :=
      (Complex.continuous_ofReal.comp (continuous_eval_const (ComplexUCB.im f))).mul
        continuous_const
    exact (hre.add him).congr fun _ ↦ by simp [Equiv.toFun_as_coe]
  continuous_invFun := by
    refine Mean.isEmbedding_toWeakDual.continuous_iff.2
      (WeakDual.continuous_of_continuous_eval fun f ↦ ?_)
    have hev : Continuous fun M : ComplexMean G ↦ (M (ComplexUCB.ofReal f)).re :=
      Complex.continuous_re.comp (continuous_eval_const (ComplexUCB.ofReal f))
    exact hev.congr fun M ↦ by
      simp only [Function.comp_apply, Mean.toWeakDual_apply, Equiv.invFun_as_coe,
        Mean.complexMeanEquiv_symm_apply, M.apply_ofReal, Complex.ofReal_re]

@[simp] theorem Mean.complexMeanHomeomorph_apply (m : Mean G) :
    Mean.complexMeanHomeomorph m = m.toComplexMean := by
  rw [← Homeomorph.coe_toEquiv]; exact Mean.complexMeanEquiv_apply m
@[simp] theorem Mean.complexMeanHomeomorph_symm_apply (M : ComplexMean G) :
    Mean.complexMeanHomeomorph.symm M = M.toMean := by
  rw [← Homeomorph.coe_symm_toEquiv]; exact Mean.complexMeanEquiv_symm_apply M

namespace ComplexMean

/-- The state space `ComplexMean G` is weak-$*$ compact. -/
instance instCompactSpace : CompactSpace (ComplexMean G) := Mean.complexMeanHomeomorph.compactSpace

/-- Point evaluation at `x : G` as a Dirac state in `ComplexMean G`. -/
def dirac (x : G) : ComplexMean G where
  toFun f := (f : G →ᵇ ℂ) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_nonneg' f hf := by
    rw [ComplexUCB.ofReal_apply]; exact Complex.zero_le_real.2 (UCB.le_def.1 hf x)
  map_one' := rfl

theorem dirac_def (x : G) :
    (dirac x : ComplexUCB G → ℂ) = fun f : ComplexUCB G ↦ (f : G →ᵇ ℂ) x := rfl
@[simp, grind =] theorem dirac_apply (x : G) (f : ComplexUCB G) : dirac x f = (f : G →ᵇ ℂ) x := rfl
/-- `ComplexMean G` is nonempty, witnessed by `dirac 1`. -/
instance instNonempty : Nonempty (ComplexMean G) := ⟨dirac 1⟩
@[simp] theorem toMean_dirac (x : G) : (dirac x).toMean = Mean.eval G x :=
  Mean.ext fun f ↦ by
    rw [toMean_apply, dirac_apply, ComplexUCB.ofReal_apply, ofReal_re, Mean.eval_apply]
/-- The map `x ↦ dirac x` from `G` into `ComplexMean G` is weak-$*$ continuous. -/
@[fun_prop] theorem continuous_dirac : Continuous (dirac : G → ComplexMean G) :=
  isEmbedding_toWeakDual.continuous_iff.2 <| WeakDual.continuous_of_continuous_eval fun f ↦
    (f : G →ᵇ ℂ).continuous.congr fun x ↦ (toWeakDual_apply (dirac x) f).symm

/-- Left translation action of `g : G` on `M : ComplexMean G`, defined by
`(smul g M) f = M (ComplexUCB.leftTranslation g⁻¹ f)` (i.e. `M (f ∘ λ_g)`). -/
def smul (g : G) (M : ComplexMean G) : ComplexMean G where
  toLinearMap := M.toLinearMap.comp (ComplexUCB.leftTranslation g⁻¹).toLinearEquiv.toLinearMap
  map_nonneg' f hf := by
    change 0 ≤ M (ComplexUCB.leftTranslation g⁻¹ (ComplexUCB.ofReal f))
    rw [ComplexUCB.leftTranslation_ofReal]
    exact M.map_nonneg <| (map_zero (UCB.leftTranslation g⁻¹)).symm ▸
      (UCB.leftTranslation_le_leftTranslation_iff (g := g⁻¹)).2 hf
  map_one' := by
    change M (ComplexUCB.leftTranslation g⁻¹ 1) = 1
    rw [ComplexUCB.leftTranslation_apply_one, M.map_one]

/-- Left scalar action of `G` on `ComplexMean G` via `ComplexMean.smul`. -/
instance instSMul : SMul G (ComplexMean G) := ⟨smul⟩
theorem smul_def (g : G) (M : ComplexMean G) : g • M = smul g M := rfl
@[simp, grind =] theorem smul_apply (g : G) (M : ComplexMean G) (f : ComplexUCB G) :
    (g • M) f = M (ComplexUCB.leftTranslation g⁻¹ f) := rfl
/-- Left multiplicative group action of `G` on `ComplexMean G`. -/
instance instMulAction : MulAction G (ComplexMean G) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_inv_rev, map_mul]
@[simp] theorem toStrongDual_smul (g : G) (M : ComplexMean G) :
    (g • M).toStrongDual = ComplexUCB.dualLeftAction g M.toStrongDual := by ext; simp
@[simp] theorem smul_dirac (g x : G) : g • dirac x = dirac (g * x) := ext fun _ ↦ by simp [-map_inv]

/-- The dual translation action `G × ComplexMean G → ComplexMean G` is jointly continuous for the
weak-$*$ topology. -/
instance instContinuousSMul : ContinuousSMul G (ComplexMean G) where
  continuous_smul := by
    refine continuous_iff_continuousAt.2 fun ⟨g₀, M₀⟩ ↦
      tendsto_iff_forall_apply_tendsto.2 fun f ↦ ?_
    rw [← tendsto_sub_nhds_zero_iff]
    have hL : Tendsto (fun p : G × ComplexMean G ↦
        ComplexUCB.leftTranslation p.1⁻¹ f - ComplexUCB.leftTranslation g₀⁻¹ f)
        (𝓝 (g₀, M₀)) (𝓝 0) := by
      rw [tendsto_sub_nhds_zero_iff]
      exact (((ComplexUCB.continuous_leftTranslation_apply f).comp
        continuous_inv).comp continuous_fst).tendsto (g₀, M₀)
    have h₁ : Tendsto (fun p : G × ComplexMean G ↦
        p.2 (ComplexUCB.leftTranslation p.1⁻¹ f - ComplexUCB.leftTranslation g₀⁻¹ f))
        (𝓝 (g₀, M₀)) (𝓝 0) :=
      squeeze_zero_norm (fun p ↦ p.2.norm_apply_le _) (by simpa using hL.norm)
    have h₂ : Tendsto (fun p : G × ComplexMean G ↦
        p.2 (ComplexUCB.leftTranslation g₀⁻¹ f) - M₀ (ComplexUCB.leftTranslation g₀⁻¹ f))
        (𝓝 (g₀, M₀)) (𝓝 0) := by
      rw [tendsto_sub_nhds_zero_iff]
      exact ((continuous_eval_const (ComplexUCB.leftTranslation g₀⁻¹ f)).comp
        continuous_snd).tendsto (g₀, M₀)
    simpa only [add_zero] using (h₁.add h₂).congr fun _ ↦ by
      simp only [smul_apply, map_sub, sub_add_sub_cancel]

/-- A complex mean `M : ComplexMean G` is left-invariant if and only if it is fixed by `G`. -/
theorem isLeftInvariant_iff_forall_smul_eq {M : ComplexMean G} :
    M.IsLeftInvariant ↔ ∀ g : G, g • M = M :=
  ⟨fun hM g ↦ ext fun f ↦ by rw [smul_apply, hM.apply_leftTranslation],
    fun h ↦ isLeftInvariant_iff.2 fun g f ↦ by simpa using DFunLike.congr_fun (h g⁻¹) f⟩

/-- Every complex mean lies in the weak-$*$ closure of the real convex hull of the Dirac states in
`WeakDual ℂ (ComplexUCB G)`. -/
theorem subset_closure_convexHull_range_dirac :
    Set.range (toWeakDual : ComplexMean G → WeakDual ℂ (ComplexUCB G)) ⊆
      closure (_root_.convexHull ℝ (Set.range fun x : G ↦ (dirac x).toWeakDual)) := by
  rintro _ ⟨M, rfl⟩; by_contra hnot
  obtain ⟨L, u, hLK, huM⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ _).closure isClosed_closure hnot
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply L
  have hMle : M.toMean (ComplexUCB.re f) ≤ u := M.toMean.apply_le_of_forall_le fun x ↦ by
    have hx := (hLK _ (subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))).le
    change (L (dirac x).toWeakDual).re ≤ u at hx
    simpa [hf, toWeakDual_apply, dirac_apply] using hx
  change u < (L M.toWeakDual).re at huM
  rw [hf, toWeakDual_apply, M.apply_eq_toMean_re_add_toMean_im_mul_I] at huM
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at huM
  linarith

/-- In `WeakDual ℂ (ComplexUCB G)`, the weak-$*$ closed convex hull of the Dirac states equals the
state space `Set.range ComplexMean.toWeakDual`. -/
theorem closure_convexHull_range_dirac_eq :
    closure (_root_.convexHull ℝ (Set.range fun x : G ↦ (dirac x).toWeakDual)) =
      Set.range (toWeakDual : ComplexMean G → WeakDual ℂ (ComplexUCB G)) := by
  refine Subset.antisymm ?_ subset_closure_convexHull_range_dirac
  have heq : Set.range (toWeakDual : ComplexMean G → WeakDual ℂ (ComplexUCB G)) =
      (StrongDual.toWeakDual.restrictScalars ℝ) ''
        Set.range (toStrongDual : ComplexMean G → StrongDual ℂ (ComplexUCB G)) := by
    ext; simp [toWeakDual]
  exact closure_minimal (convexHull_min (by rintro _ ⟨x, rfl⟩; exact ⟨dirac x, rfl⟩)
    (heq ▸ convex_range_toStrongDual.linear_image _))
    (isCompact_range continuous_toWeakDual).isClosed

end ComplexMean

/-! ### Samuel compactification and extreme amenability -/

private theorem exists_mul_self_ucb_of_nonneg {f : UCB G} (hf : 0 ≤ f) :
    ∃ g : UCB G, g * g = f := by
  have hfx (x : G) : 0 ≤ (f : G →ᵇ ℝ) x := UCB.le_def.1 hf x
  let gbcf : G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : G ↦ Real.sqrt ((f : G →ᵇ ℝ) x)) (Real.continuous_sqrt.comp (f : G →ᵇ ℝ).continuous)
    (Real.sqrt ‖f‖) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((f : G →ᵇ ℝ).apply_le_norm x)
  refine ⟨⟨gbcf, mem_ucb_iff.2 fun ε hε ↦ ?_⟩, UCB.ext fun x ↦ Real.mul_self_sqrt (hfx x)⟩
  filter_upwards [mem_ucb_iff.1 f.2 (ε ^ 2) (sq_pos_of_pos hε)] with u hu x
  set a := (f : G →ᵇ ℝ) (u * x); set b := (f : G →ᵇ ℝ) x
  have hprod : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.mul_self_sqrt (hfx (u * x)), Real.mul_self_sqrt (hfx x)]
  have hsq : |gbcf (u * x) - gbcf x| ^ 2 ≤ |a - b| := by
    calc |Real.sqrt a - Real.sqrt b| ^ 2
        = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := sq _
      _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
          gcongr; exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Real.sqrt_nonneg a), abs_of_nonneg (Real.sqrt_nonneg b)])
      _ = |a - b| := by
          rw [← hprod, abs_mul,
            abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt (hu x))

namespace ComplexUCB

/-- Point evaluation at `x : G` as a multiplicative character in the Samuel compactification
`WeakDual.characterSpace ℂ (ComplexUCB G)`. -/
def diracCharacter (x : G) : WeakDual.characterSpace ℂ (ComplexUCB G) :=
  ⟨(ComplexMean.dirac x).toWeakDual, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨by simp, fun _ _ ↦ by simp⟩⟩
theorem diracCharacter_def (x : G) :
    (diracCharacter x : WeakDual ℂ (ComplexUCB G)) = (ComplexMean.dirac x).toWeakDual := rfl
@[simp, grind =] theorem diracCharacter_apply (x : G) (f : ComplexUCB G) :
    diracCharacter x f = (f : G →ᵇ ℂ) x := by
  change (ComplexMean.dirac x).toWeakDual f = (f : G →ᵇ ℂ) x; simp
@[fun_prop] theorem continuous_diracCharacter :
    Continuous (diracCharacter : G → WeakDual.characterSpace ℂ (ComplexUCB G)) :=
  Continuous.subtype_mk (ComplexMean.continuous_toWeakDual.comp ComplexMean.continuous_dirac) _

/-- The Dirac characters `x ↦ diracCharacter x` have dense range in the Samuel compactification
`WeakDual.characterSpace ℂ (ComplexUCB G)`. -/
theorem denseRange_diracCharacter :
    DenseRange (diracCharacter : G → WeakDual.characterSpace ℂ (ComplexUCB G)) := by
  intro χ₀; by_contra hχ₀
  obtain ⟨φ, hφK, hφχ₀, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure isClosed_singleton (disjoint_singleton_right.2 hχ₀)
  let Φ : C(WeakDual.characterSpace ℂ (ComplexUCB G), ℂ) :=
    ⟨fun χ ↦ (φ χ : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  let f : ComplexUCB G := (gelfandStarTransform (ComplexUCB G)).symm Φ
  have hgelf : gelfandStarTransform (ComplexUCB G) f = Φ :=
    (gelfandStarTransform (ComplexUCB G)).apply_symm_apply Φ
  have hf_zero : f = 0 := ext fun x ↦ by
    have hx : Φ (diracCharacter x) = 0 := by simp [Φ, hφK (subset_closure ⟨x, rfl⟩)]
    simpa [hx] using DFunLike.congr_fun hgelf (diracCharacter x)
  have hgx₀ := DFunLike.congr_fun hgelf χ₀
  rw [hf_zero, map_zero] at hgx₀
  exact zero_ne_one (hgx₀.trans (by simp [Φ, hφχ₀ rfl]))

/-- Every character `χ` in the Samuel compactification `WeakDual.characterSpace ℂ (ComplexUCB G)`
defines a state `characterToComplexMean χ : ComplexMean G`. -/
def characterToComplexMean (χ : WeakDual.characterSpace ℂ (ComplexUCB G)) : ComplexMean G where
  toLinearMap := (WeakDual.CharacterSpace.toAlgHom χ).toLinearMap
  map_nonneg' f hf := by
    obtain ⟨g, rfl⟩ := exists_mul_self_ucb_of_nonneg hf
    change 0 ≤ χ (ofReal (g * g))
    rw [map_mul]; nth_rw 1 [← star_ofReal g]
    rw [map_mul, map_star]; exact star_mul_self_nonneg (χ (ofReal g))
  map_one' := map_one χ
theorem characterToComplexMean_def (χ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    (characterToComplexMean χ).toLinearMap = (WeakDual.CharacterSpace.toAlgHom χ).toLinearMap := rfl
@[simp, grind =] theorem characterToComplexMean_apply (χ : WeakDual.characterSpace ℂ (ComplexUCB G))
    (f : ComplexUCB G) : characterToComplexMean χ f = χ f := rfl
@[simp] theorem toWeakDual_characterToComplexMean (χ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    (characterToComplexMean χ).toWeakDual = (χ : WeakDual ℂ (ComplexUCB G)) :=
  DFunLike.ext _ _ fun f ↦ by rw [ComplexMean.toWeakDual_apply, characterToComplexMean_apply]; rfl
theorem characterToComplexMean_injective :
    Function.Injective
      (characterToComplexMean : WeakDual.characterSpace ℂ (ComplexUCB G) → ComplexMean G) :=
  fun _ _ h ↦ WeakDual.CharacterSpace.ext fun f ↦ DFunLike.congr_fun h f
@[fun_prop] theorem continuous_characterToComplexMean :
    Continuous
      (characterToComplexMean : WeakDual.characterSpace ℂ (ComplexUCB G) → ComplexMean G) :=
  ComplexMean.isEmbedding_toWeakDual.continuous_iff.2 <|
    continuous_subtype_val.congr fun χ ↦ (toWeakDual_characterToComplexMean χ).symm

/-- The Samuel compactification `WeakDual.characterSpace ℂ (ComplexUCB G)` embeds as a closed
subspace of the state space `ComplexMean G`. -/
theorem isClosedEmbedding_characterToComplexMean :
    IsClosedEmbedding
      (characterToComplexMean : WeakDual.characterSpace ℂ (ComplexUCB G) → ComplexMean G) :=
  continuous_characterToComplexMean.isClosedEmbedding characterToComplexMean_injective

/-- Pullback of `ComplexUCB` along a continuous group homomorphism `φ : G →ₜ* K`. -/
def compRightStarAlgHom {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (φ : G →ₜ* K) : ComplexUCB K →⋆ₐ[ℂ] ComplexUCB G where
  toFun f := ⟨(f : K →ᵇ ℂ).compContinuous (φ : C(G, K)), by
    have hφ : Tendsto φ (𝓝 1) (𝓝 1) := by simpa using φ.continuous.tendsto (1 : G)
    exact mem_complexUCB_iff.2 fun ε hε ↦ (hφ.eventually (mem_complexUCB_iff.1 f.2 ε hε)).mono
      fun _ hu x ↦ by simpa using hu (φ x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl
@[simp] theorem compRightStarAlgHom_apply {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (φ : G →ₜ* K) (f : ComplexUCB K) (x : G) :
    (compRightStarAlgHom φ f : G →ᵇ ℂ) x = (f : K →ᵇ ℂ) (φ x) := rfl
theorem compRightStarAlgHom_leftTranslation {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (φ : G →ₜ* K) (g : G) (f : ComplexUCB K) :
    compRightStarAlgHom φ (leftTranslation (φ g) f) =
      leftTranslation g (compRightStarAlgHom φ f) := ext fun _ ↦ by simp
end ComplexUCB

variable (G) in
/-- A topological group `G` is *extremely amenable* when its Samuel compactification
`WeakDual.characterSpace ℂ (ComplexUCB G)` carries a left-invariant character. -/
class IsExtremelyAmenable : Prop where
  /-- Existence of a left-invariant character on `ComplexUCB G`. -/
  exists_character_leftTranslation_eq :
    ∃ χ : WeakDual.characterSpace ℂ (ComplexUCB G),
      ∀ (g : G) (f : ComplexUCB G), χ (ComplexUCB.leftTranslation g f) = χ f

@[simp, grind =] theorem isExtremelyAmenable_iff :
    IsExtremelyAmenable G ↔ ∃ χ : WeakDual.characterSpace ℂ (ComplexUCB G),
      ∀ (g : G) (f : ComplexUCB G), χ (ComplexUCB.leftTranslation g f) = χ f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every extremely amenable topological group is amenable. -/
theorem IsExtremelyAmenable.amenable (h : IsExtremelyAmenable G) : Amenable G := by
  obtain ⟨χ, hχ⟩ := h.exists_character_leftTranslation_eq
  exact amenable_iff_exists_complexMean.2
    ⟨ComplexUCB.characterToComplexMean χ, ComplexMean.isLeftInvariant_iff.2 hχ⟩

/-- Typeclass bridge: an extremely amenable topological group is amenable. -/
instance (priority := 100) Amenable.of_isExtremelyAmenable [h : IsExtremelyAmenable G] :
    Amenable G := h.amenable

/-- Extreme amenability passes along a continuous group homomorphism with dense range. -/
theorem IsExtremelyAmenable.of_denseRange {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [hG : IsExtremelyAmenable G] (φ : G →ₜ* K) (hφ : DenseRange φ) :
    IsExtremelyAmenable K := by
  obtain ⟨χ, hχ⟩ := hG.exists_character_leftTranslation_eq
  let ψ := ComplexUCB.compRightStarAlgHom φ
  have hψ_cont : Continuous (ψ : ComplexUCB K → ComplexUCB G) := by
    refine AddMonoidHomClass.continuous_of_bound ψ 1 fun f ↦ ?_
    rw [one_mul, AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
    exact (f : K →ᵇ ℂ).norm_compContinuous_le (φ : C(G, K))
  let χKCLM : StrongDual ℂ (ComplexUCB K) :=
    (WeakDual.CharacterSpace.toCLM χ).comp ⟨ψ.toAlgHom.toLinearMap, hψ_cont⟩
  have hχK_mem : StrongDual.toWeakDual χKCLM ∈ WeakDual.characterSpace ℂ (ComplexUCB K) := by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨by change χ (ψ 1) = 1; rw [map_one, map_one],
      fun x y ↦ by change χ (ψ (x * y)) = χ (ψ x) * χ (ψ y); rw [map_mul, map_mul]⟩
  refine ⟨⟨⟨StrongDual.toWeakDual χKCLM, hχK_mem⟩, fun k f ↦ ?_⟩⟩
  refine hφ.induction_on (p := fun x ↦ χKCLM (ComplexUCB.leftTranslation x f) = χKCLM f) k
    (isClosed_eq (χKCLM.continuous.comp (ComplexUCB.continuous_leftTranslation_apply f))
      continuous_const) fun g ↦ ?_
  change χ (ψ (ComplexUCB.leftTranslation (φ g) f)) = χ (ψ f)
  rw [ComplexUCB.compRightStarAlgHom_leftTranslation, hχ g]

end CStarAndTranslations

/-! ### Schneider–Thom Topological Day Theorem -/

section TopologicalDay

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def ruebEvalBCF {H : Set (ComplexUCB G)} {C : ℝ} (hC : ∀ f ∈ H, ‖f‖ ≤ C) (x : G) :
    ↥H →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun f : ↥H ↦ (f.1 : G →ᵇ ℂ) x)
    ((BoundedContinuousFunction.evalCLM ℂ x).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)) C
    fun f ↦ ((f.1 : G →ᵇ ℂ).norm_coe_le_norm x).trans (hC f.1 f.2)

@[simp] private theorem ruebEvalBCF_apply {H : Set (ComplexUCB G)} {C : ℝ} (hC : ∀ f ∈ H, ‖f‖ ≤ C)
    (x : G) (f : ↥H) : ruebEvalBCF hC x f = (f.1 : G →ᵇ ℂ) x := rfl

private def ruebOrbitDiff {H : Set (ComplexUCB G)} {C : ℝ} (hC : ∀ f ∈ H, ‖f‖ ≤ C)
    (F : Finset G) (x : G) : ↥F → (↥H →ᵇ ℂ) :=
  fun g ↦ ruebEvalBCF hC ((g : G) * x) - ruebEvalBCF hC x

private theorem zero_mem_closure_convexHull_range_ruebOrbitDiff [Amenable G]
    {H : Set (ComplexUCB G)} (hH : ComplexUCB.IsRUEB H) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f ∈ H, ‖f‖ ≤ C) (F : Finset G) :
    (0 : ↥F → (↥H →ᵇ ℂ)) ∈ closure (convexHull ℝ (Set.range (ruebOrbitDiff hC F))) := by
  classical
  by_contra hnot
  obtain ⟨Λ, u₀, hΛ0, hΛ⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnot
  rw [map_zero] at hΛ0
  let ιF : ↥F → (↥H →ᵇ ℂ) → (↥F → (↥H →ᵇ ℂ)) := Pi.single (M := fun _ : ↥F ↦ ↥H →ᵇ ℂ)
  set ψ : ↥F → G → ℝ := fun g x ↦ Λ (ιF g (ruebEvalBCF hC x))
  have hψ_bd (g : ↥F) (x : G) : ‖ψ g x‖ ≤ ‖Λ‖ * C :=
    (Λ.le_opNorm _).trans <| by
      rw [Pi.norm_single]
      exact mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC0 _) (norm_nonneg Λ)
  have hψ_uc (g : ↥F) : ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ x : G, |ψ g (u * x) - ψ g x| < ε := by
    intro ε hε
    have hδ : 0 < ε / (‖Λ‖ + 1) := div_pos hε (by positivity)
    filter_upwards [hH.eventually_norm_sub_lt hδ] with u hu x
    have hev : ‖ruebEvalBCF hC (u * x) - ruebEvalBCF hC x‖ ≤ ε / (‖Λ‖ + 1) :=
      (BoundedContinuousFunction.norm_le hδ.le).2 fun f ↦ (hu f.1 f.2 x).le
    have hsub : ψ g (u * x) - ψ g x = Λ (ιF g (ruebEvalBCF hC (u * x) - ruebEvalBCF hC x)) := by
      simp [ψ, ιF, Pi.single_sub, map_sub]
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖Λ (ιF g (ruebEvalBCF hC (u * x) - ruebEvalBCF hC x))‖
        ≤ ‖Λ‖ * ‖ιF g (ruebEvalBCF hC (u * x) - ruebEvalBCF hC x)‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * ‖ruebEvalBCF hC (u * x) - ruebEvalBCF hC x‖ := by rw [Pi.norm_single]
      _ ≤ ‖Λ‖ * (ε / (‖Λ‖ + 1)) := mul_le_mul_of_nonneg_left hev (norm_nonneg Λ)
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg Λ]
  let Ψ (g : ↥F) : UCB G :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (ψ g)
      (continuous_of_forall_eventually_dist_mul_lt fun ε hε ↦ by
        simpa only [Real.dist_eq] using hψ_uc g ε hε)
      (‖Λ‖ * C) (hψ_bd g), mem_ucb_iff.2 (hψ_uc g)⟩
  have hv (x : G) : Λ (ruebOrbitDiff hC F x) = ∑ g : ↥F, (ψ g ((g : G) * x) - ψ g x) := by
    conv_lhs => rw [← Finset.univ_sum_single (ruebOrbitDiff hC F x)]
    simp only [ruebOrbitDiff, map_sum, Pi.single_sub, map_sub, sum_sub_distrib, ψ, ιF]
  obtain ⟨m, hm⟩ := Amenable.exists_isLeftInvariant (G := G)
  have h0 : m (∑ g : ↥F, (UCB.leftTranslation (g : G)⁻¹ (Ψ g) - Ψ g)) = 0 := by
    simp only [map_sum, map_sub, hm.apply_leftTranslation, sub_self, sum_const_zero]
  have hu : u₀ ≤ m (∑ g : ↥F, (UCB.leftTranslation (g : G)⁻¹ (Ψ g) - Ψ g)) :=
    m.le_apply_of_forall_le fun x ↦ by
      simpa [hv, Ψ, -map_inv] using (hΛ _ (subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))).le
  linarith

private def weightedDiracMean (s : Finset G) (w : G → ℝ) (hw0 : ∀ x ∈ s, 0 ≤ w x)
    (hw1 : ∑ x ∈ s, w x = 1) : ComplexMean G where
  toFun f := ∑ x ∈ s, (w x : ℂ) * (f : G →ᵇ ℂ) x
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]
  map_nonneg' f hf := Finset.sum_nonneg fun x hx ↦ by
    rw [ComplexUCB.ofReal_apply]
    exact mul_nonneg (Complex.zero_le_real.2 (hw0 x hx))
      (Complex.zero_le_real.2 (UCB.le_def.1 hf x))
  map_one' := by
    simp only [OneMemClass.coe_one, FunLike.coe_one, Pi.one_apply, mul_one, ← Complex.ofReal_sum,
      hw1, Complex.ofReal_one]

@[simp] private theorem weightedDiracMean_apply (s : Finset G) (w : G → ℝ) (hw0 : ∀ x ∈ s, 0 ≤ w x)
    (hw1 : ∑ x ∈ s, w x = 1) (f : ComplexUCB G) :
    weightedDiracMean s w hw0 hw1 f = ∑ x ∈ s, (w x : ℂ) * (f : G →ᵇ ℂ) x := rfl
private theorem weightedDiracMean_toStrongDual (s : Finset G) (w : G → ℝ)
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1) :
    (weightedDiracMean s w hw0 hw1).toStrongDual =
      ∑ x ∈ s, w x • (ComplexMean.dirac x).toStrongDual := by
  ext f; simp [sum_apply, RCLike.real_smul_eq_coe_mul]

/-- **Schneider–Thom Topological Day Theorem (explicit finite weights)**. In an amenable
topological group `G`, for every RUEB set `H`, finite `F ⊆ G`, and `ε > 0`, there exist a finite
nonempty `s ⊆ G` and nonnegative weights `w` summing to `1` on `s` such that `M = ∑ x ∈ s, w x δ_x`
satisfies `uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε` for all `g ∈ F`. -/
theorem Amenable.exists_finset_weights_dirac_uebSeminorm_lt [Amenable G]
    {H : Set (ComplexUCB G)} (hH : ComplexUCB.IsRUEB H) (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset G) (w : G → ℝ) (M : ComplexMean G),
      s.Nonempty ∧ (∀ x ∈ s, 0 ≤ w x) ∧ ∑ x ∈ s, w x = 1 ∧
        M.toStrongDual = ∑ x ∈ s, w x • (ComplexMean.dirac x).toStrongDual ∧
        ∀ g ∈ F, ComplexUCB.uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε := by
  obtain ⟨C, hC0, hC⟩ := hH.exists_nonneg_norm_le
  obtain ⟨c, hc, hcε⟩ := Metric.mem_closure_iff.1
    (zero_mem_closure_convexHull_range_ruebOrbitDiff hH hC0 hC F) (ε / 2) (half_pos hε)
  rw [dist_zero_left] at hcε
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcε
  have hsne : s.Nonempty := by
    by_contra hsemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hsemp, Finset.sum_empty] at hw1
    exact zero_ne_one hw1
  let M := weightedDiracMean s w hw0 hw1
  refine ⟨s, w, M, hsne, hw0, hw1, weightedDiracMean_toStrongDual s w hw0 hw1, fun g hg ↦ ?_⟩
  refine lt_of_le_of_lt
    ((ComplexUCB.uebSeminorm_le_iff hH (half_pos hε).le).2 fun f hf ↦ ?_) (half_lt_self hε)
  let g' : ↥F := ⟨g, hg⟩
  let f' : ↥H := ⟨f, hf⟩
  have heq : ((g • M).toStrongDual - M.toStrongDual) f =
      ((∑ x ∈ s, w x • ruebOrbitDiff hC F x) g') f' := by
    simp [M, g', f', ruebOrbitDiff, Finset.sum_apply, RCLike.real_smul_eq_coe_mul, mul_sub,
      Finset.sum_sub_distrib, -map_inv]
  rw [heq]
  exact ((BoundedContinuousFunction.norm_coe_le_norm _ f').trans
    (norm_le_pi_norm _ g')).trans hcε.le

private theorem sum_union_ite {α R : Type*} [AddCommMonoid R] [DecidableEq α] {s t : Finset α}
    (h : t ⊆ s) (φ : α → R) : ∑ x ∈ s, (if x ∈ t then φ x else 0) = ∑ x ∈ t, φ x := by
  rw [← Finset.sum_subset h (fun x _ hx ↦ by simp [hx])]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]

/-- **Full-support refinement of the Topological Day Theorem**. In an amenable topological group
`G`, the finite Dirac mixture can additionally be chosen with `F ⊆ s` and `0 < w g` for all
`g ∈ F`. -/
theorem Amenable.exists_finset_weights_dirac_pos_on_uebSeminorm_lt [Amenable G]
    {H : Set (ComplexUCB G)} (hH : ComplexUCB.IsRUEB H) (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset G) (w : G → ℝ) (M : ComplexMean G),
      s.Nonempty ∧ F ⊆ s ∧ (∀ x ∈ s, 0 ≤ w x) ∧ (∀ g ∈ F, 0 < w g) ∧ ∑ x ∈ s, w x = 1 ∧
        M.toStrongDual = ∑ x ∈ s, w x • (ComplexMean.dirac x).toStrongDual ∧
        ∀ g ∈ F, ComplexUCB.uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨C, hC0, hC⟩ := hH.exists_nonneg_norm_le
    set η : ℝ := min 1 ε
    have hη : 0 < η := lt_min zero_lt_one hε
    set α : ℝ := η / (4 * C + 2)
    have hα_pos : 0 < α := div_pos hη (by linarith)
    have hα_le_one : α ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith [min_le_left 1 ε])
    obtain ⟨s₀, w₀, M₀, _, hw₀0, hw₀1, hM₀, hM₀_lt⟩ :=
      Amenable.exists_finset_weights_dirac_uebSeminorm_lt hH F (half_pos hη)
    let s : Finset G := s₀ ∪ F
    let w : G → ℝ := fun x ↦
      (1 - α) * (if x ∈ s₀ then w₀ x else 0) + α * (if x ∈ F then (1 : ℝ) / #F else 0)
    have hF_pos : (0 : ℝ) < #F := Nat.cast_pos.2 hF.card_pos
    have hw0 : ∀ x ∈ s, 0 ≤ w x := fun x _ ↦ add_nonneg
      (mul_nonneg (sub_nonneg.2 hα_le_one) (by split_ifs with hxs₀; exacts [hw₀0 x hxs₀, le_rfl]))
      (mul_nonneg hα_pos.le (by positivity))
    have hw_pos : ∀ g ∈ F, 0 < w g := fun g hg ↦ by
      have h₁ : 0 ≤ (1 - α) * (if g ∈ s₀ then w₀ g else 0) :=
        mul_nonneg (sub_nonneg.2 hα_le_one) (by split_ifs with hgs₀; exacts [hw₀0 g hgs₀, le_rfl])
      have h₂ : 0 < α * (if g ∈ F then (1 : ℝ) / #F else 0) := by
        simp only [hg, ↓reduceIte]; exact mul_pos hα_pos (div_pos zero_lt_one hF_pos)
      dsimp only [w]; linarith
    have hw1 : ∑ x ∈ s, w x = 1 := by
      have hsum₀ := (sum_union_ite (s := s) Finset.subset_union_left w₀).trans hw₀1
      have hsumF : ∑ x ∈ s, (if x ∈ F then (1 : ℝ) / #F else 0) = 1 := by
        rw [sum_union_ite Finset.subset_union_right, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel hF_pos.ne']
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hsum₀, hsumF]; ring
    let M := weightedDiracMean s w hw0 hw1
    let N := weightedDiracMean F (fun _ ↦ (1 : ℝ) / #F) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hF_pos.ne'])
    have hM_eval (f : ComplexUCB G) : M f = (1 - α : ℂ) * M₀ f + (α : ℂ) * N f := by
      have hs₀_eq : ∑ x ∈ s, (if x ∈ s₀ then (w₀ x : ℂ) * (f : G →ᵇ ℂ) x else 0) = M₀ f := by
        have hM₀f := DFunLike.congr_fun hM₀ f
        simp only [ComplexMean.coe_toStrongDual, sum_apply, smul_apply, ComplexMean.dirac_apply,
          RCLike.real_smul_eq_coe_mul] at hM₀f
        exact (sum_union_ite Finset.subset_union_left _).trans hM₀f.symm
      have hF_eq : ∑ x ∈ s, (if x ∈ F then ((1 : ℝ) / #F : ℂ) * (f : G →ᵇ ℂ) x else 0) = N f := by
        rw [sum_union_ite Finset.subset_union_right, weightedDiracMean_apply]; simp
      rw [weightedDiracMean_apply, ← hs₀_eq, ← hF_eq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only [w]; split_ifs <;> push_cast <;> ring
    refine ⟨s, w, M, hF.mono Finset.subset_union_right, Finset.subset_union_right, hw0, hw_pos,
      hw1, weightedDiracMean_toStrongDual s w hw0 hw1, fun g hg ↦ ?_⟩
    have hlt_bound : (1 - α) * (η / 2) + α * (2 * C) < ε := by
      have h1 : (1 - α) * (η / 2) ≤ η / 2 := by nlinarith [hα_pos, half_pos hη]
      have h2 : α * (2 * C) < η / 2 := by
        dsimp only [α]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
      linarith [min_le_right 1 ε]
    refine lt_of_le_of_lt ((ComplexUCB.uebSeminorm_le_iff hH
      (add_nonneg (mul_nonneg (sub_nonneg.2 hα_le_one) (half_pos hη).le)
        (mul_nonneg hα_pos.le (by positivity)))).2 fun f hf ↦ ?_) hlt_bound
    have hf_eq : ((g • M).toStrongDual - M.toStrongDual) f =
        ((1 - α : ℝ) : ℂ) * (((g • M₀).toStrongDual - M₀.toStrongDual) f) +
          (α : ℂ) * ((g • N) f - N f) := by
      simp only [sub_apply, ComplexMean.coe_toStrongDual, ComplexMean.smul_apply, hM_eval]
      push_cast; ring
    have hM₀_le := (ComplexUCB.norm_apply_lt_of_uebSeminorm_lt hH (hM₀_lt g hg) hf).le
    have hN_le : ‖(g • N) f - N f‖ ≤ 2 * C := (norm_sub_le _ _).trans <|
      (add_le_add ((g • N).norm_apply_le f) (N.norm_apply_le f)).trans (by linarith [hC f hf])
    rw [hf_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 hα_le_one), Real.norm_of_nonneg hα_pos.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hM₀_le (sub_nonneg.2 hα_le_one))
      (mul_le_mul_of_nonneg_left hN_le hα_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hF]
    obtain ⟨s, w, M, hsne, hw0, hw1, hM, hM_lt⟩ :=
      Amenable.exists_finset_weights_dirac_uebSeminorm_lt hH ∅ hε
    exact ⟨s, w, M, hsne, Finset.empty_subset _, hw0, fun _ hg ↦ False.elim (notMem_empty _ hg),
      hw1, hM, hM_lt⟩

private theorem amenable_of_forall_rueb_exists_complexMean
    (h : ∀ (H : Set (ComplexUCB G)), ComplexUCB.IsRUEB H → ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ M : ComplexMean G, ∀ g ∈ F, ∀ f ∈ H, ‖(g • M) f - M f‖ < ε) : Amenable G := by
  classical
  refine amenable_iff_forall_finset_exists.2 fun S ↦ ?_
  let F : Finset G := S.image fun p ↦ p.1⁻¹
  let H : Set (ComplexUCB G) := ↑(S.image fun p ↦ ComplexUCB.ofReal p.2)
  choose Ms hMs using fun n : ℕ ↦ h H (S.image _).finite_toSet.isRUEB F (1 / (n + 1 : ℝ))
    (by positivity)
  let ms : ℕ → Mean G := fun n ↦ (Ms n).toMean
  obtain ⟨m, -, hmcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := ms) (by simp)
  refine ⟨m, fun p hp ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ms n (UCB.leftTranslation p.1 p.2) - ms n p.2) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hMs n p.1⁻¹ (Finset.mem_image_of_mem _ hp) (ComplexUCB.ofReal p.2)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
    have heq : (p.1⁻¹ • Ms n) (ComplexUCB.ofReal p.2) - Ms n (ComplexUCB.ofReal p.2) =
        ((ms n (UCB.leftTranslation p.1 p.2) - ms n p.2 : ℝ) : ℂ) := by
      rw [ComplexMean.smul_apply, inv_inv, ComplexUCB.leftTranslation_ofReal,
        ComplexMean.apply_ofReal, ComplexMean.apply_ofReal, Complex.ofReal_sub]
    rw [heq, Complex.norm_real, Real.norm_eq_abs] at hlt
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hlt.trans (lt_of_le_of_lt (by gcongr) hN)
  have hc : Continuous fun k : Mean G ↦ k (UCB.leftTranslation p.1 p.2) - k p.2 :=
    (continuous_eval_const _).sub (continuous_eval_const _)
  exact sub_eq_zero.1 (eq_of_nhds_neBot
    (ClusterPt.mono (MapClusterPt.continuousAt_comp hc.continuousAt hmcl) hlim).neBot)

/-- **Schneider–Thom Topological Day Theorem (`uebSeminorm` formulation)**. A topological group `G`
is amenable if and only if for every RUEB subset `H ⊆ ComplexUCB G`, every finite `F ⊆ G`, and
every `ε > 0`, there exists a state `M : ComplexMean G` in the convex hull of the Dirac states such
that `uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε` for all `g ∈ F`. -/
theorem amenable_iff_forall_rueb_exists_uebSeminorm_lt :
    Amenable G ↔ ∀ (H : Set (ComplexUCB G)), ComplexUCB.IsRUEB H →
      ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ M : ComplexMean G,
          M.toStrongDual ∈ convexHull ℝ (Set.range fun x : G ↦ (ComplexMean.dirac x).toStrongDual) ∧
          ∀ g ∈ F, ComplexUCB.uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε := by
  refine ⟨fun _ H hH F ε hε ↦ ?_, fun h ↦ amenable_of_forall_rueb_exists_complexMean ?_⟩
  · obtain ⟨s, w, M, -, hw0, hw1, hM, hlt⟩ :=
      Amenable.exists_finset_weights_dirac_uebSeminorm_lt hH F hε
    refine ⟨M, ?_, hlt⟩
    rw [convexHull_range_eq_exists_affineCombination]
    exact ⟨s, w, hw0, hw1, by rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, ← hM]⟩
  · intro H hH F ε hε
    obtain ⟨M, -, hlt⟩ := h H hH F ε hε
    exact ⟨M, fun g hg _ hf ↦ by
      simpa using ComplexUCB.norm_apply_lt_of_uebSeminorm_lt hH (hlt g hg) hf⟩

/-- **Schneider–Thom Topological Day Theorem (`convexHull` pointwise formulation)**. A topological
group `G` is amenable if and only if for every RUEB subset `H ⊆ ComplexUCB G`, every finite `F ⊆ G`,
and every `ε > 0`, there exists a state `M : ComplexMean G` in the convex hull of the Dirac states
such that `‖(g • M) f - M f‖ < ε` for all `g ∈ F` and `f ∈ H`. -/
theorem amenable_iff_forall_rueb_exists_convexHull_dirac :
    Amenable G ↔ ∀ (H : Set (ComplexUCB G)), ComplexUCB.IsRUEB H →
      ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ M : ComplexMean G,
          M.toStrongDual ∈ convexHull ℝ (Set.range fun x : G ↦ (ComplexMean.dirac x).toStrongDual) ∧
          ∀ g ∈ F, ∀ f ∈ H, ‖(g • M) f - M f‖ < ε := by
  refine ⟨fun hG H hH F ε hε ↦ ?_,
    fun h ↦ amenable_of_forall_rueb_exists_complexMean fun H hH F ε hε ↦ ?_⟩
  · obtain ⟨M, hM, hlt⟩ := amenable_iff_forall_rueb_exists_uebSeminorm_lt.1 hG H hH F ε hε
    exact ⟨M, hM, fun g hg _ hf ↦ by
      simpa using ComplexUCB.norm_apply_lt_of_uebSeminorm_lt hH (hlt g hg) hf⟩
  · obtain ⟨M, -, hlt⟩ := h H hH F ε hε; exact ⟨M, hlt⟩

/-- **Dense-subset reduction of UEB-convergence to invariance**. For any dense subset `S ⊆ G`, a
family `Ms : ι → ComplexMean G` satisfies `uebSeminorm H ((g • Ms i) - Ms i) → 0` for all `g : G`
and RUEB `H` if and only if it does so for all `s ∈ S` and RUEB `H`. -/
theorem ComplexMean.tendsto_uebSeminorm_smul_sub_iff_of_dense {ι : Type*} {l : Filter ι}
    {S : Set G} (hS : Dense S) {Ms : ι → ComplexMean G} :
    (∀ (g : G) (H : Set (ComplexUCB G)), ComplexUCB.IsRUEB H →
        Tendsto (fun i ↦ ComplexUCB.uebSeminorm H ((g • Ms i).toStrongDual - (Ms i).toStrongDual))
          l (𝓝 0)) ↔
      ∀ s ∈ S, ∀ (H : Set (ComplexUCB G)), ComplexUCB.IsRUEB H →
        Tendsto (fun i ↦ ComplexUCB.uebSeminorm H ((s • Ms i).toStrongDual - (Ms i).toStrongDual))
          l (𝓝 0) := by
  refine ⟨fun h s _ H hH ↦ h s H hH, fun h g H hH ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  have hmul : Tendsto (fun x : G ↦ x * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_mul_const g⁻¹).tendsto g
  obtain ⟨s, hsU, hsS⟩ := mem_closure_iff_nhds.1 (hS g) _
    (hmul.eventually (hH.eventually_norm_sub_lt (ε := ε / 3) (by positivity)))
  filter_upwards [(Metric.tendsto_nhds.1 (h s hsS H hH)) (ε / 3) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hi ⊢
  have hle : ComplexUCB.uebSeminorm H ((g • Ms i).toStrongDual - (Ms i).toStrongDual) ≤
      ε / 3 + ComplexUCB.uebSeminorm H ((s • Ms i).toStrongDual - (Ms i).toStrongDual) := by
    refine (ComplexUCB.uebSeminorm_le_iff hH
      (add_nonneg (by positivity) (apply_nonneg _ _))).2 fun f hf ↦ ?_
    have hshift :
        ‖ComplexUCB.leftTranslation g⁻¹ f - ComplexUCB.leftTranslation s⁻¹ f‖ ≤ ε / 3 := by
      rw [AddSubgroupClass.coe_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
      simpa [mul_assoc, norm_sub_rev, -map_inv] using (hsU f hf (g * x)).le
    have hsplit : ((g • Ms i).toStrongDual - (Ms i).toStrongDual) f =
        Ms i (ComplexUCB.leftTranslation g⁻¹ f - ComplexUCB.leftTranslation s⁻¹ f) +
          ((s • Ms i).toStrongDual - (Ms i).toStrongDual) f := by
      simp [map_sub, sub_add_sub_cancel]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (((Ms i).norm_apply_le _).trans hshift)
      (ComplexUCB.apply_le_uebSeminorm hH _ hf))
  linarith

/-- Any family of states `Ms : ι → ComplexMean G` UEB-converging to invariance along a nontrivial
filter witnesses amenability of `G`. -/
theorem Amenable.of_tendsto_uebSeminorm_smul_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ms : ι → ComplexMean G}
    (h : ∀ (g : G) (H : Set (ComplexUCB G)), ComplexUCB.IsRUEB H →
      Tendsto (fun i ↦ ComplexUCB.uebSeminorm H ((g • Ms i).toStrongDual - (Ms i).toStrongDual))
        l (𝓝 0)) : Amenable G := by
  refine Amenable.of_tendsto (l := l) (ms := fun i ↦ (Ms i).toMean) fun g f ↦ ?_
  refine squeeze_zero_norm (fun i ↦ ?_)
    (h g⁻¹ {ComplexUCB.ofReal f} (ComplexUCB.isRUEB_singleton _))
  have heq : ((g⁻¹ • Ms i).toStrongDual - (Ms i).toStrongDual) (ComplexUCB.ofReal f) =
      (((Ms i).toMean (UCB.leftTranslation g f) - (Ms i).toMean f : ℝ) : ℂ) := by
    rw [sub_apply, ComplexMean.coe_toStrongDual, ComplexMean.coe_toStrongDual,
      ComplexMean.smul_apply, inv_inv, ComplexUCB.leftTranslation_ofReal, ComplexMean.apply_ofReal,
      ComplexMean.apply_ofReal, Complex.ofReal_sub]
  rw [ComplexUCB.uebSeminorm_singleton_apply, heq, Complex.norm_real]

end TopologicalDay

/-! ### Concrete `[Nontrivial]` witnesses and strict separation -/

section Witnesses

/-- **Nontrivial positive witness for the Topological Day Theorem** on `Multiplicative ℤ`. -/
theorem exists_convexHull_dirac_uebSeminorm_lt_multiplicative_int :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    Nontrivial (Multiplicative ℤ) ∧
      ∀ (H : Set (ComplexUCB (Multiplicative ℤ))), ComplexUCB.IsRUEB H →
        ∀ (F : Finset (Multiplicative ℤ)) (ε : ℝ), 0 < ε → ∃ M : ComplexMean (Multiplicative ℤ),
          M.toStrongDual ∈ convexHull ℝ
            (Set.range fun x : Multiplicative ℤ ↦ (ComplexMean.dirac x).toStrongDual) ∧
          ∀ g ∈ F, ComplexUCB.uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  exact ⟨inferInstance, amenable_iff_forall_rueb_exists_uebSeminorm_lt.1 inferInstance⟩

/-- **Nontrivial negative witness for the Topological Day Theorem** on `FreeGroup (Fin 2)`. -/
theorem exists_rueb_not_exists_convexHull_dirac_freeGroup :
    let _ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
    have _ : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
    Nontrivial (FreeGroup (Fin 2)) ∧
      ∃ (H : Set (ComplexUCB (FreeGroup (Fin 2)))), ComplexUCB.IsRUEB H ∧
        ∃ (F : Finset (FreeGroup (Fin 2))) (ε : ℝ), 0 < ε ∧ ¬ ∃ M : ComplexMean (FreeGroup (Fin 2)),
          M.toStrongDual ∈ convexHull ℝ
            (Set.range fun x : FreeGroup (Fin 2) ↦ (ComplexMean.dirac x).toStrongDual) ∧
          ∀ g ∈ F, ComplexUCB.uebSeminorm H ((g • M).toStrongDual - M.toStrongDual) < ε := by
  let _ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  refine ⟨⟨⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩⟩, ?_⟩
  by_contra h; push Not at h
  exact not_amenable_freeGroup (amenable_iff_forall_rueb_exists_uebSeminorm_lt.2 h)

/-- Every group equipped with the indiscrete topology `⊤` is extremely amenable. -/
theorem IsExtremelyAmenable.of_eq_top {G : Type*} [Group G] [t : TopologicalSpace G]
    [IsTopologicalGroup G] (ht : t = ⊤) : IsExtremelyAmenable G := by
  refine ⟨⟨ComplexUCB.diracCharacter 1, fun g f ↦ ?_⟩⟩
  have hconst (x : G) : (f : G →ᵇ ℂ) x = (f : G →ᵇ ℂ) 1 := by
    have htop : IsOpen[⊤] ({y : G | (f : G →ᵇ ℂ) y = (f : G →ᵇ ℂ) 1}ᶜ) :=
      (congrFun (congrArg (@IsOpen G) ht) _).mp
        (isClosed_eq (f : G →ᵇ ℂ).continuous continuous_const).isOpen_compl
    rcases (TopologicalSpace.isOpen_top_iff _).1 htop with hemp | huniv
    · exact not_notMem.1 fun hx ↦ Set.eq_empty_iff_forall_notMem.1 hemp x hx
    · exact False.elim ((Set.eq_univ_iff_forall.1 huniv 1) rfl)
  simp [hconst]

/-- **Nontrivial positive witness for extreme amenability**: indiscrete `Multiplicative ℤ`. -/
theorem isExtremelyAmenable_multiplicative_int_top :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
    have _ : IsTopologicalGroup (Multiplicative ℤ) :=
      { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
    Nontrivial (Multiplicative ℤ) ∧ IsExtremelyAmenable (Multiplicative ℤ) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
  have _ : IsTopologicalGroup (Multiplicative ℤ) :=
    { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
  exact ⟨inferInstance, IsExtremelyAmenable.of_eq_top rfl⟩

/-- No nontrivial finite discrete group is extremely amenable. -/
theorem not_isExtremelyAmenable_of_discreteTopology_of_finite {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [Finite G] [Nontrivial G] :
    ¬ IsExtremelyAmenable G := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  rintro ⟨χ, hχ⟩; obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let e : G → ComplexUCB G := fun y ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun x : G ↦ if x = y then (1 : ℂ) else 0) 1 (fun _ ↦ by split_ifs <;> simp),
      mem_complexUCB_iff.2 fun ε hε ↦ by
        filter_upwards [(isOpen_discrete ({1} : Set G)).mem_nhds rfl] with u hu _
        rcases Set.mem_singleton_iff.1 hu with rfl; simpa using hε⟩
  have he_apply (y x : G) : (e y : G →ᵇ ℂ) x = if x = y then 1 else 0 := rfl
  have hmul : e 1 * ComplexUCB.leftTranslation g₀ (e 1) = 0 := ComplexUCB.ext fun x ↦ by
    rw [MulMemClass.coe_mul, mul_apply, ComplexUCB.leftTranslation_apply, he_apply, he_apply]
    by_cases hx : x = 1
    · subst hx; simp [inv_eq_one, hg₀]
    · simp [hx]
  have hsq : χ (e 1) * χ (e 1) = 0 := by
    nth_rw 2 [← hχ g₀ (e 1)]; rw [← map_mul χ, hmul, map_zero]
  have hall (y : G) : χ (e y) = 0 := by
    have htrans : ComplexUCB.leftTranslation y (e 1) = e y := ComplexUCB.ext fun _ ↦ by
      simp [he_apply, inv_mul_eq_one, eq_comm]
    rw [← htrans, hχ y (e 1), mul_self_eq_zero.1 hsq]
  have hsum : ∑ y : G, e y = 1 := ComplexUCB.ext fun _ ↦ by
    rw [AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum, Finset.sum_apply, OneMemClass.coe_one]
    simp [he_apply]
  exact one_ne_zero (by rw [← map_one χ, ← hsum, map_sum]; simp [hall] : (1 : ℂ) = 0)

/-- **Strict separation on a nontrivial group**: discrete `Multiplicative (ZMod 2)` is nontrivial
and amenable, yet not extremely amenable. -/
theorem amenable_and_not_isExtremelyAmenable_multiplicative_zmod_two :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    Nontrivial (Multiplicative (ZMod 2)) ∧ Amenable (Multiplicative (ZMod 2)) ∧
      ¬ IsExtremelyAmenable (Multiplicative (ZMod 2)) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact ⟨inferInstance, inferInstance, not_isExtremelyAmenable_of_discreteTopology_of_finite⟩

end Witnesses

end TauCeti
