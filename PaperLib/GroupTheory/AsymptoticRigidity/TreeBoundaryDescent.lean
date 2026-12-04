module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryMap
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryRigidity

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Boundary Descent, Equivariant Boundary Maps, and Factor Ergodicity

We prove boundary transitivity of `ballStab X 0`, Borel descent of right-`K_P`-invariant bounded
functions from `BMK f₀` to `TreeBoundary BMA × TreeBoundary (BMB f₀)`, construction of a
`Λ`-equivariant Borel boundary map `ψ : TreeBoundary BMA × TreeBoundary (BMB f₀) → StateSpace Z`,
and the polymorphic factor-ergodicity reduction used by the normal-subgroup factor theorem.

## Main Results

- `Group.BurgerMozes.ballStab_zero_transitive_boundary`: `ballStab X 0` acts transitively on
  `TreeBoundary X` for `3 ≤ Fintype.card X`.
- `Group.BurgerMozes.map_kHaar_smul_posEnd`: pushing `kHaar X` along `k ↦ k • posEnd x₀`
  recovers `visualMeasure X`.
- `Group.BurgerMozes.exists_lift_of_equivariant`: lifts a `bmQuotMeasure`-a.e. `H`-equivariant
  disintegration to a left-`Λ`-equivariant, `bmHaar`-a.e. right-`H`-invariant map on `BMGroup f₀`.
- `Group.BurgerMozes.exists_boundaryMap_of_pEquivariant`: builds a Borel `Λ`-equivariant map
  `TreeBoundary BMA × TreeBoundary (BMB f₀) → StateSpace Z`.
- `Group.BurgerMozes.ae_eq_fst_pullback_of_invariant`: reduces diagonal `G`-invariant sets on
  `A × X × B` to pullbacks from `A` via `H`-ergodicity on `(X, mX)`.
-/

@[expose] public section

open MeasureTheory Topology Filter Set
open PaperLib.Analysis PaperLib.Group.BurgerMozes
open scoped ENNReal NNReal BigOperators ContinuousMap

namespace Group.BurgerMozes

/-! ### 1. Boundary Transitivity, `kHaar` Pushforward, and `K · P` Decomposition -/

section BoundaryDecomposition

/-- `ballStab X 0` acts transitively on `TreeBoundary X` whenever `3 ≤ Fintype.card X`. -/
theorem ballStab_zero_transitive_boundary {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) (ξ : TreeBoundary X) :
    ∃ k ∈ AltTreeGroup.ballStab X 0, k • TreeBoundary.posEnd x₀ = ξ := by
  let S : ℕ → Set (AltTreeGroup X) := fun n ↦
    {k ∈ AltTreeGroup.ballStab X 0 |
      k • TreeBoundary.posEnd x₀ ∈ TreeBoundary.cyl (TreeBoundary.ray ξ n)}
  have hS_closed : ∀ n, IsClosed (S n) := fun n ↦
    (AltTreeGroup.isClosed_ballStab 0).inter
      ((TreeBoundary.isClosed_cyl (TreeBoundary.ray ξ n)).preimage
        (continuous_smul.comp (continuous_id.prodMk continuous_const)))
  have hS_compact : ∀ n, IsCompact (S n) := fun n ↦
    AltTreeGroup.isCompact_ballStab_zero.of_isClosed_subset (hS_closed n) (fun _ hk ↦ hk.1)
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ by
    obtain ⟨k, hk, hkeq⟩ := AltTreeGroup.ballStab_zero_transitive_sphere hX n
      ((FreeGroup.of x₀) ^ n) (TreeBoundary.ray ξ n)
      (AltTreeGroup.norm_of_pow x₀ n) (TreeBoundary.norm_ray ξ n)
    refine ⟨k, hk, ?_⟩
    rw [TreeBoundary.mem_cyl_iff, TreeBoundary.norm_ray]
    have h1 : k 1 = 1 := AltTreeGroup.mem_ballStab_zero_iff.mp hk
    have hray := TreeBoundary.ray_smul_map_ray k (TreeBoundary.posEnd x₀) (m := n)
      (by simp [h1])
    rw [TreeBoundary.ray_posEnd, hkeq, TreeBoundary.norm_ray] at hray
    exact hray
  have hS_step : ∀ n, S (n + 1) ⊆ S n := fun n k hk ↦ ⟨hk.1, by
    have hmem := hk.2
    rw [TreeBoundary.mem_cyl_iff, TreeBoundary.norm_ray] at hmem ⊢
    calc TreeBoundary.ray (k • TreeBoundary.posEnd x₀) n
        = parent (TreeBoundary.ray (k • TreeBoundary.posEnd x₀) (n + 1)) :=
            (TreeBoundary.parent_ray_succ _ n).symm
      _ = parent (TreeBoundary.ray ξ (n + 1)) := congrArg parent hmem
      _ = TreeBoundary.ray ξ n := TreeBoundary.parent_ray_succ ξ n⟩
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hS_step hS_ne (hS_compact 0) hS_closed
  have hk_all : ∀ n, k ∈ S n := Set.mem_iInter.mp hk
  refine ⟨k, (hk_all 0).1, TreeBoundary.ext_of_ray fun n ↦ ?_⟩
  have hmem := (hk_all n).2
  rwa [TreeBoundary.mem_cyl_iff, TreeBoundary.norm_ray] at hmem

/-- Pushing `TreeBoundary.kHaar X` forward along the orbit map `k ↦ k • posEnd x₀` recovers
`visualMeasure X`. -/
theorem map_kHaar_smul_posEnd {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    (TreeBoundary.kHaar X).map (fun k : AltTreeGroup X ↦ k • TreeBoundary.posEnd x₀) =
      TreeBoundary.visualMeasure X := by
  have _ := TreeBoundary.isProbabilityMeasure_kHaar (X := X)
  have horb_cont : Continuous (fun k : AltTreeGroup X ↦ k • TreeBoundary.posEnd x₀) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  have _ : IsProbabilityMeasure
      ((TreeBoundary.kHaar X).map (fun k : AltTreeGroup X ↦ k • TreeBoundary.posEnd x₀)) :=
    ⟨by rw [Measure.map_apply horb_cont.measurable .univ, Set.preimage_univ, measure_univ]⟩
  refine TreeBoundary.eq_visualMeasure_of_ballStab_zero_invariant hX fun k hk ↦ ?_
  have hkm : Measurable (fun ξ : TreeBoundary X ↦ k • ξ) :=
    (continuous_const_smul k).measurable
  rw [Measure.map_map hkm horb_cont.measurable]
  have hcomp : (fun ξ : TreeBoundary X ↦ k • ξ) ∘
      (fun g : AltTreeGroup X ↦ g • TreeBoundary.posEnd x₀) =
      (fun g : AltTreeGroup X ↦ g • TreeBoundary.posEnd x₀) ∘ (k * ·) := by
    funext g; simp [mul_smul]
  rw [hcomp, ← Measure.map_map horb_cont.measurable (continuous_const_mul k).measurable,
    TreeBoundary.map_mul_left_kHaar hk]

/-- Every element of `AltTreeGroup X` factors as `k * p` with `k ∈ ballStab X 0` and
`p ∈ endStab X x₀`. -/
lemma exists_ballStab_zero_mul_endStab {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) (g : AltTreeGroup X) :
    ∃ k ∈ AltTreeGroup.ballStab X 0, ∃ p ∈ TreeBoundary.endStab X x₀, g = k * p := by
  obtain ⟨k, hk, hkeq⟩ :=
    ballStab_zero_transitive_boundary hX x₀ (g • TreeBoundary.posEnd x₀)
  refine ⟨k, hk, k⁻¹ * g, ?_, by simp⟩
  change (k⁻¹ * g) • TreeBoundary.posEnd x₀ = TreeBoundary.posEnd x₀
  rw [mul_smul, ← hkeq, inv_smul_smul]

/-- Every element of `BMGroup f₀` factors as `k * p` with `k ∈ BMK f₀` and
`p ∈ bmEndStab f₀ x₀ y₀`. -/
lemma exists_BMK_mul_bmEndStab {f₀ : ℕ} (x₀ : BMA) (y₀ : BMB f₀) (g : BMGroup f₀) :
    ∃ k ∈ BMK f₀, ∃ p ∈ bmEndStab f₀ x₀ y₀, g = k * p := by
  obtain ⟨k₁, hk₁, p₁, hp₁, hg₁⟩ :=
    exists_ballStab_zero_mul_endStab card_BMA_ge x₀ g.1
  obtain ⟨k₂, hk₂, p₂, hp₂, hg₂⟩ :=
    exists_ballStab_zero_mul_endStab (by have := card_BMB_ge f₀; omega) y₀ g.2
  refine ⟨(k₁, k₂), mem_BMK_iff.mpr
      ⟨AltTreeGroup.mem_ballStab_zero_iff.mp hk₁, AltTreeGroup.mem_ballStab_zero_iff.mp hk₂⟩,
    (p₁, p₂), mem_bmEndStab_iff.mpr ⟨hp₁, hp₂⟩, Prod.ext hg₁ hg₂⟩

private lemma bmHaar_eq_prod (f₀ : ℕ) :
    bmHaar f₀ =
      (AltTreeGroup.altHaar (X := BMA)).prod (AltTreeGroup.altHaar (X := BMB f₀)) := by
  let ν : Measure (BMGroup f₀) :=
    (AltTreeGroup.altHaar (X := BMA)).prod (AltTreeGroup.altHaar (X := BMB f₀))
  have _ : TopologicalSpace.MetrizableSpace (BMGroup f₀) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (BMGroup f₀)
  have _ : (bmHaar f₀).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (bmHaar f₀)
  have _ : ν.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have heq : bmHaar f₀ = (Measure.haarScalarFactor (bmHaar f₀) ν : ℝ≥0∞) • ν :=
    Measure.isMulLeftInvariant_eq_smul_of_regular (bmHaar f₀) ν
  have hKset : (BMK f₀ : Set (BMGroup f₀)) =
      (AltTreeGroup.ballStab BMA 0 : Set (AltTreeGroup BMA)) ×ˢ
        (AltTreeGroup.ballStab (BMB f₀) 0 : Set (AltTreeGroup (BMB f₀))) := by
    ext g
    simp only [SetLike.mem_coe, mem_BMK_iff, Set.mem_prod, AltTreeGroup.mem_ballStab_zero_iff]
  have hνK : ν (BMK f₀ : Set (BMGroup f₀)) = 1 := by
    rw [hKset, Measure.prod_prod, AltTreeGroup.altHaar_ballStab_zero,
      AltTreeGroup.altHaar_ballStab_zero, mul_one]
  have h1 := congrArg (fun μ : Measure (BMGroup f₀) ↦ μ (BMK f₀ : Set (BMGroup f₀))) heq
  rw [bmHaar_BMK, smul_apply, smul_eq_mul, hνK, mul_one] at h1
  rw [← h1, one_smul] at heq
  exact heq

private lemma isInvInvariant_bmHaar (f₀ : ℕ) : (bmHaar f₀).IsInvInvariant := by
  have _ : (AltTreeGroup.altHaar (X := BMA)).IsInvInvariant :=
    AltTreeGroup.isInvInvariant_altHaar card_BMA_ge
  have _ : (AltTreeGroup.altHaar (X := BMB f₀)).IsInvInvariant :=
    AltTreeGroup.isInvInvariant_altHaar (by have := card_BMB_ge f₀; omega)
  refine ⟨?_⟩
  rw [bmHaar_eq_prod f₀]
  have hinv_eq : (Inv.inv : BMGroup f₀ → BMGroup f₀) = Prod.map Inv.inv Inv.inv := by
    funext p; rfl
  rw [Measure.inv, hinv_eq,
    ← Measure.map_prod_map _ _ continuous_inv.measurable continuous_inv.measurable]
  change (AltTreeGroup.altHaar (X := BMA)).inv.prod (AltTreeGroup.altHaar (X := BMB f₀)).inv = _
  rw [Measure.inv_eq_self, Measure.inv_eq_self]

private lemma restrict_bmHaar_BMK_eq_prod_kHaar (f₀ : ℕ) :
    (bmHaar f₀).restrict (BMK f₀ : Set (BMGroup f₀)) =
      (TreeBoundary.kHaar BMA).prod (TreeBoundary.kHaar (BMB f₀)) := by
  have hKset : (BMK f₀ : Set (BMGroup f₀)) =
      (AltTreeGroup.ballStab BMA 0 : Set (AltTreeGroup BMA)) ×ˢ
        (AltTreeGroup.ballStab (BMB f₀) 0 : Set (AltTreeGroup (BMB f₀))) := by
    ext g
    simp only [SetLike.mem_coe, mem_BMK_iff, Set.mem_prod, AltTreeGroup.mem_ballStab_zero_iff]
  rw [bmHaar_eq_prod f₀, hKset, ← Measure.prod_restrict]
  rfl

end BoundaryDecomposition

/-! ### 2. Borel Descent of Right-`K_P`-Invariant Bounded Functions -/

section BorelDescent

/-- Any bounded measurable function on `BMK f₀` that is almost everywhere right-invariant under
`K_P = BMK f₀ ∩ bmEndStab f₀ x₀ y₀` descends almost everywhere to a bounded Borel function on
`TreeBoundary BMA × TreeBoundary (BMB f₀)`. -/
private theorem exists_borel_descent_of_right_inv {f₀ : ℕ} (x₀ : BMA) (y₀ : BMB f₀)
    {h : ↥(BMK f₀) → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M)
    (hh_bdd : ∀ k, |h k| ≤ M)
    (hh_inv : ∀ p ∈ bmEndStab f₀ x₀ y₀, ∀ hp : p ∈ BMK f₀,
      ∀ᵐ k ∂((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)),
        h (k * ⟨p, hp⟩) = h k) :
    ∃ g : TreeBoundary BMA × TreeBoundary (BMB f₀) → ℝ,
      Measurable g ∧ (∀ b, |g b| ≤ M) ∧
      ∀ᵐ k ∂((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)),
        g (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = h k := by
  let K := ↥(BMK f₀)
  let B₁ := TreeBoundary BMA
  let B₂ := TreeBoundary (BMB f₀)
  let μK : Measure K := (bmHaar f₀).comap (Subtype.val : K → BMGroup f₀)
  have hK_open : IsOpen (BMK f₀ : Set (BMGroup f₀)) := isOpen_BMK f₀
  have hK_meas : MeasurableSet (BMK f₀ : Set (BMGroup f₀)) := hK_open.measurableSet
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_BMK f₀)
  have hcomap : ∀ s : Set K, MeasurableSet s → μK s = bmHaar f₀ (Subtype.val '' s) := fun s hs ↦
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe hK_meas).measurableSet_image.mpr ht)
      (bmHaar f₀) hs
  have _ : IsProbabilityMeasure μK := by
    refine ⟨?_⟩
    rw [hcomap Set.univ .univ, Set.image_univ, Subtype.range_coe, bmHaar_BMK]
  have _ : μK.IsMulRightInvariant := by
    refine ⟨fun k₀ ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_mul_const k₀).measurable hs,
      hcomap _ (hs.preimage (continuous_mul_const k₀).measurable), hcomap s hs]
    have himg : Subtype.val '' ((· * k₀) ⁻¹' s) =
        (· * k₀.1) ⁻¹' (Subtype.val '' s) := by
      ext g
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k * k₀, hk, rfl⟩
      · rintro ⟨k, hk, hgk⟩
        have hg_mem : g ∈ BMK f₀ := by
          have : g = k.1 * k₀.1⁻¹ := by rw [hgk, mul_inv_cancel_right]
          rw [this]; exact mul_mem k.2 (inv_mem k₀.2)
        refine ⟨⟨g, hg_mem⟩, ?_, rfl⟩
        have heq : (⟨g, hg_mem⟩ : K) * k₀ = k := Subtype.ext hgk.symm
        rwa [heq]
    rw [himg, measure_preimage_mul_right]
  have _ : SecondCountableTopology K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : TopologicalSpace.MetrizableSpace K :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable K
  have _ : μK.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μK
  -- Compact subgroup `K_P ≤ K` stabilizing `(posEnd x₀, posEnd y₀)`
  let KP : Subgroup K := (bmEndStab f₀ x₀ y₀).comap (BMK f₀).subtype
  have hKP_closed : IsClosed (KP : Set K) := by
    have hP_set : (bmEndStab f₀ x₀ y₀ : Set (BMGroup f₀)) =
        (TreeBoundary.endStab BMA x₀ : Set (AltTreeGroup BMA)) ×ˢ
          (TreeBoundary.endStab (BMB f₀) y₀ : Set (AltTreeGroup (BMB f₀))) := by
      ext g; exact mem_bmEndStab_iff
    have hP_closed : IsClosed (bmEndStab f₀ x₀ y₀ : Set (BMGroup f₀)) := by
      rw [hP_set]
      exact (TreeBoundary.isClosed_endStab x₀).prod (TreeBoundary.isClosed_endStab y₀)
    exact hP_closed.preimage continuous_subtype_val
  have _ : CompactSpace KP :=
    isCompact_iff_compactSpace.mp (isCompact_univ.of_isClosed_subset hKP_closed (subset_univ _))
  let μKP : Measure KP := Measure.haarMeasure
    (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts KP)
  have _ : IsProbabilityMeasure μKP := ⟨Measure.haarMeasure_self⟩
  -- Continuous quotient map `πK : K → B₁ × B₂`
  let πK : K → B₁ × B₂ := fun k ↦
    (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)
  have hπK_cont : Continuous πK :=
    (continuous_smul.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)).prodMk
      (continuous_smul.comp
        ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))
  have hπK_surj : Function.Surjective πK := fun ⟨ξ₁, ξ₂⟩ ↦ by
    obtain ⟨k₁, hk₁, hξ₁⟩ := ballStab_zero_transitive_boundary card_BMA_ge x₀ ξ₁
    obtain ⟨k₂, hk₂, hξ₂⟩ :=
      ballStab_zero_transitive_boundary (by have := card_BMB_ge f₀; omega) y₀ ξ₂
    refine ⟨⟨(k₁, k₂), mem_BMK_iff.mpr
      ⟨AltTreeGroup.mem_ballStab_zero_iff.mp hk₁,
        AltTreeGroup.mem_ballStab_zero_iff.mp hk₂⟩⟩, Prod.ext hξ₁ hξ₂⟩
  have hπK_quot : Topology.IsQuotientMap πK :=
    hπK_cont.isClosedMap.isQuotientMap hπK_cont hπK_surj
  -- For each `n : ℕ`, build continuous `gSeq n : B₁ × B₂ → ℝ` with `‖gSeq n‖ ≤ M` and
  -- `∫ |h k - gSeq n (πK k)| ∂μK ≤ (4 : ℝ)⁻¹ ^ n`.
  have hstep : ∀ n : ℕ, ∃ gn : B₁ × B₂ → ℝ,
      Continuous gn ∧ (∀ b, |gn b| ≤ M) ∧
      ∫ k, |h k - gn (πK k)| ∂μK ≤ (4 : ℝ)⁻¹ ^ n := fun n ↦ by
    have hh_int : Integrable h μK :=
      Integrable.of_bound hh_meas.aestronglyMeasurable M (ae_of_all _ fun k ↦ by
        rw [Real.norm_eq_abs]; exact hh_bdd k)
    have hε : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
    obtain ⟨c, -, hc_err, hc_cont, -⟩ :=
      hh_int.exists_hasCompactSupport_integral_sub_le hε
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : K, ‖c x‖ ≤ B := by
      have hcomp_img : IsCompact (Set.range (fun x : K ↦ ‖c x‖)) :=
        isCompact_range hc_cont.norm
      obtain ⟨B, hB⟩ := hcomp_img.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨B, fun x ↦ ?_⟩
      have hx := hB (Set.mem_range_self x)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hx
      exact hx
    -- Average `c` over `KP` on the right
    let cAvg : K → ℝ := fun k ↦ ∫ q : KP, c (k * q.1) ∂μKP
    have hcAvg_cont : Continuous cAvg := by
      refine continuous_of_dominated (F := fun k (q : KP) ↦ c (k * q.1))
        (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
      · intro k
        exact (hc_cont.comp
          ((continuous_const_mul k).comp continuous_subtype_val)).aestronglyMeasurable
      · intro k
        exact ae_of_all _ fun q ↦ (hB _).trans (le_max_left _ _)
      · exact ae_of_all _ fun q ↦ hc_cont.comp (continuous_mul_const q.1)
    have hcAvg_inv : ∀ (k : K) (q₀ : KP), cAvg (k * q₀.1) = cAvg k := fun k q₀ ↦ by
      dsimp only [cAvg]
      have hmul : (fun q : KP ↦ c (k * q₀.1 * q.1)) =
          (fun q : KP ↦ c (k * (q₀ * q).1)) := by
        funext q; simp [mul_assoc]
      rw [hmul]
      exact integral_mul_left_eq_self (fun q : KP ↦ c (k * q.1)) q₀
    -- Descend `cAvg` to continuous `gRaw : B₁ × B₂ → ℝ`
    let gRaw : B₁ × B₂ → ℝ := fun b ↦ cAvg (Function.surjInv hπK_surj b)
    have hgRaw_comp : ∀ k : K, gRaw (πK k) = cAvg k := fun k ↦ by
      let k₀ := Function.surjInv hπK_surj (πK k)
      have hk₀ : πK k₀ = πK k := Function.surjInv_eq hπK_surj (πK k)
      have hmem_KP : k⁻¹ * k₀ ∈ KP := by
        change (k⁻¹ * k₀).1 ∈ bmEndStab f₀ x₀ y₀
        have h1 : k₀.1.1 • TreeBoundary.posEnd x₀ = k.1.1 • TreeBoundary.posEnd x₀ :=
          congrArg Prod.fst hk₀
        have h2 : k₀.1.2 • TreeBoundary.posEnd y₀ = k.1.2 • TreeBoundary.posEnd y₀ :=
          congrArg Prod.snd hk₀
        exact mem_bmEndStab_iff.mpr
          ⟨show (k.1.1⁻¹ * k₀.1.1) • TreeBoundary.posEnd x₀ = TreeBoundary.posEnd x₀ by
              rw [mul_smul, h1, inv_smul_smul],
            show (k.1.2⁻¹ * k₀.1.2) • TreeBoundary.posEnd y₀ = TreeBoundary.posEnd y₀ by
              rw [mul_smul, h2, inv_smul_smul]⟩
      have heq : k₀ = k * (⟨k⁻¹ * k₀, hmem_KP⟩ : KP).1 := by simp
      change cAvg k₀ = cAvg k
      rw [heq]
      exact hcAvg_inv k ⟨k⁻¹ * k₀, hmem_KP⟩
    have hgRaw_cont : Continuous gRaw := by
      rw [hπK_quot.continuous_iff]
      convert hcAvg_cont using 1
      funext k; exact hgRaw_comp k
    -- Clamp `gRaw` to `[-M, M]`
    let gn : B₁ × B₂ → ℝ := fun b ↦ max (-M) (min M (gRaw b))
    have hgn_cont : Continuous gn := continuous_const.max (continuous_const.min hgRaw_cont)
    have hgn_bdd : ∀ b, |gn b| ≤ M := fun b ↦ by
      rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hclamp_le : ∀ k : K, |h k - gn (πK k)| ≤ |h k - cAvg k| := fun k ↦ by
      have hkM : -M ≤ h k ∧ h k ≤ M := abs_le.mp (hh_bdd k)
      rw [← hgRaw_comp k]
      dsimp only [gn]
      rcases le_total (gRaw (πK k)) (-M) with hle1 | hge1
      · have hmin : min M (gRaw (πK k)) = gRaw (πK k) := min_eq_right (by linarith)
        rw [hmin, max_eq_left hle1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rcases le_total (gRaw (πK k)) M with hle2 | hge2
        · rw [min_eq_right hle2, max_eq_right hge1]
        · rw [min_eq_left hge2, max_eq_right (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
    -- `L¹` estimate via Jensen + Fubini + right `KP`-invariance of `h` + right invariance of `μK`
    have hint_prod :
        Integrable (fun p : K × KP ↦ |h p.1 - c (p.1 * p.2.1)|) (μK.prod μKP) := by
      have hm : Measurable (fun p : K × KP ↦ |h p.1 - c (p.1 * p.2.1)|) :=
        continuous_abs.measurable.comp ((hh_meas.comp measurable_fst).sub
          (hc_cont.measurable.comp
            (continuous_mul.measurable.comp
              (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd)))))
      refine Integrable.of_bound hm.aestronglyMeasurable (M + max B 0) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      calc |h p.1 - c (p.1 * p.2.1)| ≤ |h p.1| + |c (p.1 * p.2.1)| := abs_sub _ _
        _ ≤ M + max B 0 := add_le_add (hh_bdd p.1)
            (by rw [← Real.norm_eq_abs]; exact (hB _).trans (le_max_left _ _))
    have hpt_jensen :
        ∀ k : K, |h k - cAvg k| ≤ ∫ q : KP, |h k - c (k * q.1)| ∂μKP := fun k ↦ by
      have hc_int_k : Integrable (fun q : KP ↦ c (k * q.1)) μKP :=
        (hc_cont.comp ((continuous_const_mul k).comp
          continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub : h k - cAvg k = ∫ q : KP, (h k - c (k * q.1)) ∂μKP := by
        rw [integral_sub (integrable_const (h k)) hc_int_k, integral_const, probReal_univ,
          one_smul]
      rw [hsub, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq
        (congrArg (fun f ↦ ∫ q : KP, f q ∂μKP) (funext fun q ↦ Real.norm_eq_abs _))
    have hcAvg_int : Integrable (fun k : K ↦ |h k - cAvg k|) μK :=
      Integrable.of_bound
        (continuous_abs.measurable.comp (hh_meas.sub hcAvg_cont.measurable)).aestronglyMeasurable
        (M + max B 0) (ae_of_all _ fun k ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          calc |h k - cAvg k| ≤ |h k| + |cAvg k| := abs_sub _ _
            _ ≤ M + max B 0 := add_le_add (hh_bdd k) (by
              rw [← Real.norm_eq_abs]
              calc ‖∫ q : KP, c (k * q.1) ∂μKP‖ ≤ ∫ q : KP, ‖c (k * q.1)‖ ∂μKP :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _ : KP, max B 0 ∂μKP := integral_mono_of_nonneg
                    (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
                    (ae_of_all _ fun q ↦ (hB _).trans (le_max_left _ _))
                _ = max B 0 := by rw [integral_const, probReal_univ, one_smul]))
    have hI1 : ∫ k, |h k - gn (πK k)| ∂μK ≤ ∫ k, |h k - cAvg k| ∂μK := by
      refine integral_mono ?_ hcAvg_int hclamp_le
      refine Integrable.of_bound
        (continuous_abs.measurable.comp
          (hh_meas.sub (hgn_cont.measurable.comp hπK_cont.measurable))).aestronglyMeasurable
        (2 * M) (ae_of_all _ fun k ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      calc |h k - gn (πK k)| ≤ |h k| + |gn (πK k)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hh_bdd k) (hgn_bdd _)
        _ = 2 * M := by ring
    have hI2 :
        ∫ k, |h k - cAvg k| ∂μK ≤ ∫ k, ∫ q : KP, |h k - c (k * q.1)| ∂μKP ∂μK :=
      integral_mono hcAvg_int hint_prod.integral_prod_left hpt_jensen
    have hI3 : ∫ k, ∫ q : KP, |h k - c (k * q.1)| ∂μKP ∂μK =
        ∫ k, |h k - c k| ∂μK := by
      rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
      have hinner : ∀ q : KP,
          ∫ k, |h k - c (k * q.1)| ∂μK = ∫ k, |h k - c k| ∂μK := fun q ↦ by
        have hinv_q : ∀ᵐ k ∂μK, h (k * q.1) = h k := hh_inv q.1.1 q.2 q.1.2
        have hcongr : ∫ k, |h k - c (k * q.1)| ∂μK = ∫ k, |h (k * q.1) - c (k * q.1)| ∂μK :=
          integral_congr_ae (hinv_q.mono fun k hk ↦ by dsimp only; rw [hk])
        rw [hcongr]
        exact integral_mul_right_eq_self (fun k : K ↦ |h k - c k|) q.1
      simp_rw [hinner, integral_const, probReal_univ, one_smul]
    refine ⟨gn, hgn_cont, hgn_bdd, ?_⟩
    calc ∫ k, |h k - gn (πK k)| ∂μK
        ≤ ∫ k, |h k - cAvg k| ∂μK := hI1
      _ ≤ ∫ k, ∫ q : KP, |h k - c (k * q.1)| ∂μKP ∂μK := hI2
      _ = ∫ k, |h k - c k| ∂μK := hI3
      _ = ∫ k, ‖h k - c k‖ ∂μK :=
          congrArg (fun f ↦ ∫ k : K, f k ∂μK) (funext fun k ↦ (Real.norm_eq_abs _).symm)
      _ ≤ (4 : ℝ)⁻¹ ^ n := hc_err
  -- Extract sequence `gSeq` and take Borel liminf on `B₁ × B₂`
  choose gSeq hgSeq_cont hgSeq_bdd hgSeq_err using hstep
  have hbad_sum :
      (∑' n : ℕ, μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}) ≠ ∞ := by
    have hmarkov : ∀ n : ℕ,
        μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|} ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
      have hle_int : (2 : ℝ)⁻¹ ^ n *
          (μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}).toReal ≤
          ∫ k, |h k - gSeq n (πK k)| ∂μK := by
        have hint : Integrable (fun k : K ↦ |h k - gSeq n (πK k)|) μK := by
          refine Integrable.of_bound
            (continuous_abs.measurable.comp
              (hh_meas.sub
                ((hgSeq_cont n).measurable.comp hπK_cont.measurable))).aestronglyMeasurable
            (2 * M) (ae_of_all _ fun k ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs]
          calc |h k - gSeq n (πK k)| ≤ |h k| + |gSeq n (πK k)| := abs_sub _ _
            _ ≤ M + M := add_le_add (hh_bdd k) (hgSeq_bdd n _)
            _ = 2 * M := by ring
        have hmeas_s : MeasurableSet {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|} :=
          measurableSet_le measurable_const
            (continuous_abs.measurable.comp
              (hh_meas.sub ((hgSeq_cont n).measurable.comp hπK_cont.measurable)))
        calc (2 : ℝ)⁻¹ ^ n *
              (μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}).toReal
            = ∫ _ in {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|},
                ((2 : ℝ)⁻¹ ^ n : ℝ) ∂μK := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ k in {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|},
                |h k - gSeq n (πK k)| ∂μK :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                hint.integrableOn hmeas_s (fun k hk ↦ hk)
          _ ≤ ∫ k, |h k - gSeq n (πK k)| ∂μK :=
              setIntegral_le_integral hint (ae_of_all _ fun _ ↦ abs_nonneg _)
      have hle_real : (μK {k : K | (2 : ℝ)⁻¹ ^ n ≤ |h k - gSeq n (πK k)|}).toReal ≤
          (2 : ℝ)⁻¹ ^ n := by
        have h4 : (4 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n := by
          rw [← mul_pow]; norm_num
        nlinarith [hgSeq_err n]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μK _)]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hgeom : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) ≠ ∞ := by
      have hconv : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (by norm_num) n) hconv]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hgeom (tsum_le_tsum hmarkov)
  have hae_ev : ∀ᵐ k ∂μK, ∀ᶠ n in atTop, |h k - gSeq n (πK k)| < (2 : ℝ)⁻¹ ^ n := by
    filter_upwards [ae_eventually_notMem hbad_sum] with k hk
    exact hk.mono fun n hn ↦ lt_of_not_ge hn
  -- Borel liminf function `g : B₁ × B₂ → ℝ`
  let g : B₁ × B₂ → ℝ := fun b ↦
    (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal - M
  have hg_meas : Measurable g := by
    have hseq : ∀ n, Measurable (fun b : B₁ × B₂ ↦ ENNReal.ofReal (gSeq n b + M)) := fun n ↦
      ENNReal.measurable_ofReal.comp ((hgSeq_cont n).measurable.add measurable_const)
    exact (ENNReal.measurable_toReal.comp (Measurable.liminf hseq)).sub measurable_const
  have hg_bdd : ∀ b, |g b| ≤ M := fun b ↦ by
    have hle : Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop ≤
        ENNReal.ofReal (2 * M) := by
      refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
      apply ENNReal.ofReal_le_ofReal
      have := (abs_le.mp (hgSeq_bdd n b)).2
      linarith
    have htoReal : (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal ≤
        2 * M := by
      calc (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal
          ≤ (ENNReal.ofReal (2 * M)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = 2 * M := ENNReal.toReal_ofReal (by linarith)
    rw [abs_le]
    have hnn : 0 ≤ (Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n b + M)) atTop).toReal :=
      ENNReal.toReal_nonneg
    exact ⟨by linarith, by linarith⟩
  refine ⟨g, hg_meas, hg_bdd, ?_⟩
  filter_upwards [hae_ev] with k hk
  have htend_real : Tendsto (fun n ↦ gSeq n (πK k)) atTop (𝓝 (h k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)) ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hk
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlt1 := hN₂ n (le_of_max_le_right hn)
    have hlt2 := hN₁ n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) n)] at hlt2
    exact hlt1.trans hlt2
  have htend_enn : Tendsto (fun n ↦ ENNReal.ofReal (gSeq n (πK k) + M)) atTop
      (𝓝 (ENNReal.ofReal (h k + M))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (htend_real.add tendsto_const_nhds)
  have hliminf : Filter.liminf (fun n ↦ ENNReal.ofReal (gSeq n (πK k) + M)) atTop =
      ENNReal.ofReal (h k + M) := htend_enn.liminf_eq
  dsimp only [g]
  rw [hliminf, ENNReal.toReal_ofReal (by linarith [(abs_le.mp (hh_bdd k)).1])]
  ring

end BorelDescent

/-! ### 3. Lifting Disintegrations and Constructing the `Λ`-Equivariant Boundary Map -/

section BoundaryMapConstruction

/-- Lift a Borel map `φ : bmFundDom f₀ Λ → StateSpace Z` that is `bmQuotMeasure`-a.e.
`H`-equivariant to a Borel map `ψ₀ : BMGroup f₀ → StateSpace Z` that is EVERYWHERE left
`Λ`-equivariant and `bmHaar`-a.e. right `H`-invariant. -/
lemma exists_lift_of_equivariant {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀))
    [Λ.FiniteIndex] (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {H : Subgroup (BMGroup f₀)}
    {φ : bmFundDom f₀ Λ → StateSpace Z} (hφ_meas : Measurable φ)
    (hφ_eq : ∀ h ∈ H, ∀ᵐ x ∂(bmQuotMeasure f₀ Λ),
      φ (h • x) = (QuotientGroup.mk (bmCocycle Λ h x) : Λ ⧸ N) • φ x) :
    ∃ ψ₀ : BMGroup f₀ → StateSpace Z, Measurable ψ₀ ∧
      (∀ (γ : Λ) (g : BMGroup f₀),
        ψ₀ (bmEmbed f₀ γ.1 * g) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ₀ g) ∧
      (∀ h ∈ H, ∀ᵐ g ∂(bmHaar f₀), ψ₀ (g * h) = ψ₀ g) := by
  classical
  have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
  have _ := isInvInvariant_bmHaar f₀
  let decomp : BMGroup f₀ → bmFundDom f₀ Λ × Λ := fun g ↦
    (bmFundDom_unique_decomp Λ g⁻¹).choose
  have hdecomp_spec : ∀ g : BMGroup f₀,
      g⁻¹ = (decomp g).1.1 * bmEmbed f₀ (decomp g).2.1 := fun g ↦
    (bmFundDom_unique_decomp Λ g⁻¹).choose_spec.1
  have hdecomp_uniq : ∀ (g : BMGroup f₀) (x : bmFundDom f₀ Λ) (lam : Λ),
      g⁻¹ = x.1 * bmEmbed f₀ lam.1 → decomp g = (x, lam) := fun g x lam h ↦
    ((bmFundDom_unique_decomp Λ g⁻¹).choose_spec.2 (x, lam) h).symm
  let ψ₀ : BMGroup f₀ → StateSpace Z := fun g ↦
    (QuotientGroup.mk (decomp g).2⁻¹ : Λ ⧸ N) • φ (decomp g).1
  have hψ₀_meas : Measurable ψ₀ := by
    let V : Λ → Set (BMGroup f₀) := fun lam ↦
      {g : BMGroup f₀ | g⁻¹ * (bmEmbed f₀ lam.1)⁻¹ ∈ bmFundDom f₀ Λ}
    have hV_open : ∀ lam : Λ, IsOpen (V lam) := fun lam ↦
      (isOpen_bmFundDom Λ).preimage (continuous_inv.mul continuous_const)
    have hV_eq : ∀ (lam : Λ) (g : BMGroup f₀), g ∈ V lam ↔ (decomp g).2 = lam := fun lam g ↦ by
      constructor
      · intro hg
        have heq : g⁻¹ = (⟨g⁻¹ * (bmEmbed f₀ lam.1)⁻¹, hg⟩ : bmFundDom f₀ Λ).1 *
            bmEmbed f₀ lam.1 := by simp [mul_assoc]
        exact congrArg Prod.snd (hdecomp_uniq g ⟨g⁻¹ * (bmEmbed f₀ lam.1)⁻¹, hg⟩ lam heq)
      · intro hlam
        change g⁻¹ * (bmEmbed f₀ lam.1)⁻¹ ∈ bmFundDom f₀ Λ
        rw [hdecomp_spec g, hlam, mul_inv_cancel_right]
        exact (decomp g).1.2
    intro A hA
    have hpre : ψ₀ ⁻¹' A = ⋃ lam : Λ,
        (V lam ∩ {g : BMGroup f₀ | g ∈ V lam ∧
          (QuotientGroup.mk lam⁻¹ : Λ ⧸ N) •
            φ (if hg : g ∈ V lam then ⟨g⁻¹ * (bmEmbed f₀ lam.1)⁻¹, hg⟩
              else Classical.arbitrary _) ∈ A}) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred]
      constructor
      · intro hg
        refine ⟨(decomp g).2, (hV_eq _ _).mpr rfl, (hV_eq _ _).mpr rfl, ?_⟩
        have hmem : g ∈ V (decomp g).2 := (hV_eq _ _).mpr rfl
        simp only [hmem, ↓reduceDIte]
        have hx : (⟨g⁻¹ * (bmEmbed f₀ (decomp g).2.1)⁻¹, hmem⟩ : bmFundDom f₀ Λ) =
            (decomp g).1 := Subtype.ext (by
          change g⁻¹ * (bmEmbed f₀ (decomp g).2.1)⁻¹ = (decomp g).1.1
          rw [hdecomp_spec g, mul_inv_cancel_right])
        rw [hx]; exact hg
      · rintro ⟨lam, hmem, -, hA'⟩
        simp only [hmem, ↓reduceDIte] at hA'
        have hlam : (decomp g).2 = lam := (hV_eq lam g).mp hmem
        have hx : (⟨g⁻¹ * (bmEmbed f₀ lam.1)⁻¹, hmem⟩ : bmFundDom f₀ Λ) = (decomp g).1 :=
          Subtype.ext (by
            change g⁻¹ * (bmEmbed f₀ lam.1)⁻¹ = (decomp g).1.1
            rw [hdecomp_spec g, hlam, mul_inv_cancel_right])
        rw [hx] at hA'
        simpa only [ψ₀, hlam] using hA'
    rw [hpre]
    refine MeasurableSet.iUnion fun lam ↦ ?_
    have hV_m : MeasurableSet (V lam) := (hV_open lam).measurableSet
    let ι : ↥(V lam) → bmFundDom f₀ Λ := fun g ↦ ⟨g.1⁻¹ * (bmEmbed f₀ lam.1)⁻¹, g.2⟩
    have hι_cont : Continuous ι :=
      ((continuous_inv.comp continuous_subtype_val).mul continuous_const).subtype_mk _
    have hsub_meas : MeasurableSet
        ((fun g : ↥(V lam) ↦ (QuotientGroup.mk lam⁻¹ : Λ ⧸ N) • φ (ι g)) ⁻¹' A) :=
      ((continuous_const_smul (QuotientGroup.mk lam⁻¹ : Λ ⧸ N)).measurable.comp
        (hφ_meas.comp hι_cont.measurable)) hA
    have heq_set : V lam ∩ {g : BMGroup f₀ | g ∈ V lam ∧
        (QuotientGroup.mk lam⁻¹ : Λ ⧸ N) •
          φ (if hg : g ∈ V lam then ⟨g⁻¹ * (bmEmbed f₀ lam.1)⁻¹, hg⟩
            else Classical.arbitrary _) ∈ A} =
        Subtype.val ''
          ((fun g : ↥(V lam) ↦ (QuotientGroup.mk lam⁻¹ : Λ ⧸ N) • φ (ι g)) ⁻¹' A) := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨hmem, -, hA'⟩
        simp only [hmem, ↓reduceDIte] at hA'
        exact ⟨⟨g, hmem⟩, hA', rfl⟩
      · rintro ⟨⟨g, hmem⟩, hA', rfl⟩
        exact ⟨hmem, hmem, by simpa only [hmem, ↓reduceDIte] using hA'⟩
    rw [heq_set]
    exact (MeasurableEmbedding.subtype_coe hV_m).measurableSet_image.mpr hsub_meas
  have hψ₀_left : ∀ (γ : Λ) (g : BMGroup f₀),
      ψ₀ (bmEmbed f₀ γ.1 * g) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ₀ g := fun γ g ↦ by
    have hinv : (bmEmbed f₀ γ.1 * g)⁻¹ = (decomp g).1.1 * bmEmbed f₀ ((decomp g).2 * γ⁻¹).1 := by
      rw [mul_inv_rev, hdecomp_spec g, mul_assoc, ← map_inv, ← map_mul]; rfl
    have hd := hdecomp_uniq (bmEmbed f₀ γ.1 * g) (decomp g).1 ((decomp g).2 * γ⁻¹) hinv
    dsimp only [ψ₀]
    rw [hd, mul_inv_rev, inv_inv, QuotientGroup.mk_mul, mul_smul]
  have hψ₀_right : ∀ h ∈ H, ∀ᵐ g ∂(bmHaar f₀), ψ₀ (g * h) = ψ₀ g := fun h hh ↦ by
    have hae_x := hφ_eq h⁻¹ (inv_mem hh)
    let E : Set (bmFundDom f₀ Λ) :=
      {x : bmFundDom f₀ Λ |
        φ (h⁻¹ • x) ≠ (QuotientGroup.mk (bmCocycle Λ h⁻¹ x) : Λ ⧸ N) • φ x}
    have hE_null : bmQuotMeasure f₀ Λ E = 0 := by
      rw [ae_iff] at hae_x
      exact hae_x
    obtain ⟨E', hEE', hE'_meas, hE'_null⟩ := exists_measurable_superset_of_null hE_null
    have hE'_haar : bmHaar f₀ (Subtype.val '' E') = 0 := by
      rw [bmQuotMeasure_apply Λ hE'_meas] at hE'_null
      rcases mul_eq_zero.mp hE'_null with hinv0 | h0
      · exact absurd hinv0 (ENNReal.inv_ne_zero.mpr (bmHaar_bmFundDom_ne_top Λ))
      · exact h0
    let bad : Set (BMGroup f₀) :=
      ⋃ lam : Λ, Inv.inv ⁻¹' ((· * bmEmbed f₀ lam.1) '' (Subtype.val '' E'))
    have hbad_null : bmHaar f₀ bad = 0 := by
      refine measure_iUnion_null fun lam ↦ ?_
      have himg : (· * bmEmbed f₀ lam.1) '' (Subtype.val '' E') =
          (· * (bmEmbed f₀ lam.1)⁻¹) ⁻¹' (Subtype.val '' E') := by
        ext g
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; simpa [mul_assoc] using hu
        · intro hg; exact ⟨g * (bmEmbed f₀ lam.1)⁻¹, hg, by simp [mul_assoc]⟩
      rw [Measure.measure_preimage_inv, himg, measure_preimage_mul_right, hE'_haar]
    refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hbad_null) fun g hg ↦ ?_
    have hx_not : (decomp g).1 ∉ E := fun hxE ↦ by
      apply hg
      refine Set.mem_iUnion.mpr ⟨(decomp g).2, ?_⟩
      change g⁻¹ ∈ (· * bmEmbed f₀ (decomp g).2.1) '' (Subtype.val '' E')
      exact ⟨(decomp g).1.1, ⟨(decomp g).1, hEE' hxE, rfl⟩, (hdecomp_spec g).symm⟩
    have hφ_at : φ (h⁻¹ • (decomp g).1) =
        (QuotientGroup.mk (bmCocycle Λ h⁻¹ (decomp g).1) : Λ ⧸ N) • φ (decomp g).1 :=
      not_not.mp hx_not
    have hinv_gh : (g * h)⁻¹ =
        (h⁻¹ • (decomp g).1).1 * bmEmbed f₀ (bmCocycle Λ h⁻¹ (decomp g).1 * (decomp g).2).1 := by
      calc (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
        _ = h⁻¹ * ((decomp g).1.1 * bmEmbed f₀ (decomp g).2.1) := by rw [hdecomp_spec g]
        _ = (h⁻¹ * (decomp g).1.1) * bmEmbed f₀ (decomp g).2.1 := (mul_assoc _ _ _).symm
        _ = ((h⁻¹ • (decomp g).1).1 * bmEmbed f₀ (bmCocycle Λ h⁻¹ (decomp g).1).1) *
              bmEmbed f₀ (decomp g).2.1 := by rw [bmFundAction_mul_bmCocycle, smul_bmFundDom_def]
        _ = _ := by rw [mul_assoc, ← map_mul]; rfl
    have hd := hdecomp_uniq (g * h) (h⁻¹ • (decomp g).1)
      (bmCocycle Λ h⁻¹ (decomp g).1 * (decomp g).2) hinv_gh
    change (QuotientGroup.mk (decomp (g * h)).2⁻¹ : Λ ⧸ N) • φ (decomp (g * h)).1 = _
    rw [hd, hφ_at, mul_inv_rev, QuotientGroup.mk_mul, mul_smul,
      ← mul_smul (QuotientGroup.mk (bmCocycle Λ h⁻¹ (decomp g).1)⁻¹ : Λ ⧸ N),
      ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul]
  exact ⟨ψ₀, hψ₀_meas, hψ₀_left, hψ₀_right⟩

private lemma exists_stateMap_of_dense_coords
    {B Z : Type*} [MeasurableSpace B]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    {D₀ : Submodule ℚ C(Z, ℝ)} [Countable D₀]
    (hD₀_dense : Dense (D₀ : Set C(Z, ℝ))) (h1_mem_D₀ : (1 : C(Z, ℝ)) ∈ D₀)
    {gD : D₀ → B → ℝ} (hgD_meas : ∀ d : D₀, Measurable (gD d)) :
    ∃ ψ : B → StateSpace Z, Measurable ψ ∧
      ∀ b : B,
        (∀ d₁ d₂ : D₀, gD (d₁ + d₂) b = gD d₁ b + gD d₂ b) →
        (∀ (q : ℚ) (d : D₀), gD (q • d) b = (q : ℝ) * gD d b) →
        gD ⟨1, h1_mem_D₀⟩ b = 1 →
        (∀ d : D₀, |gD d b| ≤ ‖d.1‖) →
        ∀ d : D₀, (ψ b).1 d.1 = gD d b := by
  classical
  let ΩB : Set B :=
    (⋂ (d₁ : D₀) (d₂ : D₀), {b | gD (d₁ + d₂) b = gD d₁ b + gD d₂ b}) ∩
    (⋂ (q : ℚ) (d : D₀), {b | gD (q • d) b = (q : ℝ) * gD d b}) ∩
    {b | gD ⟨1, h1_mem_D₀⟩ b = 1} ∩
    (⋂ d : D₀, {b | |gD d b| ≤ ‖d.1‖})
  have hΩB_meas : MeasurableSet ΩB :=
    (((MeasurableSet.iInter fun d₁ ↦ MeasurableSet.iInter fun d₂ ↦
        measurableSet_eq_fun (hgD_meas (d₁ + d₂)) ((hgD_meas d₁).add (hgD_meas d₂))).inter
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun d ↦
        measurableSet_eq_fun (hgD_meas (q • d)) (measurable_const.mul (hgD_meas d)))).inter
      (measurableSet_eq_fun (hgD_meas ⟨1, h1_mem_D₀⟩) measurable_const)).inter
      (MeasurableSet.iInter fun d ↦
        measurableSet_le (continuous_abs.measurable.comp (hgD_meas d)) measurable_const)
  have hlip : ∀ (b : B), b ∈ ΩB → LipschitzWith 1 (fun d : D₀ ↦ gD d b) := fun b hb ↦
    LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hadd : ∀ a c : D₀, gD (a + c) b = gD a b + gD c b := fun a c ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hb.1.1.1 a) c
      have hbdd : ∀ d : D₀, |gD d b| ≤ ‖d.1‖ := fun d ↦ Set.mem_iInter.mp hb.2 d
      have hsub : gD (d₁ - d₂) b = gD d₁ b - gD d₂ b := by
        have h1 := hadd (d₁ - d₂) d₂
        rw [sub_add_cancel] at h1; linarith
      rw [← hsub]
      exact hbdd (d₁ - d₂)
  let mkState : (b : B) → b ∈ ΩB → StateSpace Z := fun b hb ↦
    have hadd : ∀ d₁ d₂ : D₀, gD (d₁ + d₂) b = gD d₁ b + gD d₂ b := fun d₁ d₂ ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hb.1.1.1 d₁) d₂
    have hsmul : ∀ (q : ℚ) (d : D₀), gD (q • d) b = (q : ℝ) * gD d b := fun q d ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hb.1.1.2 q) d
    have hone : gD ⟨1, h1_mem_D₀⟩ b = 1 := hb.1.2
    have hbdd : ∀ d : D₀, |gD d b| ≤ ‖d.1‖ := fun d ↦ Set.mem_iInter.mp hb.2 d
    let Lfun : C(Z, ℝ) → ℝ := hD₀_dense.extend (fun d : D₀ ↦ gD d b)
    have hLfun_cont : Continuous Lfun :=
      (hD₀_dense.uniformContinuous_extend (hlip b hb).uniformContinuous).continuous
    have hLfun_eq : ∀ d : D₀, Lfun d.1 = gD d b := fun d ↦
      hD₀_dense.extend_of_ind (hlip b hb).uniformContinuous d
    have hLfun_add : ∀ f₁ f₂ : C(Z, ℝ), Lfun (f₁ + f₂) = Lfun f₁ + Lfun f₂ := fun f₁ f₂ ↦ by
      have h_eq : Set.EqOn (fun p : C(Z, ℝ) × C(Z, ℝ) ↦ Lfun (p.1 + p.2))
          (fun p ↦ Lfun p.1 + Lfun p.2) ((D₀ : Set C(Z, ℝ)) ×ˢ (D₀ : Set C(Z, ℝ))) := by
        rintro ⟨d₁, d₂⟩ ⟨hd₁, hd₂⟩
        change Lfun ((⟨d₁, hd₁⟩ + ⟨d₂, hd₂⟩ : D₀).1) = Lfun d₁ + Lfun d₂
        rw [hLfun_eq, hLfun_eq ⟨d₁, hd₁⟩, hLfun_eq ⟨d₂, hd₂⟩, hadd]
      exact congrFun ((hLfun_cont.comp continuous_add).ext_on (hD₀_dense.prod hD₀_dense)
        ((hLfun_cont.comp continuous_fst).add (hLfun_cont.comp continuous_snd)) h_eq) (f₁, f₂)
    have hLfun_smul : ∀ (r : ℝ) (f : C(Z, ℝ)), Lfun (r • f) = r * Lfun f := fun r f ↦ by
      have hrat : ∀ (q : ℚ), Lfun ((q : ℝ) • f) = (q : ℝ) * Lfun f := fun q ↦ by
        have h_eq : Set.EqOn (fun g : C(Z, ℝ) ↦ Lfun ((q : ℝ) • g))
            (fun g ↦ (q : ℝ) * Lfun g) (D₀ : Set C(Z, ℝ)) := fun d hd ↦ by
          change Lfun (q • (⟨d, hd⟩ : D₀)).1 = (q : ℝ) * Lfun d
          rw [hLfun_eq, hLfun_eq ⟨d, hd⟩, hsmul]
        exact congrFun ((hLfun_cont.comp (continuous_const_smul (q : ℝ))).ext_on hD₀_dense
          (continuous_const.mul hLfun_cont) h_eq) f
      have h_eq : Set.EqOn (fun t : ℝ ↦ Lfun (t • f)) (fun t : ℝ ↦ t * Lfun f)
          (Set.range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨q, rfl⟩; exact hrat q
      exact congrFun ((hLfun_cont.comp (continuous_id.smul continuous_const)).ext_on
        Rat.denseRange_cast (continuous_id.mul continuous_const) h_eq) r
    have hL_bdd : ∀ f : C(Z, ℝ), |Lfun f| ≤ ‖f‖ := fun f ↦ by
      have hcl : IsClosed {g : C(Z, ℝ) | |Lfun g| ≤ ‖g‖} :=
        isClosed_le hLfun_cont.abs continuous_norm
      have hsub : (D₀ : Set C(Z, ℝ)) ⊆ {g : C(Z, ℝ) | |Lfun g| ≤ ‖g‖} := fun g hg ↦ by
        change |Lfun (⟨g, hg⟩ : D₀).1| ≤ ‖g‖
        rw [hLfun_eq]; exact hbdd ⟨g, hg⟩
      have huniv : Set.univ ⊆ {g : C(Z, ℝ) | |Lfun g| ≤ ‖g‖} := by
        rw [← hD₀_dense.closure_eq]
        exact closure_minimal hsub hcl
      exact huniv (Set.mem_univ f)
    let Lclm : StrongDual ℝ C(Z, ℝ) :=
      LinearMap.mkContinuous
        { toFun := Lfun, map_add' := hLfun_add, map_smul' := hLfun_smul }
        1 fun f ↦ by rw [one_mul, Real.norm_eq_abs]; exact hL_bdd f
    have hL_norm : ‖Lclm‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hL_one : Lclm 1 = 1 := (hLfun_eq ⟨1, h1_mem_D₀⟩).trans hone
    ⟨WeakDual.toStrongDual.symm Lclm,
      mem_stateSpace_iff.mpr
        ⟨fun f hf ↦ pos_of_norm_le_one_of_apply_one hL_norm hL_one hf, hL_one⟩⟩
  have hmkState_eq : ∀ (b : B) (hb : b ∈ ΩB) (d : D₀), (mkState b hb).1 d.1 = gD d b :=
    fun b hb d ↦ hD₀_dense.extend_of_ind (hlip b hb).uniformContinuous d
  let z₀ : Z := Classical.arbitrary Z
  let ψ : B → StateSpace Z := fun b ↦ if hb : b ∈ ΩB then mkState b hb else evalState z₀
  have hψ_meas : Measurable ψ := by
    have hcl := isClosedEmbedding_stateEvalOn (Z := Z) hD₀_dense
    have hme : MeasurableEmbedding (stateEvalOn (Z := Z) (D₀ : Set C(Z, ℝ))) :=
      hcl.measurableEmbedding
    rw [← hme.measurable_comp_iff, measurable_pi_iff]
    intro d
    have hcomp : (fun b : B ↦ stateEvalOn (Z := Z) (D₀ : Set C(Z, ℝ)) (ψ b) d) =
        fun b : B ↦ (ψ b).1 d.1 := funext fun b ↦ stateEvalOn_apply _ _ _
    have heq : (fun b : B ↦ (ψ b).1 d.1) = Set.piecewise ΩB (gD d) (fun _ ↦ d.1 z₀) := by
      funext b
      by_cases hb : b ∈ ΩB
      · simp only [ψ, hb, ↓reduceDIte, Set.piecewise_eq_of_mem _ _ _ hb, hmkState_eq b hb d]
      · simp only [ψ, hb, ↓reduceDIte, Set.piecewise_eq_of_notMem _ _ _ hb, evalState_apply]
    change Measurable (fun b : B ↦ stateEvalOn (Z := Z) (D₀ : Set C(Z, ℝ)) (ψ b) d)
    rw [hcomp, heq]
    exact Measurable.piecewise hΩB_meas (hgD_meas d) measurable_const
  refine ⟨ψ, hψ_meas, fun b h1 h2 h3 h4 d ↦ ?_⟩
  have hb : b ∈ ΩB := ⟨⟨⟨Set.mem_iInter.mpr fun d₁ ↦ Set.mem_iInter.mpr fun d₂ ↦ h1 d₁ d₂,
    Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun d ↦ h2 q d⟩, h3⟩,
    Set.mem_iInter.mpr fun d ↦ h4 d⟩
  simp only [ψ, hb, ↓reduceDIte, hmkState_eq b hb d]

private lemma exists_countable_dense_ratSubmodule
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] :
    ∃ D₀ : Submodule ℚ C(Z, ℝ),
      Dense (D₀ : Set C(Z, ℝ)) ∧ (1 : C(Z, ℝ)) ∈ D₀ ∧ Countable D₀ := by
  obtain ⟨S₀, hS₀_count, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense C(Z, ℝ)
  let S₁ : Set C(Z, ℝ) := insert (1 : C(Z, ℝ)) S₀
  have hS₁_count : Countable S₁ := (hS₀_count.insert 1).to_subtype
  let D₀ : Submodule ℚ C(Z, ℝ) := Submodule.span ℚ S₁
  have hD₀_dense : Dense (D₀ : Set C(Z, ℝ)) :=
    hS₀_dense.mono (fun f hf ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hf))
  have h1_mem_D₀ : (1 : C(Z, ℝ)) ∈ D₀ := Submodule.subset_span (Set.mem_insert 1 S₀)
  have hD₀_count : Countable D₀ := by
    let lin : (S₁ →₀ ℚ) → D₀ := fun c ↦
      ⟨Finsupp.linearCombination ℚ (Subtype.val : S₁ → C(Z, ℝ)) c, by
        rw [Finsupp.linearCombination_apply]
        exact Submodule.sum_mem D₀ fun s _ ↦
          Submodule.smul_mem D₀ _ (Submodule.subset_span s.2)⟩
    have hsurj : Function.Surjective lin := fun ⟨f, hf⟩ ↦ by
      rw [Submodule.mem_span_set'] at hf
      obtain ⟨n, q, g, hsum⟩ := hf
      refine ⟨∑ i : Fin n, Finsupp.single (g i) (q i), Subtype.ext ?_⟩
      simp [lin, map_sum, Finsupp.linearCombination_single, hsum]
    exact Function.Surjective.countable hsurj
  exact ⟨D₀, hD₀_dense, h1_mem_D₀, hD₀_count⟩

private lemma map_comap_BMK_piB {f₀ : ℕ} (x₀ : BMA) (y₀ : BMB f₀) :
    ((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)).map
      (fun k : ↥(BMK f₀) ↦ (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)) =
    (TreeBoundary.visualMeasure BMA).prod (TreeBoundary.visualMeasure (BMB f₀)) := by
  let K := ↥(BMK f₀)
  let μK : Measure K := (bmHaar f₀).comap (Subtype.val : K → BMGroup f₀)
  have hK_meas : MeasurableSet (BMK f₀ : Set (BMGroup f₀)) := (isOpen_BMK f₀).measurableSet
  have hcomap : ∀ s : Set K, MeasurableSet s → μK s = bmHaar f₀ (Subtype.val '' s) := fun s hs ↦
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe hK_meas).measurableSet_image.mpr ht)
      (bmHaar f₀) hs
  let π_B : BMGroup f₀ → TreeBoundary BMA × TreeBoundary (BMB f₀) := fun g ↦
    (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀)
  have hπB_cont : Continuous π_B :=
    (continuous_smul.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_snd.prodMk continuous_const))
  have h1 : μK.map (Subtype.val : K → BMGroup f₀) =
      (bmHaar f₀).restrict (BMK f₀ : Set (BMGroup f₀)) := by
    ext s hs
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      hcomap _ (hs.preimage continuous_subtype_val.measurable),
      Measure.restrict_apply hs, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have h2 : μK.map (fun k : K ↦ π_B k.1) =
      ((bmHaar f₀).restrict (BMK f₀ : Set (BMGroup f₀))).map π_B := by
    rw [← h1, Measure.map_map hπB_cont.measurable continuous_subtype_val.measurable]; rfl
  rw [h2, restrict_bmHaar_BMK_eq_prod_kHaar]
  have hπB_eq : π_B = Prod.map (fun g : AltTreeGroup BMA ↦ g • TreeBoundary.posEnd x₀)
      (fun g : AltTreeGroup (BMB f₀) ↦ g • TreeBoundary.posEnd y₀) := rfl
  have _ := TreeBoundary.isProbabilityMeasure_kHaar (X := BMA)
  have _ := TreeBoundary.isProbabilityMeasure_kHaar (X := BMB f₀)
  have hm1 : Measurable (fun g : AltTreeGroup BMA ↦ g • TreeBoundary.posEnd x₀) :=
    (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
  have hm2 : Measurable (fun g : AltTreeGroup (BMB f₀) ↦ g • TreeBoundary.posEnd y₀) :=
    (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
  rw [hπB_eq, ← Measure.map_prod_map _ _ hm1 hm2,
    map_kHaar_smul_posEnd card_BMA_ge x₀,
    map_kHaar_smul_posEnd (by have := card_BMB_ge f₀; omega) y₀]

private lemma extend_ae_eq_of_BMK_right_inv {f₀ : ℕ} (x₀ : BMA) (y₀ : BMB f₀) {α : Type*}
    {ψ₀ : BMGroup f₀ → α} {ψ : TreeBoundary BMA × TreeBoundary (BMB f₀) → α}
    (hψ₀_right : ∀ h ∈ bmEndStab f₀ x₀ y₀, ∀ᵐ g ∂(bmHaar f₀), ψ₀ (g * h) = ψ₀ g)
    (hae_BMK : bmHaar f₀
      {g : BMGroup f₀ | g ∈ BMK f₀ ∧
        ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) ≠ ψ₀ g} = 0) :
    ∀ᵐ g ∂(bmHaar f₀),
      ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) = ψ₀ g := by
  let π_B : BMGroup f₀ → TreeBoundary BMA × TreeBoundary (BMB f₀) := fun g ↦
    (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀)
  let cov : ↥(bmEndStab f₀ x₀ y₀) → Set (BMGroup f₀) := fun p ↦
    (· * p.1) '' (BMK f₀ : Set (BMGroup f₀))
  have hcov_open : ∀ p : ↥(bmEndStab f₀ x₀ y₀), IsOpen (cov p) := fun p ↦
    (Homeomorph.mulRight p.1).isOpenMap _ (isOpen_BMK f₀)
  have hcov_univ : (⋃ p : ↥(bmEndStab f₀ x₀ y₀), cov p) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk, p, hp, rfl⟩ := exists_BMK_mul_bmEndStab x₀ y₀ g
    exact ⟨⟨p, hp⟩, k, hk, rfl⟩
  obtain ⟨P₀, hP₀_count, hP₀_eq⟩ := TopologicalSpace.isOpen_iUnion_countable cov hcov_open
  have _ : Countable P₀ := hP₀_count.to_subtype
  have hP₀_univ : (⋃ p : P₀, cov p.1) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hg : g ∈ ⋃ i ∈ P₀, cov i := by rw [hP₀_eq, hcov_univ]; trivial
    obtain ⟨i, hi, hg'⟩ := Set.mem_iUnion₂.mp hg
    exact ⟨⟨i, hi⟩, hg'⟩
  rw [ae_iff]
  have hsub : {g : BMGroup f₀ | ¬ ψ (π_B g) = ψ₀ g} ⊆
      ⋃ p : P₀, {g : BMGroup f₀ | g ∈ cov p.1 ∧ ψ (π_B g) ≠ ψ₀ g} := fun g hg ↦ by
    have : g ∈ ⋃ p : P₀, cov p.1 := hP₀_univ.symm ▸ Set.mem_univ g
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp this
    exact Set.mem_iUnion.mpr ⟨p, hp, hg⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  have hright_p := hψ₀_right p.1.1 p.1.2
  rw [ae_iff] at hright_p
  have hπ_inv : ∀ k : BMGroup f₀, π_B (k * p.1.1) = π_B k := fun k ↦ by
    refine Prod.ext ?_ ?_
    · change (k.1 * p.1.1.1) • TreeBoundary.posEnd x₀ = k.1 • TreeBoundary.posEnd x₀
      rw [mul_smul]; exact congrArg (k.1 • ·) (mem_bmEndStab_iff.mp p.1.2).1
    · change (k.2 * p.1.1.2) • TreeBoundary.posEnd y₀ = k.2 • TreeBoundary.posEnd y₀
      rw [mul_smul]; exact congrArg (k.2 • ·) (mem_bmEndStab_iff.mp p.1.2).2
  have hpre_sub : {g : BMGroup f₀ | g ∈ cov p.1 ∧ ψ (π_B g) ≠ ψ₀ g} ⊆
      (· * p.1.1⁻¹) ⁻¹'
        ({k : BMGroup f₀ | k ∈ BMK f₀ ∧ ψ (π_B k) ≠ ψ₀ k} ∪
          {k : BMGroup f₀ | ¬ ψ₀ (k * p.1.1) = ψ₀ k}) := by
    rintro g ⟨⟨k, hk, rfl⟩, hne⟩
    simp only [Set.mem_preimage, mul_inv_cancel_right, Set.mem_union, Set.mem_ofPred]
    by_cases h1 : ψ₀ (k * p.1.1) = ψ₀ k
    · left; exact ⟨hk, by rwa [← hπ_inv k, ← h1]⟩
    · right; exact h1
  refine measure_mono_null hpre_sub ?_
  rw [measure_preimage_mul_right]
  exact measure_union_null hae_BMK hright_p

private lemma comap_BMK_apply {f₀ : ℕ} (s : Set ↥(BMK f₀)) (hs : MeasurableSet s) :
    (bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀) s =
      bmHaar f₀ (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦
      (MeasurableEmbedding.subtype_coe (isOpen_BMK f₀).measurableSet).measurableSet_image.mpr ht)
    (bmHaar f₀) hs

private lemma exists_coord_descent_BMK {f₀ : ℕ} (x₀ : BMA) (y₀ : BMB f₀)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {ψ₀ : BMGroup f₀ → StateSpace Z} (hψ₀_meas : Measurable ψ₀)
    (hψ₀_right : ∀ h ∈ bmEndStab f₀ x₀ y₀, ∀ᵐ g ∂(bmHaar f₀), ψ₀ (g * h) = ψ₀ g)
    (f : C(Z, ℝ)) :
    ∃ gd : TreeBoundary BMA × TreeBoundary (BMB f₀) → ℝ, Measurable gd ∧
      ∀ᵐ k ∂((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)),
        gd (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = (ψ₀ k.1).1 f := by
  have hcont_ev : Continuous (fun μ : StateSpace Z ↦ μ.1 f) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) f).comp continuous_subtype_val
  have hh_meas : Measurable (fun k : ↥(BMK f₀) ↦ (ψ₀ k.1).1 f) :=
    hcont_ev.measurable.comp (hψ₀_meas.comp continuous_subtype_val.measurable)
  have hh_inv : ∀ p ∈ bmEndStab f₀ x₀ y₀, ∀ hp : p ∈ BMK f₀,
      ∀ᵐ k ∂((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)),
        (ψ₀ (k * ⟨p, hp⟩).1).1 f = (ψ₀ k.1).1 f := fun p hp hpK ↦ by
    have hae_G : bmHaar f₀ {g : BMGroup f₀ | ¬ ψ₀ (g * p) = ψ₀ g} = 0 :=
      ae_iff.mp (hψ₀_right p hp)
    have hmul_eq : (fun k : ↥(BMK f₀) ↦ (ψ₀ (k * ⟨p, hpK⟩).1).1 f) =
        fun k : ↥(BMK f₀) ↦ (ψ₀ (k.1 * p)).1 f := rfl
    have hh_shift : Measurable (fun k : ↥(BMK f₀) ↦ (ψ₀ (k * ⟨p, hpK⟩).1).1 f) := by
      rw [hmul_eq]
      exact (hcont_ev.measurable.comp
        (hψ₀_meas.comp (continuous_mul_const p).measurable)).comp
          continuous_subtype_val.measurable
    have hs_m : MeasurableSet
        {k : ↥(BMK f₀) | ¬ (ψ₀ (k * ⟨p, hpK⟩).1).1 f = (ψ₀ k.1).1 f} :=
      (measurableSet_eq_fun hh_shift hh_meas).compl
    rw [ae_iff, comap_BMK_apply _ hs_m]
    refine measure_mono_null ?_ hae_G
    rintro _ ⟨k, hk, rfl⟩ heq
    exact hk (congrArg (fun μ : StateSpace Z ↦ μ.1 f) heq)
  obtain ⟨gd, hgd_meas, -, hgd_ae⟩ :=
    exists_borel_descent_of_right_inv x₀ y₀ hh_meas (norm_nonneg f)
      (fun k ↦ abs_stateSpace_apply_le (ψ₀ k.1) f) hh_inv
  exact ⟨gd, hgd_meas, hgd_ae⟩

private lemma exists_boundaryMap_of_right_inv_lift {f₀ : ℕ} (x₀ : BMA) (y₀ : BMB f₀)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z]
    {ψ₀ : BMGroup f₀ → StateSpace Z} (hψ₀_meas : Measurable ψ₀)
    (hψ₀_right : ∀ h ∈ bmEndStab f₀ x₀ y₀, ∀ᵐ g ∂(bmHaar f₀), ψ₀ (g * h) = ψ₀ g) :
    ∃ ψ : TreeBoundary BMA × TreeBoundary (BMB f₀) → StateSpace Z, Measurable ψ ∧
      ∀ᵐ g ∂(bmHaar f₀),
        ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) = ψ₀ g := by
  classical
  obtain ⟨D₀, hD₀_dense, h1_mem_D₀, hD₀_count⟩ := exists_countable_dense_ratSubmodule (Z := Z)
  have hcoord : ∀ d : D₀, ∃ gd : TreeBoundary BMA × TreeBoundary (BMB f₀) → ℝ, Measurable gd ∧
      ∀ᵐ k ∂((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)),
        gd (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) =
          (ψ₀ k.1).1 d.1 :=
    fun d ↦ exists_coord_descent_BMK x₀ y₀ hψ₀_meas hψ₀_right d.1
  choose gD hgD_meas hgD_ae using hcoord
  obtain ⟨ψ, hψ_meas, hψ_spec⟩ :=
    exists_stateMap_of_dense_coords (B := TreeBoundary BMA × TreeBoundary (BMB f₀)) (Z := Z)
      hD₀_dense h1_mem_D₀ hgD_meas
  have hae_K : ∀ᵐ k ∂((bmHaar f₀).comap (Subtype.val : ↥(BMK f₀) → BMGroup f₀)),
      ψ (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = ψ₀ k.1 := by
    filter_upwards [ae_all_iff.mpr hgD_ae] with k hk
    refine injective_stateEvalOn hD₀_dense (funext fun d ↦ ?_)
    rw [stateEvalOn_apply, stateEvalOn_apply, hψ_spec _
      (fun d₁ d₂ ↦ by rw [hk (d₁ + d₂), hk d₁, hk d₂]; exact map_add (ψ₀ k.1).1 d₁.1 d₂.1)
      (fun q d ↦ by
        rw [hk (q • d), hk d]
        change (ψ₀ k.1).1 ((q : ℝ) • d.1) = (q : ℝ) * (ψ₀ k.1).1 d.1
        rw [map_smul, smul_eq_mul])
      (by rw [hk ⟨1, h1_mem_D₀⟩]; exact stateSpace_apply_one (ψ₀ k.1))
      (fun d ↦ by rw [hk d]; exact abs_stateSpace_apply_le (ψ₀ k.1) d.1) d, hk d]
  have hπK_cont : Continuous (fun k : ↥(BMK f₀) ↦
      (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)) :=
    ((continuous_smul.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_snd.prodMk continuous_const))).comp
        continuous_subtype_val
  have hae_BMK : bmHaar f₀
      {g : BMGroup f₀ | g ∈ BMK f₀ ∧
        ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) ≠ ψ₀ g} = 0 := by
    have hset_m : MeasurableSet
        {k : ↥(BMK f₀) |
          ¬ ψ (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀) = ψ₀ k.1} :=
      (measurableSet_eq_fun (hψ_meas.comp hπK_cont.measurable)
        (hψ₀_meas.comp continuous_subtype_val.measurable)).compl
    rw [ae_iff, comap_BMK_apply _ hset_m] at hae_K
    refine measure_mono_null ?_ hae_K
    rintro g ⟨hgK, hne⟩
    exact ⟨⟨g, hgK⟩, hne, rfl⟩
  exact ⟨ψ, hψ_meas, extend_ae_eq_of_BMK_right_inv x₀ y₀ hψ₀_right hae_BMK⟩

private lemma ae_equivariant_of_ae_lift {f₀ : ℕ}
    (Λ : Subgroup (burgerMozesAmbient f₀))
    (N : Subgroup Λ) [N.Normal] (x₀ : BMA) (y₀ : BMB f₀)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ₀ : BMGroup f₀ → StateSpace Z}
    (hψ₀_left : ∀ γ : Λ, ∀ g : BMGroup f₀,
      ψ₀ (bmEmbed f₀ γ.1 * g) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ₀ g)
    {ψ : TreeBoundary BMA × TreeBoundary (BMB f₀) → StateSpace Z} (hψ_meas : Measurable ψ)
    (hae_G : ∀ᵐ g ∂(bmHaar f₀),
      ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) = ψ₀ g)
    (γ : Λ) :
    ∀ᵐ b ∂((TreeBoundary.visualMeasure BMA).prod (TreeBoundary.visualMeasure (BMB f₀))),
      ψ ((bmEmbed f₀ γ.1).1 • b.1, (bmEmbed f₀ γ.1).2 • b.2) =
        (QuotientGroup.mk γ : Λ ⧸ N) • ψ b := by
  let h : BMGroup f₀ := bmEmbed f₀ γ.1
  have hshift_G : ∀ᵐ g ∂(bmHaar f₀),
      ψ ((h * g).1 • TreeBoundary.posEnd x₀, (h * g).2 • TreeBoundary.posEnd y₀) =
        ψ₀ (h * g) :=
    (measurePreserving_mul_left (bmHaar f₀) h).quasiMeasurePreserving.ae_eq_comp hae_G
  have hcomb_G : ∀ᵐ g ∂(bmHaar f₀),
      ψ (h.1 • (g.1 • TreeBoundary.posEnd x₀), h.2 • (g.2 • TreeBoundary.posEnd y₀)) =
        (QuotientGroup.mk γ : Λ ⧸ N) •
          ψ (g.1 • TreeBoundary.posEnd x₀, g.2 • TreeBoundary.posEnd y₀) := by
    filter_upwards [hae_G, hshift_G] with g hg1 hg2
    have hπh : (h.1 • (g.1 • TreeBoundary.posEnd x₀), h.2 • (g.2 • TreeBoundary.posEnd y₀)) =
        ((h * g).1 • TreeBoundary.posEnd x₀, (h * g).2 • TreeBoundary.posEnd y₀) :=
      Prod.ext (mul_smul h.1 g.1 _).symm (mul_smul h.2 g.2 _).symm
    rw [hπh, hg2, hψ₀_left γ g, hg1]
  have hbad_meas : MeasurableSet
      {b : TreeBoundary BMA × TreeBoundary (BMB f₀) |
        ψ (h.1 • b.1, h.2 • b.2) ≠ (QuotientGroup.mk γ : Λ ⧸ N) • ψ b} :=
    (measurableSet_eq_fun
      (hψ_meas.comp
        (((continuous_const_smul h.1).measurable.comp measurable_fst).prodMk
          ((continuous_const_smul h.2).measurable.comp measurable_snd)))
      ((continuous_const_smul (QuotientGroup.mk γ : Λ ⧸ N)).measurable.comp hψ_meas)).compl
  have hπK_cont : Continuous (fun k : ↥(BMK f₀) ↦
      (k.1.1 • TreeBoundary.posEnd x₀, k.1.2 • TreeBoundary.posEnd y₀)) :=
    ((continuous_smul.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_snd.prodMk continuous_const))).comp
        continuous_subtype_val
  rw [ae_iff, ← map_comap_BMK_piB x₀ y₀, Measure.map_apply hπK_cont.measurable hbad_meas,
    comap_BMK_apply _ (hbad_meas.preimage hπK_cont.measurable)]
  rw [ae_iff] at hcomb_G
  refine measure_mono_null ?_ hcomb_G
  rintro _ ⟨k, hk, rfl⟩
  exact hk

/-- Existence of a Borel `Λ`-equivariant boundary map
`ψ : TreeBoundary BMA × TreeBoundary (BMB f₀) → StateSpace Z`. -/
theorem exists_boundaryMap_of_pEquivariant {f₀ : ℕ}
    (Λ : Subgroup (burgerMozesAmbient f₀)) [Λ.FiniteIndex]
    (N : Subgroup Λ) [N.Normal] (x₀ : BMA) (y₀ : BMB f₀)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z] :
    ∃ ψ : TreeBoundary BMA × TreeBoundary (BMB f₀) → StateSpace Z, Measurable ψ ∧
      ∀ γ : Λ, ∀ᵐ b ∂((TreeBoundary.visualMeasure BMA).prod (TreeBoundary.visualMeasure (BMB f₀))),
        ψ ((bmEmbed f₀ γ.1).1 • b.1, (bmEmbed f₀ γ.1).2 • b.2) =
          (QuotientGroup.mk γ : Λ ⧸ N) • ψ b := by
  obtain ⟨μ', _, -, hmarg', hP_inv'⟩ := exists_pInvariant_measure Λ N x₀ y₀ (Z := Z)
  obtain ⟨φ, hφ_meas, hφ_dis⟩ := exists_disintegration Λ μ' hmarg'
  have hφ_eq : ∀ p ∈ bmEndStab f₀ x₀ y₀, ∀ᵐ x ∂(bmQuotMeasure f₀ Λ),
      φ (p • x) = (QuotientGroup.mk (bmCocycle Λ p x) : Λ ⧸ N) • φ x :=
    fun p hp ↦ disintegration_equivariant Λ N hφ_meas hφ_dis (hP_inv' p hp)
  obtain ⟨ψ₀, hψ₀_meas, hψ₀_left, hψ₀_right⟩ :=
    exists_lift_of_equivariant Λ N hφ_meas hφ_eq
  obtain ⟨ψ, hψ_meas, hae_G⟩ :=
    exists_boundaryMap_of_right_inv_lift x₀ y₀ hψ₀_meas hψ₀_right
  exact ⟨ψ, hψ_meas, fun γ ↦ ae_equivariant_of_ae_lift Λ N x₀ y₀ hψ₀_left hψ_meas hae_G γ⟩

end BoundaryMapConstruction

/-! ### 4. Polymorphic Factor-Ergodicity Reduction -/

section FactorErgodicityReduction

/-- If `E ⊆ A × X × B` is invariant under the diagonal `G`-action on `X × B` modulo
`mA × mX × mB`, and `G = K · H` with `H ≤ Stab(b₀)` acting ergodically on `(X, mX)` and
`(μG|_K).map (· • b₀) = mB`, then `E` depends only on `A` modulo null sets. -/
theorem ae_eq_fst_pullback_of_invariant
    {A X G B : Type*} [MeasurableSpace A]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [MulAction G X] [ContinuousSMul G X]
    [MulAction G B] [ContinuousSMul G B]
    {mA : Measure A} [IsProbabilityMeasure mA]
    {mX : Measure X} [IsProbabilityMeasure mX] [SMulInvariantMeasure G X mX]
    {μG : Measure G} [SigmaFinite μG] [μG.IsMulRightInvariant]
    {K : Subgroup G} (hK_open : IsOpen (K : Set G)) (hK_one : μG (K : Set G) = 1)
    {b₀ : B} {H : Subgroup G}
    (hH_stab : ∀ p ∈ H, p • b₀ = b₀)
    (hGH : ∀ g : G, ∃ k ∈ K, ∃ p ∈ H, g = k * p)
    (hH_erg : ErgodicSMul H X mX)
    {mB : Measure B} [IsProbabilityMeasure mB]
    (hmB : (μG.restrict (K : Set G)).map (fun g : G ↦ g • b₀) = mB)
    {E : Set (A × X × B)} (hE : MeasurableSet E)
    (hE_inv : ∀ g : G, (mA.prod (mX.prod mB))
      (symmDiff ((fun p : A × X × B ↦ (p.1, g • p.2.1, g • p.2.2)) ⁻¹' E) E) = 0) :
    ∃ D : Set A, MeasurableSet D ∧
      E =ᵐ[mA.prod (mX.prod mB)] D ×ˢ Set.univ := by
  classical
  let μK : Measure G := μG.restrict (K : Set G)
  have _ : IsProbabilityMeasure μK := ⟨by rw [Measure.restrict_apply_univ, hK_one]⟩
  let Θ : A × X × G → A × X × B := fun p ↦ (p.1, p.2.2 • p.2.1, p.2.2 • b₀)
  have hΘ_meas : Measurable Θ :=
    measurable_fst.prodMk
      ((continuous_smul.measurable.comp
        ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_snd))).prodMk
      ((continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable.comp
        (measurable_snd.comp measurable_snd)))
  -- Pushforward of `mA × (mX × μK)` by `Θ` equals `mA × (mX × mB)`
  have hΘ_push : (mA.prod (mX.prod μK)).map Θ = mA.prod (mX.prod mB) := by
    ext S hS
    rw [Measure.map_apply hΘ_meas hS, Measure.prod_apply (hS.preimage hΘ_meas),
      Measure.prod_apply hS]
    congr 1; funext a
    have hSa : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage measurable_prodMk_left
    have hmeas_q : Measurable (fun q : X × G ↦ (q.2 • q.1, q.2 • b₀)) :=
      (continuous_smul.measurable.comp (measurable_snd.prodMk measurable_fst)).prodMk
        ((continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable.comp
          measurable_snd)
    have hpre_a : Prod.mk a ⁻¹' (Θ ⁻¹' S) =
        (fun q : X × G ↦ (q.2 • q.1, q.2 • b₀)) ⁻¹' (Prod.mk a ⁻¹' S) := rfl
    rw [hpre_a, Measure.prod_apply_symm (hSa.preimage hmeas_q)]
    have hslice : ∀ g : G,
        mX {x : X | (a, g • x, g • b₀) ∈ S} = mX {x : X | (a, x, g • b₀) ∈ S} := fun g ↦
      MeasureTheory.measure_preimage_smul mX g {x : X | (a, x, g • b₀) ∈ S}
    change ∫⁻ g, mX {x : X | (a, g • x, g • b₀) ∈ S} ∂μK = (mX.prod mB) (Prod.mk a ⁻¹' S)
    simp_rw [hslice]
    have hsmul_b₀ : Measurable (fun g : G ↦ g • b₀) :=
      (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← hmB, Measure.prod_apply_symm hSa,
      lintegral_map (measurable_measure_prodMk_right hSa) hsmul_b₀]
    rfl
  -- Pull back `E` via `Θ`
  let Bset : Set (A × X × G) := Θ ⁻¹' E
  have hBset_meas : MeasurableSet Bset := hE.preimage hΘ_meas
  let μTot : Measure (A × X × G) := mA.prod (mX.prod μG)
  -- `Bset` is left-`G`-invariant on the `G`-coordinate modulo `μTot`
  have hBset_left : ∀ h : G,
      μTot (symmDiff ((fun p : A × X × G ↦ (p.1, p.2.1, h * p.2.2)) ⁻¹' Bset) Bset) = 0 := by
    intro h
    let Δ : Set (A × X × G) :=
      symmDiff ((fun p : A × X × G ↦ (p.1, p.2.1, h * p.2.2)) ⁻¹' Bset) Bset
    have hΔ_eq : Δ = Θ ⁻¹'
        (symmDiff ((fun p : A × X × B ↦ (p.1, h • p.2.1, h • p.2.2)) ⁻¹' E) E) := by
      ext ⟨a, x, g⟩
      simp only [Δ, Bset, Θ, Set.mem_symmDiff, Set.mem_preimage, mul_smul]
    have hΔE_m : MeasurableSet
        (symmDiff ((fun p : A × X × B ↦ (p.1, h • p.2.1, h • p.2.2)) ⁻¹' E) E) :=
      (hE.preimage (measurable_fst.prodMk
        (((continuous_const_smul h).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((continuous_const_smul h).measurable.comp
            (measurable_snd.comp measurable_snd))))).symmDiff hE
    have hΔ_meas : MeasurableSet Δ := by
      rw [hΔ_eq]
      exact hΔE_m.preimage hΘ_meas
    have hΔ_K : μTot (Δ ∩ (Set.univ ×ˢ (Set.univ ×ˢ (K : Set G)))) = 0 := by
      have hres : μTot.restrict (Set.univ ×ˢ (Set.univ ×ˢ (K : Set G))) =
          mA.prod (mX.prod μK) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ,
          ← Measure.prod_restrict, Measure.restrict_univ]
      have hsub : μTot (Δ ∩ (Set.univ ×ˢ (Set.univ ×ˢ (K : Set G)))) =
          (mA.prod (mX.prod μK)) Δ := by
        rw [← hres, Measure.restrict_apply hΔ_meas]
      rw [hsub, hΔ_eq, ← Measure.map_apply hΘ_meas hΔE_m, hΘ_push]
      exact hE_inv h
    -- Cover `G` by countably many open right translates `K * p` with `p ∈ H`
    let cov : H → Set G := fun p ↦ (· * p.1) '' (K : Set G)
    have hcov_open : ∀ p : H, IsOpen (cov p) := fun p ↦
      (Homeomorph.mulRight p.1).isOpenMap _ hK_open
    have hcov_univ : (⋃ p : H, cov p) = Set.univ := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨k, hk, p, hp, rfl⟩ := hGH g
      exact ⟨⟨p, hp⟩, k, hk, rfl⟩
    obtain ⟨P₀, hP₀_count, hP₀_eq⟩ := TopologicalSpace.isOpen_iUnion_countable cov hcov_open
    have _ : Countable P₀ := hP₀_count.to_subtype
    have hP₀_univ : (⋃ p : P₀, cov p.1) = Set.univ := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hg : g ∈ ⋃ i ∈ P₀, cov i := by rw [hP₀_eq, hcov_univ]; trivial
      obtain ⟨i, hi, hg'⟩ := Set.mem_iUnion₂.mp hg
      exact ⟨⟨i, hi⟩, hg'⟩
    have hsub_cov : Δ ⊆ ⋃ p : P₀, Δ ∩ (Set.univ ×ˢ (Set.univ ×ˢ cov p.1)) := fun q hq ↦ by
      have : q.2.2 ∈ ⋃ p : P₀, cov p.1 := hP₀_univ.symm ▸ Set.mem_univ q.2.2
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp this
      exact Set.mem_iUnion.mpr ⟨p, hq, trivial, trivial, hp⟩
    refine measure_mono_null hsub_cov (measure_iUnion_null fun p ↦ ?_)
    let T_p : A × X × G → A × X × G := fun q ↦ (q.1, p.1.1 • q.2.1, q.2.2 * p.1.1⁻¹)
    have hTp_mp : MeasurePreserving T_p μTot μTot :=
      (MeasurePreserving.id mA).prod
        ((MeasureTheory.measurePreserving_smul p.1.1 mX).prod
          (measurePreserving_mul_right μG p.1.1⁻¹))
    have hΔ_Tp : T_p ⁻¹' (Δ ∩ (Set.univ ×ˢ (Set.univ ×ˢ (K : Set G)))) =
        Δ ∩ (Set.univ ×ˢ (Set.univ ×ˢ cov p.1)) := by
      ext ⟨a, x, g⟩
      have hΘ_Tp : Θ (T_p (a, x, g)) = Θ (a, x, g) := by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · change (g * p.1.1⁻¹) • (p.1.1 • x) = g • x
          rw [← mul_smul, inv_mul_cancel_right]
        · change (g * p.1.1⁻¹) • b₀ = g • b₀
          rw [mul_smul, hH_stab p.1.1⁻¹ (inv_mem p.1.2)]
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
        hΔ_eq, hΘ_Tp, T_p, cov]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, g * p.1.1⁻¹, h2, by simp⟩
      · rintro ⟨h1, k, hk, hkg⟩
        refine ⟨h1, ?_⟩
        rw [← hkg, mul_inv_cancel_right]; exact hk
    rw [← hΔ_Tp, hTp_mp.measure_preimage
      (hΔ_meas.inter (.univ |>.prod (.univ |>.prod hK_open.measurableSet))).nullMeasurableSet]
    exact hΔ_K
  -- Tonelli over `h : G` using right-invariance of `μG`: for `(mA × mX)`-a.e. `(a, x)`,
  -- the `G`-fiber `Bset_{a,x}` is either `μG`-null or `μG`-conull
  let S_big : Set (G × (A × X × G)) :=
    {q | ¬ ((q.2.1, q.2.2.1, q.1 * q.2.2.2) ∈ Bset ↔ q.2 ∈ Bset)}
  have hS_big_meas : MeasurableSet S_big := by
    have hm1 : MeasurableSet {q : G × (A × X × G) | (q.2.1, q.2.2.1, q.1 * q.2.2.2) ∈ Bset} :=
      hBset_meas.preimage
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_fst.mul (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hm2 : MeasurableSet {q : G × (A × X × G) | q.2 ∈ Bset} :=
      hBset_meas.preimage measurable_snd
    have heq : S_big = symmDiff {q : G × (A × X × G) | (q.2.1, q.2.2.1, q.1 * q.2.2.2) ∈ Bset}
        {q : G × (A × X × G) | q.2 ∈ Bset} := by
      ext q; simp [S_big, Set.mem_symmDiff, iff_iff_and_or_not_and_not]; tauto
    rw [heq]; exact hm1.symmDiff hm2
  have hprod_zero : (μG.prod μTot) S_big = 0 := by
    rw [Measure.prod_apply hS_big_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_big_meas) |>.mpr
      (ae_of_all _ fun h ↦ ?_)
    have heq : Prod.mk h ⁻¹' S_big =
        symmDiff ((fun p : A × X × G ↦ (p.1, p.2.1, h * p.2.2)) ⁻¹' Bset) Bset := by
      ext p; simp [S_big, Set.mem_symmDiff, iff_iff_and_or_not_and_not]; tauto
    change μTot (Prod.mk h ⁻¹' S_big) = 0
    rw [heq]; exact hBset_left h
  have hfiber_zero : ∀ᵐ p ∂(mA.prod mX),
      μG {g : G | (p.1, p.2, g) ∈ Bset} = 0 ∨ μG {g : G | (p.1, p.2, g) ∈ Bset}ᶜ = 0 := by
    rw [Measure.prod_apply_symm hS_big_meas] at hprod_zero
    have hae_tot := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_big_meas)).mp
      hprod_zero
    -- Convert `∫⁻ h, 1_{S_big}(h, a, x, g)` via right-invariance of `μG`
    have hinner : ∀ (a : A) (x : X) (g : G),
        μG (Prod.swap ⁻¹' S_big |> fun T ↦ Prod.mk (a, x, g) ⁻¹' T) =
        if (a, x, g) ∈ Bset then μG {u : G | (a, x, u) ∈ Bset}ᶜ
        else μG {u : G | (a, x, u) ∈ Bset} := fun a x g ↦ by
      by_cases hmem : (a, x, g) ∈ Bset
      · simp only [hmem, ↓reduceIte]
        have heq : (fun h : G ↦ (h, a, x, g)) ⁻¹' S_big =
            (· * g) ⁻¹' {u : G | (a, x, u) ∈ Bset}ᶜ := by
          ext h; simp [S_big, hmem]
        change μG ((fun h : G ↦ (h, a, x, g)) ⁻¹' S_big) = _
        rw [heq, measure_preimage_mul_right]
      · simp only [hmem, ↓reduceIte]
        have heq : (fun h : G ↦ (h, a, x, g)) ⁻¹' S_big =
            (· * g) ⁻¹' {u : G | (a, x, u) ∈ Bset} := by
          ext h; simp [S_big, hmem]
        change μG ((fun h : G ↦ (h, a, x, g)) ⁻¹' S_big) = _
        rw [heq, measure_preimage_mul_right]
    have hae_ax : ∀ᵐ p ∂(mA.prod mX), ∀ᵐ g ∂μG,
        (if (p.1, p.2, g) ∈ Bset then μG {u : G | (p.1, p.2, u) ∈ Bset}ᶜ
          else μG {u : G | (p.1, p.2, u) ∈ Bset}) = 0 := by
      have htot' : ∀ᵐ q ∂((mA.prod mX).prod μG),
          (if (q.1.1, q.1.2, q.2) ∈ Bset then μG {u : G | (q.1.1, q.1.2, u) ∈ Bset}ᶜ
            else μG {u : G | (q.1.1, q.1.2, u) ∈ Bset}) = 0 := by
        have hassoc : MeasurePreserving (Equiv.prodAssoc A X G) ((mA.prod mX).prod μG) μTot :=
          MeasureTheory.measurePreserving_prodAssoc mA mX μG
        filter_upwards [hassoc.quasiMeasurePreserving.ae_eq_comp hae_tot] with ⟨⟨a, x⟩, g⟩ hq
        exact (hinner a x g).symm.trans hq
      exact Measure.ae_ae_of_ae_prod htot'
    filter_upwards [hae_ax] with ⟨a, x⟩ hax
    by_cases h0 : μG {u : G | (a, x, u) ∈ Bset} = 0
    · exact Or.inl h0
    · right
      have hnot_all : ¬ ∀ᵐ g ∂μG, (a, x, g) ∉ Bset := fun h ↦ h0 (by simpa [ae_iff] using h)
      have hne : ({g : G | (a, x, g) ∈ Bset} ∩
          {g : G | (if (a, x, g) ∈ Bset then μG {u : G | (a, x, u) ∈ Bset}ᶜ
            else μG {u : G | (a, x, u) ∈ Bset}) = 0}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        apply hnot_all
        filter_upwards [hax] with g hg hmem
        have : g ∈ ({g : G | (a, x, g) ∈ Bset} ∩
            {g : G | (if (a, x, g) ∈ Bset then μG {u : G | (a, x, u) ∈ Bset}ᶜ
              else μG {u : G | (a, x, u) ∈ Bset}) = 0}) := ⟨hmem, hg⟩
        rw [hempty] at this; exact this
      obtain ⟨g, hmem, hite⟩ := hne
      change (a, x, g) ∈ Bset at hmem
      change (if (a, x, g) ∈ Bset then μG {u : G | (a, x, u) ∈ Bset}ᶜ
        else μG {u : G | (a, x, u) ∈ Bset}) = 0 at hite
      simp only [hmem, ↓reduceIte] at hite
      exact hite
  -- For `mA`-a.e. `a`, define `S_a := {x | μK {g | (a, x, g) ∈ Bset} = 1}` and apply `H`-ergodicity
  let S_slice : A → Set X := fun a ↦ {x : X | μK {g : G | (a, x, g) ∈ Bset} = 1}
  have hS_slice_meas : ∀ a : A, MeasurableSet (S_slice a) := fun a ↦ by
    have hBa : MeasurableSet (Prod.mk a ⁻¹' Bset) := hBset_meas.preimage measurable_prodMk_left
    exact (measurable_measure_prodMk_left hBa) (measurableSet_singleton 1)
  have hae_a_dich : ∀ᵐ a ∂mA,
      (mX.prod mB) (Prod.mk a ⁻¹' E) = 0 ∨ (mX.prod mB) (Prod.mk a ⁻¹' E)ᶜ = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfiber_zero] with a ha
    have hBa_eq : Prod.mk a ⁻¹' Bset =ᵐ[mX.prod μG] S_slice a ×ˢ Set.univ := by
      have hbad : (mX.prod μG) (symmDiff (Prod.mk a ⁻¹' Bset) (S_slice a ×ˢ Set.univ)) = 0 := by
        have hm : MeasurableSet (symmDiff (Prod.mk a ⁻¹' Bset) (S_slice a ×ˢ Set.univ)) :=
          (hBset_meas.preimage measurable_prodMk_left).symmDiff
            ((hS_slice_meas a).prod .univ)
        rw [Measure.prod_apply hm]
        refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
        filter_upwards [ha] with x hx
        rcases hx with h0 | h1
        · have hx_not : x ∉ S_slice a := fun hmem ↦ by
            have hK0 : μK {g : G | (a, x, g) ∈ Bset} = 0 :=
              nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans h0.le)
            change μK {g : G | (a, x, g) ∈ Bset} = 1 at hmem
            rw [hK0] at hmem; exact zero_ne_one hmem
          have hpre : Prod.mk x ⁻¹' symmDiff (Prod.mk a ⁻¹' Bset) (S_slice a ×ˢ Set.univ) =
              {g : G | (a, x, g) ∈ Bset} := by
            ext g; simp [Set.mem_symmDiff, hx_not]
          rw [hpre]; exact h0
        · have hx_mem : x ∈ S_slice a := by
            have hKc : μK {g : G | (a, x, g) ∈ Bset}ᶜ = 0 :=
              nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans h1.le)
            have hBm : MeasurableSet {g : G | (a, x, g) ∈ Bset} :=
              (hBset_meas.preimage measurable_prodMk_left).preimage measurable_prodMk_left
            have := measure_add_measure_compl (μ := μK) hBm
            rw [hKc, add_zero, measure_univ] at this
            exact this
          have hpre : Prod.mk x ⁻¹' symmDiff (Prod.mk a ⁻¹' Bset) (S_slice a ×ˢ Set.univ) =
              {g : G | (a, x, g) ∈ Bset}ᶜ := by
            ext g; simp [Set.mem_symmDiff, hx_mem]
          rw [hpre]; exact h1
      exact MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hbad,
        measure_mono_null Set.subset_union_right hbad⟩
    -- Check `H`-invariance of `S_slice a` mod `mX`
    have hSa_inv : ∀ p : H, ((p • ·) ⁻¹' S_slice a : Set X) =ᵐ[mX] S_slice a := fun p ↦ by
      let Φp : X × G → X × G := fun q ↦ (p.1 • q.1, q.2 * p.1⁻¹)
      have hΦp_mp : MeasurePreserving Φp (mX.prod μG) (mX.prod μG) :=
        (MeasureTheory.measurePreserving_smul p.1 mX).prod
          (measurePreserving_mul_right μG p.1⁻¹)
      have hBa_inv : Φp ⁻¹' (Prod.mk a ⁻¹' Bset) = Prod.mk a ⁻¹' Bset := by
        ext ⟨x, g⟩
        change (a, (g * p.1⁻¹) • (p.1 • x), (g * p.1⁻¹) • b₀) ∈ E ↔ (a, g • x, g • b₀) ∈ E
        rw [← mul_smul, inv_mul_cancel_right, mul_smul, hH_stab p.1⁻¹ (inv_mem p.2)]
      have hpre_ae : ((p • ·) ⁻¹' S_slice a : Set X) ×ˢ Set.univ =ᵐ[mX.prod μG]
          S_slice a ×ˢ Set.univ := by
        have h1 : Φp ⁻¹' (S_slice a ×ˢ Set.univ) =
            ((p • ·) ⁻¹' S_slice a : Set X) ×ˢ Set.univ := by
          ext ⟨x, g⟩; rfl
        rw [← h1]
        exact (hΦp_mp.quasiMeasurePreserving.preimage_ae_eq hBa_eq).symm.trans
          (hBa_inv.symm ▸ hBa_eq)
      have hdiff0 : (mX.prod μG)
          (symmDiff (((p • ·) ⁻¹' S_slice a : Set X) ×ˢ Set.univ) (S_slice a ×ˢ Set.univ)) = 0 :=
        MeasureTheory.ae_eq_set.mp hpre_ae |>.1 |> fun h1 ↦
          measure_mono_null (by rintro q (hq | hq) <;> simp [hq])
            (measure_union_null h1 (MeasureTheory.ae_eq_set.mp hpre_ae).2)
      have hsym_K : mX (symmDiff ((p • ·) ⁻¹' S_slice a : Set X) (S_slice a)) = 0 := by
        have hsub : symmDiff ((p • ·) ⁻¹' S_slice a : Set X) (S_slice a) ×ˢ (K : Set G) ⊆
            symmDiff (((p • ·) ⁻¹' S_slice a : Set X) ×ˢ Set.univ) (S_slice a ×ˢ Set.univ) := by
          rintro ⟨x, g⟩ ⟨hx, -⟩
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨⟨h1, trivial⟩, fun h ↦ h2 h.1⟩
          · exact Or.inr ⟨⟨h1, trivial⟩, fun h ↦ h2 h.1⟩
        have h0 := measure_mono_null hsub hdiff0
        rw [Measure.prod_prod, hK_one, mul_one] at h0
        exact h0
      exact MeasureTheory.ae_eq_set.mpr
        ⟨measure_mono_null Set.subset_union_left hsym_K,
          measure_mono_null Set.subset_union_right hsym_K⟩
    have hSa_erg : mX (S_slice a) = 0 ∨ mX (S_slice a)ᶜ = 0 := by
      have h := Filter.eventuallyEmptyOrUniv_iff'.mp
        (hH_erg.aeconst_of_forall_preimage_smul_ae_eq (hS_slice_meas a) hSa_inv)
      rcases h with h0 | h1
      · left; exact MeasureTheory.ae_eq_empty.mp h0
      · right; exact MeasureTheory.ae_eq_univ.mp h1
    -- Relate `(mX × mB) (Prod.mk a ⁻¹' E)` to `mX (S_slice a)` via `mX × μK`
    have hEa_eq_Sa : (mX.prod mB) (Prod.mk a ⁻¹' E) = mX (S_slice a) := by
      have hBa_K : Prod.mk a ⁻¹' Bset =ᵐ[mX.prod μK] S_slice a ×ˢ Set.univ := by
        have hle : mX.prod μK ≤ mX.prod μG := Measure.prod_mono le_rfl Measure.restrict_le_self
        exact ae_mono hle hBa_eq
      have hpush_a : (mX.prod μK) (Prod.mk a ⁻¹' Bset) = (mX.prod mB) (Prod.mk a ⁻¹' E) := by
        have hEa_meas : MeasurableSet (Prod.mk a ⁻¹' E) := hE.preimage measurable_prodMk_left
        have h1 : (mX.prod μK) (Prod.mk a ⁻¹' Bset) =
            ∫⁻ g, mX {x : X | (a, g • x, g • b₀) ∈ E} ∂μK := by
          rw [Measure.prod_apply_symm (hBset_meas.preimage measurable_prodMk_left)]
          rfl
        rw [h1]
        have hslice : ∀ g : G,
            mX {x : X | (a, g • x, g • b₀) ∈ E} = mX {x : X | (a, x, g • b₀) ∈ E} := fun g ↦
          MeasureTheory.measure_preimage_smul mX g {x : X | (a, x, g • b₀) ∈ E}
        simp_rw [hslice]
        have hsmul_b₀ : Measurable (fun g : G ↦ g • b₀) :=
          (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
        rw [← hmB, Measure.prod_apply_symm hEa_meas,
          lintegral_map (measurable_measure_prodMk_right hEa_meas) hsmul_b₀]
        rfl
      rw [← hpush_a, measure_congr hBa_K, Measure.prod_prod, measure_univ, mul_one]
    have hEac_eq : (mX.prod mB) (Prod.mk a ⁻¹' E)ᶜ = mX (S_slice a)ᶜ := by
      have h1 := measure_add_measure_compl (μ := mX.prod mB)
        (hE.preimage (measurable_prodMk_left (x := a)))
      have h2 := measure_add_measure_compl (μ := mX) (hS_slice_meas a)
      rw [measure_univ, hEa_eq_Sa] at h1
      rw [measure_univ] at h2
      have hfin : mX (S_slice a) ≠ ∞ := measure_ne_top _ _
      exact (ENNReal.add_right_inj hfin).mp (h1.trans h2.symm)
    rw [hEa_eq_Sa, hEac_eq]; exact hSa_erg
  -- Collect `D := {a : A | (mX × mB) (Prod.mk a ⁻¹' E) = 1}`
  let D : Set A := {a : A | (mX.prod mB) (Prod.mk a ⁻¹' E) = 1}
  have hD_meas : MeasurableSet D :=
    (measurable_measure_prodMk_left hE) (measurableSet_singleton 1)
  refine ⟨D, hD_meas, ?_⟩
  have hbad : (mA.prod (mX.prod mB)) (symmDiff E (D ×ˢ Set.univ)) = 0 := by
    have hm : MeasurableSet (symmDiff E (D ×ˢ Set.univ)) := hE.symmDiff (hD_meas.prod .univ)
    rw [Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
    filter_upwards [hae_a_dich] with a ha
    rcases ha with h0 | h1
    · have ha_not : a ∉ D := fun hmem ↦ by
        change (mX.prod mB) (Prod.mk a ⁻¹' E) = 1 at hmem
        rw [h0] at hmem; exact zero_ne_one hmem
      have hpre : Prod.mk a ⁻¹' symmDiff E (D ×ˢ Set.univ) = Prod.mk a ⁻¹' E := by
        ext q; simp [Set.mem_symmDiff, ha_not]
      rw [hpre]; exact h0
    · have ha_mem : a ∈ D := by
        have h2 := measure_add_measure_compl (μ := mX.prod mB)
          (hE.preimage (measurable_prodMk_left (x := a)))
        rw [h1, add_zero, measure_univ] at h2; exact h2
      have hpre : Prod.mk a ⁻¹' symmDiff E (D ×ˢ Set.univ) = (Prod.mk a ⁻¹' E)ᶜ := by
        ext q; simp [Set.mem_symmDiff, ha_mem]
      rw [hpre]; exact h1
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null Set.subset_union_left hbad,
      measure_mono_null Set.subset_union_right hbad⟩

end FactorErgodicityReduction


end Group.BurgerMozes
