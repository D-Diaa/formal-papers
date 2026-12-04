module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import PaperLib.MeasureTheory.Covering.VolumetricCovering
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Covering.PackingNumber

/-!
# Volumetric Ball Covering Bounds in Finite-Dimensional Normed Spaces and Subspaces

Explicit volumetric covering-number and packing-number upper bounds for subsets of closed balls
in finite-dimensional real normed spaces and in finite-dimensional subspaces of arbitrary
(possibly infinite-dimensional) real normed spaces, under standard Lean axioms.

Given a finite-dimensional real normed space `E`, `x₀ : E`, `r ≥ 0`, `ε > 0`, and
`A ⊆ Metric.closedBall x₀ r`, equipping `E` with the Borel `σ`-algebra and the additive Haar
measure `(Module.finBasis ℝ E).addHaar` turns the half-ball packing bound and closed-ball Haar
scaling `MeasureTheory.addHaar_closedBall_scaling` into the uniform bound

`(Metric.packingNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ E)`.

Pulling back along the isometric subspace inclusion `L.subtype : L → E` transfers the bound
verbatim to any subset `A ⊆ (L : Set E) ∩ Metric.closedBall x₀ r` with `x₀ ∈ L` in an arbitrary
real normed space `E`, replacing `Module.finrank ℝ E` by `Module.finrank ℝ L` (or any upper
dimension bound `Module.finrank ℝ L ≤ d`) without requiring `E` itself to be finite-dimensional.

## Main declarations

- `Metric.isSeparated_image_iff_of_isometry`, `Metric.packingNumber_image_of_isometry'`,
  `Metric.packingNumber_image_of_isometry`: preservation of `Metric.IsSeparated` and
  `Metric.packingNumber` under isometries.
- `Metric.packingNumber_le_of_subset_closedBall`, `Metric.coveringNumber_le_of_subset_closedBall`,
  `Metric.exists_finset_isCover_isSeparated_closedBall`,
  `Metric.exists_finite_isCover_closedBall_card_le`: volumetric packing/covering bounds and
  finite internal `ε`-nets in finite-dimensional real normed spaces.
- `Metric.packingNumber_le_of_subset_subspace_closedBall`,
  `Metric.coveringNumber_le_of_subset_subspace_closedBall`,
  `Metric.exists_finset_isCover_isSeparated_subspace_closedBall`,
  `Metric.exists_finite_isCover_subspace_closedBall_card_le`,
  `Metric.exists_finite_isCover_subspace_closedBall_zero_card_le`: subspace volumetric packing
  and covering bounds in arbitrary real normed spaces.
- `Metric.coveringNumber_closedBall_zero_sharpness`: sharpness of the volumetric bound at zero
  radius.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Isometric Invariance of Separation and Packing Numbers -/

section IsometryPacking

/-- An isometry injective on `s` preserves `ε`-separation in both directions. -/
theorem isSeparated_image_iff_of_isometry {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) {ε : ℝ≥0∞} {s : Set X}
    (hf_inj : Set.InjOn f s) :
    Metric.IsSeparated ε (f '' s) ↔ Metric.IsSeparated ε s := by
  constructor
  · intro h x hx y hy hxy
    have hne : f x ≠ f y := fun hEq ↦ hxy (hf_inj hx hy hEq)
    simpa only [hf.edist_eq] using h (mem_image_of_mem f hx) (mem_image_of_mem f hy) hne
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun hEq ↦ hne (congrArg f hEq)
    simpa only [hf.edist_eq] using h hx hy hxy

/-- The packing number of `f '' A` equals the packing number of `A` for any isometry `f` that is
injective on `A`. -/
theorem packingNumber_image_of_isometry' {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) {ε : ℝ≥0} {A : Set X}
    (hf_inj : Set.InjOn f A) :
    Metric.packingNumber ε (f '' A) = Metric.packingNumber ε A := by
  refine le_antisymm ?_ ?_
  · simp only [Metric.packingNumber, iSup_le_iff]
    intro C hCA hC
    let C' : Set X := f ⁻¹' C ∩ A
    have hC'_sub : C' ⊆ A := inter_subset_right
    have himg : f '' C' = C := by
      ext y
      refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx.1, fun hyC ↦ ?_⟩
      obtain ⟨x, hxA, rfl⟩ := hCA hyC
      exact ⟨x, ⟨hyC, hxA⟩, rfl⟩
    have hC'_sep : Metric.IsSeparated ε C' := by
      rw [← isSeparated_image_iff_of_isometry hf (hf_inj.mono hC'_sub), himg]
      exact hC
    calc C.encard = (f '' C').encard := by rw [himg]
      _ = C'.encard := (hf_inj.mono hC'_sub).encard_image
      _ ≤ Metric.packingNumber ε A := hC'_sep.encard_le_packingNumber hC'_sub
  · simp only [Metric.packingNumber, iSup_le_iff]
    intro C hCA hC
    have hC_img_sub : f '' C ⊆ f '' A := image_mono hCA
    have hC_img_sep : Metric.IsSeparated ε (f '' C) :=
      (isSeparated_image_iff_of_isometry hf (hf_inj.mono hCA)).mpr hC
    calc C.encard = (f '' C).encard := (hf_inj.mono hCA).encard_image.symm
      _ ≤ Metric.packingNumber ε (f '' A) := hC_img_sep.encard_le_packingNumber hC_img_sub

/-- The packing number of `f '' A` equals the packing number of `A` for any isometry `f` out of
an extended metric space. -/
theorem packingNumber_image_of_isometry {X Y : Type*} [EMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) {ε : ℝ≥0} {A : Set X} :
    Metric.packingNumber ε (f '' A) = Metric.packingNumber ε A :=
  packingNumber_image_of_isometry' hf hf.injective.injOn

end IsometryPacking

/-! ### Finite-Dimensional Closed-Ball Packing and Covering Bounds -/

section FiniteDimensionalBall

private lemma cthickening_half_subset_closedBall {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) {r : ℝ} {ε : ℝ≥0} {A : Set X} (hA : A ⊆ Metric.closedBall x₀ r) :
    Metric.cthickening ((ε : ℝ) / 2) A ⊆ Metric.closedBall x₀ (r + (ε : ℝ) / 2) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [Metric.cthickening_empty]; exact empty_subset _
  · intro y hy
    have hinf : Metric.infDist y A ≤ (ε : ℝ) / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hy)
    rw [Metric.mem_closedBall]
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨a, haA, hya⟩ := (Metric.infDist_lt_iff hAne).mp (lt_add_of_le_of_pos hinf hη)
    have hax₀ : dist a x₀ ≤ r := Metric.mem_closedBall.mp (hA haA)
    linarith [dist_triangle y a x₀]

private lemma exists_finset_isCover_isSeparated_of_packingNumber_le {X : Type*}
    [PseudoEMetricSpace X] {ε : ℝ≥0} {A : Set X} {B : ℝ} (hB : 0 ≤ B)
    (hpack : (Metric.packingNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal B) :
    ∃ C : Finset X, (C : Set X) ⊆ A ∧ Metric.IsCover ε A C ∧
      Metric.IsSeparated ε (C : Set X) ∧ (C.card : ℝ) ≤ B := by
  have hlt : (Metric.packingNumber ε A : ℝ≥0∞) < ⊤ :=
    lt_of_le_of_lt hpack ENNReal.ofReal_lt_top
  have hne : Metric.packingNumber ε A ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top] at hlt
    exact lt_irrefl _ hlt
  have hfin : (Metric.maximalSeparatedSet ε A).Finite := by
    rw [← Set.encard_ne_top_iff, Metric.encard_maximalSeparatedSet hne]
    exact hne
  refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa only [Finite.coe_toFinset] using Metric.maximalSeparatedSet_subset
  · simpa only [Finite.coe_toFinset] using Metric.isCover_maximalSeparatedSet hne
  · simpa only [Finite.coe_toFinset] using Metric.isSeparated_maximalSeparatedSet
  · have hcard : ENNReal.ofReal (hfin.toFinset.card : ℝ) ≤ ENNReal.ofReal B := by
      rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe,
        ← hfin.encard_eq_coe_toFinset_card, Metric.encard_maximalSeparatedSet hne]
      exact hpack
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hcard

/-- **Volumetric packing bound inside a closed ball.** For any finite-dimensional real normed
space `E`, center `x₀ : E`, radius `r ≥ 0`, scale `ε > 0`, and subset `A ⊆ closedBall x₀ r`,
the `ε`-packing number of `A` is at most `(1 + 2 * r / ε) ^ finrank ℝ E`. -/
theorem packingNumber_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hA : A ⊆ Metric.closedBall x₀ r) :
    (Metric.packingNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ E) := by
  let instM : MeasurableSpace E := borel E
  let instB : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hhalf : 0 < (ε : ℝ) / 2 := half_pos hεr
  have hball_pos : 0 < μ (Metric.closedBall (0 : E) 1) := by
    rw [μ.addHaar_unitClosedBall_eq_addHaar_unitBall]
    exact measure_ball_pos μ 0 zero_lt_one
  have hball_ne_top : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := by
    rw [μ.addHaar_unitClosedBall_eq_addHaar_unitBall]
    exact measure_ball_lt_top.ne
  set d := Module.finrank ℝ E
  set m : ℝ≥0∞ := ENNReal.ofReal (((ε : ℝ) / 2) ^ d) * μ (Metric.closedBall 0 1)
  have hm₀ : m ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hhalf d)).ne' hball_pos.ne'
  have hm_top : m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_ne_top
  have hpack : (Metric.packingNumber ε A : ℝ≥0∞) * m ≤
      μ (Metric.cthickening ((ε : ℝ) / 2) A) :=
    TauCeti.packingNumber_mul_le_measure_cthickening fun x _ ↦
      (MeasureTheory.addHaar_closedBall_scaling μ x hhalf.le).ge
  have hcthick : μ (Metric.cthickening ((ε : ℝ) / 2) A) ≤
      ENNReal.ofReal ((r + (ε : ℝ) / 2) ^ d) * μ (Metric.closedBall 0 1) := by
    calc μ (Metric.cthickening ((ε : ℝ) / 2) A)
        ≤ μ (Metric.closedBall x₀ (r + (ε : ℝ) / 2)) :=
          measure_mono (cthickening_half_subset_closedBall x₀ hA)
      _ = ENNReal.ofReal ((r + (ε : ℝ) / 2) ^ d) * μ (Metric.closedBall 0 1) :=
          MeasureTheory.addHaar_closedBall_scaling μ x₀ (by positivity)
  have hdiv := (ENNReal.le_div_iff_mul_le (.inl hm₀) (.inl hm_top)).mpr (hpack.trans hcthick)
  refine hdiv.trans_eq ?_
  rw [show m = ENNReal.ofReal (((ε : ℝ) / 2) ^ d) * μ (Metric.closedBall 0 1) from rfl,
    ENNReal.mul_div_mul_right _ _ hball_pos.ne' hball_ne_top,
    ← ENNReal.ofReal_div_of_pos (pow_pos hhalf d), ← div_pow,
    show (r + (ε : ℝ) / 2) / ((ε : ℝ) / 2) = 1 + 2 * r / (ε : ℝ) by field_simp; ring]

/-- **Volumetric covering bound inside a closed ball.** For any finite-dimensional real normed
space `E`, center `x₀ : E`, radius `r ≥ 0`, scale `ε > 0`, and subset `A ⊆ closedBall x₀ r`,
the internal `ε`-covering number of `A` is at most `(1 + 2 * r / ε) ^ finrank ℝ E`. -/
theorem coveringNumber_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hA : A ⊆ Metric.closedBall x₀ r) :
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ E) :=
  (ENat.toENNReal_le.mpr (Metric.coveringNumber_le_packingNumber ε A)).trans
    (packingNumber_le_of_subset_closedBall x₀ hr hε hA)

/-- **Finite `ε`-separated internal `ε`-net inside a closed ball.** Under the hypotheses of
`Metric.packingNumber_le_of_subset_closedBall`, `A` admits a finite subset `C ⊆ A` that is both
an `ε`-cover and `ε`-separated with cardinality at most `(1 + 2 * r / ε) ^ finrank ℝ E`. -/
theorem exists_finset_isCover_isSeparated_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hA : A ⊆ Metric.closedBall x₀ r) :
    ∃ C : Finset E, (C : Set E) ⊆ A ∧ Metric.IsCover ε A C ∧
      Metric.IsSeparated ε (C : Set E) ∧
      (C.card : ℝ) ≤ (1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ E :=
  exists_finset_isCover_isSeparated_of_packingNumber_le (by positivity)
    (packingNumber_le_of_subset_closedBall x₀ hr hε hA)

/-- **Finite internal `ε`-cover inside a closed ball.** Under the hypotheses of
`Metric.coveringNumber_le_of_subset_closedBall`, `A` admits a finite subset `C ⊆ A` that is an
`ε`-cover of `A` with cardinality at most `(1 + 2 * r / ε) ^ finrank ℝ E`. -/
theorem exists_finite_isCover_closedBall_card_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hA : A ⊆ Metric.closedBall x₀ r) :
    ∃ C : Finset E, (C : Set E) ⊆ A ∧ Metric.IsCover ε A C ∧
      (C.card : ℝ) ≤ (1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ E := by
  obtain ⟨C, hCA, hCcov, _, hcard⟩ :=
    exists_finset_isCover_isSeparated_closedBall x₀ hr hε hA
  exact ⟨C, hCA, hCcov, hcard⟩

end FiniteDimensionalBall

/-! ### Subspace Closed-Ball Packing and Covering Bounds -/

section SubspaceBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Subspace volumetric packing bound.** If `L` is a finite-dimensional real subspace of an
arbitrary real normed space `E`, `x₀ ∈ L`, `r ≥ 0`, `ε > 0`, and `A ⊆ L ∩ closedBall x₀ r`,
then `(Metric.packingNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * r / ε) ^ finrank ℝ L)`. -/
theorem packingNumber_le_of_subset_subspace_closedBall (L : Submodule ℝ E)
    [FiniteDimensional ℝ L] {x₀ : E} (hx₀ : x₀ ∈ L) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hAL : A ⊆ (L : Set E)) (hAb : A ⊆ Metric.closedBall x₀ r) :
    (Metric.packingNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ L) := by
  let A₀ : Set L := L.subtype ⁻¹' A
  have himg : L.subtype '' A₀ = A := by
    ext y
    refine ⟨fun ⟨u, hu, huy⟩ ↦ huy ▸ hu, fun hyA ↦ ?_⟩
    exact ⟨⟨y, hAL hyA⟩, hyA, rfl⟩
  have hA₀ : A₀ ⊆ Metric.closedBall (⟨x₀, hx₀⟩ : L) r := fun y hy ↦ by
    rw [Metric.mem_closedBall, Subtype.dist_eq]
    exact Metric.mem_closedBall.mp (hAb hy)
  have hiso : Isometry L.subtype := Isometry.of_dist_eq fun _ _ ↦ rfl
  calc (Metric.packingNumber ε A : ℝ≥0∞)
      = (Metric.packingNumber ε (L.subtype '' A₀) : ℝ≥0∞) := by rw [himg]
    _ = (Metric.packingNumber ε A₀ : ℝ≥0∞) := by
          rw [packingNumber_image_of_isometry hiso]
    _ ≤ ENNReal.ofReal ((1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ L) :=
          packingNumber_le_of_subset_closedBall (⟨x₀, hx₀⟩ : L) hr hε hA₀

/-- **Subspace volumetric covering bound.** Under the hypotheses of
`Metric.packingNumber_le_of_subset_subspace_closedBall`,
`(Metric.coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * r / ε) ^ finrank ℝ L)`. -/
theorem coveringNumber_le_of_subset_subspace_closedBall (L : Submodule ℝ E)
    [FiniteDimensional ℝ L] {x₀ : E} (hx₀ : x₀ ∈ L) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hAL : A ⊆ (L : Set E)) (hAb : A ⊆ Metric.closedBall x₀ r) :
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ L) :=
  (ENat.toENNReal_le.mpr (Metric.coveringNumber_le_packingNumber ε A)).trans
    (packingNumber_le_of_subset_subspace_closedBall L hx₀ hr hε hAL hAb)

/-- **Finite `ε`-separated internal `ε`-net in a subspace closed ball.** Under the hypotheses
of `Metric.packingNumber_le_of_subset_subspace_closedBall`, `A` admits a finite subset `C ⊆ A`
that is both an `ε`-cover and `ε`-separated with `(C.card : ℝ) ≤ (1 + 2 * r / ε) ^ finrank ℝ L`.
-/
theorem exists_finset_isCover_isSeparated_subspace_closedBall (L : Submodule ℝ E)
    [FiniteDimensional ℝ L] {x₀ : E} (hx₀ : x₀ ∈ L) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0}
    (hε : 0 < ε) {A : Set E} (hAL : A ⊆ (L : Set E)) (hAb : A ⊆ Metric.closedBall x₀ r) :
    ∃ C : Finset E, (C : Set E) ⊆ A ∧ Metric.IsCover ε A C ∧
      Metric.IsSeparated ε (C : Set E) ∧
      (C.card : ℝ) ≤ (1 + 2 * r / (ε : ℝ)) ^ Module.finrank ℝ L :=
  exists_finset_isCover_isSeparated_of_packingNumber_le (by positivity)
    (packingNumber_le_of_subset_subspace_closedBall L hx₀ hr hε hAL hAb)

/-- **Finite internal `ε`-cover in a subspace closed ball with dimension upper bound.** If
`Module.finrank ℝ L ≤ d`, `x₀ ∈ L`, `r ≥ 0`, `ε > 0`, and `A ⊆ L ∩ closedBall x₀ r`, then `A`
admits a finite subset `C ⊆ A` forming an `ε`-cover of `A` with
`(C.card : ℝ) ≤ (1 + 2 * r / ε) ^ d`. -/
theorem exists_finite_isCover_subspace_closedBall_card_le (L : Submodule ℝ E)
    [FiniteDimensional ℝ L] {d : ℕ} (hd : Module.finrank ℝ L ≤ d) {x₀ : E} (hx₀ : x₀ ∈ L)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0} (hε : 0 < ε) {A : Set E} (hAL : A ⊆ (L : Set E))
    (hAb : A ⊆ Metric.closedBall x₀ r) :
    ∃ C : Finset E, (C : Set E) ⊆ A ∧ Metric.IsCover ε A C ∧
      (C.card : ℝ) ≤ (1 + 2 * r / (ε : ℝ)) ^ d := by
  obtain ⟨C, hCA, hCcov, _, hcard⟩ :=
    exists_finset_isCover_isSeparated_subspace_closedBall L hx₀ hr hε hAL hAb
  have h1 : 1 ≤ 1 + 2 * r / (ε : ℝ) := by
    have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    linarith [div_nonneg (mul_nonneg zero_le_two hr) hεr.le]
  exact ⟨C, hCA, hCcov, hcard.trans (pow_le_pow_right₀ h1 hd)⟩

/-- **Origin-centered finite internal `ε`-cover in a subspace closed ball.** Specialization of
`Metric.exists_finite_isCover_subspace_closedBall_card_le` to center `0 ∈ L`. -/
theorem exists_finite_isCover_subspace_closedBall_zero_card_le (L : Submodule ℝ E)
    [FiniteDimensional ℝ L] {d : ℕ} (hd : Module.finrank ℝ L ≤ d) {r : ℝ} (hr : 0 ≤ r)
    {ε : ℝ≥0} (hε : 0 < ε) {A : Set E} (hAL : A ⊆ (L : Set E))
    (hAb : A ⊆ Metric.closedBall 0 r) :
    ∃ C : Finset E, (C : Set E) ⊆ A ∧ Metric.IsCover ε A C ∧
      (C.card : ℝ) ≤ (1 + 2 * r / (ε : ℝ)) ^ d :=
  exists_finite_isCover_subspace_closedBall_card_le L hd L.zero_mem hr hε hAL hAb

end SubspaceBall

/-! ### Sharpness at Zero Radius -/

/-- **Sharpness at zero radius.** For every finite-dimensional real normed space `E`, center
`x₀ : E`, and scale `ε > 0`, the volumetric bound at `r = 0` holds with exact equality `1` for
both `Metric.coveringNumber` and `Metric.packingNumber`. -/
theorem coveringNumber_closedBall_zero_sharpness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (Metric.closedBall x₀ 0) = 1 ∧
      Metric.packingNumber ε (Metric.closedBall x₀ 0) = 1 ∧
      (Metric.coveringNumber ε (Metric.closedBall x₀ 0) : ℝ≥0∞) =
        ENNReal.ofReal ((1 + 2 * (0 : ℝ) / (ε : ℝ)) ^ Module.finrank ℝ E) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.closedBall_zero, Metric.coveringNumber_singleton]
  · rw [Metric.closedBall_zero, Metric.packingNumber_singleton]
  · have hle := coveringNumber_le_of_subset_closedBall x₀ le_rfl hε
      (A := Metric.closedBall x₀ 0) Subset.rfl
    rw [Metric.closedBall_zero, Metric.coveringNumber_singleton] at hle ⊢
    exact le_antisymm hle (by simp)

end Metric
