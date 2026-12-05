module

public import PaperLib.Combinatorics.IntegerTiling.JointTiling.Defs
public import PaperLib.LinearAlgebra.Submodule.Saturation
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Module.ZLattice.RationalSubspace
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Discrete
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Amenable Subgroup Averaging, Lattice Saturations, and Hyperplane Transversality

This module constructs translation-invariant amenable averaging operators `JointTiling.piMean`
along arbitrary subgroups of abelian groups, establishes rational-saturation hyperplane
representations and transversality properties for codimension-one sublattices of $\mathbb{Z}^d$,
and provides concrete positive and negative checkerboard and periodicity witnesses on
$\mathbb{Z}^2$.

## Main declarations

* **Amenable subgroup averaging**: `JointTiling.piMean`, `JointTiling.piMean_add`,
  `JointTiling.piMean_sub`, `JointTiling.piMean_smul`, `JointTiling.piMean_const`,
  `JointTiling.piMean_mono`, `JointTiling.piMean_mem_Icc`, `JointTiling.piMean_translate`,
  `JointTiling.hasPeriodSubgroup_piMean`, `JointTiling.piMean_eq_self_of_hasPeriodSubgroup`,
  `JointTiling.HasPeriodSubgroup.piMean`.
* **Lattice saturations and hyperplane transversality**: `JointTiling.finrank_saturation`,
  `JointTiling.finiteIndex_comap_saturation`, `JointTiling.exists_nsmul_mem_of_mem_saturation`,
  `JointTiling.linearForm_ne_zero_of_surjective`,
  `JointTiling.exists_surjective_linearForm_ker_eq_saturation`,
  `JointTiling.exists_mem_ker_apply_ne_zero`, `JointTiling.finiteIndex_ker_sup_ker`,
  `JointTiling.exists_nsmul_mem_ker_sup_ker`.
* **Concrete witnesses**: `JointTiling.checkerboardPair`, `JointTiling.checkerboardSet`,
  `JointTiling.isNormalizedIndependent_checkerboardPair`, `JointTiling.isJointCotile_checkerboard`,
  `JointTiling.isFullyPeriodic_checkerboardSet`,
  `JointTiling.not_isNormalizedIndependent_collinear`, `JointTiling.not_isJointCotile_empty`,
  `JointTiling.isCodimOnePeriodic_axisLine_and_not_isFullyPeriodic`,
  `JointTiling.isPiecewiseCodimOnePeriodic_and_not_isCodimOnePeriodic`.
-/

open Filter Module Topology
open scoped BoundedContinuousFunction Pointwise

namespace JointTiling

/-! ### Section 4: Amenable Subgroup Averaging (`piMean`) -/

public section

section InvariantMean

private def DiscGrp (H : Type*) := H

private instance instTopologicalSpaceDiscGrp (H : Type*) : TopologicalSpace (DiscGrp H) := ⊥

private instance instDiscreteTopologyDiscGrp (H : Type*) : DiscreteTopology (DiscGrp H) :=
  discreteTopology_bot (DiscGrp H)

private instance instCommGroupDiscGrp (H : Type*) [CommGroup H] : CommGroup (DiscGrp H) :=
  ‹CommGroup H›

private instance instIsTopologicalGroupDiscGrp (H : Type*) [CommGroup H] :
    IsTopologicalGroup (DiscGrp H) :=
  inferInstance

private noncomputable def discMean (H : Type*) [CommGroup H] :
    {m : BoundedContinuousFunction (DiscGrp H) ℝ →ₚ[ℝ] ℝ //
      m 1 = 1 ∧ ∀ (g : DiscGrp H) (f : BoundedContinuousFunction (DiscGrp H) ℝ),
        m (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) = m f} :=
  have hA : TauCeti.Amenable (DiscGrp H) := TauCeti.Amenable.of_commGroup
  have hEx := (TauCeti.amenable_iff_exists_boundedContinuousFunction_mean (DiscGrp H)).mp hA
  ⟨Classical.choose hEx, Classical.choose_spec hEx⟩

private noncomputable def bcfDisc {H : Type*} (f : H → ℝ) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    BoundedContinuousFunction (DiscGrp H) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x : DiscGrp H ↦ f x) B fun x ↦ by
    simpa [Real.norm_eq_abs] using hB x

private noncomputable def discMeanApply {H : Type*} [CommGroup H] (f : H → ℝ) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) : ℝ :=
  (discMean H).1 (bcfDisc f B hB)

private lemma discMeanApply_congr {H : Type*} [CommGroup H] {f₁ f₂ : H → ℝ} {B₁ B₂ : ℝ}
    (h₁ : ∀ x, |f₁ x| ≤ B₁) (h₂ : ∀ x, |f₂ x| ≤ B₂) (hEq : ∀ x, f₁ x = f₂ x) :
    discMeanApply f₁ B₁ h₁ = discMeanApply f₂ B₂ h₂ := by
  dsimp only [discMeanApply]
  congr 1
  ext x
  exact hEq x

private lemma discMeanApply_add {H : Type*} [CommGroup H] {f₁ f₂ : H → ℝ} {B₁ B₂ : ℝ}
    (h₁ : ∀ x, |f₁ x| ≤ B₁) (h₂ : ∀ x, |f₂ x| ≤ B₂)
    (h₁₂ : ∀ x, |f₁ x + f₂ x| ≤ B₁ + B₂) :
    discMeanApply (fun x ↦ f₁ x + f₂ x) (B₁ + B₂) h₁₂ =
      discMeanApply f₁ B₁ h₁ + discMeanApply f₂ B₂ h₂ := by
  dsimp only [discMeanApply]
  rw [← map_add]
  congr 1

private lemma discMeanApply_smul {H : Type*} [CommGroup H] (c : ℝ) {f : H → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hcB : ∀ x, |c * f x| ≤ |c| * B) :
    discMeanApply (fun x ↦ c * f x) (|c| * B) hcB = c * discMeanApply f B hB := by
  dsimp only [discMeanApply]
  have hF : bcfDisc (fun x ↦ c * f x) (|c| * B) hcB = c • bcfDisc f B hB := by
    ext x; rfl
  rw [hF, map_smul, smul_eq_mul]

private lemma discMeanApply_const {H : Type*} [CommGroup H] (c : ℝ)
    (hB : ∀ _ : H, |c| ≤ |c|) :
    discMeanApply (fun _ : H ↦ c) |c| hB = c := by
  dsimp only [discMeanApply]
  have hcone : bcfDisc (fun _ : H ↦ c) |c| hB =
      c • (1 : BoundedContinuousFunction (DiscGrp H) ℝ) := by
    ext x; simp [bcfDisc]
  rw [hcone, map_smul, (discMean H).2.1, smul_eq_mul, mul_one]

private lemma discMeanApply_mono {H : Type*} [CommGroup H] {f₁ f₂ : H → ℝ} {B₁ B₂ : ℝ}
    (h₁ : ∀ x, |f₁ x| ≤ B₁) (h₂ : ∀ x, |f₂ x| ≤ B₂) (hle : ∀ x, f₁ x ≤ f₂ x) :
    discMeanApply f₁ B₁ h₁ ≤ discMeanApply f₂ B₂ h₂ :=
  (discMean H).1.monotone hle

private lemma discMeanApply_mulLeft {H : Type*} [CommGroup H] (g : H) {f : H → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hBg : ∀ x, |f (g⁻¹ * x)| ≤ B) :
    discMeanApply (fun x ↦ f (g⁻¹ * x)) B hBg = discMeanApply f B hB := by
  dsimp only [discMeanApply]
  have hinv := (discMean H).2.2 (g : DiscGrp H) (bcfDisc f B hB)
  have hF : bcfDisc (fun x ↦ f (g⁻¹ * x)) B hBg =
      (bcfDisc f B hB).compContinuous (ContinuousMap.mulLeft (g : DiscGrp H)⁻¹) := by
    ext x; rfl
  rw [hF, hinv]

private noncomputable def subgroupAvg {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    (f : L → ℝ) : ℝ :=
  @dite _ (∃ B : ℝ, ∀ k : L, |f k| ≤ B) (Classical.propDecidable _)
    (fun hf ↦ discMeanApply (fun x : Multiplicative L ↦ f x.toAdd) hf.choose
      (fun x ↦ hf.choose_spec x.toAdd))
    (fun _ ↦ 0)

private lemma subgroupAvg_eq_discMean {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    {f : L → ℝ} {B : ℝ} (hB : ∀ k : L, |f k| ≤ B) :
    subgroupAvg L f = discMeanApply (fun x : Multiplicative L ↦ f x.toAdd) B
      (fun x ↦ hB x.toAdd) := by
  dsimp only [subgroupAvg]
  rw [dite_eq_left_of_eq_true (eq_true ⟨B, hB⟩)]
  exact discMeanApply_congr _ _ fun _ ↦ rfl

private lemma subgroupAvg_eq_zero {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    {f : L → ℝ} (hf : ¬ ∃ B : ℝ, ∀ k : L, |f k| ≤ B) :
    subgroupAvg L f = 0 := by
  dsimp only [subgroupAvg]
  rw [dite_eq_right_of_eq_false (eq_false hf)]

/-- Amenable invariant averaging operator along a subgroup `L : AddSubgroup G`. On each coset
`x + L`, `piMean L u x` applies a fixed left-invariant mean on the discrete abelian group
`Multiplicative L` to `k ↦ u (x + k)` when `u` is bounded on that coset (and returns `0`
otherwise). -/
noncomputable def piMean {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (u : G → ℝ)
    (x : G) : ℝ :=
  subgroupAvg L (fun k : L ↦ u (x + k))

/-- `piMean L` is additive on bounded functions. -/
theorem piMean_add {G : Type*} [AddCommGroup G] (L : AddSubgroup G) {u v : G → ℝ}
    (hu : ∃ Bu : ℝ, ∀ x, |u x| ≤ Bu) (hv : ∃ Bv : ℝ, ∀ x, |v x| ≤ Bv) :
    piMean L (u + v) = piMean L u + piMean L v := by
  obtain ⟨Bu, hBu⟩ := hu
  obtain ⟨Bv, hBv⟩ := hv
  ext x
  have hBuv : ∀ k : L, |u (x + k) + v (x + k)| ≤ Bu + Bv := fun k ↦
    (abs_add_le _ _).trans (add_le_add (hBu _) (hBv _))
  change subgroupAvg L (fun k : L ↦ u (x + k) + v (x + k)) =
    subgroupAvg L (fun k : L ↦ u (x + k)) + subgroupAvg L (fun k : L ↦ v (x + k))
  rw [subgroupAvg_eq_discMean L hBuv, subgroupAvg_eq_discMean L (fun k : L ↦ hBu (x + k)),
    subgroupAvg_eq_discMean L (fun k : L ↦ hBv (x + k))]
  exact discMeanApply_add _ _ _

/-- `piMean L` commutes with scalar multiplication. -/
theorem piMean_smul {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (c : ℝ) (u : G → ℝ) :
    piMean L (c • u) = c • piMean L u := by
  ext x
  by_cases hc : c = 0
  · subst hc
    have h0 : ∀ k : L, |(0 : ℝ) * u (x + k)| ≤ 0 := fun _ ↦ by simp
    change subgroupAvg L (fun k : L ↦ (0 : ℝ) * u (x + k)) =
      (0 : ℝ) * subgroupAvg L (fun k : L ↦ u (x + k))
    rw [subgroupAvg_eq_discMean L h0, zero_mul]
    rw [discMeanApply_congr (f₂ := fun _ : Multiplicative L ↦ (0 : ℝ))
      _ (fun _ : Multiplicative L ↦ le_rfl) (fun _ ↦ by simp)]
    exact discMeanApply_const (0 : ℝ) _
  · by_cases hu : ∃ B : ℝ, ∀ k : L, |u (x + k)| ≤ B
    · obtain ⟨B, hB⟩ := hu
      have hBc : ∀ k : L, |c * u (x + k)| ≤ |c| * B := fun k ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg c)
      change subgroupAvg L (fun k : L ↦ c * u (x + k)) =
        c * subgroupAvg L (fun k : L ↦ u (x + k))
      rw [subgroupAvg_eq_discMean L hBc, subgroupAvg_eq_discMean L hB]
      exact discMeanApply_smul c _ _
    · have hcu : ¬ ∃ B : ℝ, ∀ k : L, |(c • u) (x + k)| ≤ B := by
        rintro ⟨B, hB⟩
        refine hu ⟨B / |c|, fun k ↦ ?_⟩
        rw [le_div_iff₀ (abs_pos.mpr hc), mul_comm, ← abs_mul]
        exact hB k
      change subgroupAvg L (fun k : L ↦ (c • u) (x + k)) =
        c * subgroupAvg L (fun k : L ↦ u (x + k))
      rw [subgroupAvg_eq_zero L hcu, subgroupAvg_eq_zero L hu, mul_zero]

/-- `piMean L` fixes constant functions. -/
theorem piMean_const {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (c : ℝ) :
    piMean L (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  have hB : ∀ _ : L, |c| ≤ |c| := fun _ ↦ le_rfl
  rw [piMean, subgroupAvg_eq_discMean L hB]
  exact discMeanApply_const c _

/-- `piMean L` is monotone on bounded functions. -/
theorem piMean_mono {G : Type*} [AddCommGroup G] (L : AddSubgroup G) {u v : G → ℝ}
    (hu : ∃ Bu : ℝ, ∀ x, |u x| ≤ Bu) (hv : ∃ Bv : ℝ, ∀ x, |v x| ≤ Bv)
    (huv : ∀ x, u x ≤ v x) :
    ∀ x, piMean L u x ≤ piMean L v x := by
  obtain ⟨Bu, hBu⟩ := hu
  obtain ⟨Bv, hBv⟩ := hv
  intro x
  rw [piMean, piMean, subgroupAvg_eq_discMean L (fun k : L ↦ hBu (x + k)),
    subgroupAvg_eq_discMean L (fun k : L ↦ hBv (x + k))]
  exact discMeanApply_mono _ _ fun y ↦ huv (x + y.toAdd)

/-- If `u` takes values in `[a, b]`, then so does `piMean L u`. -/
theorem piMean_mem_Icc {G : Type*} [AddCommGroup G] (L : AddSubgroup G) {u : G → ℝ} {a b : ℝ}
    (hu : ∀ x, u x ∈ Set.Icc a b) :
    ∀ x, piMean L u x ∈ Set.Icc a b := by
  have hB : ∃ B : ℝ, ∀ x, |u x| ≤ B := ⟨max |a| |b|, fun x ↦ by
    rcases hu x with ⟨hax, hxb⟩
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩⟩
  have haB : ∃ B : ℝ, ∀ _ : G, |a| ≤ B := ⟨|a|, fun _ ↦ le_rfl⟩
  have hbB : ∃ B : ℝ, ∀ _ : G, |b| ≤ B := ⟨|b|, fun _ ↦ le_rfl⟩
  intro x
  refine ⟨?_, ?_⟩
  · simpa [piMean_const] using piMean_mono L haB hB (fun y ↦ (hu y).1) x
  · simpa [piMean_const] using piMean_mono L hB hbB (fun y ↦ (hu y).2) x

/-- If `|u x| ≤ B` everywhere, then `|piMean L u x| ≤ B` everywhere. -/
theorem piMean_abs_le {G : Type*} [AddCommGroup G] (L : AddSubgroup G) {u : G → ℝ} {B : ℝ}
    (hu : ∀ x, |u x| ≤ B) : ∀ x, |piMean L u x| ≤ B := fun x ↦
  abs_le.mpr (piMean_mem_Icc L (fun y ↦ abs_le.mp (hu y)) x)

/-- `piMean L` commutes with all translations `x ↦ u (x + z)` on `G`. -/
theorem piMean_translate {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (u : G → ℝ)
    (z x : G) : piMean L (fun y ↦ u (y + z)) x = piMean L u (x + z) := by
  simp only [piMean, add_right_comm]

/-- `piMean L u` is `L`-periodic for every function `u : G → ℝ`. -/
theorem hasPeriodSubgroup_piMean {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (u : G → ℝ) :
    HasPeriodSubgroup (piMean L u) L := by
  intro x h hh
  by_cases hbdd : ∃ B : ℝ, ∀ k : L, |u (x + k)| ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    have hB' : ∀ k : L, |u (x + h + k)| ≤ B := fun k ↦ by
      simpa [add_assoc] using hB (⟨h, hh⟩ + k)
    rw [piMean, piMean, subgroupAvg_eq_discMean L hB', subgroupAvg_eq_discMean L hB]
    let g : Multiplicative L := Multiplicative.ofAdd (-⟨h, hh⟩ : L)
    have hshift : ∀ y : Multiplicative L, u (x + h + y.toAdd) = u (x + (g⁻¹ * y).toAdd) :=
      fun y ↦ by simp [g, add_assoc]
    have hBg : ∀ y : Multiplicative L, |u (x + (g⁻¹ * y).toAdd)| ≤ B := fun y ↦ by
      rw [← hshift y]; exact hB' y.toAdd
    rw [discMeanApply_congr _ hBg hshift]
    exact discMeanApply_mulLeft g (fun y : Multiplicative L ↦ hB y.toAdd) hBg
  · have hbdd' : ¬ ∃ B : ℝ, ∀ k : L, |u (x + h + k)| ≤ B := by
      rintro ⟨B, hB'⟩
      refine hbdd ⟨B, fun k ↦ ?_⟩
      simpa [add_assoc, add_neg_cancel_left] using hB' (k - ⟨h, hh⟩)
    rw [piMean, piMean, subgroupAvg_eq_zero L hbdd', subgroupAvg_eq_zero L hbdd]

/-- If `u` is already `L`-periodic, then `piMean L u = u`. -/
theorem piMean_eq_self_of_hasPeriodSubgroup {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    {u : G → ℝ} (hu : HasPeriodSubgroup u L) :
    piMean L u = u := by
  ext x
  have hconst : ∀ k : L, u (x + k) = u x := fun k ↦ hu x k k.2
  have hB : ∀ k : L, |u (x + k)| ≤ |u x| := fun k ↦ by rw [hconst k]
  rw [piMean, subgroupAvg_eq_discMean L hB]
  rw [discMeanApply_congr _ (fun _ : Multiplicative L ↦ le_rfl) (fun y ↦ hconst y.toAdd)]
  exact discMeanApply_const (u x) _

/-- Averaging along `L` preserves any existing period subgroup `L'`, upgrading the period
subgroup of `piMean L u` to `L ⊔ L'`. -/
theorem HasPeriodSubgroup.piMean {G : Type*} [AddCommGroup G] (L : AddSubgroup G) {u : G → ℝ}
    {L' : AddSubgroup G} (hu : HasPeriodSubgroup u L') :
    HasPeriodSubgroup (JointTiling.piMean L u) (L ⊔ L') := by
  refine (hasPeriodSubgroup_piMean L u).sup fun x h hh ↦ ?_
  rw [← piMean_translate]
  have hEq : (fun y ↦ u (y + h)) = u := funext fun y ↦ hu y h hh
  rw [hEq]

end InvariantMean

end

@[expose] public section

/-! ### Section 5: Lattice Saturations, Hyperplane Transversality, and Witnesses -/

section SaturationAndTransversality

/-- The saturation of a sublattice `L ≤ ℤ^d` has the same `ℤ`-rank as `L`. -/
theorem finrank_saturation {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) :
    Module.finrank ℤ (Submodule.saturation L) = Module.finrank ℤ L := by
  let V : Submodule ℚ (Fin d → ℚ) :=
    Submodule.span ℚ ((fun (z : Fin d → ℤ) (i : Fin d) ↦ (z i : ℚ)) '' (L : Set (Fin d → ℤ)))
  have hsat_eq : Submodule.saturation L = V.intPoints := by
    ext x
    rw [Submodule.mem_saturation_iff, Submodule.mem_intPoints]
    constructor
    · rintro ⟨c, hc, hcx⟩
      have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
      have hmemV : (fun i ↦ ((c • x) i : ℚ)) ∈ V :=
        Submodule.subset_span ⟨c • x, hcx, rfl⟩
      have hsmul : (c : ℚ) • (fun i ↦ (x i : ℚ)) = fun i ↦ ((c • x) i : ℚ) := by
        ext i; simp [smul_eq_mul]
      rw [← hsmul] at hmemV
      have hdiv := V.smul_mem (c : ℚ)⁻¹ hmemV
      rwa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hc0)] at hdiv
    · intro hxV
      have hxspan : (fun i ↦ (x i : ℚ)) ∈
          Submodule.span ℚ ((fun (z : Fin d → ℤ) (i : Fin d) ↦ (z i : ℚ)) ''
            (L : Set (Fin d → ℤ))) := hxV
      rw [Finsupp.mem_span_image_iff_linearCombination] at hxspan
      obtain ⟨l, hlL, hlx⟩ := hxspan
      obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) l.support l
      choose z hz using fun i hi ↦ hc i hi
      let y : Fin d → ℤ := ∑ i ∈ l.support.attach, z i.1 i.2 • i.1
      have hyL : y ∈ L := L.sum_mem fun i _ ↦ L.smul_mem _ (hlL i.2)
      refine ⟨(c : ℤ), c.2, ?_⟩
      suffices hEq : (c : ℤ) • x = y by rwa [hEq]
      ext j
      have hxj : (x j : ℚ) = ∑ i ∈ l.support, l i * (i j : ℚ) := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using congrFun hlx.symm j
      have hyj : (y j : ℚ) = ((c : ℤ) : ℚ) * (x j : ℚ) := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
          Int.cast_mul, hxj, Finset.mul_sum]
        rw [← Finset.sum_attach (s := l.support)
          (f := fun i ↦ ((c : ℤ) : ℚ) * (l i * (i j : ℚ)))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hzi : ((z i.1 i.2 : ℤ) : ℚ) = ((c : ℤ) : ℚ) * l i.1 := by
          simpa [Algebra.smul_def, mul_comm] using hz i.1 i.2
        rw [hzi, mul_assoc]
      exact Int.cast_injective (α := ℚ) (by simpa [smul_eq_mul] using hyj.symm)
  rw [hsat_eq, Submodule.finrank_intPoints]
  have hle1 : Module.finrank ℤ L ≤ Module.finrank ℤ (Submodule.saturation L) :=
    Submodule.finrank_mono (Submodule.le_saturation L)
  have hle2 : Module.finrank ℚ V ≤ Module.finrank ℤ L := by
    let b := Module.finBasis ℤ L
    let vq : Fin (Module.finrank ℤ L) → (Fin d → ℚ) := fun i j ↦ ((b i : Fin d → ℤ) j : ℚ)
    have hV_le : V ≤ Submodule.span ℚ (Set.range vq) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hwL, rfl⟩
      have hw_mem : w ∈ Submodule.span ℤ (Set.range fun i ↦ (b i : Fin d → ℤ)) := by
        have hsp : Submodule.span ℤ (Set.range fun i ↦ (b i : Fin d → ℤ)) = L := by
          rw [Set.range_comp' Subtype.val b, ← L.coe_subtype, Submodule.span_image,
            b.span_eq, Submodule.map_subtype_top]
        rwa [hsp]
      have hw_int := Submodule.apply_mem_span_image_of_mem_span
        ((Algebra.linearMap ℤ ℚ).compLeft (Fin d)) hw_mem
      rw [← Set.range_comp'] at hw_int
      exact Submodule.span_le_restrictScalars ℤ ℚ _ hw_int
    refine (Submodule.finrank_mono hV_le).trans ((finrank_span_le_card _).trans ?_)
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  rw [hsat_eq, Submodule.finrank_intPoints] at hle1
  exact le_antisymm hle2 hle1

/-- The original lattice `L` has finite index inside its saturation `Submodule.saturation L`. -/
theorem finiteIndex_comap_saturation {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) :
    (L.comap (Submodule.saturation L).subtype).toAddSubgroup.FiniteIndex := by
  let f : L →ₗ[ℤ] Submodule.saturation L := Submodule.inclusion (Submodule.le_saturation L)
  have hfinj : Function.Injective f := Submodule.inclusion_injective (Submodule.le_saturation L)
  have hrank : Module.finrank ℤ L = Module.finrank ℤ (Submodule.saturation L) :=
    (finrank_saturation L).symm
  have hfin : Finite (Submodule.saturation L ⧸ LinearMap.range f) :=
    Submodule.finiteQuotientOfFreeOfRankEq _
      ((LinearMap.finrank_range_of_inj hfinj).trans hrank)
  have hrange : LinearMap.range f = L.comap (Submodule.saturation L).subtype := by
    ext ⟨x, hx⟩
    exact ⟨by rintro ⟨⟨a, ha⟩, h⟩; cases h; exact ha, fun hxL ↦ ⟨⟨x, hxL⟩, rfl⟩⟩
  rw [hrange] at hfin
  have : Finite
      (Submodule.saturation L ⧸ (L.comap (Submodule.saturation L).subtype).toAddSubgroup) :=
    hfin
  exact ⟨AddSubgroup.index_ne_zero_of_finite⟩

/-- There exists `q ≥ 1` such that `q • x ∈ L` for all `x ∈ Submodule.saturation L`. -/
theorem exists_nsmul_mem_of_mem_saturation {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ x ∈ Submodule.saturation L, (q : ℤ) • x ∈ L := by
  have hfin := finiteIndex_comap_saturation L
  let K : AddSubgroup (Submodule.saturation L) :=
    (L.comap (Submodule.saturation L).subtype).toAddSubgroup
  have hne : K.index ≠ 0 := hfin.index_ne_zero
  refine ⟨K.index, Nat.one_le_iff_ne_zero.mpr hne, fun x hx ↦ ?_⟩
  have hmem : K.index • (⟨x, hx⟩ : Submodule.saturation L) ∈ K := K.nsmul_index_mem ⟨x, hx⟩
  simpa [K, natCast_zsmul] using hmem

private lemma finrank_add_finrank_quotient_of_free {d : ℕ} (S : Submodule ℤ (Fin d → ℤ))
    [Module.Free ℤ ((Fin d → ℤ) ⧸ S)] :
    Module.finrank ℤ S + Module.finrank ℤ ((Fin d → ℤ) ⧸ S) = d := by
  let Q := (Fin d → ℤ) ⧸ S
  have : Module.Finite ℤ Q := inferInstance
  let bS := Module.finBasis ℤ S
  let bQ := Module.finBasis ℤ Q
  let lift : Fin (Module.finrank ℤ Q) → (Fin d → ℤ) :=
    fun i ↦ Classical.choose (S.mkQ_surjective (bQ i))
  have hlift : ∀ i, S.mkQ (lift i) = bQ i :=
    fun i ↦ Classical.choose_spec (S.mkQ_surjective (bQ i))
  let s : Q →ₗ[ℤ] (Fin d → ℤ) := bQ.constr ℤ lift
  have hs_sec : ∀ y : Q, S.mkQ (s y) = y := fun y ↦ by
    have hcomp : S.mkQ ∘ₗ s = LinearMap.id := by
      refine bQ.ext fun i ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      simp [s, hlift]
    exact LinearMap.congr_fun hcomp y
  let e : (S × Q) ≃ₗ[ℤ] (Fin d → ℤ) :=
    { toFun := fun p ↦ p.1.1 + s p.2
      map_add' := fun _ _ ↦ by simp [map_add]; abel
      map_smul' := fun _ _ ↦ by simp [map_smul]
      invFun := fun z ↦
        (⟨z - s (S.mkQ z), (Submodule.Quotient.mk_eq_zero S).mp (by
          change S.mkQ (z - s (S.mkQ z)) = 0
          rw [map_sub, hs_sec, sub_self])⟩, S.mkQ z)
      left_inv := fun ⟨⟨x, hx⟩, y⟩ ↦ by
        have hmk : S.mkQ (x + s y) = y := by
          rw [map_add, S.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, zero_add, hs_sec]
        ext <;> simp [hmk]
      right_inv := fun z ↦ by simp }
  have hcard := Module.finrank_eq_card_basis ((bS.prod bQ).map e)
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hcard
  exact hcard.symm

/-- For any sublattice `L ≤ ℤ^d` of rank `d - 1` (with `1 ≤ d`), there exists a surjective
`ℤ`-linear form `ℓ : (Fin d → ℤ) →ₗ[ℤ] ℤ` whose kernel equals `Submodule.saturation L`. -/
theorem exists_surjective_linearForm_ker_eq_saturation {d : ℕ} (hd : 1 ≤ d)
    {L : Submodule ℤ (Fin d → ℤ)} (hL : Module.finrank ℤ L = d - 1) :
    ∃ ℓ : (Fin d → ℤ) →ₗ[ℤ] ℤ,
      Function.Surjective ℓ ∧ LinearMap.ker ℓ = Submodule.saturation L := by
  let S := Submodule.saturation L
  let Q := (Fin d → ℤ) ⧸ S
  have hQ_tf : Module.IsTorsionFree ℤ Q :=
    Submodule.isSaturated_iff_isTorsionFree_quotient.mp (Submodule.isSaturated_saturation L)
  have hQ_fin : Module.Finite ℤ Q := inferInstance
  have hQ_free : Module.Free ℤ Q := inferInstance
  have hrank : Module.finrank ℤ Q = 1 := by
    have hr := finrank_add_finrank_quotient_of_free S
    rw [finrank_saturation, hL] at hr
    dsimp only [Q]
    omega
  let b : Module.Basis (Fin 1) ℤ Q := Module.finBasisOfFinrankEq ℤ Q hrank
  let e : Q ≃ₗ[ℤ] ℤ := b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  let ℓ : (Fin d → ℤ) →ₗ[ℤ] ℤ := e.toLinearMap.comp S.mkQ
  refine ⟨ℓ, e.surjective.comp S.mkQ_surjective, ?_⟩
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, e.map_eq_zero_iff,
    ← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Two nonzero `ℤ`-linear forms on `ℤ^d` with distinct kernels have a vector in the kernel of
the second where the first does not vanish. -/
theorem exists_mem_ker_apply_ne_zero {d : ℕ} {ℓ₁ ℓ₂ : (Fin d → ℤ) →ₗ[ℤ] ℤ}
    (h1 : ℓ₁ ≠ 0) (h2 : ℓ₂ ≠ 0) (hne : LinearMap.ker ℓ₁ ≠ LinearMap.ker ℓ₂) :
    ∃ v ∈ LinearMap.ker ℓ₂, ℓ₁ v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h21 : LinearMap.ker ℓ₂ ≤ LinearMap.ker ℓ₁ := fun v hv ↦ hcon v hv
  have hrank_ker : ∀ ℓ : (Fin d → ℤ) →ₗ[ℤ] ℤ, ℓ ≠ 0 →
      Module.finrank ℤ (LinearMap.ker ℓ) + 1 = d := fun ℓ hℓ ↦ by
    have hne_bot : LinearMap.range ℓ ≠ ⊥ := fun hbot ↦ hℓ (LinearMap.ext fun x ↦ by
      simpa using (Submodule.eq_bot_iff _).mp hbot (ℓ x) (LinearMap.mem_range_self ℓ x))
    have hrange_pos : 0 < Module.finrank ℤ (LinearMap.range ℓ) := by
      rw [Module.finrank_pos_iff]
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨⟨y, hy⟩, 0, fun h0 ↦ hy0 (congrArg Subtype.val h0)⟩
    have hrange_le : Module.finrank ℤ (LinearMap.range ℓ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range ℓ)
    have hrange_eq : Module.finrank ℤ (LinearMap.range ℓ) = 1 := by omega
    let _ : Module.Free ℤ ((Fin d → ℤ) ⧸ LinearMap.ker ℓ) :=
      Module.Free.of_equiv (LinearMap.quotKerEquivRange ℓ).symm
    have hr := finrank_add_finrank_quotient_of_free (LinearMap.ker ℓ)
    rw [(LinearMap.quotKerEquivRange ℓ).finrank_eq, hrange_eq] at hr
    exact hr
  have hr1 := hrank_ker ℓ₁ h1
  have hr2 := hrank_ker ℓ₂ h2
  have hr_eq : Module.finrank ℤ (LinearMap.ker ℓ₂) = Module.finrank ℤ (LinearMap.ker ℓ₁) := by
    omega
  let f : LinearMap.ker ℓ₂ →ₗ[ℤ] LinearMap.ker ℓ₁ := Submodule.inclusion h21
  have hfinj : Function.Injective f := Submodule.inclusion_injective h21
  obtain ⟨c, hc, _, hfg, _⟩ := LinearMap.exists_comp_eq_nsmul_id_of_injective hfinj hr_eq
  refine hne (le_antisymm (fun v hv ↦ ?_) h21)
  have hcv : (c : ℤ) • ⟨v, hv⟩ ∈ LinearMap.range f := by
    have heq := LinearMap.congr_fun hfg ⟨v, hv⟩
    exact ⟨_, by simpa [LinearMap.comp_apply, natCast_zsmul] using heq⟩
  obtain ⟨⟨w, hw⟩, hw_eq⟩ := hcv
  have hwv : w = (c : ℤ) • v := congrArg Subtype.val hw_eq
  have hzero : (c : ℤ) * ℓ₂ v = 0 := by
    have h2v : ℓ₂ ((c : ℤ) • v) = 0 := by rw [← hwv]; exact hw
    rwa [map_smul, smul_eq_mul] at h2v
  exact (mul_eq_zero.mp hzero).resolve_left (Int.natCast_ne_zero.mpr hc)

/-- When two nonzero `ℤ`-linear forms on `ℤ^d` have distinct kernels, the sum of their kernels
contains a nonzero scalar multiple `Q • ℤ^d` (`1 ≤ Q`). -/
theorem exists_nsmul_mem_ker_sup_ker {d : ℕ} {ℓ₁ ℓ₂ : (Fin d → ℤ) →ₗ[ℤ] ℤ}
    (h1 : ℓ₁ ≠ 0) (h2 : ℓ₂ ≠ 0) (hne : LinearMap.ker ℓ₁ ≠ LinearMap.ker ℓ₂) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ y : Fin d → ℤ,
        (Q : ℤ) • y ∈ (LinearMap.ker ℓ₁).toAddSubgroup ⊔ (LinearMap.ker ℓ₂).toAddSubgroup := by
  obtain ⟨v, hv2, hv1⟩ := exists_mem_ker_apply_ne_zero h1 h2 hne
  refine ⟨(ℓ₁ v).natAbs, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv1), fun y ↦ ?_⟩
  let c : ℤ := ℓ₁ v
  have hsplit : c • y = (c • y - (ℓ₁ y) • v) + (ℓ₁ y) • v := by abel
  have hmem1 : c • y - (ℓ₁ y) • v ∈ LinearMap.ker ℓ₁ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm, sub_self]
  have hmem2 : (ℓ₁ y) • v ∈ LinearMap.ker ℓ₂ := (LinearMap.ker ℓ₂).smul_mem (ℓ₁ y) hv2
  have hc_mem : c • y ∈ (LinearMap.ker ℓ₁).toAddSubgroup ⊔ (LinearMap.ker ℓ₂).toAddSubgroup := by
    rw [hsplit]
    exact AddSubgroup.add_mem_sup hmem1 hmem2
  rcases Int.natAbs_eq c with hpos | hneg
  · have hpos' : ((ℓ₁ v).natAbs : ℤ) = c := hpos.symm
    rwa [hpos']
  · have hneg' : ((ℓ₁ v).natAbs : ℤ) = -c := by omega
    rw [hneg', neg_smul]
    exact AddSubgroup.neg_mem _ hc_mem

/-- The sum of the kernels of two nonzero `ℤ`-linear forms on `ℤ^d` with distinct kernels has
finite index in `ℤ^d`. -/
theorem finiteIndex_ker_sup_ker {d : ℕ} {ℓ₁ ℓ₂ : (Fin d → ℤ) →ₗ[ℤ] ℤ}
    (h1 : ℓ₁ ≠ 0) (h2 : ℓ₂ ≠ 0) (hne : LinearMap.ker ℓ₁ ≠ LinearMap.ker ℓ₂) :
    ((LinearMap.ker ℓ₁).toAddSubgroup ⊔ (LinearMap.ker ℓ₂).toAddSubgroup).FiniteIndex := by
  obtain ⟨Q, hQ, hmem⟩ := exists_nsmul_mem_ker_sup_ker h1 h2 hne
  have : NeZero Q := ⟨by omega⟩
  let φ : (Fin d → ℤ) →+ (Fin d → ZMod Q) :=
    AddMonoidHom.compLeft (Int.castAddHom (ZMod Q)) (Fin d)
  have hker_fin : φ.ker.FiniteIndex := by
    let _ : Finite ((Fin d → ℤ) ⧸ φ.ker) :=
      Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange φ).injective
    exact ⟨AddSubgroup.index_ne_zero_of_finite⟩
  have hle : φ.ker ≤ (LinearMap.ker ℓ₁).toAddSubgroup ⊔ (LinearMap.ker ℓ₂).toAddSubgroup := by
    intro h hh
    have hdvd : ∀ i : Fin d, (Q : ℤ) ∣ h i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) Q).mp
        (congrFun (AddMonoidHom.mem_ker.mp hh) i)
    choose y hy using hdvd
    have hEq : h = (Q : ℤ) • y := by ext i; simpa [smul_eq_mul] using hy i
    rw [hEq]
    exact hmem y
  exact AddSubgroup.finiteIndex_of_le hle

section Witnesses

private lemma finrank_span_singleton_int {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    Module.finrank ℤ (Submodule.span ℤ {v}) = 1 := by
  have hli : LinearIndependent ℤ (fun _ : Unit ↦ v) :=
    linearIndependent_unique_iff.mpr (by simp [hv])
  have hr : Set.range (fun _ : Unit ↦ v) = {v} := Set.range_const
  have h := finrank_span_eq_card hli
  rwa [hr, Fintype.card_unit] at h

private lemma hasPeriodSubgroup_indicator_span {d : ℕ} (S : Set (Fin d → ℤ)) (v : Fin d → ℤ)
    (hS : ∀ x (c : ℤ), x + c • v ∈ S ↔ x ∈ S) :
    HasPeriodSubgroup (Set.indicator S (fun _ ↦ (1 : ℝ)))
      (Submodule.span ℤ {v}).toAddSubgroup := by
  intro x h hh
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr (hS x c) rfl rfl

/-- The canonical coordinate-axis domino pair `{ (0,0), (1,0) }`, `{ (0,0), (0,1) }` in `ℤ^2`. -/
def checkerboardPair : Fin 2 → Finset (Fin 2 → ℤ)
  | 0 => {0, Pi.single 0 1}
  | 1 => {0, Pi.single 1 1}

/-- The 2D checkerboard set `{ x ∈ ℤ^2 | Even (x 0 + x 1) }`. -/
def checkerboardSet : Set (Fin 2 → ℤ) :=
  {x | Even (x 0 + x 1)}

/-- Definitional unfolding of `checkerboardSet`. -/
theorem checkerboardSet_def : checkerboardSet = {x : Fin 2 → ℤ | Even (x 0 + x 1)} :=
  rfl

/-- Membership characterization for `checkerboardSet`. -/
@[simp, grind =]
theorem mem_checkerboardSet_iff (x : Fin 2 → ℤ) :
    x ∈ checkerboardSet ↔ Even (x 0 + x 1) :=
  Iff.rfl

/-- The coordinate-axis domino pair `checkerboardPair` is normalized and independent. -/
theorem isNormalizedIndependent_checkerboardPair :
    IsNormalizedIndependent checkerboardPair := by
  rw [isNormalizedIndependent_iff_int]
  refine ⟨fun i ↦ by fin_cases i <;> simp [checkerboardPair], fun v hv ↦ ?_⟩
  have hv0 : v 0 = Pi.single 0 1 := by
    have hmem := (hv 0).1
    simp only [checkerboardPair, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (hv 0).2
  have hv1 : v 1 = Pi.single 1 1 := by
    have hmem := (hv 1).1
    simp only [checkerboardPair, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (hv 1).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 = 0 := by simpa [hv0, hv1, Fin.sum_univ_two] using congrFun hg 0
  have h1 : g 1 = 0 := by simpa [hv0, hv1, Fin.sum_univ_two] using congrFun hg 1
  fin_cases i <;> assumption

private lemma isComplement_domino_checkerboard (j : Fin 2) :
    AddSubgroup.IsComplement (({0, Pi.single j (1 : ℤ)} : Finset (Fin 2 → ℤ)) : Set _)
      checkerboardSet := by
  rw [isComplement_iff_existsUnique_sub_mem]
  intro x
  let e : Fin 2 → ℤ := Pi.single j (1 : ℤ)
  have hsum : (x - e) 0 + (x - e) 1 = x 0 + x 1 - 1 := by
    fin_cases j <;> simp [e, Pi.sub_apply] <;> ring
  by_cases hx : Even (x 0 + x 1)
  · refine ⟨0, ⟨by simp, by simpa [checkerboardSet] using hx⟩, ?_⟩
    rintro f ⟨hf, hxf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rfl
    · exfalso
      have h1 : Even (x 0 + x 1 - 1) := by
        have : (x - e) ∈ checkerboardSet := hxf
        simpa only [checkerboardSet, Set.mem_ofPred_eq, hsum] using this
      obtain ⟨k, hk⟩ := h1
      exact (Int.not_even_iff_odd.mpr ⟨k, by omega⟩) hx
  · refine ⟨e, ⟨by simp [e], ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hx
      change Even ((x - e) 0 + (x - e) 1)
      rw [hsum]
      exact ⟨k, by omega⟩
    · rintro f ⟨hf, hxf⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact absurd (by simpa [checkerboardSet] using hxf) hx
      · rfl

/-- The checkerboard set is a joint co-tile of the two coordinate-axis dominoes. -/
theorem isJointCotile_checkerboard :
    IsJointCotile checkerboardPair checkerboardSet := fun i ↦ by
  fin_cases i
  · exact isComplement_domino_checkerboard 0
  · exact isComplement_domino_checkerboard 1

/-- The indicator of the checkerboard set is fully periodic (with period lattice `2 • ℤ^2`). -/
theorem isFullyPeriodic_checkerboardSet :
    IsFullyPeriodic (Set.indicator checkerboardSet (fun _ ↦ (1 : ℝ))) := by
  rw [isFullyPeriodic_iff_exists_scalar_period]
  refine ⟨2, by omega, fun x y ↦ ?_⟩
  have heq : (x + ((2 : ℕ) : ℤ) • y) ∈ checkerboardSet ↔ x ∈ checkerboardSet := by
    simp only [checkerboardSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : (x 0 + 2 * y 0) + (x 1 + 2 * y 1) = (x 0 + x 1) + 2 * (y 0 + y 1) := by ring
    rw [Nat.cast_ofNat, this]
    simp [Int.even_add]
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr heq rfl rfl

/-- Negative witness: two collinear dominoes fail `IsNormalizedIndependent`. -/
theorem not_isNormalizedIndependent_collinear :
    ¬ IsNormalizedIndependent
      (fun i : Fin 2 ↦ match i with
        | 0 => {0, Pi.single (0 : Fin 2) (1 : ℤ)}
        | 1 => {0, (2 : ℤ) • Pi.single (0 : Fin 2) (1 : ℤ)}) := by
  intro h
  have hli := (isNormalizedIndependent_iff_int _).mp h
  have hv := hli.2 (fun i ↦ match i with
    | 0 => Pi.single (0 : Fin 2) (1 : ℤ)
    | 1 => (2 : ℤ) • Pi.single (0 : Fin 2) (1 : ℤ)) fun i ↦ by
      fin_cases i
      · exact ⟨by simp, fun h0 ↦ by simpa using congrFun h0 0⟩
      · exact ⟨by simp, fun h0 ↦ by have := congrFun h0 0; norm_num at this⟩
  have hdep := Fintype.linearIndependent_iff.mp hv ![2, -1] (by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two]) (0 : Fin 2)
  norm_num at hdep

/-- Negative witness: the empty set is not a co-tile of `{0, e₀}`. -/
theorem not_isJointCotile_empty :
    ¬ IsJointCotile (fun _ : Fin 1 ↦ ({0, Pi.single 0 1} : Finset (Fin 2 → ℤ))) ∅ := by
  intro h
  have hne := (h 0).nonempty_right
  simp at hne

/-- Separating witness between codimension-one periodicity and full periodicity on `ℤ^2`:
the vertical line `{ x : Fin 2 → ℤ | x 0 = 0 }` has a `1`-periodic indicator yet is not
fully periodic. -/
theorem isCodimOnePeriodic_axisLine_and_not_isFullyPeriodic :
    let u := Set.indicator ({x : Fin 2 → ℤ | x 0 = 0}) (fun _ ↦ (1 : ℝ))
    IsCodimOnePeriodic u ∧ ¬ IsFullyPeriodic u := by
  intro u
  refine ⟨⟨Submodule.span ℤ {Pi.single (1 : Fin 2) (1 : ℤ)}, ?_, ?_⟩, ?_⟩
  · exact finrank_span_singleton_int (fun h0 ↦ by simpa using congrFun h0 1)
  · exact hasPeriodSubgroup_indicator_span _ _ fun x c ↦ by simp [Set.mem_ofPred_eq]
  · intro hfull
    obtain ⟨q, hq, hper⟩ := (isFullyPeriodic_iff_exists_scalar_period u).mp hfull
    have h0 := hper 0 (Pi.single (0 : Fin 2) (1 : ℤ))
    have h1 : u 0 = 1 := by simp [u]
    have h2 : u ((0 : Fin 2 → ℤ) + (q : ℤ) • Pi.single (0 : Fin 2) (1 : ℤ)) = 0 := by
      have hnot : ((0 : Fin 2 → ℤ) + (q : ℤ) • Pi.single (0 : Fin 2) (1 : ℤ)) ∉
          ({x : Fin 2 → ℤ | x 0 = 0}) := by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          zero_add, mul_one]
        omega
      exact Set.indicator_of_notMem hnot _
    linarith

/-- Separating witness between piecewise codimension-one periodicity and global codimension-one
periodicity on `ℤ^2`: `{ x | (x 0 = 0 ∧ Even (x 1)) ∨ x 1 = 1 }` is a disjoint union of two
`1`-periodic pieces with transverse period directions, hence piecewise codimension-one periodic
without being globally codimension-one periodic. -/
theorem isPiecewiseCodimOnePeriodic_and_not_isCodimOnePeriodic :
    let A : Set (Fin 2 → ℤ) := {x | (x 0 = 0 ∧ Even (x 1)) ∨ x 1 = 1}
    IsPiecewiseCodimOnePeriodic A ∧
      ¬ IsCodimOnePeriodic (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
  intro A
  let P : Fin 2 → Set (Fin 2 → ℤ)
    | 0 => {x | x 0 = 0 ∧ Even (x 1)}
    | 1 => {x | x 1 = 1}
  refine ⟨⟨2, P, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨_, heven⟩ hx1
      simp only [P, Set.mem_ofPred_eq] at hx1
      rw [hx1] at heven
      exact (by decide : ¬ Even (1 : ℤ)) heven
    · rw [Function.onFun, Set.disjoint_left]
      rintro x hx1 ⟨_, heven⟩
      simp only [P, Set.mem_ofPred_eq] at hx1
      rw [hx1] at heven
      exact (by decide : ¬ Even (1 : ℤ)) heven
  · intro i
    fin_cases i
    · refine ⟨Submodule.span ℤ {Pi.single (1 : Fin 2) (2 : ℤ)}, ?_, ?_⟩
      · exact finrank_span_singleton_int (fun h0 ↦ by simpa using congrFun h0 1)
      · exact hasPeriodSubgroup_indicator_span _ _ fun x c ↦ by
          simp [P, Set.mem_ofPred_eq, Int.even_add]
    · refine ⟨Submodule.span ℤ {Pi.single (0 : Fin 2) (1 : ℤ)}, ?_, ?_⟩
      · exact finrank_span_singleton_int (fun h0 ↦ by simpa using congrFun h0 0)
      · exact hasPeriodSubgroup_indicator_span _ _ fun x c ↦ by simp [P, Set.mem_ofPred_eq]
  · ext x
    simp [A, P, Fin.exists_fin_two]
  · rintro ⟨L, hrank, hper⟩
    have hpos : 0 < Module.finrank ℤ L := by omega
    rw [Module.finrank_pos_iff] at hpos
    obtain ⟨⟨v, hvL⟩, hv0⟩ := exists_ne (0 : L)
    have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hmem_iff : ∀ x : Fin 2 → ℤ, x + v ∈ A ↔ x ∈ A := fun x ↦ by
      classical
      have h := hper x v hvL
      by_cases hx : x ∈ A <;> by_cases hxv : x + v ∈ A <;> simp [hx, hxv] at h ⊢
    by_cases hv1 : v 1 = 0
    · have hv0' : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
      have hvA : (0 : Fin 2 → ℤ) + v ∈ A := (hmem_iff 0).mpr (by simp [A])
      simp only [zero_add, A, Set.mem_ofPred_eq] at hvA
      rcases hvA with ⟨hv0_eq, _⟩ | hv1_eq
      · exact hv0' hv0_eq
      · omega
    · have hm0 : (![0, 1] + v) ∈ A := (hmem_iff ![0, 1]).mpr (by simp [A])
      have hm1 : (![1, 1] + v) ∈ A := (hmem_iff ![1, 1]).mpr (by simp [A])
      simp only [A, Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hm0 hm1
      rcases hm0 with ⟨h0a, _⟩ | h0b <;> rcases hm1 with ⟨h1a, _⟩ | h1b <;> omega

end Witnesses


/-- Every surjective integer linear form on `ℤ^d` is nonzero. -/
theorem linearForm_ne_zero_of_surjective {d : ℕ} {ℓ : (Fin d → ℤ) →ₗ[ℤ] ℤ}
    (hℓ : Function.Surjective ℓ) : ℓ ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := hℓ 1
  simp [h0] at hv

end SaturationAndTransversality

end

end JointTiling
