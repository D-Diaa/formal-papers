module

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Fundamental-Domain Chart and Diophantine Frequencies on the Unit Torus

Theory under standard Lean axioms of the canonical fundamental-domain chart
`PaperLib.UnitAddTorus.toUnitCube` on the unit additive torus
`UnitAddTorus d = d → UnitAddCircle`, measure-preserving bridges between torus Haar measure and
restricted Lebesgue measure on `[0, 1)^b` and `[0, 1]^b`, quotient-to-cube sup-norm contraction,
and homogeneous Diophantine (`IsDiophantineWith`, `IsDiophantine`) and simultaneous weak
Diophantine (`IsWeakDiophantineWith`, `IsWeakDiophantine`) frequency classes with full Haar
measure theorems and explicit quadratic-irrational and zero witnesses.

## Main declarations

* `PaperLib.UnitAddCircle.norm_coe_eq_distInt`,
  `PaperLib.UnitAddCircle.measurePreserving_zsmul`, `PaperLib.UnitAddTorus.toUnitCube`,
  `PaperLib.UnitAddTorus.measurePreserving_toUnitCube_pi_Ico`,
  `PaperLib.UnitAddTorus.measurePreserving_toUnitCube_Icc`,
  `PaperLib.UnitAddTorus.measurePreserving_torusMk_pi_Ico`,
  `PaperLib.UnitAddTorus.measurePreserving_torusMk_Icc`,
  `PaperLib.UnitAddTorus.norm_sub_le_norm_toUnitCube_sub`,
  `PaperLib.UnitAddTorus.measurePreserving_sum_zsmul`:
  canonical fundamental-domain chart `UnitAddTorus d → [0, 1)^d`, measure-preserving bridges
  between torus Haar measure and restricted Lebesgue measure on `[0, 1)^d` and `[0, 1]^d`,
  quotient-to-cube sup-norm contraction, and Haar preservation of nonzero integer characters.
* `PaperLib.UnitAddTorus.IsDiophantineWith`, `PaperLib.UnitAddTorus.IsDiophantine`,
  `PaperLib.UnitAddTorus.IsWeakDiophantineWith`, `PaperLib.UnitAddTorus.IsWeakDiophantine`,
  `PaperLib.UnitAddTorus.ae_isDiophantine`, `PaperLib.UnitAddTorus.ae_isWeakDiophantine`,
  `PaperLib.UnitAddTorus.ae_isDiophantine_and_forall_isWeakDiophantine`:
  torus Diophantine classes $\mathrm{DC}(\gamma, \tau)$ and $\mathrm{WDC}(\gamma, \tau)$,
  orbit-separation and parameter-monotonicity properties, quadratic-irrational and zero witnesses,
  and full Haar measure theorems.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959,
  DOI `10.1007/978-3-642-62035-5`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, DOI `10.1017/cbo9780511809187`.
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped BigOperators ENNReal Topology

namespace PaperLib.UnitAddCircle

/-- For every real number $x \in \mathbb{R}$, the quotient norm of $(x : \mathrm{UnitAddCircle})$
equals the nearest-integer distance `Real.distInt x`. -/
theorem norm_coe_eq_distInt (x : ℝ) : ‖(x : UnitAddCircle)‖ = Real.distInt x :=
  _root_.UnitAddCircle.norm_eq.trans (Real.distInt_def x).symm

/-- Evaluating `AddCircle.equivIco 1 0` at `(x : UnitAddCircle)` extracts `Int.fract x`. -/
theorem coe_equivIco_zero_one_coe (x : ℝ) :
    (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ) = Int.fract x := by
  have hmem : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simpa only [zero_add] using ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [Int.fract, AddCircle.coe_sub]
    exact sub_eq_self.mpr ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x⌋, by simp⟩)
  rw [← hcoe]
  exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) hmem

/-- Every nonzero integer scalar multiplication `z ↦ n • z` on `UnitAddCircle` is
measure-preserving. -/
theorem measurePreserving_zsmul {n : ℤ} (hn : n ≠ 0) :
    MeasurePreserving (fun z : UnitAddCircle ↦ n • z) volume volume := by
  let φ : UnitAddCircle →+ UnitAddCircle := zsmulAddGroupHom n
  have hcont : Continuous φ := continuous_zsmul n
  have hsurj : Function.Surjective φ := by
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    intro w
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    refine ⟨((x / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    change n • ((x / (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hnR]
  exact φ.measurePreserving hcont hsurj (by simp)

end PaperLib.UnitAddCircle

namespace PaperLib.UnitAddTorus

/-! ### 1. Canonical Fundamental-Domain Chart and Norm Contraction -/

section ToUnitCube

variable {d : Type*}

/-- Canonical fundamental-domain representative `UnitAddTorus d → (d → ℝ)` sending each coordinate
`z i : UnitAddCircle` to its unique representative in $[0, 1)$. -/
noncomputable def toUnitCube (z : UnitAddTorus d) : d → ℝ :=
  fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ)

theorem toUnitCube_def (z : UnitAddTorus d) :
    toUnitCube z = fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) := by
  rfl

@[grind =]
theorem toUnitCube_apply (z : UnitAddTorus d) (i : d) :
    toUnitCube z i = (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) := by
  rfl

/-- Evaluating `toUnitCube` on `torusMk x` extracts the coordinatewise fractional part
`Int.fract (x i)`. -/
@[simp, grind =]
theorem toUnitCube_torusMk (x : d → ℝ) (i : d) :
    toUnitCube (_root_.UnitAddTorus.torusMk x) i = Int.fract (x i) :=
  PaperLib.UnitAddCircle.coe_equivIco_zero_one_coe (x i)

/-- Each coordinate of `toUnitCube z` lies in $[0, 1)$. -/
theorem toUnitCube_mem_Ico (z : UnitAddTorus d) (i : d) :
    toUnitCube z i ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [toUnitCube_apply, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (z i)).2

/-- Every representative `toUnitCube z` lies in the closed unit cube $[0, 1]^d$. -/
theorem toUnitCube_mem_Icc (z : UnitAddTorus d) :
    toUnitCube z ∈ Set.Icc (0 : d → ℝ) 1 :=
  ⟨fun i ↦ (toUnitCube_mem_Ico z i).1, fun i ↦ (toUnitCube_mem_Ico z i).2.le⟩

/-- Every representative `toUnitCube z` lies in the half-open unit cube `[0, 1)^d`. -/
theorem toUnitCube_mem_pi_Ico (z : UnitAddTorus d) :
    toUnitCube z ∈ Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1 :=
  fun i _ ↦ toUnitCube_mem_Ico z i

/-- Projecting `toUnitCube z` back to the torus recovers `z`. -/
@[simp, grind =]
theorem torusMk_toUnitCube (z : UnitAddTorus d) :
    _root_.UnitAddTorus.torusMk (toUnitCube z) = z := by
  ext i
  exact AddCircle.coe_equivIco

/-- `toUnitCube` is injective on `UnitAddTorus d`. -/
theorem toUnitCube_injective : Function.Injective (toUnitCube (d := d)) :=
  Function.LeftInverse.injective torusMk_toUnitCube

@[simp, grind =]
theorem toUnitCube_zero : toUnitCube (0 : UnitAddTorus d) = 0 := by
  ext i
  rw [← _root_.UnitAddTorus.torusMk_zero, toUnitCube_torusMk, Pi.zero_apply, Int.fract_zero]

/-- On $[0, 1)^d$, `toUnitCube` is a left inverse of `torusMk`. -/
theorem toUnitCube_torusMk_of_mem_Ico {x : d → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) :
    toUnitCube (_root_.UnitAddTorus.torusMk x) = x := by
  ext i
  rw [toUnitCube_torusMk, Int.fract_eq_self.mpr (hx i)]

/-- On `Set.pi Set.univ fun _ ↦ Set.Ico 0 1`, `toUnitCube` is a left inverse of `torusMk`. -/
theorem toUnitCube_torusMk_of_mem_pi_Ico {x : d → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1) :
    toUnitCube (_root_.UnitAddTorus.torusMk x) = x :=
  toUnitCube_torusMk_of_mem_Ico fun i ↦ hx i (Set.mem_univ i)

/-- The canonical fundamental-domain chart `toUnitCube` is Borel measurable. -/
@[fun_prop]
theorem measurable_toUnitCube : Measurable (toUnitCube (d := d)) := by
  refine Measurable.of_eval fun i ↦ ?_
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

/-- Over a countable index type `d`, `toUnitCube` is a measurable embedding into `d → ℝ`. -/
theorem measurableEmbedding_toUnitCube [Countable d] :
    MeasurableEmbedding (toUnitCube (d := d)) := by
  let e : UnitAddTorus d ≃ᵐ {x : d → ℝ // ∀ i, x i ∈ Set.Ico (0 : ℝ) (0 + 1)} :=
    (MeasurableEquiv.piCongrRight fun _ : d ↦ AddCircle.measurableEquivIco (1 : ℝ) 0).trans
      MeasurableEquiv.subtypePiEquivPi.symm
  exact (MeasurableEmbedding.subtype_coe
    (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ico)).comp e.measurableEmbedding

end ToUnitCube

section MeasureAndNormBridges

private lemma measurePreserving_equivIco_unitAddCircle :
    MeasurePreserving
      (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
      volume (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable, ?_⟩
  simpa only [zero_add] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0

private lemma measurePreserving_coe_unitAddCircle_Ico :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) volume := by
  refine ⟨AddCircle.measurable_mk', ?_⟩
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (_root_.UnitAddCircle.measurePreserving_mk 0).map_eq

/-- `toUnitCube` is measure-preserving from Haar measure on `UnitAddTorus d` (`[Fintype d]`) to
Lebesgue measure restricted to `[0, 1)^d`. -/
theorem measurePreserving_toUnitCube_pi_Ico {d : Type*} [Fintype d] :
    MeasurePreserving (toUnitCube (d := d))
      volume (volume.restrict (Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1)) := by
  have hdom : (volume : Measure (UnitAddTorus d)) =
      Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := volume_pi
  have hcod : (volume : Measure (d → ℝ)).restrict (Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1) =
      Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hdom, hcod]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_equivIco_unitAddCircle

/-- `toUnitCube` is measure-preserving from Haar measure on `UnitAddTorus d` (`[Fintype d]`) to
Lebesgue measure restricted to `Set.Icc (0 : d → ℝ) 1`. -/
theorem measurePreserving_toUnitCube_Icc {d : Type*} [Fintype d] :
    MeasurePreserving (toUnitCube (d := d))
      volume (volume.restrict (Set.Icc (0 : d → ℝ) 1)) := by
  have h1d : MeasurePreserving
      (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
      volume (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact measurePreserving_equivIco_unitAddCircle
  have hdom : (volume : Measure (UnitAddTorus d)) =
      Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := volume_pi
  have hcod : (volume : Measure (d → ℝ)).restrict (Set.Icc (0 : d → ℝ) 1) =
      Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  rw [hdom, hcod]
  exact measurePreserving_pi _ _ fun _ ↦ h1d

/-- `torusMk` is measure-preserving from Lebesgue measure restricted to `[0, 1)^d` onto Haar
measure on `UnitAddTorus d` (`[Fintype d]`). -/
theorem measurePreserving_torusMk_pi_Ico {d : Type*} [Fintype d] :
    MeasurePreserving (_root_.UnitAddTorus.torusMk (d := d))
      (volume.restrict (Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1)) volume := by
  have hdom : (volume : Measure (d → ℝ)).restrict (Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1) =
      Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hcod : (volume : Measure (UnitAddTorus d)) =
      Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := volume_pi
  rw [hdom, hcod]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_coe_unitAddCircle_Ico

/-- `torusMk` is measure-preserving from Lebesgue measure restricted to `Set.Icc (0 : d → ℝ) 1`
onto Haar measure on `UnitAddTorus d` (`[Fintype d]`). -/
theorem measurePreserving_torusMk_Icc {d : Type*} [Fintype d] :
    MeasurePreserving (_root_.UnitAddTorus.torusMk (d := d))
      (volume.restrict (Set.Icc (0 : d → ℝ) 1)) volume := by
  have h1d : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) volume := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact measurePreserving_coe_unitAddCircle_Ico
  have hdom : (volume : Measure (d → ℝ)).restrict (Set.Icc (0 : d → ℝ) 1) =
      Measure.pi fun _ : d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  have hcod : (volume : Measure (UnitAddTorus d)) =
      Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle) := volume_pi
  rw [hdom, hcod]
  exact measurePreserving_pi _ _ fun _ ↦ h1d

/-- For every subset `B ⊆ ℝ^d` (`[Fintype d]`), the Haar measure of `toUnitCube ⁻¹' B` equals the
Lebesgue outer measure of `B ∩ [0, 1)^d`. -/
theorem volume_preimage_toUnitCube_eq_inter_pi_Ico {d : Type*} [Fintype d] (B : Set (d → ℝ)) :
    volume (toUnitCube ⁻¹' B) = volume (B ∩ Set.pi Set.univ fun _ : d ↦ Set.Ico (0 : ℝ) 1) := by
  rw [← (measurableEmbedding_toUnitCube (d := d)).map_apply,
    measurePreserving_toUnitCube_pi_Ico.map_eq,
    Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)]

/-- For every subset `B ⊆ ℝ^d` (`[Fintype d]`), the Haar measure of `toUnitCube ⁻¹' B` equals the
Lebesgue outer measure of `B ∩ Set.Icc 0 1`. -/
theorem volume_preimage_toUnitCube_eq_inter_Icc {d : Type*} [Fintype d] (B : Set (d → ℝ)) :
    volume (toUnitCube ⁻¹' B) = volume (B ∩ Set.Icc (0 : d → ℝ) 1) := by
  rw [← (measurableEmbedding_toUnitCube (d := d)).map_apply,
    measurePreserving_toUnitCube_Icc.map_eq,
    Measure.restrict_apply' isClosed_Icc.measurableSet]

/-- Quotient-to-cube norm contraction on `UnitAddTorus d`: the torus distance `‖z - w‖` never
exceeds the sup-norm distance `‖toUnitCube z - toUnitCube w‖` of fundamental-domain
representatives. -/
theorem norm_sub_le_norm_toUnitCube_sub {d : Type*} [Fintype d] (z w : UnitAddTorus d) :
    ‖z - w‖ ≤ ‖toUnitCube z - toUnitCube w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hmk : z i - w i = ((toUnitCube z i - toUnitCube w i : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub]
    have hz := congr_fun (torusMk_toUnitCube z) i
    have hw := congr_fun (torusMk_toUnitCube w) i
    exact congrArg₂ (· - ·) hz.symm hw.symm
  rw [Pi.sub_apply, hmk, PaperLib.UnitAddCircle.norm_coe_eq_distInt]
  exact ((Real.distInt_le_abs_sub_int _ 0).trans_eq (by simp)).trans
    (norm_le_pi_norm (toUnitCube z - toUnitCube w) i)

/-- Metric distance contraction `dist z w ≤ dist (toUnitCube z) (toUnitCube w)` on
`UnitAddTorus d`. -/
theorem dist_le_dist_toUnitCube {d : Type*} [Fintype d] (z w : UnitAddTorus d) :
    dist z w ≤ dist (toUnitCube z) (toUnitCube w) := by
  simpa only [dist_eq_norm] using norm_sub_le_norm_toUnitCube_sub z w

/-- Difference of shifted torus multiples bounded by difference of cube representatives:
`‖(n - n') • α‖ ≤ ‖toUnitCube (θ + n • α) - toUnitCube (θ + n' • α)‖`. -/
theorem norm_zsmul_sub_le_norm_toUnitCube_sub {d : Type*} [Fintype d]
    (θ α : UnitAddTorus d) (n n' : ℤ) :
    ‖(n - n') • α‖ ≤ ‖toUnitCube (θ + n • α) - toUnitCube (θ + n' • α)‖ := by
  have heq : (n - n') • α = (θ + n • α) - (θ + n' • α) := by
    rw [sub_zsmul]; abel
  rw [heq]
  exact norm_sub_le_norm_toUnitCube_sub _ _

private instance instIsAddHaarMeasureVolumeUnitAddTorus {d : Type*} [Fintype d] :
    IsAddHaarMeasure (volume : Measure (UnitAddTorus d)) :=
  isAddHaarMeasure_of_isCompact_nonempty_interior volume Set.univ isCompact_univ
    (by simp) (by simp) (measure_ne_top _ _)

/-- Every nonzero integer linear form `α ↦ ∑ j, h j • α j` on `UnitAddTorus d` (`[Fintype d]`) is
measure-preserving onto `UnitAddCircle`. -/
theorem measurePreserving_sum_zsmul {d : Type*} [Fintype d] {h : d → ℤ} (hh : h ≠ 0) :
    MeasurePreserving (fun α : UnitAddTorus d ↦ ∑ j : d, h j • α j) volume volume := by
  let φ : UnitAddTorus d →+ UnitAddCircle :=
    { toFun := fun α ↦ ∑ j : d, h j • α j
      map_zero' := by simp
      map_add' := fun α β ↦ by simp [smul_add, Finset.sum_add_distrib] }
  have hcont : Continuous φ := by
    change Continuous fun α : UnitAddTorus d ↦ ∑ j, h j • α j
    fun_prop
  have hsurj : Function.Surjective φ := by
    classical
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hh
    simp only [Pi.zero_apply] at hj₀
    have hj₀R : (h j₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
    intro w
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    refine ⟨Pi.single j₀ ((x / (h j₀ : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    change ∑ j : d, h j • Pi.single j₀ ((x / (h j₀ : ℝ) : ℝ) : UnitAddCircle) j =
      (x : UnitAddCircle)
    rw [Finset.sum_eq_single j₀]
    · simp only [Pi.single_eq_same, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      rw [mul_div_cancel₀ _ hj₀R]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  exact φ.measurePreserving hcont hsurj (by simp)

end MeasureAndNormBridges

/-! ### 2. Torus Diophantine $\mathrm{DC}(\gamma, \tau)$ and Weak Diophantine Classes -/

section DiophantineClasses

private lemma one_le_norm_intCast_pi_of_ne_zero {d : Type*} [Fintype d] {n : d → ℤ} (hn : n ≠ 0) :
    (1 : ℝ) ≤ ‖fun j : d ↦ (n j : ℝ)‖ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hn
  simp only [Pi.zero_apply] at hj₀
  have h1 : (1 : ℝ) ≤ |(n j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
  have hle : |(n j₀ : ℝ)| ≤ ‖fun j : d ↦ (n j : ℝ)‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j : d ↦ (n j : ℝ)) j₀
  exact h1.trans hle

private lemma volume_unitAddCircle_norm_lt_le (r : ℝ) :
    volume {z : UnitAddCircle | ‖z‖ < r} ≤ ENNReal.ofReal (2 * r) := by
  have hsub : {z : UnitAddCircle | ‖z‖ < r} ⊆ Metric.closedBall (0 : UnitAddCircle) r := by
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hz
  calc volume {z : UnitAddCircle | ‖z‖ < r}
      ≤ volume (Metric.closedBall (0 : UnitAddCircle) r) := measure_mono hsub
    _ = ENNReal.ofReal (min 1 (2 * r)) := AddCircle.volume_closedBall (T := (1 : ℝ)) r
    _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (min_le_right 1 (2 * r))

private lemma volume_unitAddCircle_singleton_zero :
    volume ({0} : Set UnitAddCircle) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hsub : ({0} : Set UnitAddCircle) ⊆ Metric.closedBall (0 : UnitAddCircle) 0 := by
    intro z hz; simp [mem_singleton_iff.mp hz]
  calc volume ({0} : Set UnitAddCircle)
      ≤ volume (Metric.closedBall (0 : UnitAddCircle) 0) := measure_mono hsub
    _ = ENNReal.ofReal (min 1 (2 * 0)) := AddCircle.volume_closedBall (T := (1 : ℝ)) 0
    _ = 0 := by simp

/-- Homogeneous Diophantine condition $\alpha \in \mathrm{DC}(\gamma, \tau)$ on
`UnitAddTorus (Fin b)`: $\gamma > 0$, $\tau \ge b$, and
$\|\sum_{j=1}^b n_j \alpha_j\|_{\mathbb{T}} \ge \gamma \|n\|_\infty^{-\tau}$ for all nonzero
$n \in \mathbb{Z}^b$. -/
def IsDiophantineWith {b : ℕ} (α : UnitAddTorus (Fin b)) (γ τ : ℝ) : Prop :=
  0 < γ ∧ (b : ℝ) ≤ τ ∧
    ∀ n : Fin b → ℤ, n ≠ 0 →
      γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ ≤ ‖∑ j : Fin b, n j • α j‖

theorem isDiophantineWith_def {b : ℕ} (α : UnitAddTorus (Fin b)) (γ τ : ℝ) :
    IsDiophantineWith α γ τ =
      (0 < γ ∧ (b : ℝ) ≤ τ ∧
        ∀ n : Fin b → ℤ, n ≠ 0 →
          γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ ≤ ‖∑ j : Fin b, n j • α j‖) := by
  rfl

@[grind =]
theorem isDiophantineWith_iff {b : ℕ} {α : UnitAddTorus (Fin b)} {γ τ : ℝ} :
    IsDiophantineWith α γ τ ↔
      0 < γ ∧ (b : ℝ) ≤ τ ∧
        ∀ n : Fin b → ℤ, n ≠ 0 →
          γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ ≤ ‖∑ j : Fin b, n j • α j‖ := Iff.rfl

/-- Diophantine class $\alpha \in \mathrm{DC}(\tau) = \bigcup_{\gamma > 0}
\mathrm{DC}(\gamma, \tau)$ on `UnitAddTorus (Fin b)`. -/
def IsDiophantine {b : ℕ} (α : UnitAddTorus (Fin b)) (τ : ℝ) : Prop :=
  ∃ γ > 0, IsDiophantineWith α γ τ

theorem isDiophantine_def {b : ℕ} (α : UnitAddTorus (Fin b)) (τ : ℝ) :
    IsDiophantine α τ = (∃ γ > 0, IsDiophantineWith α γ τ) := by
  rfl

@[grind =]
theorem isDiophantine_iff {b : ℕ} {α : UnitAddTorus (Fin b)} {τ : ℝ} :
    IsDiophantine α τ ↔ ∃ γ > 0, IsDiophantineWith α γ τ := Iff.rfl

private lemma sum_zsmul_torusMk_eq_coe {d : Type*} [Fintype d] (a : d → ℝ) (n : d → ℤ) :
    (∑ j : d, n j • _root_.UnitAddTorus.torusMk a j) =
      ((∑ j : d, (n j : ℝ) * a j : ℝ) : UnitAddCircle) := by
  have hmk : ∀ j : d, n j • _root_.UnitAddTorus.torusMk a j =
      (((n j : ℝ) * a j : ℝ) : UnitAddCircle) := fun j ↦ by
    rw [_root_.UnitAddTorus.torusMk_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  simp_rw [hmk]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).symm

/-- Lift characterization of `IsDiophantineWith` on `torusMk a` via `Real.distInt`. -/
theorem isDiophantineWith_torusMk_iff {b : ℕ} (a : Fin b → ℝ) (γ τ : ℝ) :
    IsDiophantineWith (_root_.UnitAddTorus.torusMk a) γ τ ↔
      0 < γ ∧ (b : ℝ) ≤ τ ∧
        ∀ n : Fin b → ℤ, n ≠ 0 →
          γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ ≤ Real.distInt (∑ j : Fin b, (n j : ℝ) * a j) := by
  rw [isDiophantineWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun n _ ↦ ?_
  rw [sum_zsmul_torusMk_eq_coe, PaperLib.UnitAddCircle.norm_coe_eq_distInt]

/-- Lift characterization of `IsDiophantine` on `torusMk a` via `Real.distInt`. -/
theorem isDiophantine_torusMk_iff {b : ℕ} (a : Fin b → ℝ) (τ : ℝ) :
    IsDiophantine (_root_.UnitAddTorus.torusMk a) τ ↔
      ∃ γ > 0, 0 < γ ∧ (b : ℝ) ≤ τ ∧
        ∀ n : Fin b → ℤ, n ≠ 0 →
          γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ ≤ Real.distInt (∑ j : Fin b, (n j : ℝ) * a j) := by
  simp_rw [isDiophantine_def, isDiophantineWith_torusMk_iff]

/-- Decreasing $\gamma > 0$ preserves `IsDiophantineWith`. -/
theorem IsDiophantineWith.mono_gamma {b : ℕ} {α : UnitAddTorus (Fin b)} {γ γ' τ : ℝ}
    (h : IsDiophantineWith α γ τ) (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    IsDiophantineWith α γ' τ := by
  refine ⟨hγ', h.2.1, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ ‖fun j : Fin b ↦ (n j : ℝ)‖ := one_le_norm_intCast_pi_of_ne_zero hn
  exact (div_le_div_of_nonneg_right hle (Real.rpow_nonneg ( zero_le_one.trans h1) τ)).trans
    (h.2.2 n hn)

/-- Increasing the exponent $\tau$ preserves `IsDiophantineWith`. -/
theorem IsDiophantineWith.mono_tau {b : ℕ} {α : UnitAddTorus (Fin b)} {γ τ τ' : ℝ}
    (h : IsDiophantineWith α γ τ) (hτ : τ ≤ τ') :
    IsDiophantineWith α γ τ' := by
  refine ⟨h.1, h.2.1.trans hτ, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ ‖fun j : Fin b ↦ (n j : ℝ)‖ := one_le_norm_intCast_pi_of_ne_zero hn
  have hpow : 0 < ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) τ
  exact (div_le_div_of_nonneg_left h.1.le hpow (Real.rpow_le_rpow_of_exponent_le h1 hτ)).trans
    (h.2.2 n hn)

/-- Increasing the exponent $\tau$ preserves `IsDiophantine`. -/
theorem IsDiophantine.mono_tau {b : ℕ} {α : UnitAddTorus (Fin b)} {τ τ' : ℝ}
    (h : IsDiophantine α τ) (hτ : τ ≤ τ') :
    IsDiophantine α τ' := by
  rcases h with ⟨γ, hγ, hα⟩
  exact ⟨γ, hγ, hα.mono_tau hτ⟩

/-- Every $\alpha \in \mathrm{DC}(\gamma, \tau)$ has non-vanishing integer linear combinations
$\sum_j n_j \alpha_j \neq 0$ for all $n \neq 0$. -/
theorem IsDiophantineWith.sum_zsmul_ne_zero {b : ℕ} {α : UnitAddTorus (Fin b)} {γ τ : ℝ}
    (h : IsDiophantineWith α γ τ) {n : Fin b → ℤ} (hn : n ≠ 0) :
    ∑ j : Fin b, n j • α j ≠ 0 := by
  have h1 : (1 : ℝ) ≤ ‖fun j : Fin b ↦ (n j : ℝ)‖ := one_le_norm_intCast_pi_of_ne_zero hn
  have hpos : 0 < γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ :=
    div_pos h.1 (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) τ)
  exact norm_pos_iff.mp (hpos.trans_le (h.2.2 n hn))

/-- Every $\alpha \in \mathrm{DC}(\gamma, \tau)$ has fundamental-domain representative
`toUnitCube α` satisfying `IsNonResonantModZ`. -/
theorem IsDiophantineWith.isNonResonantModZ_toUnitCube {b : ℕ} {α : UnitAddTorus (Fin b)}
    {γ τ : ℝ} (h : IsDiophantineWith α γ τ) :
    _root_.UnitAddTorus.IsNonResonantModZ (toUnitCube α) := by
  rw [_root_.UnitAddTorus.isNonResonantModZ_iff]
  intro n hn m hm
  apply h.sum_zsmul_ne_zero hn
  conv_lhs => rw [← torusMk_toUnitCube α]
  rw [sum_zsmul_torusMk_eq_coe, hm, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

/-- Simultaneous weak Diophantine condition $\alpha \in \mathrm{WDC}(\gamma, \tau)$ on
`UnitAddTorus (Fin b)`: $\gamma > 0$, $\tau \ge b^{-1}$, and
$\|n \alpha\|_{\mathbb{T}^b} \ge \gamma |n|^{-\tau}$ for all nonzero $n \in \mathbb{Z}$. -/
def IsWeakDiophantineWith {b : ℕ} (α : UnitAddTorus (Fin b)) (γ τ : ℝ) : Prop :=
  0 < γ ∧ (b : ℝ)⁻¹ ≤ τ ∧ ∀ n : ℤ, n ≠ 0 → γ / |(n : ℝ)| ^ τ ≤ ‖n • α‖

theorem isWeakDiophantineWith_def {b : ℕ} (α : UnitAddTorus (Fin b)) (γ τ : ℝ) :
    IsWeakDiophantineWith α γ τ =
      (0 < γ ∧ (b : ℝ)⁻¹ ≤ τ ∧ ∀ n : ℤ, n ≠ 0 → γ / |(n : ℝ)| ^ τ ≤ ‖n • α‖) := by
  rfl

@[grind =]
theorem isWeakDiophantineWith_iff {b : ℕ} {α : UnitAddTorus (Fin b)} {γ τ : ℝ} :
    IsWeakDiophantineWith α γ τ ↔
      0 < γ ∧ (b : ℝ)⁻¹ ≤ τ ∧ ∀ n : ℤ, n ≠ 0 → γ / |(n : ℝ)| ^ τ ≤ ‖n • α‖ := Iff.rfl

/-- Weak Diophantine class $\alpha \in \mathrm{WDC}(\tau) = \bigcup_{\gamma > 0}
\mathrm{WDC}(\gamma, \tau)$ on `UnitAddTorus (Fin b)`. -/
def IsWeakDiophantine {b : ℕ} (α : UnitAddTorus (Fin b)) (τ : ℝ) : Prop :=
  ∃ γ > 0, IsWeakDiophantineWith α γ τ

theorem isWeakDiophantine_def {b : ℕ} (α : UnitAddTorus (Fin b)) (τ : ℝ) :
    IsWeakDiophantine α τ = (∃ γ > 0, IsWeakDiophantineWith α γ τ) := by
  rfl

@[grind =]
theorem isWeakDiophantine_iff {b : ℕ} {α : UnitAddTorus (Fin b)} {τ : ℝ} :
    IsWeakDiophantine α τ ↔ ∃ γ > 0, IsWeakDiophantineWith α γ τ := Iff.rfl

/-- Positive-integer characterization of `IsWeakDiophantineWith`. -/
theorem isWeakDiophantineWith_iff_nat {b : ℕ} {α : UnitAddTorus (Fin b)} {γ τ : ℝ} :
    IsWeakDiophantineWith α γ τ ↔
      0 < γ ∧ (b : ℝ)⁻¹ ≤ τ ∧ ∀ n : ℕ, 1 ≤ n → γ / (n : ℝ) ^ τ ≤ ‖n • α‖ := by
  rw [isWeakDiophantineWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h := h (n : ℤ) (by omega)
    rwa [Int.cast_natCast, abs_of_nonneg hpos, natCast_zsmul] at h
  · have hk : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
    have h := h n.natAbs hk
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    have hnorm : ‖n • α‖ = ‖n.natAbs • α‖ := by
      rcases Int.natAbs_eq n with heq | heq
      · conv_lhs => rw [heq, natCast_zsmul]
      · conv_lhs => rw [heq, neg_zsmul, norm_neg, natCast_zsmul]
    rwa [hnorm]

/-- Lift characterization of `IsWeakDiophantineWith` on `torusMk a` via `Real.distInt`. -/
theorem isWeakDiophantineWith_torusMk_iff {b : ℕ} (a : Fin b → ℝ) (γ τ : ℝ) :
    IsWeakDiophantineWith (_root_.UnitAddTorus.torusMk a) γ τ ↔
      0 < γ ∧ (b : ℝ)⁻¹ ≤ τ ∧
        ∀ n : ℤ, n ≠ 0 →
          γ / |(n : ℝ)| ^ τ ≤ ‖fun j : Fin b ↦ Real.distInt ((n : ℝ) * a j)‖ := by
  rw [isWeakDiophantineWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun n _ ↦ ?_
  have hnorm : ‖n • _root_.UnitAddTorus.torusMk a‖ =
      ‖fun j : Fin b ↦ Real.distInt ((n : ℝ) * a j)‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
      have hj : ‖(n • _root_.UnitAddTorus.torusMk a) j‖ = Real.distInt ((n : ℝ) * a j) := by
        rw [Pi.smul_apply, _root_.UnitAddTorus.torusMk_apply, ← AddCircle.coe_zsmul,
          zsmul_eq_mul, PaperLib.UnitAddCircle.norm_coe_eq_distInt]
      rw [hj]
      exact (le_abs_self _).trans
        (norm_le_pi_norm (fun i : Fin b ↦ Real.distInt ((n : ℝ) * a i)) j)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
      have hj : ‖Real.distInt ((n : ℝ) * a j)‖ = ‖(n • _root_.UnitAddTorus.torusMk a) j‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.distInt_nonneg _), Pi.smul_apply,
          _root_.UnitAddTorus.torusMk_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul,
          PaperLib.UnitAddCircle.norm_coe_eq_distInt]
      rw [hj]
      exact norm_le_pi_norm (n • _root_.UnitAddTorus.torusMk a) j
  rw [hnorm]

/-- Lift characterization of `IsWeakDiophantine` on `torusMk a` via `Real.distInt`. -/
theorem isWeakDiophantine_torusMk_iff {b : ℕ} (a : Fin b → ℝ) (τ : ℝ) :
    IsWeakDiophantine (_root_.UnitAddTorus.torusMk a) τ ↔
      ∃ γ > 0, 0 < γ ∧ (b : ℝ)⁻¹ ≤ τ ∧
        ∀ n : ℤ, n ≠ 0 →
          γ / |(n : ℝ)| ^ τ ≤ ‖fun j : Fin b ↦ Real.distInt ((n : ℝ) * a j)‖ := by
  simp_rw [isWeakDiophantine_def, isWeakDiophantineWith_torusMk_iff]

/-- Decreasing $\gamma > 0$ preserves `IsWeakDiophantineWith`. -/
theorem IsWeakDiophantineWith.mono_gamma {b : ℕ} {α : UnitAddTorus (Fin b)} {γ γ' τ : ℝ}
    (h : IsWeakDiophantineWith α γ τ) (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    IsWeakDiophantineWith α γ' τ := by
  refine ⟨hγ', h.2.1, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact (div_le_div_of_nonneg_right hle (Real.rpow_nonneg (zero_le_one.trans h1) τ)).trans
    (h.2.2 n hn)

/-- Increasing the exponent $\tau$ preserves `IsWeakDiophantineWith`. -/
theorem IsWeakDiophantineWith.mono_tau {b : ℕ} {α : UnitAddTorus (Fin b)} {γ τ τ' : ℝ}
    (h : IsWeakDiophantineWith α γ τ) (hτ : τ ≤ τ') :
    IsWeakDiophantineWith α γ τ' := by
  refine ⟨h.1, h.2.1.trans hτ, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hpow : 0 < |(n : ℝ)| ^ τ := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) τ
  exact (div_le_div_of_nonneg_left h.1.le hpow (Real.rpow_le_rpow_of_exponent_le h1 hτ)).trans
    (h.2.2 n hn)

/-- Increasing the exponent $\tau$ preserves `IsWeakDiophantine`. -/
theorem IsWeakDiophantine.mono_tau {b : ℕ} {α : UnitAddTorus (Fin b)} {τ τ' : ℝ}
    (h : IsWeakDiophantine α τ) (hτ : τ ≤ τ') :
    IsWeakDiophantine α τ' := by
  rcases h with ⟨γ, hγ, hα⟩
  exact ⟨γ, hγ, hα.mono_tau hτ⟩

/-- In positive dimension $b \ge 1$, every homogeneous Diophantine vector
$\alpha \in \mathrm{DC}(\gamma, \tau)$ also belongs to $\mathrm{WDC}(\gamma, \tau)$. -/
theorem IsDiophantineWith.isWeakDiophantineWith {b : ℕ} (hb : 1 ≤ b) {α : UnitAddTorus (Fin b)}
    {γ τ : ℝ} (h : IsDiophantineWith α γ τ) :
    IsWeakDiophantineWith α γ τ := by
  classical
  let j₀ : Fin b := ⟨0, hb⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hinv : (b : ℝ)⁻¹ ≤ (b : ℝ) :=
    (inv_le_one_of_one_le₀ hb1).trans hb1
  refine ⟨h.1, hinv.trans h.2.1, fun m hm ↦ ?_⟩
  let n : Fin b → ℤ := Pi.single j₀ m
  have hn : n ≠ 0 := fun h0 ↦ hm (by simpa [n] using congr_fun h0 j₀)
  have hnorm_n : ‖fun j : Fin b ↦ (n j : ℝ)‖ = |(m : ℝ)| := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_
      by_cases hj : j = j₀
      · subst hj; simp [n]
      · simp [n, Pi.single_eq_of_ne hj]
    · simpa [n, Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin b ↦ (n j : ℝ)) j₀
  have hsum : ∑ j : Fin b, n j • α j = m • α j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp [n]
    · intro j _ hj; simp [n, Pi.single_eq_of_ne hj]
    · simp
  calc γ / |(m : ℝ)| ^ τ
      = γ / ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ := by rw [hnorm_n]
    _ ≤ ‖∑ j : Fin b, n j • α j‖ := h.2.2 n hn
    _ = ‖(m • α) j₀‖ := by rw [hsum, Pi.smul_apply]
    _ ≤ ‖m • α‖ := norm_le_pi_norm (m • α) j₀

/-- Orbit-separation lemma for $\alpha \in \mathrm{WDC}(\gamma, \tau)$: for any phase $\theta$,
horizon $N \in \mathbb{N}$, center $c \in \mathbb{R}^b$, and radius $\varepsilon$ with
$2 \varepsilon < \gamma / N^\tau$, at most one integer $n \in \{1, \dots, N\}$ visits
`Metric.closedBall c ε` under `n ↦ toUnitCube (θ + n • α)`. -/
theorem IsWeakDiophantineWith.subsingleton_Icc_toUnitCube_mem_closedBall {b : ℕ}
    {α : UnitAddTorus (Fin b)} {γ τ : ℝ} (hα : IsWeakDiophantineWith α γ τ)
    (θ : UnitAddTorus (Fin b)) (N : ℕ) (c : Fin b → ℝ) {ε : ℝ}
    (hε : 2 * ε < γ / (N : ℝ) ^ τ) :
    {n : ℕ | n ∈ Set.Icc 1 N ∧ toUnitCube (θ + n • α) ∈ Metric.closedBall c ε}.Subsingleton := by
  rintro n ⟨hnI, hnB⟩ n' ⟨hn'I, hn'B⟩
  obtain ⟨hn1, hnN⟩ := Set.mem_Icc.mp hnI
  obtain ⟨hn'1, hn'N⟩ := Set.mem_Icc.mp hn'I
  by_contra hne
  let m : ℤ := (n : ℤ) - (n' : ℤ)
  have hm_ne : m ≠ 0 := sub_ne_zero.mpr (by omega)
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
  have hleN : |(m : ℝ)| ≤ (N : ℝ) := by
    have hZ : |m| ≤ (N : ℤ) := by
      dsimp only [m]; rw [abs_le]; constructor <;> omega
    exact_mod_cast hZ
  have hτ0 : 0 ≤ τ := (inv_nonneg.mpr (Nat.cast_nonneg b)).trans hα.2.1
  have hpow_le : |(m : ℝ)| ^ τ ≤ (N : ℝ) ^ τ :=
    Real.rpow_le_rpow (zero_le_one.trans h1) hleN hτ0
  have hpow_pos : 0 < |(m : ℝ)| ^ τ :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) τ
  have hlow : γ / (N : ℝ) ^ τ ≤ ‖m • α‖ :=
    (div_le_div_of_nonneg_left hα.1.le hpow_pos hpow_le).trans (hα.2.2 m hm_ne)
  have hup : ‖m • α‖ ≤ 2 * ε := by
    calc ‖((n : ℤ) - (n' : ℤ)) • α‖
        ≤ ‖toUnitCube (θ + (n : ℤ) • α) - toUnitCube (θ + (n' : ℤ) • α)‖ :=
          norm_zsmul_sub_le_norm_toUnitCube_sub θ α n n'
      _ = dist (toUnitCube (θ + n • α)) (toUnitCube (θ + n' • α)) := by
          simp [dist_eq_norm, natCast_zsmul]
      _ ≤ dist (toUnitCube (θ + n • α)) c + dist c (toUnitCube (θ + n' • α)) := dist_triangle _ _ _
      _ ≤ ε + ε := add_le_add (Metric.mem_closedBall.mp hnB) (Metric.mem_closedBall'.mp hn'B)
      _ = 2 * ε := by ring
  linarith

private lemma card_shell_fin_le (b k : ℕ) (hk : 1 ≤ (k : ℝ)) :
    (((Fintype.piFinset fun _ : Fin b ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
      fun n : Fin b → ℤ ↦ ∃ j, (n j).natAbs = k).card : ℝ) ≤
      (2 * (b : ℝ) * (3 : ℝ) ^ (b - 1)) * (k : ℝ) ^ (b - 1) := by
  classical
  let shell := (Fintype.piFinset fun _ : Fin b ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun n : Fin b → ℤ ↦ ∃ j, (n j).natAbs = k
  let face : Fin b → Finset (Fin b → ℤ) := fun i₀ ↦
    Fintype.piFinset fun j : Fin b ↦
      if j = i₀ then ({-(k : ℤ), (k : ℤ)} : Finset ℤ) else Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hsub : shell ⊆ Finset.univ.biUnion face := by
    intro n hn
    simp only [shell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hn
    obtain ⟨hn_box, i₀, hi₀⟩ := hn
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    split_ifs with hji
    · subst hji
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (n j) with h | h <;> omega
    · exact Finset.mem_Icc.mpr (hn_box j)
  have hcard_icc : ((Finset.Icc (-(k : ℤ)) (k : ℤ)).card : ℝ) ≤ 3 * (k : ℝ) := by
    rw [Int.card_Icc]
    have hz : 0 ≤ (k : ℤ) + 1 - -(k : ℤ) := by omega
    have hto : ((((k : ℤ) + 1 - -(k : ℤ)).toNat : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
      have hzZ : ((((k : ℤ) + 1 - -(k : ℤ)).toNat : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by
        rw [Int.toNat_of_nonneg hz]; ring
      exact_mod_cast hzZ
    rw [hto]; linarith
  have hface_card : ∀ i₀ : Fin b, ((face i₀).card : ℝ) ≤ 2 * (3 * (k : ℝ)) ^ (b - 1) := fun i₀ ↦ by
    dsimp only [face]
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.prod_ite, Finset.filter_eq', Finset.mem_univ,
      ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one, Nat.cast_mul, Nat.cast_pow]
    have hcard_pair : ((({-(k : ℤ), (k : ℤ)} : Finset ℤ).card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Finset.card_insert_le (-(k : ℤ)) {(k : ℤ)}
    have hcard_rem : (Finset.univ.filter (fun x : Fin b ↦ ¬x = i₀)).card = b - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin]
    rw [hcard_rem]
    exact mul_le_mul hcard_pair (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_icc (b - 1))
      (by positivity) zero_le_two
  have hcard_nat : shell.card ≤ ∑ i₀ : Fin b, (face i₀).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (shell.card : ℝ)
      ≤ ∑ i₀ : Fin b, ((face i₀).card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ _i₀ : Fin b, 2 * (3 * (k : ℝ)) ^ (b - 1) := Finset.sum_le_sum fun i₀ _ ↦ hface_card i₀
    _ = (2 * (b : ℝ) * (3 : ℝ) ^ (b - 1)) * (k : ℝ) ^ (b - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring

/-- **Full Haar measure of $\mathrm{DC}(\tau)$**: for every dimension $b \ge 1$ and exponent
$\tau > b$, Haar almost every $\alpha \in \mathbb{T}^b$ belongs to `IsDiophantine α τ`. -/
theorem ae_isDiophantine {b : ℕ} (hb : 1 ≤ b) {τ : ℝ} (hτ : (b : ℝ) < τ) :
    ∀ᵐ α : UnitAddTorus (Fin b), IsDiophantine α τ := by
  classical
  have hae_pos : ∀ᵐ α : UnitAddTorus (Fin b), ∀ n : Fin b → ℤ, n ≠ 0 →
      0 < ‖∑ j : Fin b, n j • α j‖ := by
    rw [ae_iff]
    have hsub : {α : UnitAddTorus (Fin b) | ¬ ∀ n : Fin b → ℤ, n ≠ 0 →
        0 < ‖∑ j : Fin b, n j • α j‖} ⊆
        ⋃ n : {n : Fin b → ℤ // n ≠ 0},
          (fun α : UnitAddTorus (Fin b) ↦ ∑ j : Fin b, n.1 j • α j) ⁻¹'
            ({0} : Set UnitAddCircle) := by
      intro α hα
      rw [mem_ofPred_eq] at hα; push Not at hα
      obtain ⟨n, hn, hle⟩ := hα
      exact mem_iUnion.mpr ⟨⟨n, hn⟩,
        mem_preimage.mpr (mem_singleton_iff.mpr (norm_le_zero_iff.mp hle))⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun n ↦ ?_)
    rw [(measurePreserving_sum_zsmul n.2).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet]
    exact volume_unitAddCircle_singleton_zero
  let shell : ℕ → Finset (Fin b → ℤ) := fun k ↦
    (Fintype.piFinset fun _ : Fin b ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
      fun n : Fin b → ℤ ↦ ∃ j, (n j).natAbs = k
  let E : ℕ → Set (UnitAddTorus (Fin b)) := fun k ↦
    if k = 0 then ∅ else
      ⋃ n ∈ shell k, {α : UnitAddTorus (Fin b) | ‖∑ j : Fin b, n j • α j‖ < (k : ℝ) ^ (-τ)}
  have hae_shell : ∀ᵐ α : UnitAddTorus (Fin b), α ∉ limsup E atTop := by
    rw [ae_iff]; simp only [Classical.not_not]
    refine measure_limsup_atTop_eq_zero ?_
    let C : ℝ := 4 * (b : ℝ) * (3 : ℝ) ^ (b - 1)
    have hC_nn : 0 ≤ C := by positivity
    have hE_le : ∀ k : ℕ, volume (E k) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((k : ℝ) ^ ((b : ℝ) - 1 - τ)) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [E]
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hterm : ∀ n ∈ shell k,
          volume {α : UnitAddTorus (Fin b) | ‖∑ j : Fin b, n j • α j‖ < (k : ℝ) ^ (-τ)} ≤
            ENNReal.ofReal (2 * (k : ℝ) ^ (-τ)) := by
        intro n hn
        simp only [shell, Finset.mem_filter] at hn
        obtain ⟨_, j₀, hj₀⟩ := hn
        have hne : n ≠ 0 := fun h0 ↦ hk0 (by simpa [h0] using hj₀.symm)
        have hmeas : MeasurableSet {z : UnitAddCircle | ‖z‖ < (k : ℝ) ^ (-τ)} :=
          isOpen_lt continuous_norm continuous_const |>.measurableSet
        calc volume ((fun α : UnitAddTorus (Fin b) ↦ ∑ j : Fin b, n j • α j) ⁻¹'
              {z : UnitAddCircle | ‖z‖ < (k : ℝ) ^ (-τ)})
            = volume {z : UnitAddCircle | ‖z‖ < (k : ℝ) ^ (-τ)} :=
              (measurePreserving_sum_zsmul hne).measure_preimage hmeas.nullMeasurableSet
          _ ≤ ENNReal.ofReal (2 * (k : ℝ) ^ (-τ)) :=
              volume_unitAddCircle_norm_lt_le _
      dsimp only [E]; rw [ite_eq_right hk0]
      calc volume (⋃ n ∈ shell k,
            {α : UnitAddTorus (Fin b) | ‖∑ j : Fin b, n j • α j‖ < (k : ℝ) ^ (-τ)})
          ≤ ∑ n ∈ shell k,
              volume {α : UnitAddTorus (Fin b) | ‖∑ j : Fin b, n j • α j‖ < (k : ℝ) ^ (-τ)} :=
            measure_biUnion_finset_le (shell k) _
        _ ≤ ∑ _n ∈ shell k, ENNReal.ofReal (2 * (k : ℝ) ^ (-τ)) := Finset.sum_le_sum hterm
        _ = ((shell k).card : ℝ≥0∞) * ENNReal.ofReal (2 * (k : ℝ) ^ (-τ)) := by simp
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((k : ℝ) ^ ((b : ℝ) - 1 - τ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul hC_nn]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ((shell k).card : ℝ) * (2 * (k : ℝ) ^ (-τ))
                ≤ ((2 * (b : ℝ) * (3 : ℝ) ^ (b - 1)) * (k : ℝ) ^ (b - 1)) *
                    (2 * (k : ℝ) ^ (-τ)) :=
                  mul_le_mul_of_nonneg_right (card_shell_fin_le b k hk_real) (by positivity)
              _ = C * ((k : ℝ) ^ (b - 1) * (k : ℝ) ^ (-τ)) := by dsimp only [C]; ring
              _ = C * (k : ℝ) ^ ((b : ℝ) - 1 - τ) := by
                  congr 1
                  rw [← Real.rpow_natCast (k : ℝ) (b - 1), ← Real.rpow_add hk_pos_real,
                    Nat.cast_sub hb, Nat.cast_one]
                  ring_nf
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ ((b : ℝ) - 1 - τ)) := by
      rw [Real.summable_nat_rpow]; linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hae_pos, hae_shell] with α hpos hnot
  rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hnot
  obtain ⟨K₀, hK₀⟩ := hnot
  let M : ℕ := max K₀ 1
  let F : Finset (Fin b → ℤ) :=
    (Fintype.piFinset fun _ : Fin b ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun n ↦ n ≠ 0
  let S : Finset ℝ :=
    insert 1 (F.image fun n ↦ ‖∑ j : Fin b, n j • α j‖ * ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ)
  let γ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hγ_pos : 0 < γ := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hr
      have hn : n ≠ 0 := (Finset.mem_filter.mp hnF).2
      have h1 : (1 : ℝ) ≤ ‖fun j : Fin b ↦ (n j : ℝ)‖ := one_le_norm_intCast_pi_of_ne_zero hn
      exact mul_pos (hpos n hn) (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) τ)
  refine ⟨γ, hγ_pos, hγ_pos, hτ.le, fun n hn ↦ ?_⟩
  have hne_univ : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ (n j).natAbs) hne_univ
  let k : ℕ := (n j₀).natAbs
  have hk_eq_norm : (k : ℝ) = ‖fun j : Fin b ↦ (n j : ℝ)‖ := le_antisymm
    (by
      have hle := norm_le_pi_norm (fun j : Fin b ↦ (n j : ℝ)) j₀
      rwa [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hle)
    ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg k)).mpr fun j ↦ by
      rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hj₀_max j (Finset.mem_univ j))
  have hk_pos : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := hk_eq_norm.symm ▸ one_le_norm_intCast_pi_of_ne_zero hn
    exact_mod_cast h1
  have hk_rpow_pos : 0 < ‖fun j : Fin b ↦ (n j : ℝ)‖ ^ τ :=
    Real.rpow_pos_of_pos (by rw [← hk_eq_norm]; exact_mod_cast hk_pos) τ
  by_cases hkM : k ≤ M
  · have hnF : n ∈ F := by
      simp only [F, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j ↦ abs_le.mp ?_, hn⟩
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (hj₀_max j (Finset.mem_univ j)).trans hkM
    have hle := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hnF))
    exact (div_le_iff₀ hk_rpow_pos).mpr hle
  · have hkK₀ : K₀ ≤ k := (le_max_left K₀ 1).trans (by omega)
    have hn_shell : n ∈ shell k := by
      simp only [shell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j ↦ abs_le.mp ?_, j₀, rfl⟩
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hj₀_max j (Finset.mem_univ j)
    have hnotE := hK₀ k hkK₀
    dsimp only [E] at hnotE
    rw [ite_eq_right (by omega : k ≠ 0), mem_iUnion₂] at hnotE
    push Not at hnotE
    have hge : (k : ℝ) ^ (-τ) ≤ ‖∑ j : Fin b, n j • α j‖ :=
      not_lt.mp (by simpa only [mem_ofPred_eq] using hnotE n hn_shell)
    have hγ1 : γ ≤ 1 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    rw [← hk_eq_norm] at hk_rpow_pos ⊢
    calc γ / (k : ℝ) ^ τ
        ≤ 1 / (k : ℝ) ^ τ := div_le_div_of_nonneg_right hγ1 hk_rpow_pos.le
      _ = (k : ℝ) ^ (-τ) := by rw [one_div, Real.rpow_neg (Nat.cast_nonneg k)]
      _ ≤ ‖∑ j : Fin b, n j • α j‖ := hge

/-- **Full Haar measure of $\mathrm{WDC}(\tau)$**: for every dimension $b \ge 1$ and exponent
$\tau > b^{-1}$, Haar almost every $\alpha \in \mathbb{T}^b$ belongs to
`IsWeakDiophantine α τ`. -/
theorem ae_isWeakDiophantine {b : ℕ} (hb : 1 ≤ b) {τ : ℝ} (hτ : (b : ℝ)⁻¹ < τ) :
    ∀ᵐ α : UnitAddTorus (Fin b), IsWeakDiophantine α τ := by
  classical
  let j₀ : Fin b := ⟨0, hb⟩
  have hae_pos : ∀ᵐ α : UnitAddTorus (Fin b), ∀ n : ℕ, 1 ≤ n → 0 < ‖n • α‖ := by
    rw [ae_iff]
    have hsub : {α : UnitAddTorus (Fin b) | ¬ ∀ n : ℕ, 1 ≤ n → 0 < ‖n • α‖} ⊆
        ⋃ n : {n : ℕ // 1 ≤ n},
          (fun α : UnitAddTorus (Fin b) ↦ (n.1 : ℤ) • α j₀) ⁻¹' ({0} : Set UnitAddCircle) := by
      intro α hα
      rw [mem_ofPred_eq] at hα; push Not at hα
      obtain ⟨n, hn1, hle⟩ := hα
      have h0 : n • α = 0 := norm_le_zero_iff.mp hle
      exact mem_iUnion.mpr ⟨⟨n, hn1⟩, mem_preimage.mpr (mem_singleton_iff.mpr
        (by rw [natCast_zsmul]; exact congr_fun h0 j₀))⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun n ↦ ?_)
    have hmp_eval : MeasurePreserving (Function.eval j₀)
        (volume : Measure (UnitAddTorus (Fin b))) (volume : Measure UnitAddCircle) := by
      rw [show (volume : Measure (UnitAddTorus (Fin b))) =
        Measure.pi fun _ : Fin b ↦ (volume : Measure UnitAddCircle) from volume_pi]
      exact measurePreserving_eval _ j₀
    have hmp : MeasurePreserving (fun α : UnitAddTorus (Fin b) ↦ (n.1 : ℤ) • α j₀)
        volume volume :=
      (PaperLib.UnitAddCircle.measurePreserving_zsmul (n := (n.1 : ℤ))
        (by have := n.2; omega)).comp hmp_eval
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact volume_unitAddCircle_singleton_zero
  let A : ℕ → Set (UnitAddTorus (Fin b)) := fun n ↦
    if n = 0 then ∅ else {α : UnitAddTorus (Fin b) | ‖n • α‖ < (n : ℝ) ^ (-τ)}
  have hae_A : ∀ᵐ α : UnitAddTorus (Fin b), α ∉ limsup A atTop := by
    rw [ae_iff]; simp only [Classical.not_not]
    refine measure_limsup_atTop_eq_zero ?_
    have hA_le : ∀ n : ℕ, volume (A n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ b) * ENNReal.ofReal ((n : ℝ) ^ (-(b : ℝ) * τ)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [A]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      let r : ℝ := (n : ℝ) ^ (-τ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos (-τ)
      have hEq : {α : UnitAddTorus (Fin b) | ‖n • α‖ < r} =
          Set.pi Set.univ fun _ : Fin b ↦ {z : UnitAddCircle | ‖(n : ℤ) • z‖ < r} := by
        ext α
        simp only [mem_ofPred_eq, pi_norm_lt_iff hr_pos, Pi.smul_apply, natCast_zsmul,
          Set.mem_pi, Set.mem_univ, true_implies]
      have h1d : volume {z : UnitAddCircle | ‖(n : ℤ) • z‖ < r} ≤ ENNReal.ofReal (2 * r) := by
        have hmeas : MeasurableSet {z : UnitAddCircle | ‖z‖ < r} :=
          isOpen_lt continuous_norm continuous_const |>.measurableSet
        calc volume ((fun z : UnitAddCircle ↦ (n : ℤ) • z) ⁻¹' {z : UnitAddCircle | ‖z‖ < r})
            = volume {z : UnitAddCircle | ‖z‖ < r} :=
              (PaperLib.UnitAddCircle.measurePreserving_zsmul
                (by omega : (n : ℤ) ≠ 0)).measure_preimage hmeas.nullMeasurableSet
          _ ≤ ENNReal.ofReal (2 * r) := volume_unitAddCircle_norm_lt_le r
      dsimp only [A]; rw [ite_eq_right hn0, hEq, volume_pi_pi]
      calc (∏ _i : Fin b, volume {z : UnitAddCircle | ‖(n : ℤ) • z‖ < r})
          ≤ ∏ _i : Fin b, ENNReal.ofReal (2 * r) := Finset.prod_le_prod fun _ _ ↦ h1d
        _ = ENNReal.ofReal ((2 * r) ^ b) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal ((2 : ℝ) ^ b) * ENNReal.ofReal ((n : ℝ) ^ (-(b : ℝ) * τ)) := by
            rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
            congr 2
            dsimp only [r]
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-τ)) b, ← Real.rpow_mul hn_pos.le]
            ring_nf
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hA_le)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hexp : -(b : ℝ) * τ < -1 := by
      have h1 : 1 < (b : ℝ) * τ := (inv_lt_iff_one_lt_mul₀' hb_pos).mp hτ
      linarith
    have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(b : ℝ) * τ)) :=
      Real.summable_nat_rpow.mpr hexp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hae_pos, hae_A] with α hpos hnot
  rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hnot
  obtain ⟨N₀, hN₀⟩ := hnot
  let S : Finset ℝ :=
    insert 1 ((Finset.Icc 1 N₀).image fun n : ℕ ↦ ‖n • α‖ * (n : ℝ) ^ τ)
  let γ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hγ_pos : 0 < γ := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp hr
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      exact mul_pos (hpos n hn1) (Real.rpow_pos_of_pos (by exact_mod_cast hn1) τ)
  refine ⟨γ, hγ_pos, isWeakDiophantineWith_iff_nat.mpr ⟨hγ_pos, hτ.le, fun n hn1 ↦ ?_⟩⟩
  have hn_rpow_pos : 0 < (n : ℝ) ^ τ := Real.rpow_pos_of_pos (by exact_mod_cast hn1) τ
  by_cases hnN₀ : n ≤ N₀
  · have hnI : n ∈ Finset.Icc 1 N₀ := Finset.mem_Icc.mpr ⟨hn1, hnN₀⟩
    have hle := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hnI))
    exact (div_le_iff₀ hn_rpow_pos).mpr hle
  · have hnotA := hN₀ n (by omega)
    dsimp only [A] at hnotA
    rw [ite_eq_right (by omega : n ≠ 0), mem_ofPred_eq, not_lt] at hnotA
    have hγ1 : γ ≤ 1 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    calc γ / (n : ℝ) ^ τ
        ≤ 1 / (n : ℝ) ^ τ := div_le_div_of_nonneg_right hγ1 hn_rpow_pos.le
      _ = (n : ℝ) ^ (-τ) := by rw [one_div, Real.rpow_neg (Nat.cast_nonneg n)]
      _ ≤ ‖n • α‖ := hnotA

/-- Countable-intersection full Haar measure corollary: for every $b \ge 1$, Haar almost every
$\alpha \in \mathbb{T}^b$ lies simultaneously in $\mathrm{DC}(b + 1)$ and in
$\bigcap_{m \ge 1} \mathrm{WDC}(b^{-1} + m^{-1})$. -/
theorem ae_isDiophantine_and_forall_isWeakDiophantine {b : ℕ} (hb : 1 ≤ b) :
    ∀ᵐ α : UnitAddTorus (Fin b),
      IsDiophantine α ((b : ℝ) + 1) ∧
        ∀ m : ℕ, 1 ≤ m → IsWeakDiophantine α ((b : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
  have hDC : ∀ᵐ α : UnitAddTorus (Fin b), IsDiophantine α ((b : ℝ) + 1) :=
    ae_isDiophantine hb (by linarith)
  have hWDC : ∀ᵐ α : UnitAddTorus (Fin b),
      ∀ m : ℕ, 1 ≤ m → IsWeakDiophantine α ((b : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    rw [ae_all_iff]
    intro m
    by_cases hm : 1 ≤ m
    · have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
      filter_upwards [ae_isWeakDiophantine hb (by linarith : (b : ℝ)⁻¹ < (b : ℝ)⁻¹ + (m : ℝ)⁻¹)]
        with α hα _
      exact hα
    · exact Eventually.of_forall fun _ h ↦ False.elim (hm h)
  exact hDC.and hWDC

/-- Positive explicit witness for `IsWeakDiophantine`: for $b \ge 1$, the quadratic irrational
diagonal frequency `torusMk (fun _ : Fin b ↦ √2)` belongs to $\mathrm{WDC}(1)$. -/
theorem isWeakDiophantine_torusMk_sqrt_two {b : ℕ} (hb : 1 ≤ b) :
    IsWeakDiophantine (_root_.UnitAddTorus.torusMk fun _ : Fin b ↦ √2) 1 := by
  obtain ⟨c, hc, hsqrt⟩ := TauCeti.badlyApproximable_iff.mp TauCeti.badlyApproximable_sqrt_two
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hinv : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  refine ⟨c, hc, isWeakDiophantineWith_iff_nat.mpr ⟨hc, hinv, fun n hn ↦ ?_⟩⟩
  let j₀ : Fin b := ⟨0, hb⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdist : c / (n : ℝ) ≤ Real.distInt ((n : ℝ) * √2) := by
    rw [Real.distInt_def, div_le_iff₀ hnR, mul_comm]
    exact hsqrt n hn
  rw [Real.rpow_one]
  refine hdist.trans ?_
  have hj : Real.distInt ((n : ℝ) * √2) =
      ‖(n • _root_.UnitAddTorus.torusMk (fun _ : Fin b ↦ √2)) j₀‖ := by
    rw [Pi.smul_apply, _root_.UnitAddTorus.torusMk_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      PaperLib.UnitAddCircle.norm_coe_eq_distInt]
  rw [hj]
  exact norm_le_pi_norm (n • _root_.UnitAddTorus.torusMk fun _ : Fin b ↦ √2) j₀

/-- Positive explicit witness for `IsDiophantine` on `Fin 1`: `torusMk (fun _ ↦ √2)` belongs to
$\mathrm{DC}(1)$. -/
theorem isDiophantine_torusMk_sqrt_two_fin_one :
    IsDiophantine (_root_.UnitAddTorus.torusMk fun _ : Fin 1 ↦ √2) 1 := by
  obtain ⟨c, hc, hsqrt⟩ := TauCeti.badlyApproximable_iff.mp TauCeti.badlyApproximable_sqrt_two
  refine ⟨c, hc, isDiophantineWith_torusMk_iff _ _ _ |>.mpr ⟨hc, by norm_num, fun n hn ↦ ?_⟩⟩
  have hn0 : n 0 ≠ 0 := fun h0 ↦ hn (funext fun j ↦ by rw [Fin.eq_zero j, h0]; rfl)
  have hnorm : ‖fun j : Fin 1 ↦ (n j : ℝ)‖ = |(n 0 : ℝ)| := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_
      rw [Fin.eq_zero j, Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin 1 ↦ (n j : ℝ)) 0
  let q : ℕ := (n 0).natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr hn0
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have habs : |(n 0 : ℝ)| = (q : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdist_q : Real.distInt ((q : ℝ) * √2) = Real.distInt (∑ j : Fin 1, (n j : ℝ) * √2) := by
    rw [Fin.sum_univ_one]
    rcases Int.natAbs_eq (n 0) with heq | heq
    · conv_rhs => rw [heq, Int.cast_natCast]
    · conv_rhs => rw [heq, Int.cast_neg, Int.cast_natCast, neg_mul, Real.distInt_neg]
  rw [hnorm, Real.rpow_one, habs, ← hdist_q, Real.distInt_def, div_le_iff₀ hqR, mul_comm]
  exact hsqrt q hq

/-- Non-vacuity witness for `IsDiophantine` in every dimension $b \ge 1$ and $\tau > b$. -/
theorem exists_isDiophantine {b : ℕ} (hb : 1 ≤ b) {τ : ℝ} (hτ : (b : ℝ) < τ) :
    ∃ α : UnitAddTorus (Fin b), IsDiophantine α τ :=
  (ae_isDiophantine hb hτ).exists

/-- Non-vacuity witness for `IsWeakDiophantine` in every dimension $b \ge 1$ and
$\tau > b^{-1}$. -/
theorem exists_isWeakDiophantine {b : ℕ} (hb : 1 ≤ b) {τ : ℝ} (hτ : (b : ℝ)⁻¹ < τ) :
    ∃ α : UnitAddTorus (Fin b), IsWeakDiophantine α τ :=
  (ae_isWeakDiophantine hb hτ).exists

/-- Negative witness: for $b \ge 1$, `0 : UnitAddTorus (Fin b)` never satisfies
`IsDiophantineWith 0 γ τ`. -/
theorem not_isDiophantineWith_zero {b : ℕ} (hb : 1 ≤ b) (γ τ : ℝ) :
    ¬ IsDiophantineWith (0 : UnitAddTorus (Fin b)) γ τ := by
  intro h
  have hn : (fun _ : Fin b ↦ (1 : ℤ)) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, hb⟩)
  exact h.sum_zsmul_ne_zero hn (by simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero])

/-- Negative witness: for $b \ge 1$, `0 : UnitAddTorus (Fin b)` never satisfies
`IsDiophantine 0 τ`. -/
theorem not_isDiophantine_zero {b : ℕ} (hb : 1 ≤ b) (τ : ℝ) :
    ¬ IsDiophantine (0 : UnitAddTorus (Fin b)) τ := by
  rintro ⟨γ, -, h⟩
  exact not_isDiophantineWith_zero hb γ τ h

/-- Non-tautology witness for `IsDiophantine` on `UnitAddTorus (Fin b)` ($b \ge 1$). -/
theorem exists_not_isDiophantine {b : ℕ} (hb : 1 ≤ b) (τ : ℝ) :
    ∃ α : UnitAddTorus (Fin b), ¬ IsDiophantine α τ :=
  ⟨0, not_isDiophantine_zero hb τ⟩

/-- Negative witness: in every dimension $b$, `0 : UnitAddTorus (Fin b)` never satisfies
`IsWeakDiophantineWith 0 γ τ`. -/
theorem not_isWeakDiophantineWith_zero (b : ℕ) (γ τ : ℝ) :
    ¬ IsWeakDiophantineWith (0 : UnitAddTorus (Fin b)) γ τ := by
  intro h
  have hle := h.2.2 1 one_ne_zero
  simp only [Int.cast_one, abs_one, Real.one_rpow, div_one, smul_zero, norm_zero] at hle
  exact not_lt_of_ge hle h.1

/-- Negative witness: in every dimension $b$, `0 : UnitAddTorus (Fin b)` never satisfies
`IsWeakDiophantine 0 τ`. -/
theorem not_isWeakDiophantine_zero (b : ℕ) (τ : ℝ) :
    ¬ IsWeakDiophantine (0 : UnitAddTorus (Fin b)) τ := by
  rintro ⟨γ, -, h⟩
  exact not_isWeakDiophantineWith_zero b γ τ h

/-- Non-tautology witness for `IsWeakDiophantine` on `UnitAddTorus (Fin b)`. -/
theorem exists_not_isWeakDiophantine (b : ℕ) (τ : ℝ) :
    ∃ α : UnitAddTorus (Fin b), ¬ IsWeakDiophantine α τ :=
  ⟨0, not_isWeakDiophantine_zero b τ⟩

end DiophantineClasses

end PaperLib.UnitAddTorus
