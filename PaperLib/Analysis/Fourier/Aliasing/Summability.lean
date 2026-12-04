module

public import PaperLib.Analysis.Fourier.Aliasing.Basic
public import PaperLib.Analysis.Fourier.Aliasing.MultiDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Coordinate-Cell FTC and Lattice $W^{d,1}$ Summability

On a finite-dimensional real inner product space `E` with an orthonormal basis
`b : OrthonormalBasis ι ℝ E` and step size `h > 0`, this module proves the multivariate
fundamental theorem of calculus estimate on coordinate cells `cellIcc b h m` (`m : ι → ℤ`)
and deduces absolute lattice summability `Summable fun m : ι → ℤ ↦ ‖u (latticePoint b h m)‖`:

* `MeasureTheory.summable_latticePoint_of_contDiff_integrable` for `ContDiff ℝ (Fintype.card ι) u`
  whose mixed coordinate derivatives up to order one in each direction are integrable;
* `MeasureTheory.summable_latticePoint_of_distributional` for continuous `u : E → ℂ` with
  `Integrable u` and integrable distributional derivatives up to order `Fintype.card ι`, proved by
  applying the `C^d` cell bound uniformly to `ContDiffBump` mollifications and passing to the limit.

## Main declarations

* `MeasureTheory.cellIco`, `MeasureTheory.cellIcc`: half-open and closed coordinate cells of step
  `h` indexed by `m : ι → ℤ`.
* `MeasureTheory.norm_latticePoint_le_sum_cellIcc_integral`: quantitative coordinate-cell FTC bound
  for `C^d` functions (`d = Fintype.card ι`).
* `MeasureTheory.summable_cellIcc_integral`: summability of `∫ x in cellIcc b h m, ‖G x‖` for
  integrable `G : E → ℂ`.
* `MeasureTheory.summable_latticePoint_of_contDiff_integrable`: lattice summability for `C^d`
  functions with integrable coordinate derivatives.
* `MeasureTheory.norm_normed_convolution_latticePoint_le`: uniform summable cell majorant for
  small-radius normalized bump mollifications of `W^{d,1}` functions.
* `MeasureTheory.summable_latticePoint_of_distributional`: lattice summability for continuous
  distributional `W^{d,1}` functions.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Topology

namespace MeasureTheory

section Cells

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half-open coordinate cell of step `h` anchored at `m : ι → ℤ` in orthonormal basis `b`. -/
@[expose] def cellIco (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) : Set E :=
  {x : E | ∀ i : ι, b.repr x i ∈ Set.Ico ((m i : ℝ) * h) (((m i : ℝ) + 1) * h)}

/-- Closed coordinate cell of step `h` anchored at `m : ι → ℤ` in orthonormal basis `b`. -/
@[expose] def cellIcc (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) : Set E :=
  {x : E | ∀ i : ι, b.repr x i ∈ Set.Icc ((m i : ℝ) * h) (((m i : ℝ) + 1) * h)}

/-- Membership characterization for `cellIco`. -/
@[simp, grind =]
theorem mem_cellIco {b : OrthonormalBasis ι ℝ E} {h : ℝ} {m : ι → ℤ} {x : E} :
    x ∈ cellIco b h m ↔
      ∀ i : ι, b.repr x i ∈ Set.Ico ((m i : ℝ) * h) (((m i : ℝ) + 1) * h) :=
  Iff.rfl

/-- Membership characterization for `cellIcc`. -/
@[simp, grind =]
theorem mem_cellIcc {b : OrthonormalBasis ι ℝ E} {h : ℝ} {m : ι → ℤ} {x : E} :
    x ∈ cellIcc b h m ↔
      ∀ i : ι, b.repr x i ∈ Set.Icc ((m i : ℝ) * h) (((m i : ℝ) + 1) * h) :=
  Iff.rfl

private lemma cellIco_subset_cellIcc (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    cellIco b h m ⊆ cellIcc b h m := fun _ hx i ↦
  Set.Ico_subset_Icc_self (hx i)

private lemma pairwise_disjoint_cellIco (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h) :
    Pairwise fun m₁ m₂ : ι → ℤ ↦ Disjoint (cellIco b h m₁) (cellIco b h m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  obtain ⟨h1l, h1u⟩ := hx₁ i
  obtain ⟨h2l, h2u⟩ := hx₂ i
  have h12 : (m₁ i : ℝ) < (m₂ i : ℝ) + 1 :=
    (mul_lt_mul_iff_left₀ hh).mp (h1l.trans_lt h2u)
  have h21 : (m₂ i : ℝ) < (m₁ i : ℝ) + 1 :=
    (mul_lt_mul_iff_left₀ hh).mp (h2l.trans_lt h1u)
  have hi1 : m₁ i < m₂ i + 1 := by exact_mod_cast h12
  have hi2 : m₂ i < m₁ i + 1 := by exact_mod_cast h21
  omega

private lemma iUnion_cellIco (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h) :
    (⋃ m : ι → ℤ, cellIco b h m) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_cellIco, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ Int.floor (b.repr x i / h), fun i ↦ ?_⟩
  have hfl := Int.floor_le (b.repr x i / h)
  have hlt := Int.lt_floor_add_one (b.repr x i / h)
  refine ⟨(le_div_iff₀ hh).mp hfl, (div_lt_iff₀ hh).mp ?_⟩
  exact_mod_cast hlt

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_cellIco (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    MeasurableSet (cellIco b h m) := by
  have heq : cellIco b h m = ⋂ i : ι, (fun x : E ↦ b.repr x i) ⁻¹'
      Set.Ico ((m i : ℝ) * h) (((m i : ℝ) + 1) * h) := by
    ext x; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage ?_
  exact ((EuclideanSpace.proj i).continuous.comp b.repr.continuous).measurable

private lemma measurableSet_cellIcc (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    MeasurableSet (cellIcc b h m) := by
  have heq : cellIcc b h m = ⋂ i : ι, (fun x : E ↦ b.repr x i) ⁻¹'
      Set.Icc ((m i : ℝ) * h) (((m i : ℝ) + 1) * h) := by
    ext x; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage ?_
  exact ((EuclideanSpace.proj i).continuous.comp b.repr.continuous).measurable

private noncomputable def cellEquiv (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    (ι → ℝ) ≃ᵐ E :=
  ((MeasurableEquiv.toLp 2 (ι → ℝ)).trans b.measurableEquiv.symm).trans
    (MeasurableEquiv.addLeft (latticePoint b h m))

private lemma cellEquiv_apply (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) (t : ι → ℝ) :
    cellEquiv b h m t = latticePoint b h m + b.repr.symm (WithLp.toLp 2 t) :=
  rfl

private lemma cellEquiv_preimage_cellIco (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    cellEquiv b h m ⁻¹' cellIco b h m = Set.univ.pi (fun _ : ι ↦ Set.Ico 0 h) := by
  ext t
  simp only [Set.mem_preimage, mem_cellIco, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ico, cellEquiv_apply, map_add, PiLp.add_apply, latticePoint_apply,
    b.repr.apply_symm_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma cellEquiv_preimage_cellIcc (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    cellEquiv b h m ⁻¹' cellIcc b h m = Set.univ.pi (fun _ : ι ↦ Set.Icc 0 h) := by
  ext t
  simp only [Set.mem_preimage, mem_cellIcc, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc, cellEquiv_apply, map_add, PiLp.add_apply, latticePoint_apply,
    b.repr.apply_symm_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

variable [FiniteDimensional ℝ E]

private lemma measurePreserving_cellEquiv (b : OrthonormalBasis ι ℝ E) (h : ℝ) (m : ι → ℤ) :
    MeasurePreserving (cellEquiv b h m) volume volume :=
  (measurePreserving_add_left volume (latticePoint b h m)).comp
    (b.measurePreserving_measurableEquiv.symm.comp (PiLp.volume_preserving_toLp ι))

private lemma cellIco_ae_eq_cellIcc (b : OrthonormalBasis ι ℝ E) {h : ℝ} (_hh : 0 < h)
    (m : ι → ℤ) : (cellIco b h m : Set E) =ᵐ[volume] cellIcc b h m := by
  have hmp := measurePreserving_cellEquiv b h m
  have hm_ico : volume (cellIco b h m) = (ENNReal.ofReal h) ^ Fintype.card ι := by
    rw [← hmp.measure_preimage (measurableSet_cellIco b h m).nullMeasurableSet,
      cellEquiv_preimage_cellIco]
    change (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))) _ = _
    rw [Measure.pi_pi]
    simp
  have hm_icc : volume (cellIcc b h m) = (ENNReal.ofReal h) ^ Fintype.card ι := by
    rw [← hmp.measure_preimage (measurableSet_cellIcc b h m).nullMeasurableSet,
      cellEquiv_preimage_cellIcc]
    change (Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))) _ = _
    rw [Measure.pi_pi]
    simp
  have hlt : volume (cellIco b h m) < ⊤ := by
    rw [hm_ico]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.mpr (cellIco_subset_cellIcc b h m)]
  · rw [measure_sdiff (cellIco_subset_cellIcc b h m)
      (measurableSet_cellIco b h m).nullMeasurableSet hlt.ne, hm_icc, hm_ico, tsub_self]

/-- Summability of `∫ x in cellIcc b h m, ‖G x‖` over `m : ι → ℤ` for any integrable `G`. -/
theorem summable_cellIcc_integral (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {G : E → ℂ} (hG : Integrable G volume) :
    Summable fun m : ι → ℤ ↦ ∫ x in cellIcc b h m, ‖G x‖ := by
  have hhas : HasSum (fun m : ι → ℤ ↦ ∫ x in cellIco b h m, ‖G x‖)
      (∫ x in ⋃ m : ι → ℤ, cellIco b h m, ‖G x‖) :=
    hasSum_integral_iUnion (measurableSet_cellIco b h) (pairwise_disjoint_cellIco b hh)
      hG.norm.integrableOn
  refine hhas.summable.congr fun m ↦ ?_
  exact setIntegral_congr_set (cellIco_ae_eq_cellIcc b hh m)

end Cells

section CubeFTC

variable {ι E : Type*}

private def extendCoord [DecidableEq ι] (s : Finset ι) (t : ↥s → ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun j ↦ if hj : j ∈ s then t ⟨j, hj⟩ else y j

private def coordCube (s : Finset ι) (h : ℝ) : Set (↥s → ℝ) :=
  Set.univ.pi fun _ : ↥s ↦ Set.Icc (0 : ℝ) h

private def kSet [DecidableEq ι] (T : Finset ι) : ι → ℕ :=
  fun j ↦ if j ∈ T then 1 else 0

private lemma sum_kSet [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    ∑ j : ι, kSet T j = T.card := by
  simp [kSet]

private lemma kSet_insert [DecidableEq ι] {T : Finset ι} {i : ι} (hi : i ∉ T) :
    kSet (insert i T) = kSet T + Pi.single i (1 : ℕ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [kSet, hi]
  · simp [kSet, hj]

@[instance_reducible]
private def insertSubtypeUnique [DecidableEq ι] {s : Finset ι} (i : ι) :
    Unique {j : ↥(insert i s) // (j : ι) = i} where
  default := ⟨⟨i, Finset.mem_insert_self i s⟩, rfl⟩
  uniq j := Subtype.ext (Subtype.ext j.2)

private def insertSubtypeEquiv [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    {j : ↥(insert i s) // (j : ι) ≠ i} ≃ ↥s where
  toFun j := ⟨j.1.1, Finset.mem_of_mem_insert_of_ne j.1.2 j.2⟩
  invFun j := ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, fun h ↦ hi (h ▸ j.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def insertPiEquiv [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    (↥(insert i s) → ℝ) ≃ᵐ ℝ × (↥s → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥(insert i s) ↦ ℝ)
    (fun j ↦ (j : ι) = i)).trans
    (MeasurableEquiv.prodCongr
      (@MeasurableEquiv.funUnique _ ℝ (insertSubtypeUnique (s := s) i) _)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (insertSubtypeEquiv hi)))

private lemma measurePreserving_insertPiEquiv [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) : MeasurePreserving (insertPiEquiv hi) volume volume := by
  have mp1 := volume_preserving_piEquivPiSubtypeProd (fun _ : ↥(insert i s) ↦ ℝ)
    (fun j ↦ (j : ι) = i)
  have mp2 : MeasurePreserving
      (@MeasurableEquiv.funUnique {j : ↥(insert i s) // (j : ι) = i} ℝ
        (insertSubtypeUnique (s := s) i) _) volume volume := by
    convert @volume_preserving_funUnique {j : ↥(insert i s) // (j : ι) = i} ℝ
      (insertSubtypeUnique (s := s) i) _
  have mp3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (insertSubtypeEquiv hi))
      volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (insertSubtypeEquiv hi)
  have mp23 : MeasurePreserving (MeasurableEquiv.prodCongr
      (@MeasurableEquiv.funUnique {j : ↥(insert i s) // (j : ι) = i} ℝ
        (insertSubtypeUnique (s := s) i) _)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (insertSubtypeEquiv hi))) volume volume := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (mp2.prod mp3).map_eq
  exact mp23.comp mp1

private lemma insertPiEquiv_symm_apply_self [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (u : ℝ) (t : ↥s → ℝ) :
    (insertPiEquiv hi).symm (u, t) ⟨i, Finset.mem_insert_self i s⟩ = u := by
  dsimp only [insertPiEquiv, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piCongrLeft, MeasurableEquiv.funUnique, MeasurableEquiv.trans,
    MeasurableEquiv.symm, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
  change (Equiv.piEquivPiSubtypeProd (fun j : ↥(insert i s) ↦ (j : ι) = i) (fun _ ↦ ℝ)).symm
    ((@Equiv.funUnique {j : ↥(insert i s) // (j : ι) = i} ℝ
        (insertSubtypeUnique (s := s) i)).symm u,
      (Equiv.piCongrLeft (fun _ ↦ ℝ) (insertSubtypeEquiv hi)).symm t)
    ⟨i, Finset.mem_insert_self i s⟩ = u
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left rfl]
  rfl

private lemma insertPiEquiv_symm_apply_of_mem [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (u : ℝ) (t : ↥s → ℝ) {j : ι} (hj : j ∈ s) :
    (insertPiEquiv hi).symm (u, t) ⟨j, Finset.mem_insert_of_mem hj⟩ = t ⟨j, hj⟩ := by
  have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
  dsimp only [insertPiEquiv, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piCongrLeft, MeasurableEquiv.funUnique, MeasurableEquiv.trans,
    MeasurableEquiv.symm, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
  change (Equiv.piEquivPiSubtypeProd (fun j : ↥(insert i s) ↦ (j : ι) = i) (fun _ ↦ ℝ)).symm
    ((@Equiv.funUnique {j : ↥(insert i s) // (j : ι) = i} ℝ
        (insertSubtypeUnique (s := s) i)).symm u,
      (Equiv.piCongrLeft (fun _ ↦ ℝ) (insertSubtypeEquiv hi)).symm t)
    ⟨j, Finset.mem_insert_of_mem hj⟩ = t ⟨j, hj⟩
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hne]
  rfl

private lemma insertPiEquiv_symm_extend [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (u : ℝ) (t : ↥s → ℝ) (y : ι → ℝ) :
    extendCoord (insert i s) ((insertPiEquiv hi).symm (u, t)) y =
      extendCoord s t (Function.update y i u) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [extendCoord, hi, insertPiEquiv_symm_apply_self]
  · by_cases hjs : j ∈ s
    · have hj_ins : j ∈ insert i s := Finset.mem_insert_of_mem hjs
      simp [extendCoord, hjs, hj_ins, insertPiEquiv_symm_apply_of_mem]
    · have hj_ins : j ∉ insert i s := by simp [hji, hjs]
      simp [extendCoord, hji, hjs, hj_ins]

private lemma insertPiEquiv_preimage_coordCube [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (h : ℝ) :
    (insertPiEquiv hi).symm ⁻¹' coordCube (insert i s) h = Set.Icc (0 : ℝ) h ×ˢ coordCube s h := by
  ext ⟨u, t⟩
  simp only [Set.mem_preimage, coordCube, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_prod]
  constructor
  · intro hmem
    refine ⟨?_, fun j ↦ ?_⟩
    · simpa [insertPiEquiv_symm_apply_self] using hmem ⟨i, Finset.mem_insert_self i s⟩
    · have hj := hmem ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      rwa [insertPiEquiv_symm_apply_of_mem hi u t j.2] at hj
  · rintro ⟨hu, ht⟩ ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      simpa [insertPiEquiv_symm_apply_self] using hu
    · have hjs : j ∈ s := Finset.mem_of_mem_insert_of_ne hj hji
      simpa [insertPiEquiv_symm_apply_of_mem hi u t hjs] using ht ⟨j, hjs⟩

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma repr_extend_update (b : OrthonormalBasis ι ℝ E) (s : Finset ι) {i : ι} (hi : i ∉ s)
    (t : ↥s → ℝ) (y : ι → ℝ) (u : ℝ) (x₀ : E) :
    x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i u))) =
      (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0)))) + u • b i := by
  apply b.repr.injective
  ext j
  by_cases hji : j = i
  · subst hji
    simp [extendCoord, hi, b.repr_self]
  · simp [extendCoord, hji, b.repr_self]

private lemma cube_ftc_step (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {s T : Finset ι} {i : ι} (hi : i ∉ s) (hT : T ∈ s.powerset)
    {w : E → ℂ} (hw : ContDiff ℝ (s.card + 1 : ℕ) w) (x₀ : E) (y : ι → ℝ) :
    (h ^ (-((s.card - T.card : ℕ) : ℝ)) *
      ∫ t : ↥s → ℝ in coordCube s h,
        ‖basisMultiDeriv b (kSet T) w
          (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0))))‖) ≤
      (h ^ (-((s.card + 1 - T.card : ℕ) : ℝ)) *
        ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
          ‖basisMultiDeriv b (kSet T) w
            (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))‖) +
      (h ^ (-((s.card + 1 - (insert i T).card : ℕ) : ℝ)) *
        ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
          ‖basisMultiDeriv b (kSet (insert i T)) w
            (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))‖) := by
  have hTs : T ⊆ s := Finset.mem_powerset.mp hT
  have hiT : i ∉ T := fun hmem ↦ hi (hTs hmem)
  have hTcard : T.card ≤ s.card := Finset.card_le_card hTs
  have hT_cd : ContDiff ℝ 1 (basisMultiDeriv b (kSet T) w) := by
    rw [funext (basisMultiDeriv_def b (kSet T) w)]
    refine (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ j, kSet T j) ↦ E) ℂ
      (fun p ↦ b (basisMultiEquiv (kSet T) p).1)).contDiff.comp ?_
    have hle : ((∑ j, kSet T j + 1 : ℕ) : ℕ∞ω) ≤ (s.card + 1 : ℕ) := by
      rw [sum_kSet]
      exact_mod_cast Nat.succ_le_succ hTcard
    exact (hw.of_le hle).iteratedFDeriv_right (by norm_cast; omega)
  have hTi_cont : Continuous (basisMultiDeriv b (kSet (insert i T)) w) := by
    refine continuous_basisMultiDeriv b (kSet (insert i T)) (hw.of_le ?_)
    rw [sum_kSet, Finset.card_insert_of_notMem hiT]
    exact_mod_cast Nat.succ_le_succ hTcard
  have hcube_s : IsCompact (coordCube s h) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h1d (t : ↥s → ℝ) :
      ‖basisMultiDeriv b (kSet T) w
        (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0))))‖ ≤
      (h⁻¹ * ∫ u in Set.Icc (0 : ℝ) h,
        ‖basisMultiDeriv b (kSet T) w
          (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i u))))‖) +
      ∫ r in Set.Icc (0 : ℝ) h,
        ‖basisMultiDeriv b (kSet (insert i T)) w
          (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i r))))‖ := by
    let z₀ := x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0)))
    let φ : ℝ → ℂ := fun u ↦ basisMultiDeriv b (kSet T) w (z₀ + u • b i)
    let φ' : ℝ → ℂ := fun u ↦ basisMultiDeriv b (kSet (insert i T)) w (z₀ + u • b i)
    have hderiv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
      have hl : HasDerivAt (fun v : ℝ ↦ z₀ + v • b i) (b i) u := by
        simpa using ((hasDerivAt_id u).smul_const (b i)).const_add z₀
      have hd := (hT_cd.differentiable one_ne_zero (z₀ + u • b i)).hasFDerivAt.comp_hasDerivAt
        u hl
      have hstep : fderiv ℝ (basisMultiDeriv b (kSet T) w) (z₀ + u • b i) (b i) = φ' u := by
        have hle : ((∑ j, kSet T j + 1 : ℕ) : ℕ∞ω) ≤ (s.card + 1 : ℕ) := by
          rw [sum_kSet]; exact_mod_cast Nat.succ_le_succ hTcard
        have hadd := basisMultiDeriv_add_single b (kSet T) i (hw.of_le hle) (z₀ + u • b i)
        rw [← kSet_insert hiT] at hadd
        exact hadd.symm
      rwa [hstep] at hd
    have hφ_cont : Continuous φ :=
      hT_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hφ'_cont : Continuous φ' :=
      hTi_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hpt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) h) :
        ‖φ 0‖ ≤ ‖φ u‖ + ∫ r in Set.Icc (0 : ℝ) h, ‖φ' r‖ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hderiv r) (hφ'_cont.intervalIntegrable 0 u)
      have hnorm : ‖φ 0‖ ≤ ‖φ u‖ + ‖∫ r in (0 : ℝ)..u, φ' r‖ := by
        have heq : φ 0 = φ u - ∫ r in (0 : ℝ)..u, φ' r := by rw [hftc, sub_sub_cancel]
        rw [heq]
        exact norm_sub_le _ _
      have hbd : ‖∫ r in (0 : ℝ)..u, φ' r‖ ≤ ∫ r in Set.Icc (0 : ℝ) h, ‖φ' r‖ := by
        refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
        rw [intervalIntegral.integral_of_le hu.1]
        exact setIntegral_mono_set hφ'_cont.norm.integrableOn_Icc
          (.of_forall fun _ ↦ norm_nonneg _) (Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc_right hu.2)).eventuallySubset
      exact hnorm.trans (add_le_add le_rfl hbd)
    have hint_const : ∫ _u in Set.Icc (0 : ℝ) h, ‖φ 0‖ = h * ‖φ 0‖ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hh.le, sub_zero, smul_eq_mul]
    have hint_rhs : ∫ u in Set.Icc (0 : ℝ) h, (‖φ u‖ + ∫ r in Set.Icc (0 : ℝ) h, ‖φ' r‖) =
        (∫ u in Set.Icc (0 : ℝ) h, ‖φ u‖) + h * ∫ r in Set.Icc (0 : ℝ) h, ‖φ' r‖ := by
      rw [integral_add hφ_cont.norm.integrableOn_Icc
          (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        setIntegral_const, Real.volume_real_Icc_of_le hh.le, sub_zero, smul_eq_mul]
    have hle_mul : h * ‖φ 0‖ ≤
        (∫ u in Set.Icc (0 : ℝ) h, ‖φ u‖) + h * ∫ r in Set.Icc (0 : ℝ) h, ‖φ' r‖ := by
      rw [← hint_const, ← hint_rhs]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hφ_cont.norm.integrableOn_Icc.add (integrableOn_const (hs := measure_Icc_lt_top.ne)))
        measurableSet_Icc hpt
    have hdiv : ‖φ 0‖ ≤
        (h⁻¹ * ∫ u in Set.Icc (0 : ℝ) h, ‖φ u‖) + ∫ r in Set.Icc (0 : ℝ) h, ‖φ' r‖ := by
      have hmul := mul_le_mul_of_nonneg_left hle_mul (inv_nonneg.mpr hh.le)
      rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hh.ne', one_mul] at hmul
      exact hmul
    have h0_eq : φ 0 = basisMultiDeriv b (kSet T) w
        (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0)))) := by
      simp [φ, z₀]
    have hφ_eq (u : ℝ) : φ u = basisMultiDeriv b (kSet T) w
        (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i u)))) := by
      simp [φ, z₀, repr_extend_update b s hi t y u x₀]
    have hφ'_eq (r : ℝ) : φ' r = basisMultiDeriv b (kSet (insert i T)) w
        (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i r)))) := by
      simp [φ', z₀, repr_extend_update b s hi t y r x₀]
    simpa only [h0_eq, hφ_eq, hφ'_eq] using hdiv
  have hcont_extend (G : E → ℝ) (hGc : Continuous G) :
      Continuous fun p : (↥s → ℝ) × ℝ ↦
        G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s p.1 (Function.update y i p.2)))) := by
    refine hGc.comp (continuous_const.add (b.repr.symm.continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))))
    by_cases hj : j ∈ s
    · simp only [extendCoord, hj, ↓reduceDIte]
      exact (continuous_apply (⟨j, hj⟩ : ↥s)).comp continuous_fst
    · by_cases hji : j = i
      · subst hji
        simp only [extendCoord, hi, ↓reduceDIte, Function.update_self]
        exact continuous_snd
      · simp only [extendCoord, hj, ↓reduceDIte, Function.update_of_ne hji]
        exact continuous_const
  have hcont_setInt {F : (↥s → ℝ) → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
      Continuous fun t : ↥s → ℝ ↦ ∫ u in Set.Icc (0 : ℝ) h, F t u := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨K, hKc, ht₀K⟩ := exists_compact_mem_nhds t₀
    obtain ⟨M, hM⟩ := (hKc.prod (isCompact_Icc (a := (0 : ℝ))
      (b := h))).exists_bound_of_continuousOn hF.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ |M|)
      (.of_forall fun t ↦
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
      ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (.of_forall fun u ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
    filter_upwards [ht₀K] with t ht
    exact ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦
      (hM (t, u) ⟨ht, hu⟩).trans (le_abs_self M)
  have hfub (G : E → ℝ) (hGc : Continuous G) :
      ∫ t : ↥s → ℝ in coordCube s h,
        (∫ u in Set.Icc (0 : ℝ) h,
          G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i u))))) =
      ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
        G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y))) := by
    have hmp := (measurePreserving_insertPiEquiv hi).symm
    rw [← hmp.setIntegral_preimage_emb (insertPiEquiv hi).symm.measurableEmbedding
      (fun t' ↦ G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))) _]
    rw [insertPiEquiv_preimage_coordCube hi h]
    have hcont_ins : Continuous fun p : ℝ × (↥s → ℝ) ↦
        (insertPiEquiv hi).symm p := by
      refine continuous_pi fun ⟨j, hj⟩ ↦ ?_
      by_cases hji : j = i
      · subst hji
        simpa [insertPiEquiv_symm_apply_self hi] using continuous_fst
      · have hjs : j ∈ s := Finset.mem_of_mem_insert_of_ne hj hji
        rw [funext fun p : ℝ × (↥s → ℝ) ↦ insertPiEquiv_symm_apply_of_mem hi p.1 p.2 hjs]
        exact (continuous_apply (⟨j, hjs⟩ : ↥s)).comp continuous_snd
    have hcont_prod : Continuous fun p : ℝ × (↥s → ℝ) ↦
        G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s)
          ((insertPiEquiv hi).symm p) y))) := by
      refine hGc.comp (continuous_const.add (b.repr.symm.continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))))
      dsimp only [extendCoord]
      split_ifs with hji
      · exact (continuous_apply (⟨j, hji⟩ : ↥(insert i s))).comp hcont_ins
      · exact continuous_const
    have hint_prod : IntegrableOn (fun p : ℝ × (↥s → ℝ) ↦
        G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s)
          ((insertPiEquiv hi).symm p) y))))
        (Set.Icc (0 : ℝ) h ×ˢ coordCube s h) volume :=
      hcont_prod.continuousOn.integrableOn_compact (isCompact_Icc.prod hcube_s)
    have hint_swap : Integrable (fun p : (↥s → ℝ) × ℝ ↦
        G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s p.1 (Function.update y i p.2)))))
        ((volume.restrict (coordCube s h)).prod (volume.restrict (Set.Icc (0 : ℝ) h))) := by
      have hi_on : IntegrableOn (fun p : (↥s → ℝ) × ℝ ↦
          G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s p.1 (Function.update y i p.2)))))
          (coordCube s h ×ˢ Set.Icc (0 : ℝ) h) volume :=
        (hcont_extend G hGc).continuousOn.integrableOn_compact (hcube_s.prod isCompact_Icc)
      rw [Measure.prod_restrict]
      exact hi_on.mono_measure (by rw [Measure.volume_eq_prod])
    rw [integral_integral_swap hint_swap]
    have hswap_congr : (∫ u in Set.Icc (0 : ℝ) h, ∫ t : ↥s → ℝ in coordCube s h,
          G (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i u))))) =
        ∫ u in Set.Icc (0 : ℝ) h, ∫ t : ↥s → ℝ in coordCube s h,
          G (x₀ + b.repr.symm (WithLp.toLp 2
            (extendCoord (insert i s) ((insertPiEquiv hi).symm (u, t)) y))) := by
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      refine setIntegral_congr_fun hcube_s.measurableSet fun t _ ↦ ?_
      rw [insertPiEquiv_symm_extend hi u t y]
    rw [hswap_congr, Measure.volume_eq_prod]
    exact (setIntegral_prod _ hint_prod).symm
  have hcont_lhs : Continuous fun t : ↥s → ℝ ↦
      ‖basisMultiDeriv b (kSet T) w
        (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0))))‖ :=
    (hcont_extend _ hT_cd.continuous.norm).comp (continuous_id.prodMk continuous_const)
  have hcont_r1 : Continuous fun t : ↥s → ℝ ↦
      h⁻¹ * ∫ u in Set.Icc (0 : ℝ) h,
        ‖basisMultiDeriv b (kSet T) w
          (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i u))))‖ :=
    continuous_const.mul (hcont_setInt (hcont_extend _ hT_cd.continuous.norm))
  have hcont_r2 : Continuous fun t : ↥s → ℝ ↦
      ∫ r in Set.Icc (0 : ℝ) h,
        ‖basisMultiDeriv b (kSet (insert i T)) w
          (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i r))))‖ :=
    hcont_setInt (hcont_extend _ hTi_cont.norm)
  have hint_sum := setIntegral_mono_on
    (hcont_lhs.continuousOn.integrableOn_compact (μ := volume) hcube_s)
    ((hcont_r1.add hcont_r2).continuousOn.integrableOn_compact (μ := volume) hcube_s)
    hcube_s.measurableSet fun t _ ↦ by simpa only [Pi.add_apply] using h1d t
  have hint_step := integral_add (hcont_r1.continuousOn.integrableOn_compact (μ := volume) hcube_s)
    (hcont_r2.continuousOn.integrableOn_compact (μ := volume) hcube_s)
  have hmul_step := mul_le_mul_of_nonneg_left
    (hint_sum.trans_eq (hint_step.trans (by
      rw [integral_const_mul, hfub _ hT_cd.continuous.norm, hfub _ hTi_cont.norm])))
    (by positivity : 0 ≤ h ^ (-((s.card - T.card : ℕ) : ℝ)))
  refine hmul_step.trans_eq ?_
  have hpow1 : h ^ (-((s.card - T.card : ℕ) : ℝ)) * h⁻¹ =
      h ^ (-((s.card + 1 - T.card : ℕ) : ℝ)) := by
    rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]
    congr 1
    have : s.card + 1 - T.card = (s.card - T.card) + 1 := by omega
    rw [this]; push_cast; ring
  have hpow2 : s.card + 1 - (insert i T).card = s.card - T.card := by
    rw [Finset.card_insert_of_notMem hiT]; omega
  rw [mul_add, ← mul_assoc, hpow1, hpow2]

private lemma cube_ftc_bound (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    (s : Finset ι) {w : E → ℂ} (hw : ContDiff ℝ s.card w) (x₀ : E) (y : ι → ℝ) :
    ‖w (x₀ + b.repr.symm (WithLp.toLp 2 fun j ↦ if j ∈ s then 0 else y j))‖ ≤
      ∑ T ∈ s.powerset, h ^ (-((s.card - T.card : ℕ) : ℝ)) *
        ∫ t : ↥s → ℝ in coordCube s h,
          ‖basisMultiDeriv b (kSet T) w
            (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t y)))‖ := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    have hc : coordCube (∅ : Finset ι) h = Set.univ := by
      ext t; simp [coordCube]
    have hpi : (volume : Measure (↥(∅ : Finset ι) → ℝ)) = Measure.dirac (fun _ ↦ 0) := by
      have : IsEmpty ↥(∅ : Finset ι) := inferInstance
      convert Measure.pi_of_empty (fun _ : ↥(∅ : Finset ι) ↦ (volume : Measure ℝ))
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
      Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, Finset.notMem_empty, ↓reduceIte,
      hc, Measure.restrict_univ, hpi, integral_dirac]
    have hk0 : kSet (∅ : Finset ι) = 0 := by ext; simp [kSet]
    have hex0 : extendCoord (∅ : Finset ι) (fun _ ↦ 0) y = y := by ext; simp [extendCoord]
    rw [hk0, hex0, basisMultiDeriv_zero]
  | @insert i s hi ih =>
    have hcard : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem hi
    have hw_s : ContDiff ℝ s.card w := hw.of_le (by rw [hcard]; exact_mod_cast Nat.le_succ _)
    have hw_s1 : ContDiff ℝ (s.card + 1 : ℕ) w := by rwa [← hcard]
    have hy0 : (fun j ↦ if j ∈ insert i s then 0 else y j) =
        fun j ↦ if j ∈ s then 0 else Function.update y i 0 j := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    rw [hy0]
    refine (ih hw_s (Function.update y i 0)).trans ?_
    rw [hcard, Finset.powerset_insert, Finset.sum_union]
    · calc ∑ T ∈ s.powerset, (h ^ (-((s.card - T.card : ℕ) : ℝ)) *
            ∫ t : ↥s → ℝ in coordCube s h,
              ‖basisMultiDeriv b (kSet T) w
                (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord s t (Function.update y i 0))))‖)
          ≤ ∑ T ∈ s.powerset,
              ((h ^ (-((s.card + 1 - T.card : ℕ) : ℝ)) *
                ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
                  ‖basisMultiDeriv b (kSet T) w
                    (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))‖) +
              (h ^ (-((s.card + 1 - (insert i T).card : ℕ) : ℝ)) *
                ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
                  ‖basisMultiDeriv b (kSet (insert i T)) w
                    (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))‖)) :=
            Finset.sum_le_sum fun T hT ↦ cube_ftc_step b hh hi hT hw_s1 x₀ y
        _ = (∑ T ∈ s.powerset, h ^ (-((s.card + 1 - T.card : ℕ) : ℝ)) *
              ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
                ‖basisMultiDeriv b (kSet T) w
                  (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))‖) +
            (∑ T ∈ s.powerset.image (insert i), h ^ (-((s.card + 1 - T.card : ℕ) : ℝ)) *
              ∫ t' : ↥(insert i s) → ℝ in coordCube (insert i s) h,
                ‖basisMultiDeriv b (kSet T) w
                  (x₀ + b.repr.symm (WithLp.toLp 2 (extendCoord (insert i s) t' y)))‖) := by
            rw [Finset.sum_add_distrib]
            congr 1
            have hinj : Set.InjOn (insert i) (s.powerset : Set (Finset ι)) := by
              intro T₁ hT₁ T₂ hT₂ heq
              have hi1 : i ∉ T₁ := fun hmem ↦ hi (Finset.mem_powerset.mp hT₁ hmem)
              have hi2 : i ∉ T₂ := fun hmem ↦ hi (Finset.mem_powerset.mp hT₂ hmem)
              ext j
              have := Finset.ext_iff.mp heq j
              by_cases hj : j = i
              · subst hj; exact ⟨fun h ↦ absurd h hi1, fun h ↦ absurd h hi2⟩
              · simpa [hj] using this
            rw [Finset.sum_image hinj]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
      exact hi (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i T'))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Coordinate-cell FTC bound**: for `C^d` functions (`d = Fintype.card ι`),
`‖w (latticePoint b h m)‖` is bounded by the sum over subsets `T : Finset ι` of `h^{-(d - |T|)}`
times the `cellIcc b h m` integral of `‖basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) w‖`. -/
theorem norm_latticePoint_le_sum_cellIcc_integral (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {w : E → ℂ} (hw : ContDiff ℝ (Fintype.card ι) w) (m : ι → ℤ) :
    ‖w (latticePoint b h m)‖ ≤
      ∑ T : Finset ι, h ^ (-((Fintype.card ι - T.card : ℕ) : ℝ)) *
        ∫ x in cellIcc b h m,
          ‖basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) w x‖ := by
  have hcube := cube_ftc_bound b hh Finset.univ (by simpa using hw) (latticePoint b h m) 0
  have hzero : (fun j : ι ↦ if j ∈ (Finset.univ : Finset ι) then (0 : ℝ) else (0 : ι → ℝ) j) =
      0 := by ext; simp
  have hzero' : latticePoint b h m + b.repr.symm (WithLp.toLp 2 (fun j : ι ↦
      if j ∈ (Finset.univ : Finset ι) then (0 : ℝ) else (0 : ι → ℝ) j)) =
      latticePoint b h m := by
    rw [hzero]; simp
  rw [hzero', Finset.card_univ, Finset.powerset_univ] at hcube
  refine hcube.trans_eq (Finset.sum_congr rfl fun T _ ↦ congrArg _ ?_)
  let e : (↥(Finset.univ : Finset ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have mp_e : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have mp_all : MeasurePreserving (e.trans (cellEquiv b h m)) volume volume :=
    (measurePreserving_cellEquiv b h m).comp mp_e
  rw [← mp_all.setIntegral_preimage_emb (e.trans (cellEquiv b h m)).measurableEmbedding
    (fun x ↦ ‖basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) w x‖) _]
  have hpre : (e.trans (cellEquiv b h m)) ⁻¹' cellIcc b h m = coordCube Finset.univ h := by
    rw [MeasurableEquiv.coe_trans, Set.preimage_comp, cellEquiv_preimage_cellIcc]
    ext t
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      coordCube, e, MeasurableEquiv.coe_piCongrLeft]
    constructor
    · intro ht j
      have hj := ht (Equiv.subtypeUnivEquiv Finset.mem_univ j)
      rwa [Equiv.piCongrLeft_apply_apply] at hj
    · intro ht j
      have hj := ht ⟨j, Finset.mem_univ j⟩
      change 0 ≤ (Equiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ)) t
        (Equiv.subtypeUnivEquiv Finset.mem_univ ⟨j, Finset.mem_univ j⟩) ∧
        (Equiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ)) t
          (Equiv.subtypeUnivEquiv Finset.mem_univ ⟨j, Finset.mem_univ j⟩) ≤ h
      rwa [Equiv.piCongrLeft_apply_apply]
  rw [hpre]
  refine setIntegral_congr_fun (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet
    fun t _ ↦ ?_
  have hext : extendCoord Finset.univ t 0 = e t := by
    ext j
    simp only [extendCoord, Finset.mem_univ, ↓reduceDIte, e, MeasurableEquiv.coe_piCongrLeft]
    exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ) t
      ⟨j, Finset.mem_univ j⟩).symm
  simp only [hext]
  rfl

end CubeFTC

section LatticeSummability

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma summable_finset_sum_fun {α β : Type*} (s : Finset β) {f : β → α → ℝ}
    (hf : ∀ b ∈ s, Summable (f b)) : Summable fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- **Lattice $W^{d,1}$ summability for smooth functions**: if `u : E → ℂ` is `C^d`
(`d = Fintype.card ι`) and each coordinate partial derivative of order at most one in every
direction is integrable, then `m ↦ ‖u (latticePoint b h m)‖` is summable. -/
theorem summable_latticePoint_of_contDiff_integrable (b : OrthonormalBasis ι ℝ E) {h : ℝ}
    (hh : 0 < h) {u : E → ℂ} (hu : ContDiff ℝ (Fintype.card ι) u)
    (hderiv : ∀ k : ι → ℕ, (∀ i : ι, k i ≤ 1) → Integrable (basisMultiDeriv b k u) volume) :
    Summable fun m : ι → ℤ ↦ ‖u (latticePoint b h m)‖ := by
  classical
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_latticePoint_le_sum_cellIcc_integral b hh hu) ?_
  refine summable_finset_sum_fun Finset.univ fun T _ ↦ Summable.mul_left _ ?_
  refine summable_cellIcc_integral b hh (hderiv _ fun i ↦ ?_)
  split_ifs <;> omega

/-- Corollary of `summable_latticePoint_of_contDiff_integrable` using `iteratedFDeriv`
integrability hypotheses. -/
theorem summable_latticePoint_of_contDiff_integrable_iteratedFDeriv (b : OrthonormalBasis ι ℝ E)
    {h : ℝ} (hh : 0 < h) {u : E → ℂ} (hu : ContDiff ℝ (Fintype.card ι) u)
    (hderiv : ∀ n ≤ Fintype.card ι, Integrable (iteratedFDeriv ℝ n u) volume) :
    Summable fun m : ι → ℤ ↦ ‖u (latticePoint b h m)‖ := by
  refine summable_latticePoint_of_contDiff_integrable b hh hu fun k hk ↦ ?_
  have hsum : ∑ i : ι, k i ≤ Fintype.card ι := by
    calc ∑ i : ι, k i ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ hk i
      _ = Fintype.card ι := by simp
  have hint := hderiv (∑ i : ι, k i) hsum
  refine (hint.norm).mono' (continuous_basisMultiDeriv b k
    (hu.of_le (by exact_mod_cast hsum))).aestronglyMeasurable ?_
  exact .of_forall fun x ↦ norm_basisMultiDeriv_le b k u x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cellIcc_sub_subset_iUnion_cellIco (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    (m : ι → ℤ) {x z : E} (hx : x ∈ cellIcc b h m) (hz : ‖z‖ < h / 2) :
    ∃ δ : ι → Fin 3, x - z ∈ cellIco b h (m + fun i ↦ (δ i : ℤ) - 1) := by
  have hz_coord (i : ι) : |b.repr z i| < h / 2 := by
    have hle : |b.repr z i| ≤ ‖b.repr z‖ := by
      simpa using PiLp.norm_apply_le (b.repr z) i
    exact (hle.trans_eq (b.repr.norm_map z)).trans_lt hz
  have hchoose : ∀ i : ι, ∃ δ : Fin 3, b.repr (x - z) i ∈
      Set.Ico (((m i + ((δ : ℤ) - 1) : ℤ) : ℝ) * h)
        ((((m i + ((δ : ℤ) - 1) : ℤ) : ℝ) + 1) * h) := by
    intro i
    obtain ⟨hxl, hxu⟩ := hx i
    have hzl := (abs_lt.mp (hz_coord i)).1
    have hzu := (abs_lt.mp (hz_coord i)).2
    have hsub : b.repr (x - z) i = b.repr x i - b.repr z i := by simp
    rw [hsub]
    by_cases h1 : b.repr x i - b.repr z i < (m i : ℝ) * h
    · refine ⟨0, ?_, ?_⟩ <;> simp <;> linarith
    · by_cases h2 : b.repr x i - b.repr z i < ((m i : ℝ) + 1) * h
      · refine ⟨1, ?_, ?_⟩ <;> simp <;> linarith
      · refine ⟨2, ?_, ?_⟩ <;> simp <;> linarith
  choose δ hδin using hchoose
  exact ⟨δ, fun i ↦ by simpa [Pi.add_apply] using hδin i⟩

private lemma setIntegral_cellIcc_convolution_le [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {ρ : E → ℝ} (hρc : Continuous ρ) (hρ0 : ∀ z, 0 ≤ ρ z) (hρ1 : ∫ z, ρ z = 1)
    (hρsupp : ∀ z ∈ Function.support ρ, ‖z‖ < h / 2) {G : E → ℂ} (hG : Integrable G volume)
    (m : ι → ℤ) :
    ∫ x in cellIcc b h m, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G y‖) x ≤
      ∑ δ : ι → Fin 3, ∫ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ‖G y‖ := by
  let G' := hG.aestronglyMeasurable.mk G
  have hGG' : G =ᵐ[volume] G' := hG.aestronglyMeasurable.ae_eq_mk
  have hGm : Measurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG'int : Integrable G' volume := hG.congr hGG'
  have hconv_eq (x : E) :
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G y‖) x =
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x := by
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    refine integral_congr_ae ?_
    have hae : (fun z ↦ G (x - z)) =ᵐ[volume] fun z ↦ G' (x - z) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hGG'
    filter_upwards [hae] with z hz
    simp [hz]
  simp_rw [hconv_eq]
  have hconv_nonneg (x : E) :
      0 ≤ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x := by
    rw [MeasureTheory.convolution_def]
    exact integral_nonneg fun z ↦ mul_nonneg (hρ0 z) (norm_nonneg _)
  have hρ_int : Integrable ρ volume := integrable_of_integral_eq_one hρ1
  have hρ_cpt : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (h / 2)) fun z hz ↦
      mem_closedBall_zero_iff.mpr (hρsupp z hz).le
  have hconv_int : Integrable (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖)
      volume :=
    hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hG'int.norm
  have hlin_int : ∫ x in cellIcc b h m,
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x =
      (∫⁻ x in cellIcc b h m, ENNReal.ofReal
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall hconv_nonneg)
      hconv_int.aestronglyMeasurable.restrict
  have hsub_eq (x : E) : ENNReal.ofReal
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x) =
      ∫⁻ z : E, ENNReal.ofReal (ρ z) * ENNReal.ofReal ‖G' (x - z)‖ := by
    rw [MeasureTheory.convolution_def]
    have hex : Integrable (fun z ↦ ρ z * ‖G' (x - z)‖) volume := by
      simpa using (hρ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρc
        hG'int.norm.locallyIntegrable x).integrable
    have heq : (fun z ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (ρ z) ‖G' (x - z)‖) =
        fun z ↦ ρ z * ‖G' (x - z)‖ := by
      ext z; simp
    rw [heq, ofReal_integral_eq_lintegral_ofReal hex
      (.of_forall fun z ↦ mul_nonneg (hρ0 z) (norm_nonneg _))]
    refine lintegral_congr fun z ↦ ENNReal.ofReal_mul (hρ0 z)
  have hmeas_xz : Measurable fun p : E × E ↦
      ENNReal.ofReal (ρ p.2) * ENNReal.ofReal ‖G' (p.1 - p.2)‖ := by
    have hm1 : Measurable fun p : E × E ↦ ENNReal.ofReal (ρ p.2) :=
      (hρc.measurable.comp measurable_snd).ennreal_ofReal
    have hm2 : Measurable fun p : E × E ↦ ENNReal.ofReal ‖G' (p.1 - p.2)‖ :=
      ((hGm.comp (measurable_fst.sub measurable_snd)).norm).ennreal_ofReal
    exact hm1.mul hm2
  have htonelli : ∫⁻ x in cellIcc b h m,
      (∫⁻ z : E, ENNReal.ofReal (ρ z) * ENNReal.ofReal ‖G' (x - z)‖) =
      ∫⁻ z : E, ENNReal.ofReal (ρ z) *
        ∫⁻ x in cellIcc b h m, ENNReal.ofReal ‖G' (x - z)‖ := by
    rw [lintegral_lintegral_swap hmeas_xz.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    exact lintegral_const_mul' (ENNReal.ofReal (ρ z)) _ ENNReal.ofReal_ne_top
  have hslice (z : E) : ENNReal.ofReal (ρ z) *
      (∫⁻ x in cellIcc b h m, ENNReal.ofReal ‖G' (x - z)‖) ≤
      ENNReal.ofReal (ρ z) * ∑ δ : ι → Fin 3,
        ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ := by
    by_cases hz : ρ z = 0
    · simp [hz]
    have hzn : ‖z‖ < h / 2 := hρsupp z hz
    gcongr
    calc ∫⁻ x in cellIcc b h m, ENNReal.ofReal ‖G' (x - z)‖
        = ∫⁻ x : E, (cellIcc b h m).indicator
            (fun x ↦ ENNReal.ofReal ‖G' (x - z)‖) x := by
          rw [lintegral_indicator (measurableSet_cellIcc b h m)]
      _ ≤ ∫⁻ x : E, ∑ δ : ι → Fin 3,
            (cellIco b h (m + fun i ↦ (δ i : ℤ) - 1)).indicator
              (fun y ↦ ENNReal.ofReal ‖G' y‖) (x - z) := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ cellIcc b h m
          · obtain ⟨δ₀, hδ₀⟩ := cellIcc_sub_subset_iUnion_cellIco b hh m hx hzn
            rw [Set.indicator_of_mem hx]
            refine le_trans ?_
              (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ δ₀))
            rw [Set.indicator_of_mem hδ₀]
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
      _ = ∑ δ : ι → Fin 3,
            ∫⁻ x : E, (cellIco b h (m + fun i ↦ (δ i : ℤ) - 1)).indicator
              (fun y ↦ ENNReal.ofReal ‖G' y‖) (x - z) := by
          refine lintegral_finsetSum _ fun δ _ ↦ ?_
          exact ((hGm.norm.ennreal_ofReal).indicator
            (measurableSet_cellIco b h _)).comp (measurable_id.sub measurable_const)
      _ = ∑ δ : ι → Fin 3,
            ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [lintegral_sub_right_eq_self _ z, lintegral_indicator (measurableSet_cellIco b h _)]
  have hρ_lint : ∫⁻ z : E, ENNReal.ofReal (ρ z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (.of_forall hρ0), hρ1, ENNReal.ofReal_one]
  have hsum_fin : ∑ δ : ι → Fin 3,
      ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun δ _ ↦ ?_
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hG'int.norm (.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hle_enn : ∫⁻ x in cellIcc b h m,
      ENNReal.ofReal ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x) ≤
      ∑ δ : ι → Fin 3,
        ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ := by
    calc ∫⁻ x in cellIcc b h m,
          ENNReal.ofReal ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G' y‖) x)
        = ∫⁻ x in cellIcc b h m, ∫⁻ z : E, ENNReal.ofReal (ρ z) * ENNReal.ofReal ‖G' (x - z)‖ :=
          setLIntegral_congr_fun (measurableSet_cellIcc b h m) fun x _ ↦ hsub_eq x
      _ = ∫⁻ z : E, ENNReal.ofReal (ρ z) *
            ∫⁻ x in cellIcc b h m, ENNReal.ofReal ‖G' (x - z)‖ := htonelli
      _ ≤ ∫⁻ z : E, ENNReal.ofReal (ρ z) * ∑ δ : ι → Fin 3,
            ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ :=
          lintegral_mono hslice
      _ = (∫⁻ z : E, ENNReal.ofReal (ρ z)) * ∑ δ : ι → Fin 3,
            ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ :=
          lintegral_mul_const _ (hρc.measurable.ennreal_ofReal)
      _ = ∑ δ : ι → Fin 3,
            ∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖ := by
          rw [hρ_lint, one_mul]
  rw [hlin_int]
  refine (ENNReal.toReal_mono hsum_fin.ne hle_enn).trans_eq ?_
  rw [ENNReal.toReal_sum fun δ _ ↦ ((setLIntegral_le_lintegral _ _).trans_lt (by
    rw [← ofReal_integral_eq_lintegral_ofReal hG'int.norm (.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top)).ne]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have h1 : (∫⁻ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ENNReal.ofReal ‖G' y‖).toReal =
      ∫ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1), ‖G' y‖ := by
    rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      hG'int.norm.aestronglyMeasurable.restrict]
  rw [h1]
  refine setIntegral_congr_ae (measurableSet_cellIco b h _) ?_
  filter_upwards [hGG'] with y hy _
  simp [hy]

/-- Uniform lattice cell majorant for small-radius mollifications of `W^{d,1}` functions. -/
@[expose] def latticeMajorant (b : OrthonormalBasis ι ℝ E) (h : ℝ) (u : E → ℂ)
    (g : (ι → ℕ) → E → ℂ) (m : ι → ℤ) : ℝ :=
  by
    classical
    exact ∑ T : Finset ι, h ^ (-((Fintype.card ι - T.card : ℕ) : ℝ)) *
      ∑ δ : ι → Fin 3,
        ∫ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1),
          ‖(if T = ∅ then u else g (fun j ↦ if j ∈ T then 1 else 0)) y‖

/-- `latticeMajorant` is summable over `m : ι → ℤ` when `u` and its coordinate derivatives up to
order one in each direction are integrable. -/
theorem summable_latticeMajorant (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {u : E → ℂ} (hu : Integrable u volume) {g : (ι → ℕ) → E → ℂ}
    (hg : ∀ k : ι → ℕ, 1 ≤ (∑ i : ι, k i) → (∀ i : ι, k i ≤ 1) → Integrable (g k) volume) :
    Summable (latticeMajorant b h u g) := by
  classical
  change Summable fun m : ι → ℤ ↦
    ∑ T : Finset ι, h ^ (-((Fintype.card ι - T.card : ℕ) : ℝ)) *
      ∑ δ : ι → Fin 3,
        ∫ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1),
          ‖(if T = ∅ then u else g (fun j ↦ if j ∈ T then 1 else 0)) y‖
  refine summable_finset_sum_fun Finset.univ fun T _ ↦ Summable.mul_left _ ?_
  refine summable_finset_sum_fun Finset.univ fun δ _ ↦ ?_
  let s : ι → ℤ := fun i ↦ (δ i : ℤ) - 1
  have hsum : Summable fun m' : ι → ℤ ↦
      ∫ y in cellIco b h m', ‖(if T = ∅ then u else g (fun j ↦ if j ∈ T then 1 else 0)) y‖ := by
    have hint : Integrable (if T = ∅ then u else g (fun j ↦ if j ∈ T then 1 else 0)) volume := by
      by_cases hT : T = ∅
      · simp [hT, hu]
      · simp only [hT, ↓reduceIte]
        have hpos : 1 ≤ ∑ i : ι, (if i ∈ T then (1 : ℕ) else 0) := by
          simpa using Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hT)
        exact hg _ hpos fun i ↦ by split_ifs <;> omega
    refine (summable_cellIcc_integral b hh hint).congr fun m' ↦ ?_
    exact (setIntegral_congr_set (cellIco_ae_eq_cellIcc b hh m')).symm
  exact (Equiv.addRight s).summable_iff.mpr hsum

/-- Uniform pointwise lattice bound for any normalized `ContDiffBump` mollification of `u` with
`ρ.rOut ≤ h / 2`. -/
theorem norm_normed_convolution_latticePoint_le (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {u : E → ℂ} (hu : Integrable u volume) {g : (ι → ℕ) → E → ℂ}
    (hg : ∀ k : ι → ℕ, 1 ≤ (∑ i : ι, k i) → (∀ i : ι, k i ≤ 1) →
      HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume)
    {ρ : ContDiffBump (0 : E)} (hρ : ρ.rOut ≤ h / 2) (m : ι → ℤ) :
    ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) (latticePoint b h m)‖ ≤
      latticeMajorant b h u g m := by
  classical
  let v := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hv_cd : ContDiff ℝ (Fintype.card ι) v :=
    (ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hu.locallyIntegrable).of_le
      (mod_cast (le_top : (Fintype.card ι : ℕ∞) ≤ ⊤))
  refine (norm_latticePoint_le_sum_cellIcc_integral b hh hv_cd m).trans ?_
  change _ ≤ ∑ T : Finset ι, h ^ (-((Fintype.card ι - T.card : ℕ) : ℝ)) *
    ∑ δ : ι → Fin 3,
      ∫ y in cellIco b h (m + fun i ↦ (δ i : ℤ) - 1),
        ‖(if T = ∅ then u else g (fun j ↦ if j ∈ T then 1 else 0)) y‖
  refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hρsupp : ∀ z ∈ Function.support (ρ.normed volume), ‖z‖ < h / 2 := fun z hz ↦ by
    rw [ρ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hz
    exact hz.trans_le hρ
  let G : E → ℂ := if T = ∅ then u else g (fun j ↦ if j ∈ T then 1 else 0)
  have hDG : HasDistributionalMultiDeriv b u (fun j ↦ if j ∈ T then 1 else 0) G ∧
      Integrable G volume := by
    by_cases hT : T = ∅
    · simp only [G, hT, ↓reduceIte]
      have hk0 : (fun j : ι ↦ if j ∈ (∅ : Finset ι) then (1 : ℕ) else 0) = 0 := by ext; simp
      rw [hk0]
      exact ⟨hasDistributionalMultiDeriv_zero b hu.locallyIntegrable, hu⟩
    · simp only [G, hT, ↓reduceIte]
      have hpos : 1 ≤ ∑ i : ι, (if i ∈ T then (1 : ℕ) else 0) := by
        simpa using Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hT)
      exact hg _ hpos fun i ↦ by split_ifs <;> omega
  have hconv_id (x : E) : basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) v x =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x :=
    hDG.1.basisMultiDeriv_convolution ρ.contDiff_normed ρ.hasCompactSupport_normed x
  have hpt (x : E) : ‖basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) v x‖ ≤
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G y‖) x := by
    rw [hconv_id x, MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hex1 : Integrable (fun z ↦ ‖(ContinuousLinearMap.lsmul ℝ ℝ) (ρ.normed volume z)
        (G (x - z))‖) volume :=
      ((ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed hDG.2.locallyIntegrable x).integrable).norm
    have hex2 : Integrable (fun z ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.normed volume z)
        ‖G (x - z)‖) volume :=
      (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed hDG.2.norm.locallyIntegrable x).integrable
    refine integral_mono hex1 hex2 fun z ↦ ?_
    simp [Real.norm_of_nonneg (ρ.nonneg_normed z)]
  have hint_lhs : IntegrableOn (fun x ↦ ‖basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) v x‖)
      (cellIcc b h m) volume := by
    have hcon : (fun x ↦ ‖basisMultiDeriv b (fun j ↦ if j ∈ T then 1 else 0) v x‖) =
        fun x ↦ ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x‖ :=
      funext fun x ↦ congrArg norm (hconv_id x)
    rw [hcon]
    exact (ρ.integrable_normed.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hDG.2).norm.integrableOn
  have hint_rhs : IntegrableOn
      (fun x ↦ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ ‖G y‖) x)
      (cellIcc b h m) volume :=
    (ρ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      hDG.2.norm).integrableOn
  refine (setIntegral_mono_on hint_lhs hint_rhs (measurableSet_cellIcc b h m)
    fun x _ ↦ hpt x).trans ?_
  exact setIntegral_cellIcc_convolution_le b hh ρ.continuous_normed
    (fun z ↦ ρ.nonneg_normed z) ρ.integral_normed hρsupp hDG.2 m

/-- **Lattice $W^{d,1}$ summability for distributional functions**: if `u : E → ℂ` is continuous,
integrable, and admits integrable distributional coordinate derivatives up to order one in each
direction, then `m ↦ ‖u (latticePoint b h m)‖` is summable. -/
theorem summable_latticePoint_of_distributional (b : OrthonormalBasis ι ℝ E) {h : ℝ} (hh : 0 < h)
    {u : E → ℂ} (huc : Continuous u) (hu : Integrable u volume) {g : (ι → ℕ) → E → ℂ}
    (hg : ∀ k : ι → ℕ, 1 ≤ (∑ i : ι, k i) → (∀ i : ι, k i ≤ 1) →
      HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume) :
    Summable fun m : ι → ℤ ↦ ‖u (latticePoint b h m)‖ := by
  have hmaj : ∀ m : ι → ℤ, ‖u (latticePoint b h m)‖ ≤ latticeMajorant b h u g m := by
    intro m
    let ρn : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (half_pos hh)
    have hbd (n : ℕ) :
        ‖((ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
          (latticePoint b h m)‖ ≤ latticeMajorant b h u g m := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
      exact norm_normed_convolution_latticePoint_le b hh hu hg (by
        rw [ContDiffBump.rOut_shrinking]
        exact div_le_self (half_pos hh).le hn1) m
    have htend : Tendsto (fun n : ℕ ↦
        ((ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
          (latticePoint b h m)) atTop (𝓝 (u (latticePoint b h m))) :=
      ContDiffBump.convolution_tendsto_right_of_continuous
        (ContDiffBump.tendsto_rOut_shrinking (half_pos hh)) huc (latticePoint b h m)
    exact le_of_tendsto htend.norm (Eventually.of_forall hbd)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj ?_
  exact summable_latticeMajorant b hh hu fun k hk1 hk2 ↦ (hg k hk1 hk2).2

end LatticeSummability

end MeasureTheory
