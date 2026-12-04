module

public import Mathlib.Topology.Instances.AddCircle.Real
public import PaperLib.Topology.FiberBundle.GroupCocycle.Classification

/-!
# The Möbius `ℤˣ`-Cocycle and Bundle Witnesses on the Circle

Building on `PaperLib.Topology.FiberBundle.GroupCocycle.Classification`, this module constructs
the two-arc open cover `TauCeti.twoArcCircleCover` of `AddCircle (1 : ℝ)` (`ℝ / ℤ`) and the Möbius
`ℤˣ`-valued transition cocycle `TauCeti.mobiusCircleCocycle`, proves non-triviality of its Čech
cohomology class `mobiusCircleClass ≠ 1` in `TopologicalCechH1 ℤˣ twoArcCircleCover`, constructs
the glued Möbius principal `ℤˣ`-bundle `TauCeti.MobiusCircleBundle`, proves that it admits no
continuous global section, and gives a negative sharpness witness
(`TauCeti.constNegOneCircleFamily`) violating the cocycle identity.

## Main declarations

* `TauCeti.twoArcCircleCover`, `TauCeti.twoArcOverlapPos`, `TauCeti.twoArcOverlapNeg`,
  `TauCeti.isOpen_twoArcCircleCover`, `TauCeti.isConnected_twoArcCircleCover`,
  `TauCeti.twoArcCircleIndexAt`, `TauCeti.iUnion_twoArcCircleCover`,
  `TauCeti.disjoint_twoArcOverlapPos_twoArcOverlapNeg`,
  `TauCeti.twoArcCircleCover_inter_eq_union`: the two-arc open cover of `AddCircle (1 : ℝ)` and
  its two-component overlap decomposition.
* `TauCeti.mobiusCircleCocycle`, `TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle`,
  `TauCeti.mobiusCircleClass`, `TauCeti.mobiusCircleClass_ne_one`,
  `TauCeti.instNontrivialTopologicalCechH1TwoArcCircle`, `TauCeti.mobiusCircleBundleCore`,
  `TauCeti.MobiusCircleBundle`, `TauCeti.not_exists_continuous_section_mobiusCircleBundle`:
  non-triviality of the Möbius `ℤˣ`-cocycle and non-existence of a continuous global section.
* `TauCeti.constNegOneCircleFamily`,
  `TauCeti.not_isContinuousGroupCocycle_constNegOneCircleFamily`: negative cocycle witness.
-/

public section

open Bundle Filter MulOpposite Set Topology

namespace TauCeti

/-! ### Two-arc circle cover and non-triviality of the Möbius `ℤˣ`-cocycle -/

section MobiusCircleWitness

/-- Two-arc open cover of `AddCircle (1 : ℝ)` (`ℝ / ℤ`) indexed by `Fin 2`: `twoArcCircleCover 0`
is the image of `(0, 1)` and `twoArcCircleCover 1` is the image of `(-1/2, 1/2)`. -/
noncomputable def twoArcCircleCover : Fin 2 → Set (AddCircle (1 : ℝ))
  | 0 => QuotientAddGroup.mk '' Set.Ioo (0 : ℝ) 1
  | 1 => QuotientAddGroup.mk '' Set.Ioo (-1 / 2 : ℝ) (1 / 2)

/-- Evaluation of `twoArcCircleCover` at index `0`. -/
@[simp, grind =]
theorem twoArcCircleCover_zero :
    twoArcCircleCover 0 = QuotientAddGroup.mk '' Set.Ioo (0 : ℝ) 1 := (rfl)

/-- Evaluation of `twoArcCircleCover` at index `1`. -/
@[simp, grind =]
theorem twoArcCircleCover_one :
    twoArcCircleCover 1 = QuotientAddGroup.mk '' Set.Ioo (-1 / 2 : ℝ) (1 / 2) := (rfl)

/-- Positive half-arc `W_+ = (0, 1/2) mod ℤ` of `twoArcCircleCover 0 ∩ twoArcCircleCover 1`. -/
noncomputable def twoArcOverlapPos : Set (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk '' Set.Ioo (0 : ℝ) (1 / 2)

/-- Definitional unfolding of `twoArcOverlapPos`. -/
theorem twoArcOverlapPos_def :
    twoArcOverlapPos = QuotientAddGroup.mk '' Set.Ioo (0 : ℝ) (1 / 2) := (rfl)

/-- Negative half-arc `W_- = (1/2, 1) mod ℤ` of `twoArcCircleCover 0 ∩ twoArcCircleCover 1`. -/
noncomputable def twoArcOverlapNeg : Set (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk '' Set.Ioo (1 / 2 : ℝ) 1

/-- Definitional unfolding of `twoArcOverlapNeg`. -/
theorem twoArcOverlapNeg_def :
    twoArcOverlapNeg = QuotientAddGroup.mk '' Set.Ioo (1 / 2 : ℝ) 1 := (rfl)

/-- `twoArcCircleCover 0` is the complement of `{0}` in `AddCircle (1 : ℝ)`. -/
theorem twoArcCircleCover_zero_eq_compl :
    twoArcCircleCover 0 = {(0 : AddCircle (1 : ℝ))}ᶜ := by
  have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (0 : ℝ)).image_source_eq_target
  rwa [AddCircle.openPartialHomeomorphCoe_source, zero_add,
    AddCircle.openPartialHomeomorphCoe_target, AddCircle.coe_zero] at h

/-- `twoArcCircleCover 1` is the complement of `{[1/2]}` in `AddCircle (1 : ℝ)`. -/
theorem twoArcCircleCover_one_eq_compl :
    twoArcCircleCover 1 = {((1 / 2 : ℝ) : AddCircle (1 : ℝ))}ᶜ := by
  have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 2 : ℝ)).image_source_eq_target
  have hsrc : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hper : ((-1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_add_period (1 : ℝ) (-1 / 2 : ℝ), hsrc]
  rwa [AddCircle.openPartialHomeomorphCoe_source, hsrc,
    AddCircle.openPartialHomeomorphCoe_target, hper] at h

private theorem zero_ne_half_addCircle :
    (0 : AddCircle (1 : ℝ)) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h0
  have hmem0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
  have hmemh : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
  have heq : (0 : ℝ) = 1 / 2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem0 hmemh).mp h0
  norm_num at heq

/-- Each arc of `twoArcCircleCover` is open in `AddCircle (1 : ℝ)`. -/
theorem isOpen_twoArcCircleCover (i : Fin 2) : IsOpen (twoArcCircleCover i) := by
  fin_cases i <;> exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Each arc of `twoArcCircleCover` is connected in `AddCircle (1 : ℝ)`. -/
theorem isConnected_twoArcCircleCover (i : Fin 2) : IsConnected (twoArcCircleCover i) := by
  fin_cases i
  · exact (isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _
      (AddCircle.continuous_mk' (1 : ℝ)).continuousOn
  · exact (isConnected_Ioo (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).image _
      (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

/-- Explicit chart-selection map `AddCircle (1 : ℝ) → Fin 2` for `twoArcCircleCover`. -/
noncomputable def twoArcCircleIndexAt (x : AddCircle (1 : ℝ)) : Fin 2 :=
  let _ := Classical.propDecidable (x = 0)
  if x = 0 then 1 else 0

/-- Definitional unfolding of `twoArcCircleIndexAt`. -/
theorem twoArcCircleIndexAt_def (x : AddCircle (1 : ℝ)) :
    twoArcCircleIndexAt x =
      (let _ := Classical.propDecidable (x = 0); if x = 0 then 1 else 0) := (rfl)

/-- Every point of `AddCircle (1 : ℝ)` lies in `twoArcCircleCover (twoArcCircleIndexAt x)`. -/
theorem mem_twoArcCircleCover_indexAt (x : AddCircle (1 : ℝ)) :
    x ∈ twoArcCircleCover (twoArcCircleIndexAt x) := by
  dsimp only [twoArcCircleIndexAt]
  split_ifs with hx
  · rw [twoArcCircleCover_one_eq_compl, mem_compl_iff, mem_singleton_iff, hx]
    exact zero_ne_half_addCircle
  · rwa [twoArcCircleCover_zero_eq_compl, mem_compl_iff, mem_singleton_iff]

/-- The two open arcs `twoArcCircleCover 0` and `twoArcCircleCover 1` cover `AddCircle (1 : ℝ)`. -/
theorem iUnion_twoArcCircleCover : (⋃ i, twoArcCircleCover i) = Set.univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨twoArcCircleIndexAt x, mem_twoArcCircleCover_indexAt x⟩

/-- `twoArcOverlapPos` is open in `AddCircle (1 : ℝ)`. -/
theorem isOpen_twoArcOverlapPos : IsOpen twoArcOverlapPos :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- `twoArcOverlapNeg` is open in `AddCircle (1 : ℝ)`. -/
theorem isOpen_twoArcOverlapNeg : IsOpen twoArcOverlapNeg :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- `twoArcOverlapPos` is connected in `AddCircle (1 : ℝ)`. -/
theorem isConnected_twoArcOverlapPos : IsConnected twoArcOverlapPos :=
  (isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 2)).image _
    (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

/-- `twoArcOverlapNeg` is connected in `AddCircle (1 : ℝ)`. -/
theorem isConnected_twoArcOverlapNeg : IsConnected twoArcOverlapNeg :=
  (isConnected_Ioo (by norm_num : (1 / 2 : ℝ) < 1)).image _
    (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

/-- The two overlap arcs `twoArcOverlapPos` and `twoArcOverlapNeg` are disjoint. -/
theorem disjoint_twoArcOverlapPos_twoArcOverlapNeg :
    Disjoint twoArcOverlapPos twoArcOverlapNeg := by
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  have h1 : t₁ ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨ht₁.1.le, by linarith [ht₁.2]⟩
  have h2 : t₂ ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have hteq : t₁ = t₂ := (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp heq.symm
  linarith [ht₁.2, ht₂.1]

/-- The overlap `twoArcCircleCover 0 ∩ twoArcCircleCover 1` splits as the union of
`twoArcOverlapPos` and `twoArcOverlapNeg`. -/
theorem twoArcCircleCover_inter_eq_union :
    twoArcCircleCover 0 ∩ twoArcCircleCover 1 = twoArcOverlapPos ∪ twoArcOverlapNeg := by
  ext x
  constructor
  · rintro ⟨hx0, hx1⟩
    rw [twoArcCircleCover_zero_eq_compl, mem_compl_iff, mem_singleton_iff] at hx0
    rw [twoArcCircleCover_one_eq_compl, mem_compl_iff, mem_singleton_iff] at hx1
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
    have ht0 : t ≠ 0 := fun h ↦ hx0 (by simp [h])
    have hth : t ≠ 1 / 2 := fun h ↦ hx1 (by simp [h])
    rcases lt_or_gt_of_ne hth with hlt | hgt
    · exact Or.inl ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), hlt⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨hgt, ht.2⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩⟩
    · refine ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩,
        ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩⟩
      have hsub : (t - 1 : ℝ) + 1 = t := sub_add_cancel t 1
      simpa only [hsub] using (AddCircle.coe_add_period (1 : ℝ) (t - 1)).symm

/-- The Möbius `ℤˣ`-cocycle on `twoArcCircleCover`: `1` on `(0, 0)` and `(1, 1)`, and on `(0, 1)`
and `(1, 0)` equal to `+1` on `twoArcOverlapPos` and `-1` on its complement (hence on
`twoArcOverlapNeg`). -/
noncomputable def mobiusCircleCocycle (i j : Fin 2) (x : AddCircle (1 : ℝ)) : ℤˣ :=
  if i = j then 1
  else
    let _ := Classical.propDecidable (x ∈ twoArcOverlapPos)
    if x ∈ twoArcOverlapPos then 1 else -1

/-- Definitional unfolding of `mobiusCircleCocycle`. -/
theorem mobiusCircleCocycle_def (i j : Fin 2) (x : AddCircle (1 : ℝ)) :
    mobiusCircleCocycle i j x =
      (if i = j then 1
       else
         let _ := Classical.propDecidable (x ∈ twoArcOverlapPos)
         if x ∈ twoArcOverlapPos then 1 else -1) := (rfl)

/-- Diagonal transition values of `mobiusCircleCocycle` equal `1`. -/
@[simp, grind =]
theorem mobiusCircleCocycle_self (i : Fin 2) (x : AddCircle (1 : ℝ)) :
    mobiusCircleCocycle i i x = 1 := ite_eq_left rfl

/-- On `twoArcOverlapPos`, off-diagonal transitions of `mobiusCircleCocycle` equal `+1`. -/
theorem mobiusCircleCocycle_of_mem_pos {i j : Fin 2} (hij : i ≠ j) {x : AddCircle (1 : ℝ)}
    (hx : x ∈ twoArcOverlapPos) : mobiusCircleCocycle i j x = 1 := by
  simp [mobiusCircleCocycle, hij, hx]

/-- On `twoArcOverlapNeg`, off-diagonal transitions of `mobiusCircleCocycle` equal `-1`. -/
theorem mobiusCircleCocycle_of_mem_neg {i j : Fin 2} (hij : i ≠ j) {x : AddCircle (1 : ℝ)}
    (hx : x ∈ twoArcOverlapNeg) : mobiusCircleCocycle i j x = -1 := by
  have hxnot : x ∉ twoArcOverlapPos :=
    Set.disjoint_right.mp disjoint_twoArcOverlapPos_twoArcOverlapNeg hx
  simp [mobiusCircleCocycle, hij, hxnot]

/-- `mobiusCircleCocycle` is a continuous `ℤˣ`-cocycle on `twoArcCircleCover`. -/
theorem isContinuousGroupCocycle_mobiusCircleCocycle :
    IsContinuousGroupCocycle twoArcCircleCover mobiusCircleCocycle := by
  refine isContinuousGroupCocycle_iff.mpr ⟨fun i j k x _ ↦ ?_, fun i j ↦ ?_⟩
  · classical
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      by_cases hx : x ∈ twoArcOverlapPos <;> simp [mobiusCircleCocycle, hx]
  · by_cases hij : i = j
    · subst hij
      exact (continuousOn_const (c := (1 : ℤˣ))).congr
        fun x _ ↦ mobiusCircleCocycle_self i x
    · have hover : twoArcCircleCover i ∩ twoArcCircleCover j =
          twoArcOverlapPos ∪ twoArcOverlapNeg := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact twoArcCircleCover_inter_eq_union
        · rw [inter_comm]
          exact twoArcCircleCover_inter_eq_union
        · exact absurd rfl hij
      rw [hover]
      refine ContinuousOn.union_of_isOpen ?_ ?_ isOpen_twoArcOverlapPos isOpen_twoArcOverlapNeg
      · exact (continuousOn_const (c := (1 : ℤˣ))).congr
          fun x hx ↦ mobiusCircleCocycle_of_mem_pos hij hx
      · exact (continuousOn_const (c := (-1 : ℤˣ))).congr
          fun x hx ↦ mobiusCircleCocycle_of_mem_neg hij hx

/-- The Čech cohomology class of `mobiusCircleCocycle` in
`TopologicalCechH1 ℤˣ twoArcCircleCover`. -/
noncomputable def mobiusCircleClass : TopologicalCechH1 ℤˣ twoArcCircleCover :=
  TopologicalCechH1.mk mobiusCircleCocycle isContinuousGroupCocycle_mobiusCircleCocycle

/-- Definitional unfolding of `mobiusCircleClass`. -/
theorem mobiusCircleClass_def :
    mobiusCircleClass =
      TopologicalCechH1.mk mobiusCircleCocycle isContinuousGroupCocycle_mobiusCircleCocycle := (rfl)

/-- The Möbius `ℤˣ`-cocycle class is non-trivial (`mobiusCircleClass ≠ 1`) in
`TopologicalCechH1 ℤˣ twoArcCircleCover`. -/
theorem mobiusCircleClass_ne_one : mobiusCircleClass ≠ 1 := by
  intro h1
  rw [mobiusCircleClass_def, TopologicalCechH1.mk_eq_one_iff] at h1
  obtain ⟨h, hh, hcob⟩ := h1
  let xPos : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  let xNeg : AddCircle (1 : ℝ) := ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
  have hxPosP : xPos ∈ twoArcOverlapPos := ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hxNegN : xNeg ∈ twoArcOverlapNeg := ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hxPosInter : xPos ∈ twoArcCircleCover 0 ∩ twoArcCircleCover 1 := by
    rw [twoArcCircleCover_inter_eq_union]
    exact Or.inl hxPosP
  have hxNegInter : xNeg ∈ twoArcCircleCover 0 ∩ twoArcCircleCover 1 := by
    rw [twoArcCircleCover_inter_eq_union]
    exact Or.inr hxNegN
  have h0eq : h 0 xPos = h 0 xNeg :=
    (isConnected_twoArcCircleCover 0).isPreconnected.constant (hh 0) hxPosInter.1 hxNegInter.1
  have h1eq : h 1 xPos = h 1 xNeg :=
    (isConnected_twoArcCircleCover 1).isPreconnected.constant (hh 1) hxPosInter.2 hxNegInter.2
  have hcPos : mobiusCircleCocycle 0 1 xPos = (h 1 xPos)⁻¹ * h 0 xPos :=
    hcob 0 1 xPos hxPosInter
  have hcNeg : mobiusCircleCocycle 0 1 xNeg = (h 1 xNeg)⁻¹ * h 0 xNeg :=
    hcob 0 1 xNeg hxNegInter
  have heq : mobiusCircleCocycle 0 1 xPos = mobiusCircleCocycle 0 1 xNeg := by
    rw [hcPos, hcNeg, h0eq, h1eq]
  rw [mobiusCircleCocycle_of_mem_pos (by decide) hxPosP,
    mobiusCircleCocycle_of_mem_neg (by decide) hxNegN] at heq
  exact absurd (congrArg Units.val heq) (by decide)

/-- Non-vacuity witness: `TopologicalCechH1 ℤˣ twoArcCircleCover` is nontrivial. -/
instance instNontrivialTopologicalCechH1TwoArcCircle :
    Nontrivial (TopologicalCechH1 ℤˣ twoArcCircleCover) :=
  ⟨⟨mobiusCircleClass, 1, mobiusCircleClass_ne_one⟩⟩

/-- `FiberBundleCore` of the Möbius principal `ℤˣ`-bundle over `AddCircle (1 : ℝ)` glued from
`mobiusCircleCocycle` on `twoArcCircleCover`. -/
noncomputable abbrev mobiusCircleBundleCore : FiberBundleCore (Fin 2) (AddCircle (1 : ℝ)) ℤˣ :=
  fiberBundleCoreOfGroupCocycle twoArcCircleCover mobiusCircleCocycle
    isContinuousGroupCocycle_mobiusCircleCocycle.mul_eq ℤˣ isOpen_twoArcCircleCover
    twoArcCircleIndexAt mem_twoArcCircleCover_indexAt
    isContinuousGroupCocycle_mobiusCircleCocycle.continuousOn

/-- Canonical Möbius principal `ℤˣ`-bundle over `AddCircle (1 : ℝ)` glued from
`mobiusCircleCocycle` on `twoArcCircleCover`. -/
noncomputable abbrev MobiusCircleBundle : AddCircle (1 : ℝ) → Type :=
  mobiusCircleBundleCore.Fiber

/-- The Möbius principal `ℤˣ`-bundle over `AddCircle (1 : ℝ)` glued from `mobiusCircleCocycle`
admits no continuous global section. -/
theorem not_exists_continuous_section_mobiusCircleBundle :
    ¬ ∃ σ : ∀ x, MobiusCircleBundle x,
      Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace ℤˣ MobiusCircleBundle) := by
  intro hsec
  exact mobiusCircleClass_ne_one
    ((TopologicalCechH1.mk_eq_one_iff_exists_continuous_section isOpen_twoArcCircleCover
      twoArcCircleIndexAt mem_twoArcCircleCover_indexAt
      isContinuousGroupCocycle_mobiusCircleCocycle).mpr hsec)

/-- Constant `-1` family on `twoArcCircleCover`, continuous on overlaps yet failing the cocycle law.
-/
def constNegOneCircleFamily : Fin 2 → Fin 2 → AddCircle (1 : ℝ) → ℤˣ := fun _ _ _ ↦ -1

/-- Definitional unfolding of `constNegOneCircleFamily`. -/
theorem constNegOneCircleFamily_def :
    constNegOneCircleFamily = fun _ _ _ ↦ (-1 : ℤˣ) := (rfl)

/-- Evaluation of `constNegOneCircleFamily` at any indices and circle point. -/
@[simp, grind =]
theorem constNegOneCircleFamily_apply (i j : Fin 2) (x : AddCircle (1 : ℝ)) :
    constNegOneCircleFamily i j x = -1 := (rfl)

/-- Negative sharpness witness: `constNegOneCircleFamily` fails `IsContinuousGroupCocycle` on
`twoArcCircleCover` because `-1 * -1 = 1 ≠ -1` on nonempty overlaps. -/
theorem not_isContinuousGroupCocycle_constNegOneCircleFamily :
    ¬ IsContinuousGroupCocycle twoArcCircleCover constNegOneCircleFamily := by
  intro hc
  have hx : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ twoArcCircleCover 0 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h1 := hc.self 0 hx
  rw [constNegOneCircleFamily_apply] at h1
  exact absurd (congrArg Units.val h1) (by decide)

end MobiusCircleWitness

end TauCeti
