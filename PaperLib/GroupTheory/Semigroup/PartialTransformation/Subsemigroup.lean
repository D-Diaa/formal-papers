/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.PartialTransformation.Basic
public import PaperLib.GroupTheory.Semigroup.StarredGreen

/-!
# Starred Green's Equivalences on Subsemigroups of $\mathcal{P}_X$

This module develops starred Green's equivalences on the full partial transformation monoid
`PartialTransformation X` and on its subsemigroups and submonoids:

1. **Starred Green's equivalences on `PartialTransformation X`**: coincidence of $\mathcal{L}^*$,
   $\mathcal{R}^*$, $\mathcal{H}^*$, and $\mathcal{D}^*$ with range equality, kernel equality,
   simultaneous kernel-and-range equality, range bijection, and finite-type height equality.
2. **Subsemigroups and submonoids of `PartialTransformation X`**: unconditional inclusion of range
   equality into $\mathcal{L}^*$, kernel equality into $\mathcal{R}^*$, and their conjunction into
   $\mathcal{H}^*$ on any subsemigroup or submonoid; full characterizations when the subsemigroup or
   submonoid contains `0` and all singleton maps `PartialTransformation.single u v`.
3. **Equal-height starred Green rigidity on finite types**: right-product height preservation
   forces $\mathcal{R}^*$-equivalence `Semigroup.GreenRStar (a * b) a`, and left-product height
   preservation forces $\mathcal{L}^*$-equivalence `Semigroup.GreenLStar (a * b) b` in any
   subsemigroup or submonoid.
4. **Hypothesis-sharpness counterexamples on `Fin 3`**: concrete null-product subsemigroups
   containing `0` in which $\mathcal{R}^*$ holds despite unequal kernels, and $\mathcal{L}^*$ holds
   despite unequal ranges.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.PartialTransformation.greenLStar_iff_ran_eq`,
  `PaperLib.PartialTransformation.greenRStar_iff_ker_eq`,
  `PaperLib.PartialTransformation.greenHStar_iff`,
  `PaperLib.PartialTransformation.greenDStar_iff_nonempty_ran_equiv`,
  `PaperLib.PartialTransformation.greenDStar_iff_height_eq`: starred Green's equivalences on
  `PartialTransformation X`.
* `PaperLib.PartialTransformation.greenLStar_subsemigroup_of_ran_eq`,
  `PaperLib.PartialTransformation.greenRStar_subsemigroup_of_ker_eq`,
  `PaperLib.PartialTransformation.greenHStar_subsemigroup_of_ker_eq_of_ran_eq`,
  `PaperLib.PartialTransformation.greenLStar_subsemigroup_iff_ran_eq`,
  `PaperLib.PartialTransformation.greenRStar_subsemigroup_iff_ker_eq`,
  `PaperLib.PartialTransformation.greenHStar_subsemigroup_iff`: sufficient conditions and exact
  characterizations on subsemigroups of `PartialTransformation X`.
* `PaperLib.PartialTransformation.greenLStar_submonoid_of_ran_eq`,
  `PaperLib.PartialTransformation.greenRStar_submonoid_of_ker_eq`,
  `PaperLib.PartialTransformation.greenHStar_submonoid_of_ker_eq_of_ran_eq`,
  `PaperLib.PartialTransformation.greenLStar_submonoid_iff_ran_eq`,
  `PaperLib.PartialTransformation.greenRStar_submonoid_iff_ker_eq`,
  `PaperLib.PartialTransformation.greenHStar_submonoid_iff`: sufficient conditions and exact
  characterizations on submonoids of `PartialTransformation X`.
* `PaperLib.PartialTransformation.greenRStar_mul_of_height_eq`,
  `PaperLib.PartialTransformation.greenLStar_mul_of_height_eq`,
  `PaperLib.PartialTransformation.greenRStar_submonoid_mul_of_height_eq`,
  `PaperLib.PartialTransformation.greenLStar_submonoid_mul_of_height_eq`: equal-height starred
  Green rigidity on finite types.
* `PaperLib.PartialTransformation.exists_subsemigroup_zero_mem_greenRStar_and_ker_ne`,
  `PaperLib.PartialTransformation.exists_subsemigroup_zero_mem_greenLStar_and_ran_ne`:
  sharpness counterexamples on `Fin 3` without the singleton hypothesis.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Chapters 2 and 3, ISBN 0-19-851194-9.
* O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*
  (2009), Algebra and Applications 9, Chapters 2 and 3, doi:10.1007/978-1-84800-281-4, ISBN
  978-1-84800-280-7.

## Tags

partial transformation, subsemigroup, submonoid, starred Green relations, height rigidity
-/

public section

namespace PaperLib.PartialTransformation

/-! ### 1. Starred Green's Equivalences on `PartialTransformation X` -/

section StarredGreenOnAmbient

variable {X : Type*}

/-- In `PartialTransformation X`, `PaperLib.Semigroup.GreenLStar α β` holds iff `α.ran = β.ran`. -/
theorem greenLStar_iff_ran_eq {α β : PartialTransformation X} :
    Semigroup.GreenLStar α β ↔ α.ran = β.ran :=
  (PaperLib.Semigroup.IsRegular.greenLStar_iff_greenL (isRegular X)).trans greenL_iff_ran_eq

/-- In `PartialTransformation X`, `Semigroup.GreenRStar α β` holds iff `α.ker = β.ker`. -/
theorem greenRStar_iff_ker_eq {α β : PartialTransformation X} :
    Semigroup.GreenRStar α β ↔ α.ker = β.ker :=
  (isRegular X).greenRStar_iff_greenR.trans greenR_iff_ker_eq

/-- In `PartialTransformation X`, `PaperLib.Semigroup.GreenHStar α β` holds iff `α.ker = β.ker` and
`α.ran = β.ran`. -/
theorem greenHStar_iff {α β : PartialTransformation X} :
    Semigroup.GreenHStar α β ↔ α.ker = β.ker ∧ α.ran = β.ran :=
  (PaperLib.Semigroup.IsRegular.greenHStar_iff_greenH (isRegular X)).trans greenH_iff

/-- In `PartialTransformation X`, `PaperLib.Semigroup.GreenDStar α β` holds iff
`Nonempty (α.ran ≃ β.ran)`. -/
theorem greenDStar_iff_nonempty_ran_equiv {α β : PartialTransformation X} :
    Semigroup.GreenDStar α β ↔ Nonempty (α.ran ≃ β.ran) :=
  (PaperLib.Semigroup.IsRegular.greenDStar_iff_greenD (isRegular X)).trans
    greenD_iff_nonempty_ran_equiv

/-- On a finite type `X`, `PaperLib.Semigroup.GreenDStar α β` holds in `PartialTransformation X` iff
`α.height = β.height`. -/
theorem greenDStar_iff_height_eq [Finite X] {α β : PartialTransformation X} :
    Semigroup.GreenDStar α β ↔ α.height = β.height :=
  (PaperLib.Semigroup.IsRegular.greenDStar_iff_greenD (isRegular X)).trans greenD_iff_height_eq

end StarredGreenOnAmbient

/-! ### 2. Starred Green's Equivalences on Subsemigroups and Submonoids -/

section SubsemigroupAndSubmonoid

variable {X : Type*}

private lemma single_self_eq_partialId (x : X) :
    single x x = partialId ({x} : Set X) :=
  DFunLike.ext _ _ fun z ↦ Option.ext fun w ↦ by
    simp only [single_eq_some_iff, partialId_eq_some_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hzx, hwx⟩ ↦ ⟨hzx, hzx.trans hwx.symm⟩,
      fun ⟨hzx, hzw⟩ ↦ ⟨hzx, hzw.symm.trans hzx⟩⟩

private lemma mul_single_self_eq_zero_iff {α : PartialTransformation X} {y : X} :
    α * single y y = 0 ↔ y ∉ α.ran := by
  refine ⟨fun h hy ↦ ?_, fun hy ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := mem_ran_iff.mp hy
    have hxy : (α * single y y) x = some y :=
      mul_apply_eq_some_iff.mpr ⟨y, hx, single_apply_self y y⟩
    rw [h, zero_apply] at hxy
    cases hxy
  · rw [zero_apply]
    cases hα : α x with
    | none => simp [hα]
    | some w =>
      have hwy : w ≠ y := fun hEq ↦ hy ⟨x, hEq ▸ hα⟩
      simp [hα, single_apply_of_ne hwy]

private lemma mul_eq_mul_iff_of_greenLStar {S : Subsemigroup (PartialTransformation X)}
    {a b : S} (h : Semigroup.GreenLStar a b) (c d : S) :
    a.1 * c.1 = a.1 * d.1 ↔ b.1 * c.1 = b.1 * d.1 := by
  have h1 := Semigroup.greenLStar_iff.mp h (c : WithOne S) (d : WithOne S)
  simpa only [← WithOne.coe_mul, WithOne.coe_inj, Subtype.ext_iff, MulMemClass.coe_mul] using h1

private lemma mul_eq_mul_iff_of_greenRStar {S : Subsemigroup (PartialTransformation X)}
    {a b : S} (h : Semigroup.GreenRStar a b) (c d : S) :
    c.1 * a.1 = d.1 * a.1 ↔ c.1 * b.1 = d.1 * b.1 := by
  have h1 := Semigroup.greenRStar_iff.mp h (c : WithOne S) (d : WithOne S)
  simpa only [← WithOne.coe_mul, WithOne.coe_inj, Subtype.ext_iff, MulMemClass.coe_mul] using h1

/-- For any subsemigroup `S` of `PartialTransformation X`, equal ranges imply
`Semigroup.GreenLStar` in `S`. -/
theorem greenLStar_subsemigroup_of_ran_eq {S : Subsemigroup (PartialTransformation X)}
    {a b : S} (h : a.1.ran = b.1.ran) : Semigroup.GreenLStar a b :=
  Semigroup.greenLStar_of_injective_map (f := MulMemClass.subtype S) Subtype.coe_injective
    (greenLStar_iff_ran_eq.mpr h)

/-- For any subsemigroup `S` of `PartialTransformation X`, equal kernels imply
`Semigroup.GreenRStar` in `S`. -/
theorem greenRStar_subsemigroup_of_ker_eq {S : Subsemigroup (PartialTransformation X)}
    {a b : S} (h : a.1.ker = b.1.ker) : Semigroup.GreenRStar a b :=
  Semigroup.greenRStar_of_injective_map (f := MulMemClass.subtype S) Subtype.coe_injective
    (greenRStar_iff_ker_eq.mpr h)

/-- For any subsemigroup `S` of `PartialTransformation X`, equal kernels and equal ranges imply
`Semigroup.GreenHStar` in `S`. -/
theorem greenHStar_subsemigroup_of_ker_eq_of_ran_eq
    {S : Subsemigroup (PartialTransformation X)} {a b : S}
    (hker : a.1.ker = b.1.ker) (hran : a.1.ran = b.1.ran) : Semigroup.GreenHStar a b :=
  Semigroup.greenHStar_iff.mpr
    ⟨greenLStar_subsemigroup_of_ran_eq hran, greenRStar_subsemigroup_of_ker_eq hker⟩

/-- On any subsemigroup `S` of `PartialTransformation X` containing `0` and all singleton maps
`single u v`, `Semigroup.GreenLStar a b` holds iff `a.1.ran = b.1.ran`. -/
theorem greenLStar_subsemigroup_iff_ran_eq {S : Subsemigroup (PartialTransformation X)}
    (h0 : (0 : PartialTransformation X) ∈ S) (hSingle : ∀ u v : X, single u v ∈ S)
    {a b : S} : Semigroup.GreenLStar a b ↔ a.1.ran = b.1.ran := by
  refine ⟨fun h ↦ Set.ext fun y ↦ ?_, greenLStar_subsemigroup_of_ran_eq⟩
  have hmul := mul_eq_mul_iff_of_greenLStar h ⟨single y y, hSingle y y⟩ ⟨0, h0⟩
  dsimp only at hmul
  rw [mul_zero, mul_zero, mul_single_self_eq_zero_iff, mul_single_self_eq_zero_iff] at hmul
  exact not_iff_not.mp hmul

/-- On any subsemigroup `S` of `PartialTransformation X` containing `0` and all singleton maps
`single u v`, `Semigroup.GreenRStar a b` holds iff `a.1.ker = b.1.ker`. -/
theorem greenRStar_subsemigroup_iff_ker_eq {S : Subsemigroup (PartialTransformation X)}
    (h0 : (0 : PartialTransformation X) ∈ S) (hSingle : ∀ u v : X, single u v ∈ S)
    {a b : S} : Semigroup.GreenRStar a b ↔ a.1.ker = b.1.ker := by
  refine ⟨fun h ↦ ?_, greenRStar_subsemigroup_of_ker_eq⟩
  have hdom : a.1.dom = b.1.dom := Set.ext fun x ↦ by
    have hmul := mul_eq_mul_iff_of_greenRStar h ⟨single x x, hSingle x x⟩ ⟨0, h0⟩
    dsimp only at hmul
    rw [zero_mul, zero_mul, single_self_eq_partialId,
      partialId_singleton_mul_eq_zero_iff, partialId_singleton_mul_eq_zero_iff] at hmul
    exact not_iff_not.mp hmul
  have heq : ∀ x y : X, a.1 x = a.1 y ↔ b.1 x = b.1 y := fun x y ↦ by
    have hmul := mul_eq_mul_iff_of_greenRStar h ⟨single x x, hSingle x x⟩ ⟨single x y, hSingle x y⟩
    dsimp only at hmul
    rwa [single_mul_eq_iff, single_mul_eq_iff] at hmul
  ext ⟨x, y⟩
  simp only [mem_ker_iff]
  refine ⟨fun ⟨z, hax, hay⟩ ↦ ?_, fun ⟨z, hbx, hby⟩ ↦ ?_⟩
  · have hbx_dom : x ∈ b.1.dom := hdom ▸ mem_dom_iff.mpr ⟨z, hax⟩
    obtain ⟨w, hbw⟩ := mem_dom_iff.mp hbx_dom
    exact ⟨w, hbw, ((heq x y).mp (hax.trans hay.symm)).symm.trans hbw⟩
  · have hax_dom : x ∈ a.1.dom := hdom.symm ▸ mem_dom_iff.mpr ⟨z, hbx⟩
    obtain ⟨w, haw⟩ := mem_dom_iff.mp hax_dom
    exact ⟨w, haw, ((heq x y).mpr (hbx.trans hby.symm)).symm.trans haw⟩

/-- On any subsemigroup `S` of `PartialTransformation X` containing `0` and all singleton maps
`single u v`, `Semigroup.GreenHStar a b` holds iff `a.1.ker = b.1.ker` and `a.1.ran = b.1.ran`. -/
theorem greenHStar_subsemigroup_iff {S : Subsemigroup (PartialTransformation X)}
    (h0 : (0 : PartialTransformation X) ∈ S) (hSingle : ∀ u v : X, single u v ∈ S)
    {a b : S} : Semigroup.GreenHStar a b ↔ a.1.ker = b.1.ker ∧ a.1.ran = b.1.ran := by
  rw [Semigroup.greenHStar_iff, greenLStar_subsemigroup_iff_ran_eq h0 hSingle,
    greenRStar_subsemigroup_iff_ker_eq h0 hSingle, and_comm]

private def submonoidToSubsemigroupEquiv {M : Submonoid (PartialTransformation X)} :
    M ≃* M.toSubsemigroup where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- For any submonoid `M` of `PartialTransformation X`, equal ranges imply `Semigroup.GreenLStar`
in `M`. -/
theorem greenLStar_submonoid_of_ran_eq {M : Submonoid (PartialTransformation X)}
    {a b : M} (h : a.1.ran = b.1.ran) : Semigroup.GreenLStar a b :=
  (PaperLib.MulEquiv.greenLStar_iff submonoidToSubsemigroupEquiv).mp
    (greenLStar_subsemigroup_of_ran_eq h)

/-- For any submonoid `M` of `PartialTransformation X`, equal kernels imply `Semigroup.GreenRStar`
in `M`. -/
theorem greenRStar_submonoid_of_ker_eq {M : Submonoid (PartialTransformation X)}
    {a b : M} (h : a.1.ker = b.1.ker) : Semigroup.GreenRStar a b :=
  submonoidToSubsemigroupEquiv.greenRStar_iff.mp (greenRStar_subsemigroup_of_ker_eq h)

/-- For any submonoid `M` of `PartialTransformation X`, equal kernels and equal ranges imply
`PaperLib.Semigroup.GreenHStar` in `M`. -/
theorem greenHStar_submonoid_of_ker_eq_of_ran_eq
    {M : Submonoid (PartialTransformation X)} {a b : M}
    (hker : a.1.ker = b.1.ker) (hran : a.1.ran = b.1.ran) : Semigroup.GreenHStar a b :=
  (PaperLib.MulEquiv.greenHStar_iff submonoidToSubsemigroupEquiv).mp
    (greenHStar_subsemigroup_of_ker_eq_of_ran_eq hker hran)

/-- On any submonoid `M` of `PartialTransformation X` containing `0` and all singleton maps
`single u v`, `PaperLib.Semigroup.GreenLStar a b` holds iff `a.1.ran = b.1.ran`. -/
theorem greenLStar_submonoid_iff_ran_eq {M : Submonoid (PartialTransformation X)}
    (h0 : (0 : PartialTransformation X) ∈ M) (hSingle : ∀ u v : X, single u v ∈ M)
    {a b : M} : Semigroup.GreenLStar a b ↔ a.1.ran = b.1.ran :=
  (PaperLib.MulEquiv.greenLStar_iff submonoidToSubsemigroupEquiv).symm.trans
    (greenLStar_subsemigroup_iff_ran_eq h0 hSingle)

/-- On any submonoid `M` of `PartialTransformation X` containing `0` and all singleton maps
`single u v`, `Semigroup.GreenRStar a b` holds iff `a.1.ker = b.1.ker`. -/
theorem greenRStar_submonoid_iff_ker_eq {M : Submonoid (PartialTransformation X)}
    (h0 : (0 : PartialTransformation X) ∈ M) (hSingle : ∀ u v : X, single u v ∈ M)
    {a b : M} : Semigroup.GreenRStar a b ↔ a.1.ker = b.1.ker :=
  submonoidToSubsemigroupEquiv.greenRStar_iff.symm.trans
    (greenRStar_subsemigroup_iff_ker_eq h0 hSingle)

/-- On any submonoid `M` of `PartialTransformation X` containing `0` and all singleton maps
`single u v`, `PaperLib.Semigroup.GreenHStar a b` holds iff `a.1.ker = b.1.ker` and
`a.1.ran = b.1.ran`. -/
theorem greenHStar_submonoid_iff {M : Submonoid (PartialTransformation X)}
    (h0 : (0 : PartialTransformation X) ∈ M) (hSingle : ∀ u v : X, single u v ∈ M)
    {a b : M} : Semigroup.GreenHStar a b ↔ a.1.ker = b.1.ker ∧ a.1.ran = b.1.ran :=
  (PaperLib.MulEquiv.greenHStar_iff submonoidToSubsemigroupEquiv).symm.trans
    (greenHStar_subsemigroup_iff h0 hSingle)

end SubsemigroupAndSubmonoid

/-! ### 3. Equal-Height Starred Green Rigidity on Finite Types -/

section EqualHeightRigidity

variable {X : Type*}

/-- On a finite type `X`, if `(a * b).1.height = a.1.height` in a subsemigroup `S` of
`PartialTransformation X`, then `Semigroup.GreenRStar (a * b) a` holds in `S`. -/
theorem greenRStar_mul_of_height_eq [Finite X] {S : Subsemigroup (PartialTransformation X)}
    {a b : S} (h : (a * b).1.height = a.1.height) : Semigroup.GreenRStar (a * b) a :=
  greenRStar_subsemigroup_of_ker_eq (ker_mul_eq_of_height_eq h)

/-- On a finite type `X`, if `(a * b).1.height = b.1.height` in a subsemigroup `S` of
`PartialTransformation X`, then `Semigroup.GreenLStar (a * b) b` holds in `S`. -/
theorem greenLStar_mul_of_height_eq [Finite X] {S : Subsemigroup (PartialTransformation X)}
    {a b : S} (h : (a * b).1.height = b.1.height) : Semigroup.GreenLStar (a * b) b :=
  greenLStar_subsemigroup_of_ran_eq (ran_mul_eq_of_height_eq h)

/-- On a finite type `X`, if `(a * b).1.height = a.1.height` in a submonoid `M` of
`PartialTransformation X`, then `Semigroup.GreenRStar (a * b) a` holds in `M`. -/
theorem greenRStar_submonoid_mul_of_height_eq [Finite X]
    {M : Submonoid (PartialTransformation X)} {a b : M}
    (h : (a * b).1.height = a.1.height) : Semigroup.GreenRStar (a * b) a :=
  greenRStar_submonoid_of_ker_eq (ker_mul_eq_of_height_eq h)

/-- On a finite type `X`, if `(a * b).1.height = b.1.height` in a submonoid `M` of
`PartialTransformation X`, then `Semigroup.GreenLStar (a * b) b` holds in `M`. -/
theorem greenLStar_submonoid_mul_of_height_eq [Finite X]
    {M : Submonoid (PartialTransformation X)} {a b : M}
    (h : (a * b).1.height = b.1.height) : Semigroup.GreenLStar (a * b) b :=
  greenLStar_submonoid_of_ran_eq (ran_mul_eq_of_height_eq h)

end EqualHeightRigidity

/-! ### 4. Hypothesis-Sharpness Counterexamples on `Fin 3` -/

section SharpnessWitnesses

private lemma single_ne_zero {X : Type*} (u v : X) : single u v ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h u
  rw [single_apply_self, zero_apply] at h1
  cases h1

private lemma single_mul_single_eq_zero_of_ne {X : Type*} {u v w z : X} (h : v ≠ w) :
    single u v * single w z = 0 :=
  DFunLike.ext _ _ fun x ↦ by
    rw [mul_apply, zero_apply]
    cases hs : single u v x with
    | none => rfl
    | some y =>
      obtain ⟨_, rfl⟩ := single_eq_some_iff.mp hs
      exact single_apply_of_ne h

private lemma withOne_mul_eq_iff_of_mul_eq_zero {X : Type*}
    {S : Subsemigroup (PartialTransformation X)} (hz : ∀ c d : S, c.1 * d.1 = 0)
    {s : S} (hs : s.1 ≠ 0) (x y : WithOne S) :
    x * (s : WithOne S) = y * s ↔ (x = 1 ↔ y = 1) := by
  have hmul_zero (c : S) : ¬ ((c : WithOne S) * s = (s : WithOne S)) := fun h ↦ by
    rw [← WithOne.coe_mul, WithOne.coe_inj, Subtype.ext_iff, MulMemClass.coe_mul, hz] at h
    exact hs h.symm
  cases x with
  | one =>
    cases y with
    | one => simp
    | coe d =>
      rw [one_mul]
      exact iff_of_false (fun h ↦ hmul_zero d h.symm) (by simp [WithOne.coe_ne_one])
  | coe c =>
    cases y with
    | one =>
      rw [one_mul]
      exact iff_of_false (hmul_zero c) (by simp [WithOne.coe_ne_one])
    | coe d =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj, Subtype.ext_iff, MulMemClass.coe_mul,
        hz, WithOne.coe_ne_one]

private lemma mul_withOne_eq_iff_of_mul_eq_zero {X : Type*}
    {S : Subsemigroup (PartialTransformation X)} (hz : ∀ c d : S, c.1 * d.1 = 0)
    {s : S} (hs : s.1 ≠ 0) (x y : WithOne S) :
    (s : WithOne S) * x = s * y ↔ (x = 1 ↔ y = 1) := by
  have hmul_zero (c : S) : ¬ ((s : WithOne S) * c = (s : WithOne S)) := fun h ↦ by
    rw [← WithOne.coe_mul, WithOne.coe_inj, Subtype.ext_iff, MulMemClass.coe_mul, hz] at h
    exact hs h.symm
  cases x with
  | one =>
    cases y with
    | one => simp
    | coe d =>
      rw [mul_one]
      exact iff_of_false (fun h ↦ hmul_zero d h.symm) (by simp [WithOne.coe_ne_one])
  | coe c =>
    cases y with
    | one =>
      rw [mul_one]
      exact iff_of_false (hmul_zero c) (by simp [WithOne.coe_ne_one])
    | coe d =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj, Subtype.ext_iff, MulMemClass.coe_mul,
        hz, WithOne.coe_ne_one]

private lemma greenRStar_of_mul_eq_zero {X : Type*}
    {S : Subsemigroup (PartialTransformation X)} (hz : ∀ c d : S, c.1 * d.1 = 0)
    {a b : S} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) : Semigroup.GreenRStar a b := fun x y ↦
  (withOne_mul_eq_iff_of_mul_eq_zero hz ha x y).trans
    (withOne_mul_eq_iff_of_mul_eq_zero hz hb x y).symm

private lemma greenLStar_of_mul_eq_zero {X : Type*}
    {S : Subsemigroup (PartialTransformation X)} (hz : ∀ c d : S, c.1 * d.1 = 0)
    {a b : S} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) : Semigroup.GreenLStar a b := fun x y ↦
  (mul_withOne_eq_iff_of_mul_eq_zero hz ha x y).trans
    (mul_withOne_eq_iff_of_mul_eq_zero hz hb x y).symm

private lemma mul_eq_zero_of_mem_nullPairSet {X : Type*} {u₁ v₁ u₂ v₂ : X}
    (h₁₁ : v₁ ≠ u₁) (h₁₂ : v₁ ≠ u₂) (h₂₁ : v₂ ≠ u₁) (h₂₂ : v₂ ≠ u₂)
    {α β : PartialTransformation X}
    (hα : α ∈ ({0, single u₁ v₁, single u₂ v₂} : Set (PartialTransformation X)))
    (hβ : β ∈ ({0, single u₁ v₁, single u₂ v₂} : Set (PartialTransformation X))) :
    α * β = 0 := by
  rcases hα with rfl | rfl | hα
  · exact zero_mul β
  · rcases hβ with rfl | rfl | hβ
    · exact mul_zero _
    · exact single_mul_single_eq_zero_of_ne h₁₁
    · rw [Set.mem_singleton_iff.mp hβ]
      exact single_mul_single_eq_zero_of_ne h₁₂
  · rw [Set.mem_singleton_iff.mp hα]
    rcases hβ with rfl | rfl | hβ
    · exact mul_zero _
    · exact single_mul_single_eq_zero_of_ne h₂₁
    · rw [Set.mem_singleton_iff.mp hβ]
      exact single_mul_single_eq_zero_of_ne h₂₂

private noncomputable def nullSinglePairSubsemigroup {X : Type*} {u₁ v₁ u₂ v₂ : X}
    (h₁₁ : v₁ ≠ u₁) (h₁₂ : v₁ ≠ u₂) (h₂₁ : v₂ ≠ u₁) (h₂₂ : v₂ ≠ u₂) :
    Subsemigroup (PartialTransformation X) where
  carrier := {0, single u₁ v₁, single u₂ v₂}
  mul_mem' ha hb :=
    (mul_eq_zero_of_mem_nullPairSet h₁₁ h₁₂ h₂₁ h₂₂ ha hb).symm ▸ Or.inl rfl

/-- On `Fin 3`, the subsemigroup `{0, single 0 2, single 1 2}` contains `0` and has
`Semigroup.GreenRStar`-related elements with distinct kernels, showing that `0 ∈ S` alone does not
force `Semigroup.GreenRStar` to coincide with kernel equality. -/
theorem exists_subsemigroup_zero_mem_greenRStar_and_ker_ne :
    ∃ (S : Subsemigroup (PartialTransformation (Fin 3))),
      (0 : PartialTransformation (Fin 3)) ∈ S ∧
        ∃ a b : S, Semigroup.GreenRStar a b ∧ a.1.ker ≠ b.1.ker := by
  let h₁₁ : (2 : Fin 3) ≠ 0 := by decide
  let h₁₂ : (2 : Fin 3) ≠ 1 := by decide
  let S := nullSinglePairSubsemigroup h₁₁ h₁₂ h₁₁ h₁₂
  let a : S := ⟨single 0 2, Or.inr (Or.inl rfl)⟩
  let b : S := ⟨single 1 2, Or.inr (Or.inr rfl)⟩
  refine ⟨S, Or.inl rfl, a, b,
    greenRStar_of_mul_eq_zero (fun c d ↦ mul_eq_zero_of_mem_nullPairSet h₁₁ h₁₂ h₁₁ h₁₂ c.2 d.2)
      (single_ne_zero 0 2) (single_ne_zero 1 2), fun hker ↦ ?_⟩
  have h00 : ((0 : Fin 3), (0 : Fin 3)) ∈ b.1.ker := by
    rw [← hker]
    simp [a]
  simp only [b, ker_single, Set.mem_singleton_iff, Prod.mk.injEq] at h00
  exact absurd h00.1 (by decide)

/-- On `Fin 3`, the subsemigroup `{0, single 0 1, single 0 2}` contains `0` and has
`Semigroup.GreenLStar`-related elements with distinct ranges, showing that `0 ∈ S` alone does not
force `Semigroup.GreenLStar` to coincide with range equality. -/
theorem exists_subsemigroup_zero_mem_greenLStar_and_ran_ne :
    ∃ (S : Subsemigroup (PartialTransformation (Fin 3))),
      (0 : PartialTransformation (Fin 3)) ∈ S ∧
        ∃ a b : S, Semigroup.GreenLStar a b ∧ a.1.ran ≠ b.1.ran := by
  let h₁ : (1 : Fin 3) ≠ 0 := by decide
  let h₂ : (2 : Fin 3) ≠ 0 := by decide
  let S := nullSinglePairSubsemigroup h₁ h₁ h₂ h₂
  let a : S := ⟨single 0 1, Or.inr (Or.inl rfl)⟩
  let b : S := ⟨single 0 2, Or.inr (Or.inr rfl)⟩
  refine ⟨S, Or.inl rfl, a, b,
    greenLStar_of_mul_eq_zero (fun c d ↦ mul_eq_zero_of_mem_nullPairSet h₁ h₁ h₂ h₂ c.2 d.2)
      (single_ne_zero 0 1) (single_ne_zero 0 2), fun hran ↦ ?_⟩
  simp only [a, b, ran_single, Set.singleton_eq_singleton_iff] at hran
  exact absurd hran (by decide)

end SharpnessWitnesses

end PaperLib.PartialTransformation
