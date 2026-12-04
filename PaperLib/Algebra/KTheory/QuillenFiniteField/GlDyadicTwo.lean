/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicAlgebra
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlSlTwo
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlThreeBase
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlThreeSylow

/-!
# Rank-2 Mod-`2` Cohomology of `GL_2(𝔽_q)` (`q ≡ 3 (mod 4)`) and `E_2`-Detection

Building on `GlSlTwo` (`finrank_slTwo_cohomology_le`), proves Quillen's (1972) Section 7 rank-2
theorem for every finite field `F` with `4 ∣ |F| + 1`:
1. **Index-2 Coinduced Long Exact Sequence (`finrank_glTwo_cohomology_le`)**: via the index-2
   normal subgroup `S_2 = ker(det^{(q-1)/2}) ≤ GL_2(F)` and the short exact sequence
   `0 → 𝔽₂ → Coind_{S_2}^{GL_2}(𝔽₂) → 𝔽₂ → 0`, Shapiro's lemma yields the sharp upper bound
   `dim H^n(GL_2(F); 𝔽₂) ≤ n / 4 + 1 + (if 3 ≤ n then (n - 3) / 4 + 1 else 0)`.
2. **Exact Detection & Rank-2 Ring Isomorphism**: matches the upper bound with linearly
   independent monomials `e_1^a c_2^b` and `e_1^a e_2 c_2^b` restricting faithfully to
   `E_2 = {diag(±1, ±1)}`, establishing `dyadicThreeElemTwo_detection_two` and
   `glCohomologyRingEquivDyadicThreeTwo`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Index-2 Coinduced LES Upper Bound for `GL_2(F)` -/

section GLTwoUpperBound

variable (F : Type) [Field F] [Fintype F]

private def diagOneHom : Fˣ →* Matrix.GeneralLinearGroup (Fin 1) F where
  toFun u := glDiagUnits (fun _ : Fin 1 ↦ u)
  map_one' := Units.ext (by ext i j; fin_cases i; fin_cases j; simp [glDiagUnits_val])
  map_mul' a b := Units.ext (by
    rw [Units.val_mul, glDiagUnits_val, glDiagUnits_val, glDiagUnits_val,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i; fin_cases j; simp)

/-- Determinant quadratic-character homomorphism `GL_2(F) →* CyclicGrp 2`. -/
def dyadicThreeDetSignHom (hq4 : 4 ∣ Fintype.card F + 1) :
    Matrix.GeneralLinearGroup (Fin 2) F →* CyclicGrp 2 :=
  (dyadicThreeSignHom F hq4).comp ((diagOneHom F).comp Matrix.GeneralLinearGroup.det)

@[simp]
theorem dyadicThreeDetSignHom_apply (hq4 : 4 ∣ Fintype.card F + 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    dyadicThreeDetSignHom F hq4 g =
      dyadicThreeSignHom F hq4 (glDiagUnits (fun _ : Fin 1 ↦ g.det)) := by
  rfl

/-- Index-`2` normal subgroup `S_2 = ker(det^{(q-1)/2}) ≤ GL_2(F)` containing `SL_2(F)` with
odd index `(q - 1) / 2`. -/
@[expose] def dyadicThreeS2 (hq4 : 4 ∣ Fintype.card F + 1) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
  (dyadicThreeDetSignHom F hq4).ker

@[simp]
theorem mem_dyadicThreeS2_iff (hq4 : 4 ∣ Fintype.card F + 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    g ∈ dyadicThreeS2 F hq4 ↔ dyadicThreeDetSignHom F hq4 g = 1 := Iff.rfl

private lemma dyadicThreeDetSignHom_Y (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeDetSignHom F hq4 (dyadicThreeY F hq4) = cyclicGrpGen 2 := by
  dsimp only [dyadicThreeDetSignHom, MonoidHom.comp_apply, diagOneHom, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [det_dyadicThreeY F hq4]
  exact dyadicThreeSignHom_neg_one F hq4

private lemma slTwo_le_dyadicThreeS2 (hq4 : 4 ∣ Fintype.card F + 1) :
    slTwoSubgroup F ≤ dyadicThreeS2 F hq4 := by
  intro g hg
  change dyadicThreeDetSignHom F hq4 g = 1
  dsimp only [dyadicThreeDetSignHom, MonoidHom.comp_apply]
  rw [(mem_slTwoSubgroup F).mp hg, map_one, map_one]

private lemma finrank_S2_cohomology_le (hq4 : 4 ∣ Fintype.card F + 1) (n : ℕ) :
    Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (dyadicThreeS2 F hq4) (ZMod 2)) n : Type) ≤
      if n % 4 = 0 ∨ n % 4 = 3 then 1 else 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let SL_in_S2 : Subgroup (dyadicThreeS2 F hq4) :=
    (slTwoSubgroup F).subgroupOf (dyadicThreeS2 F hq4)
  have hdet_surj : Function.Surjective (dyadicThreeDetSignHom F hq4) := by
    intro g
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 (Multiplicative.toAdd g) with h0 | h1
    · refine ⟨1, ?_⟩; rw [map_one]
      exact (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).symm
    · refine ⟨dyadicThreeY F hq4, ?_⟩
      rw [dyadicThreeDetSignHom_Y F hq4]
      exact (Multiplicative.toAdd.injective h1).symm
  have hidx_S2 : (dyadicThreeS2 F hq4).index = 2 := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective (dyadicThreeDetSignHom F hq4) hdet_surj
    rw [Subgroup.index_eq_card]
    change Nat.card (Matrix.GeneralLinearGroup (Fin 2) F ⧸ (dyadicThreeDetSignHom F hq4).ker) = 2
    rw [Nat.card_congr heq.toEquiv, natCard_cyclicGrp]
  have hcard_S2 : Nat.card (dyadicThreeS2 F hq4) * 2 =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) := by
    calc Nat.card (dyadicThreeS2 F hq4) * 2
        = Nat.card (dyadicThreeS2 F hq4) * (dyadicThreeS2 F hq4).index := by rw [hidx_S2]
      _ = Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) := Subgroup.card_mul_index _
  have hcard_SL : Nat.card (slTwoSubgroup F) * (Fintype.card F - 1) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) := by
    have hdet2_surj :
        Function.Surjective (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)) := by
      intro u; refine ⟨glDiagUnits ![u, 1], Units.ext ?_⟩
      change Matrix.det (glDiagUnits ![u, 1]).1 = u.1
      rw [glDiagUnits_val, Matrix.det_diagonal, Fin.prod_univ_two]; simp
    have heq := QuotientGroup.quotientKerEquivOfSurjective
      (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)) hdet2_surj
    have hidx : (slTwoSubgroup F).index = Fintype.card F - 1 := by
      rw [Subgroup.index_eq_card, slTwoSubgroup_eq_ker, Nat.card_congr heq.toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_units]
    rw [← hidx, Subgroup.card_mul_index]
  have hSL_eq_card : Nat.card SL_in_S2 = Nat.card (slTwoSubgroup F) := by
    let e : slTwoSubgroup F ≃ SL_in_S2 :=
      { toFun := fun g ↦ ⟨⟨g.1, slTwo_le_dyadicThreeS2 F hq4 g.2⟩, g.2⟩
        invFun := fun g ↦ ⟨g.1.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr e).symm
  have hidx_eq : SL_in_S2.index = (Fintype.card F - 1) / 2 := by
    have hmul : Nat.card (slTwoSubgroup F) * (SL_in_S2.index * 2) =
        Nat.card (slTwoSubgroup F) * (Fintype.card F - 1) := by
      calc Nat.card (slTwoSubgroup F) * (SL_in_S2.index * 2)
          = (Nat.card SL_in_S2 * SL_in_S2.index) * 2 := by rw [← mul_assoc, hSL_eq_card]
        _ = Nat.card (dyadicThreeS2 F hq4) * 2 := by rw [Subgroup.card_mul_index]
        _ = Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) := hcard_S2
        _ = Nat.card (slTwoSubgroup F) * (Fintype.card F - 1) := hcard_SL.symm
    have h1 := Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
    omega
  have hcop : Nat.Coprime SL_in_S2.index 2 := by
    rw [hidx_eq, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    rintro ⟨a, ha⟩; rcases hq4 with ⟨c, hc⟩; omega
  have hinj_ring := cohomologyRingMap_subtype_injective_of_coprime 2 SL_in_S2 hcop
  have hinj_n : Function.Injective (groupCohomology.map
      (A := Rep.trivial (ZMod 2) (dyadicThreeS2 F hq4) (ZMod 2)) SL_in_S2.subtype
      (𝟙 (Rep.trivial (ZMod 2) SL_in_S2 (ZMod 2))) n).hom := fun a b hab ↦ by
    have hring : groupCohomology.cohomologyRingMap (k := ZMod 2) SL_in_S2.subtype
        (DirectSum.of (fun k ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (dyadicThreeS2 F hq4) (ZMod 2)) k : Type)) n a) =
        groupCohomology.cohomologyRingMap (k := ZMod 2) SL_in_S2.subtype
        (DirectSum.of (fun k ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (dyadicThreeS2 F hq4) (ZMod 2)) k : Type)) n b) := by
      rw [groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of, hab]
    exact DirectSum.of_injective n (hinj_ring hring)
  have hfin_SL : Module.Finite (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) SL_in_S2 (ZMod 2)) n : Type) :=
    finite_groupCohomology_zmod2 n
  have hle1 := LinearMap.finrank_le_finrank_of_injective hinj_n
  let eSL : slTwoSubgroup F ≃* SL_in_S2 :=
    { toFun := fun g ↦ ⟨⟨g.1, slTwo_le_dyadicThreeS2 F hq4 g.2⟩, g.2⟩
      invFun := fun g ↦ ⟨g.1.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hiso : (groupCohomology (Rep.trivial (ZMod 2) SL_in_S2 (ZMod 2)) n : Type) ≃ₗ[ZMod 2]
      (groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) n : Type) :=
    (groupCohomology.mapIso eSL (LinearEquiv.refl (ZMod 2) (ZMod 2))
      (fun _ ↦ rfl) n).symm.toLinearEquiv
  rw [hiso.finrank_eq] at hle1
  exact le_trans hle1 (finrank_slTwo_cohomology_le F hq4 n)

private lemma finrank_le_add_of_exact (S : ShortComplex (ModuleCat (ZMod 2))) (hS : S.Exact)
    [Module.Finite (ZMod 2) S.X₁] [Module.Finite (ZMod 2) S.X₂]
    [Module.Finite (ZMod 2) S.X₃] :
    Module.finrank (ZMod 2) S.X₂ ≤
      Module.finrank (ZMod 2) S.X₁ + Module.finrank (ZMod 2) S.X₃ := by
  have hker_eq : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    hS.moduleCat_range_eq_ker
  have hrk := LinearMap.finrank_range_add_finrank_ker S.g.hom
  rw [← hker_eq] at hrk
  have h1 : Module.finrank (ZMod 2) (LinearMap.range S.f.hom) ≤ Module.finrank (ZMod 2) S.X₁ :=
    LinearMap.finrank_range_le S.f.hom
  have h2 : Module.finrank (ZMod 2) (LinearMap.range S.g.hom) ≤ Module.finrank (ZMod 2) S.X₃ :=
    Submodule.finrank_le _
  omega

/-- **All-Degree Rank-2 Dimension Upper Bound**:
`dim_{𝔽₂} H^n(GL_2(F); 𝔽₂) ≤ n / 4 + 1 + (if 3 ≤ n then (n - 3) / 4 + 1 else 0)` for EVERY `n : ℕ`
when `4 ∣ |F| + 1`! -/
theorem finrank_glTwo_cohomology_le (hq4 : 4 ∣ Fintype.card F + 1) (n : ℕ) :
    Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) n :
          Type) ≤
      n / 4 + 1 + if 3 ≤ n then (n - 3) / 4 + 1 else 0 := by
  let G := Matrix.GeneralLinearGroup (Fin 2) F
  let S2 := dyadicThreeS2 F hq4
  let T := Rep.trivial (ZMod 2) G (ZMod 2)
  let TS := Rep.trivial (ZMod 2) S2 (ZMod 2)
  let C := Rep.coind S2.subtype TS
  let y := dyadicThreeY F hq4
  have hy_not : y ∉ S2 := fun hmem ↦ by
    change dyadicThreeDetSignHom F hq4 y = 1 at hmem
    rw [dyadicThreeDetSignHom_Y F hq4] at hmem
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hmem)
  have hy_sq : y * y = 1 := by rw [← sq]; exact dyadicThreeY_sq F hq4
  have hS2_dichot : ∀ g : G, g ∈ S2 ∨ g * y ∈ S2 := fun g ↦ by
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (Multiplicative.toAdd (dyadicThreeDetSignHom F hq4 g)) with h0 | h1
    · left; change dyadicThreeDetSignHom F hq4 g = 1
      exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
    · right; change dyadicThreeDetSignHom F hq4 (g * y) = 1
      rw [map_mul, dyadicThreeDetSignHom_Y F hq4]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_one, h1]; rfl
  have hS2_normal : ∀ (g h : G), h ∈ S2 → g * h * g⁻¹ ∈ S2 := fun g h hh ↦ by
    change dyadicThreeDetSignHom F hq4 (g * h * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show dyadicThreeDetSignHom F hq4 h = 1 from hh,
      mul_one, mul_inv_cancel]
  have hS2_left : ∀ g : G, g ∉ S2 → y * g ∈ S2 := fun g hg ↦ by
    have hgy := (hS2_dichot g).resolve_left hg
    have hnorm := hS2_normal y (g * y) hgy
    have heq : y * (g * y) * y⁻¹ = y * g := by
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    rwa [heq] at hnorm
  -- Construct the index-2 short exact sequence `0 → T —ι→ Coind_{S2}^{G}(TS) —π→ T → 0`:
  let ι : T ⟶ C := Rep.ofHom
    { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  let π : C ⟶ T := Rep.ofHom
    { toFun := fun f ↦ f.1 1 + f.1 y
      map_add' := fun f₁ f₂ ↦ by
        change (f₁.1 1 + f₂.1 1) + (f₁.1 y + f₂.1 y) = (f₁.1 1 + f₁.1 y) + (f₂.1 1 + f₂.1 y); abel
      map_smul' := fun c f ↦ by
        change c • f.1 1 + c • f.1 y = c • (f.1 1 + f.1 y); rw [smul_add]
      isIntertwining' := fun h ↦ LinearMap.ext fun f ↦ by
        change f.1 (1 * h) + f.1 (y * h) = f.1 1 + f.1 y
        by_cases hh : h ∈ S2
        · have h1 : f.1 (1 * h) = f.1 1 := by
            have h2 : f.1 (h * 1) = f.1 1 := f.2 ⟨h, hh⟩ 1
            rw [mul_one] at h2; rw [one_mul]; exact h2
          have hyh : y * h * y⁻¹ ∈ S2 := hS2_normal y h hh
          have h2 : f.1 (y * h) = f.1 y := by
            have heq : y * h = (y * h * y⁻¹) * y := by rw [mul_assoc, inv_mul_cancel, mul_one]
            have h3 : f.1 ((y * h * y⁻¹) * y) = f.1 y := f.2 ⟨y * h * y⁻¹, hyh⟩ y
            rw [heq]; exact h3
          rw [h1, h2]
        · have hhy : h * y ∈ S2 := (hS2_dichot h).resolve_left hh
          have hyh : y * h ∈ S2 := hS2_left h hh
          have h1 : f.1 (1 * h) = f.1 y := by
            have heq : 1 * h = (h * y) * y := by rw [one_mul, mul_assoc, hy_sq, mul_one]
            have h3 : f.1 ((h * y) * y) = f.1 y := f.2 ⟨h * y, hhy⟩ y
            rw [heq]; exact h3
          have h2 : f.1 (y * h) = f.1 1 := by
            have h3 : f.1 ((y * h) * 1) = f.1 1 := f.2 ⟨y * h, hyh⟩ 1
            rw [mul_one] at h3; exact h3
          rw [h1, h2, add_comm] }
  have hcomp : ι ≫ π = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change c + c = 0
    exact CharTwo.add_self_eq_zero c
  let X : ShortComplex (Rep (ZMod 2) G) := ShortComplex.mk ι π hcomp
  have hX : X.ShortExact :=
    { exact := by
        apply (forget₂ (Rep (ZMod 2) G) (ModuleCat (ZMod 2))).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        ext f
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨c, rfl⟩
          exact ConcreteCategory.congr_hom hcomp c
        · intro hf
          change f.1 1 + f.1 y = 0 at hf
          have hfy : f.1 y = f.1 1 := by
            have h := congrArg (· + f.1 y) hf
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h
            exact h.symm
          refine ⟨f.1 1, Subtype.ext (funext fun g ↦ ?_)⟩
          change f.1 1 = f.1 g
          by_cases hg : g ∈ S2
          · have h1 : f.1 (g * 1) = f.1 1 := f.2 ⟨g, hg⟩ 1
            rw [mul_one] at h1; exact h1.symm
          · have hgy : g * y ∈ S2 := (hS2_dichot g).resolve_left hg
            have heq : g = (g * y) * y := by rw [mul_assoc, hy_sq, mul_one]
            have h2 : f.1 ((g * y) * y) = f.1 y := f.2 ⟨g * y, hgy⟩ y
            rw [heq, h2, hfy]
      mono_f := (Rep.mono_iff_injective ι).mpr fun a b hab ↦
        congrFun (congrArg Subtype.val hab) 1
      epi_g := (Rep.epi_iff_surjective π).mpr fun c ↦ by
        classical
        let f₀ : C.V := ⟨fun g ↦ if g ∈ S2 then c else 0, fun s g ↦ by
          change (if s.1 * g ∈ S2 then c else 0) = if g ∈ S2 then c else 0
          simp [S2.mul_mem_cancel_left s.2]⟩
        refine ⟨f₀, ?_⟩
        change (if (1 : G) ∈ S2 then c else 0) + (if y ∈ S2 then c else 0) = c
        rw [ite_eq_left S2.one_mem, ite_eq_right hy_not, add_zero] }
  -- Induct on `n` using `mapShortComplex₁_exact` and `coindIso`!
  induction n with
  | zero =>
    have hiso : (groupCohomology T 0 : Type) ≃ₗ[ZMod 2] ZMod 2 :=
      (groupCohomology.H0IsoOfIsTrivial T).toLinearEquiv
    rw [hiso.finrank_eq, Module.finrank_self]
    omega
  | succ n ih =>
    have hex := groupCohomology.mapShortComplex₁_exact hX (rfl : n + 1 = n + 1)
    have hfin1 : Module.Finite (ZMod 2) ((groupCohomology.mapShortComplex₁ hX rfl).X₁ : Type) :=
      finite_groupCohomology_zmod2 n
    have hfin2 : Module.Finite (ZMod 2) ((groupCohomology.mapShortComplex₁ hX rfl).X₂ : Type) :=
      finite_groupCohomology_zmod2 (n + 1)
    have hfinTS : Module.Finite (ZMod 2) (groupCohomology TS (n + 1) : Type) :=
      finite_groupCohomology_zmod2 (n + 1)
    have hshapiro : (groupCohomology C (n + 1) : Type) ≃ₗ[ZMod 2]
        (groupCohomology TS (n + 1) : Type) :=
      (groupCohomology.coindIso TS (n + 1)).toLinearEquiv
    have hfin3 : Module.Finite (ZMod 2) ((groupCohomology.mapShortComplex₁ hX rfl).X₃ : Type) :=
      Module.Finite.equiv hshapiro.symm
    have hstep := finrank_le_add_of_exact (groupCohomology.mapShortComplex₁ hX rfl) hex
    change Module.finrank (ZMod 2) (groupCohomology T (n + 1) : Type) ≤
      Module.finrank (ZMod 2) (groupCohomology T n : Type) +
        Module.finrank (ZMod 2) (groupCohomology C (n + 1) : Type) at hstep
    rw [hshapiro.finrank_eq] at hstep
    dsimp only [T, TS, G, S2] at hstep
    have hS2 := finrank_S2_cohomology_le F hq4 (n + 1)
    split_ifs at hS2 ih ⊢ <;> omega

end GLTwoUpperBound

/-! ### 2. Lower Bound, Exact `E_2`-Detection, and Rank-`2` Ring Isomorphism -/

section GLTwoIsomorphism

variable (F : Type) [Field F] [Fintype F]

private lemma ring_pow_homogeneous {G : Type} [Group G]
    (x : groupCohomology.CohomologyRing (ZMod 2) G) (d k : ℕ)
    (hx : ∀ m, m ≠ d → x m = 0) :
    ∀ m, m ≠ k * d → (x ^ k) m = 0 := by
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero]
    change DirectSum.of (fun r ↦ (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) r : Type))
      0 _ m = 0
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | succ k ih =>
    intro m hm
    have hx_of : x = DirectSum.of (fun r ↦
        (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) r : Type)) d (x d) := by
      ext r
      by_cases hrd : r = d
      · subst hrd; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hrd, hx r hrd]
    have hxk_of : x ^ k = DirectSum.of (fun r ↦
        (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) r : Type))
        (k * d) ((x ^ k) (k * d)) := by
      ext r
      by_cases hrk : r = k * d
      · subst hrk; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hrk, ih r hrk]
    rw [pow_succ, hxk_of, hx_of, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by
      have : (k + 1) * d = k * d + d := by ring
      omega)

private lemma ring_mul_homogeneous {G : Type} [Group G]
    (x y : groupCohomology.CohomologyRing (ZMod 2) G) (dx dy : ℕ)
    (hx : ∀ m, m ≠ dx → x m = 0) (hy : ∀ m, m ≠ dy → y m = 0) :
    ∀ m, m ≠ dx + dy → (x * y) m = 0 := by
  intro m hm
  have hx_of : x = DirectSum.of (fun r ↦
      (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) r : Type)) dx (x dx) := by
    ext r
    by_cases h : r = dx
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, hx r h]
  have hy_of : y = DirectSum.of (fun r ↦
      (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) r : Type)) dy (y dy) := by
    ext r
    by_cases h : r = dy
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, hy r h]
  rw [hx_of, hy_of, DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_ne _ _ _ hm

private lemma dyadicTwo_esymm_eval (hq4 : 4 ∣ Fintype.card F + 1) :
    let e2 := elemAbelianTwoCohomologyRingEquiv 2
    let res2 := e2.symm.toAlgHom.comp
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2))
    res2 (dyadicThreeEGen F hq4 2 0) = esymmExt 2 1 ∧
      res2 (dyadicThreeEGen F hq4 2 1) = esymmExt 2 1 * esymmExt 2 2 ∧
      res2 (dyadicThreeCGen F hq4 2 1) = (esymmExt 2 2) ^ 2 := by
  intro e2 res2
  have he21 : esymmExt 2 1 =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) + MvPolynomial.X 1 := by
    rw [esymmExt_eq, MvPolynomial.esymm]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hc⟩
        rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
        fin_cases a <;> simp
      · rintro (rfl | rfl) <;> exact ⟨Finset.subset_univ _, by decide⟩
    rw [hcard, Finset.sum_pair (by decide), Finset.prod_singleton, Finset.prod_singleton]
  have he22 : esymmExt 2 2 =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) * MvPolynomial.X 1 := by
    rw [esymmExt_eq, MvPolynomial.esymm]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · intro ⟨_, hc⟩; exact Finset.eq_univ_of_card s (by simpa using hc)
      · rintro rfl; exact ⟨Finset.subset_univ _, by decide⟩
    rw [hcard, Finset.sum_singleton, Fin.prod_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · change e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeElemTwoHom F hq4 2) (dyadicThreeEGen F hq4 2 0)) = _
    rw [dyadicThreeEGen_res_elemTwo, dyadicOddQToElemTwo_dyadicE, Fin.sum_univ_two, he21]
    simp
  · change e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeElemTwoHom F hq4 2) (dyadicThreeEGen F hq4 2 1)) = _
    rw [dyadicThreeEGen_res_elemTwo, dyadicOddQToElemTwo_dyadicE, Fin.sum_univ_two, he21, he22]
    have h0 : (Finset.univ.erase (0 : Fin 2)).powersetCard 1 = {{1}} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 2)).powersetCard 1 = {{0}} := by decide
    rw [Fin.val_one, h0, h1, Finset.sum_singleton, Finset.sum_singleton, Finset.prod_singleton,
      Finset.prod_singleton]
    ring
  · change e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeElemTwoHom F hq4 2) (dyadicThreeCGen F hq4 2 1)) = _
    rw [dyadicThreeCGen_res_elemTwo, dyadicOddQToElemTwo_dyadicC, Fin.val_one]

/-- **Rank-2 Elementary Abelian `E_2`-Detection (`4 ∣ q + 1`)**:
restriction `H^*(GL_2(F); 𝔽₂) → H^*(E_2; 𝔽₂)` is INJECTIVE, and its image in every degree `d`
is spanned by `{e_1^{d-4k} c_2^k, e_1^{d-3-4k} e_2 c_2^k}`! -/
theorem dyadicThreeElemTwo_detection_two_and_range (hq4 : 4 ∣ Fintype.card F + 1) (d : ℕ) :
    let resD : (groupCohomology (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F)
        (ZMod 2)) d : Type) →ₗ[ZMod 2]
        MvPolynomial (Fin 2) (ZMod 2) :=
      ((elemAbelianTwoCohomologyRingEquiv 2).symm.toLinearEquiv.toLinearMap.comp
        (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicThreeElemTwoHom F hq4 2)).toLinearMap).comp
        (DirectSum.lof (ZMod 2) ℕ (fun k ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) k : Type)) d)
    Function.Injective resD ∧
      ∀ x, resD x ∈ Set.range (dyadicOddQToElemTwo 2) := by
  intro resD
  let G := Matrix.GeneralLinearGroup (Fin 2) F
  let e1 := dyadicThreeEGen F hq4 2 0
  let e2 := dyadicThreeEGen F hq4 2 1
  let c2 := dyadicThreeCGen F hq4 2 1
  let evSym : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) :=
    MvPolynomial.aeval fun k : Fin 2 ↦ esymmExt 2 (k.val + 1)
  have hev_inj : Function.Injective evSym := fun p q hpq ↦ by
    apply MvPolynomial.esymmAlgHom_fin_injective (ZMod 2) (le_refl 2)
    apply Subtype.ext
    simpa only [MvPolynomial.esymmAlgHom_apply, evSym, esymmExt_eq] using hpq
  let Idx := Fin (d / 4 + 1) ⊕ Fin (if 3 ≤ d then (d - 3) / 4 + 1 else 0)
  let dimD : ℕ := d / 4 + 1 + if 3 ≤ d then (d - 3) / 4 + 1 else 0
  have hcard_idx : Fintype.card Idx = dimD := by
    simp [Idx, dimD]
  let ringElem : Idx → groupCohomology.CohomologyRing (ZMod 2) G
    | Sum.inl k => e1 ^ (d - 4 * k.val) * c2 ^ k.val
    | Sum.inr k => e1 ^ (d - 3 - 4 * k.val) * e2 * c2 ^ k.val
  let algElem : Idx → DyadicOddQAlg 2
    | Sum.inl k => dyadicE 2 0 ^ (d - 4 * k.val) * dyadicC 2 1 ^ k.val
    | Sum.inr k => dyadicE 2 0 ^ (d - 3 - 4 * k.val) * dyadicE 2 1 * dyadicC 2 1 ^ k.val
  let monExp : Idx → (Fin 2 →₀ ℕ)
    | Sum.inl k => Finsupp.single 0 (d - 4 * k.val) + Finsupp.single 1 (2 * k.val)
    | Sum.inr k => Finsupp.single 0 (d - 2 - 4 * k.val) + Finsupp.single 1 (2 * k.val + 1)
  have hmon_inj : Function.Injective monExp := by
    rintro (k₁ | k₁) (k₂ | k₂) h
    · have h1 := DFunLike.congr_fun h 1
      simp only [monExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have h1 := DFunLike.congr_fun h 1
      simp only [monExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
      omega
    · have h1 := DFunLike.congr_fun h 1
      simp only [monExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
      omega
    · have h1 := DFunLike.congr_fun h 1
      simp only [monExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
      exact congrArg Sum.inr (Fin.ext (by omega))
  -- Each `ringElem i` is homogeneous of degree `d`!
  have hhom : ∀ i : Idx, ∀ m, m ≠ d → ringElem i m = 0 := by
    rintro (k | k) m hm
    · have hk := k.isLt
      have hdeg : (d - 4 * k.val) * 1 + k.val * 4 = d := by omega
      exact ring_mul_homogeneous _ _ ((d - 4 * k.val) * 1) (k.val * 4)
        (ring_pow_homogeneous e1 1 (d - 4 * k.val) (dyadicThreeEGen_deg F hq4 2 0))
        (ring_pow_homogeneous c2 4 k.val (dyadicThreeCGen_deg F hq4 2 1))
        m (by omega)
    · have hd3 : 3 ≤ d := by
        by_contra hlt
        exact Nat.not_lt_zero k.val (lt_of_lt_of_eq k.isLt (ite_eq_right hlt))
      have hk : k.val < (d - 3) / 4 + 1 := lt_of_lt_of_eq k.isLt (ite_eq_left hd3)
      have hdeg : ((d - 3 - 4 * k.val) * 1 + 3) + k.val * 4 = d := by omega
      exact ring_mul_homogeneous _ _ ((d - 3 - 4 * k.val) * 1 + 3) (k.val * 4)
        (ring_mul_homogeneous _ _ ((d - 3 - 4 * k.val) * 1) 3
          (ring_pow_homogeneous e1 1 (d - 3 - 4 * k.val) (dyadicThreeEGen_deg F hq4 2 0))
          (dyadicThreeEGen_deg F hq4 2 1))
        (ring_pow_homogeneous c2 4 k.val (dyadicThreeCGen_deg F hq4 2 1))
        m (by omega)
  let b : Idx → groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) d := fun i ↦ ringElem i d
  have hb_of : ∀ i : Idx, DirectSum.of (fun k ↦
      (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) k : Type)) d (b i) = ringElem i :=
    fun i ↦ by
      ext m
      by_cases hmd : m = d
      · subst hmd; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hmd, hhom i m hmd]
  have hres_alg : ∀ i : Idx, resD (b i) = dyadicOddQToElemTwo 2 (algElem i) := by
    intro i
    change (elemAbelianTwoCohomologyRingEquiv 2).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2)
        (DirectSum.of _ d (b i))) = _
    rw [hb_of i]
    rcases i with k | k
    · simp only [ringElem, algElem, e1, c2, map_mul, map_pow, dyadicThreeEGen_res_elemTwo,
        dyadicThreeCGen_res_elemTwo]
    · simp only [ringElem, algElem, e1, e2, c2, map_mul, map_pow, dyadicThreeEGen_res_elemTwo,
        dyadicThreeCGen_res_elemTwo]
  have hres_mon : ∀ i : Idx, resD (b i) = evSym (MvPolynomial.monomial (monExp i) 1) := by
    intro i
    obtain ⟨he1, he2, hc2⟩ := dyadicTwo_esymm_eval F hq4
    change (elemAbelianTwoCohomologyRingEquiv 2).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2)
        (DirectSum.of _ d (b i))) = _
    rw [hb_of i]
    have hmon_eq : ∀ a₁ a₂ : ℕ,
        evSym (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a₁ + Finsupp.single 1 a₂) 1) =
        esymmExt 2 1 ^ a₁ * esymmExt 2 2 ^ a₂ := fun a₁ a₂ ↦ by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp only [evSym, MvPolynomial.aeval_X, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
        Fin.val_zero, Fin.val_one]
    rcases i with k | k
    · rw [hmon_eq]
      simp only [ringElem, map_mul, map_pow]
      rw [show (elemAbelianTwoCohomologyRingEquiv 2).symm
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) e1) =
          esymmExt 2 1 from he1,
        show (elemAbelianTwoCohomologyRingEquiv 2).symm
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) c2) =
          esymmExt 2 2 ^ 2 from hc2, ← pow_mul, mul_comm 2 k.val]
    · have hd3 : 3 ≤ d := by
        by_contra hlt
        exact Nat.not_lt_zero k.val (lt_of_lt_of_eq k.isLt (ite_eq_right hlt))
      have hk : k.val < (d - 3) / 4 + 1 := lt_of_lt_of_eq k.isLt (ite_eq_left hd3)
      rw [hmon_eq]
      simp only [ringElem, map_mul, map_pow]
      rw [show (elemAbelianTwoCohomologyRingEquiv 2).symm
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) e1) =
          esymmExt 2 1 from he1,
        show (elemAbelianTwoCohomologyRingEquiv 2).symm
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) e2) =
          esymmExt 2 1 * esymmExt 2 2 from he2,
        show (elemAbelianTwoCohomologyRingEquiv 2).symm
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) c2) =
          esymmExt 2 2 ^ 2 from hc2]
      have h1 : d - 3 - 4 * k.val + 1 = d - 2 - 4 * k.val := by omega
      calc esymmExt 2 1 ^ (d - 3 - 4 * k.val) * (esymmExt 2 1 * esymmExt 2 2) *
            (esymmExt 2 2 ^ 2) ^ k.val
          = esymmExt 2 1 ^ (d - 3 - 4 * k.val + 1) * esymmExt 2 2 ^ (2 * k.val + 1) := by
              rw [← pow_mul, pow_succ, pow_succ]; ring
        _ = esymmExt 2 1 ^ (d - 2 - 4 * k.val) * esymmExt 2 2 ^ (2 * k.val + 1) := by rw [h1]
  -- Linear independence of `resD ∘ b`!
  have hli : LinearIndependent (ZMod 2) (fun i : Idx ↦ resD (b i)) := by
    have hli_mon : LinearIndependent (ZMod 2)
        (fun i : Idx ↦ (MvPolynomial.monomial (monExp i) (1 : ZMod 2) :
          MvPolynomial (Fin 2) (ZMod 2))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (monExp i)) hc
      rw [MvPolynomial.coeff_sum, show (0 : MvPolynomial (Fin 2) (ZMod 2)).coeff (monExp i) = 0
        from rfl] at hcoeff
      have hterm : ∀ j ∈ (Finset.univ : Finset Idx),
          (c j • MvPolynomial.monomial (monExp j) (1 : ZMod 2)).coeff (monExp i) =
            if j = i then c i else 0 := fun j _ ↦ by
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp
        · rw [ite_eq_right hji, ite_eq_right (fun h ↦ hji (hmon_inj h)), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ i,
        ite_eq_left (Finset.mem_univ i)] at hcoeff
      exact hcoeff
    have hmap := hli_mon.map' evSym.toLinearMap (LinearMap.ker_eq_bot.mpr hev_inj)
    simpa [Function.comp_def, hres_mon] using hmap
  -- Match dimensions via `finrank_glTwo_cohomology_le`:
  have hfinH : Module.Finite (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) d : Type) :=
    finite_groupCohomology_zmod2 d
  have hfinR : Module.Finite (ZMod 2) (LinearMap.range resD) :=
    Module.Finite.of_surjective resD.rangeRestrict fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hli_range : LinearIndependent (ZMod 2)
      (fun i : Idx ↦ (⟨resD (b i), ⟨b i, rfl⟩⟩ : LinearMap.range resD)) :=
    LinearIndependent.of_comp (LinearMap.range resD).subtype hli
  have hcard_le : dimD ≤ Module.finrank (ZMod 2) (LinearMap.range resD) := by
    rw [← hcard_idx]
    exact hli_range.fintype_card_le_finrank
  have hrk := LinearMap.finrank_range_add_finrank_ker resD
  have hupper : Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) d : Type) ≤ dimD :=
    finrank_glTwo_cohomology_le F hq4 d
  dsimp only [G, dimD] at hcard_le hrk hupper
  have hker0 : Module.finrank (ZMod 2) (LinearMap.ker resD) = 0 := by omega
  have hker_bot : LinearMap.ker resD = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  have hinj : Function.Injective resD := LinearMap.ker_eq_bot.mp hker_bot
  refine ⟨hinj, ?_⟩
  have hspan_top : Submodule.span (ZMod 2)
      (Set.range (fun i : Idx ↦ (⟨resD (b i), ⟨b i, rfl⟩⟩ : LinearMap.range resD))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_range, hcard_idx]
    dsimp only [dimD]; omega
  intro x
  have hmem : (⟨resD x, ⟨x, rfl⟩⟩ : LinearMap.range resD) ∈
      Submodule.span (ZMod 2)
        (Set.range (fun i : Idx ↦ (⟨resD (b i), ⟨b i, rfl⟩⟩ : LinearMap.range resD))) := by
    rw [hspan_top]; trivial
  have hspan_img : resD x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Idx ↦ resD (b i))) := by
    have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.range resD).subtype hmem
    rw [← Set.range_comp] at h1
    exact h1
  have hsub : Submodule.span (ZMod 2) (Set.range (fun i : Idx ↦ resD (b i))) ≤
      LinearMap.range (dyadicOddQToElemTwo 2).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨algElem i, (hres_alg i).symm⟩
  exact hsub hspan_img

/-- **Rank-2 Elementary Abelian `E_2`-Detection (`4 ∣ q + 1`)**:
the full cohomology ring restriction `H^*(GL_2(F); 𝔽₂) → H^*(E_2; 𝔽₂)` is INJECTIVE! -/
theorem dyadicThreeElemTwo_detection_two (hq4 : 4 ∣ Fintype.card F + 1) :
    Function.Injective
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext d
  have hxd : (elemAbelianTwoCohomologyRingEquiv 2).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2)
        (DirectSum.of (fun k ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) k : Type))
          d (x d))) = 0 := by
    have hd_zero : (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (dyadicThreeElemTwoHom F hq4 2) x) d = 0 := by rw [hx]; rfl
    have hcomp : ∀ u : groupCohomology.CohomologyRing (ZMod 2)
          (Matrix.GeneralLinearGroup (Fin 2) F),
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) u) d =
        groupCohomology.map (dyadicThreeElemTwoHom F hq4 2)
          (𝟙 (Rep.trivial (ZMod 2) (ElemAbelianTwo 2) (ZMod 2))) d (u d) := fun u ↦ by
      refine DirectSum.induction_on u ?_ (fun k c ↦ ?_) (fun a b ha hb ↦ ?_)
      · simp
      · rw [groupCohomology.cohomologyRingMap_of]
        by_cases hkd : k = d
        · subst hkd; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkd),
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkd), map_zero]
      · simp [ha, hb]
    rw [hcomp x] at hd_zero
    rw [groupCohomology.cohomologyRingMap_of, hd_zero, map_zero, map_zero]
  exact (dyadicThreeElemTwo_detection_two_and_range F hq4 d).1
    (hxd.trans (map_zero _).symm)

private def dyadicThreeTwoInvMap (hq4 : 4 ∣ Fintype.card F + 1) :
    DyadicOddQAlg 2 →ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) :=
  let e2 := elemAbelianTwoCohomologyRingEquiv 2
  let res2 : groupCohomology.CohomologyRing (ZMod 2)
        (Matrix.GeneralLinearGroup (Fin 2) F) →ₐ[ZMod 2]
      MvPolynomial (Fin 2) (ZMod 2) :=
    e2.symm.toAlgHom.comp
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2))
  have hres2_inj : Function.Injective res2 :=
    e2.symm.injective.comp (dyadicThreeElemTwo_detection_two F hq4)
  have hrel : ∀ k : Fin 2,
      (dyadicThreeEGen F hq4 2 k) ^ 2 =
        strictPairSum 2 (2 * k.val + 1) (dyadicSeqExt 2 (dyadicThreeCGen F hq4 2)) := fun k ↦ by
    apply hres2_inj
    have hL : res2 ((dyadicThreeEGen F hq4 2 k) ^ 2) =
        dyadicOddQToElemTwo 2 ((dyadicE 2 k) ^ 2) := by
      rw [map_pow, map_pow]; exact congrArg (· ^ 2) (dyadicThreeEGen_res_elemTwo F hq4 2 k)
    have hR : res2 (strictPairSum 2 (2 * k.val + 1) (dyadicSeqExt 2 (dyadicThreeCGen F hq4 2))) =
        dyadicOddQToElemTwo 2 (strictPairSum 2 (2 * k.val + 1) (dyadicCExt 2)) := by
      rw [strictPairSum_eq, strictPairSum_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, map_mul]
      have hseq : ∀ t : ℕ, res2 (dyadicSeqExt 2 (dyadicThreeCGen F hq4 2) t) =
          dyadicOddQToElemTwo 2 (dyadicCExt 2 t) := fun t ↦ by
        cases t with
        | zero => simp [dyadicSeqExt_zero, dyadicCExt_zero]
        | succ j =>
          rw [dyadicSeqExt_succ, dyadicCExt_succ]
          by_cases hj : j < 2
          · rw [dite_eq_left hj, dite_eq_left hj]
            exact dyadicThreeCGen_res_elemTwo F hq4 2 ⟨j, hj⟩
          · rw [dite_eq_right hj, dite_eq_right hj, map_zero, map_zero]
      rw [hseq, hseq]
    rw [hL, hR, dyadicE_sq]
  let C := Subalgebra.center (ZMod 2)
    (groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F))
  have hcomm_all : ∀ a : groupCohomology.CohomologyRing (ZMod 2)
      (Matrix.GeneralLinearGroup (Fin 2) F), a ∈ C := fun a ↦
    Subalgebra.mem_center_iff.mpr fun z ↦ hres2_inj (by rw [map_mul, map_mul, mul_comm])
  let cCenter : Fin 2 → C := fun k ↦ ⟨dyadicThreeCGen F hq4 2 k, hcomm_all _⟩
  let eCenter : Fin 2 → C := fun k ↦ ⟨dyadicThreeEGen F hq4 2 k, hcomm_all _⟩
  have hrelC : ∀ k : Fin 2,
      (eCenter k) ^ 2 = strictPairSum 2 (2 * k.val + 1) (dyadicSeqExt 2 cCenter) := fun k ↦ by
    apply Subtype.ext
    change (dyadicThreeEGen F hq4 2 k) ^ 2 =
      ((strictPairSum 2 (2 * k.val + 1) (dyadicSeqExt 2 cCenter) : C) :
        groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F))
    rw [hrel k, strictPairSum_eq, strictPairSum_eq, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Subalgebra.coe_mul]
    have hseq : ∀ t : ℕ, ((dyadicSeqExt 2 cCenter t : C) :
        groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F)) =
        dyadicSeqExt 2 (dyadicThreeCGen F hq4 2) t := fun t ↦ by
      cases t with
      | zero => rw [dyadicSeqExt_zero, dyadicSeqExt_zero]; rfl
      | succ j =>
        rw [dyadicSeqExt_succ, dyadicSeqExt_succ]
        by_cases hj : j < 2
        · rw [dite_eq_left hj, dite_eq_left hj]
        · rw [dite_eq_right hj, dite_eq_right hj]; rfl
    rw [hseq, hseq]
  (Subalgebra.val C).comp (dyadicOddQLift 2 cCenter eCenter hrelC)

private lemma res2_comp_dyadicThreeTwoInvMap (hq4 : 4 ∣ Fintype.card F + 1) :
    ((elemAbelianTwoCohomologyRingEquiv 2).symm.toAlgHom.comp
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2))).comp
        (dyadicThreeTwoInvMap F hq4) =
      dyadicOddQToElemTwo 2 := by
  apply dyadicOddQAlg_hom_ext
  · intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    unfold dyadicThreeTwoInvMap
    rw [AlgHom.comp_apply, dyadicOddQLift_dyadicC]
    exact dyadicThreeCGen_res_elemTwo F hq4 2 k
  · intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    unfold dyadicThreeTwoInvMap
    rw [AlgHom.comp_apply, dyadicOddQLift_dyadicE]
    exact dyadicThreeEGen_res_elemTwo F hq4 2 k

private lemma dyadicThreeTwoInvMap_bijective (hq4 : 4 ∣ Fintype.card F + 1) :
    Function.Bijective (dyadicThreeTwoInvMap F hq4) := by
  let res2 : groupCohomology.CohomologyRing (ZMod 2)
        (Matrix.GeneralLinearGroup (Fin 2) F) →ₐ[ZMod 2]
      MvPolynomial (Fin 2) (ZMod 2) :=
    (elemAbelianTwoCohomologyRingEquiv 2).symm.toAlgHom.comp
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2))
  have hres2_inj : Function.Injective res2 :=
    (elemAbelianTwoCohomologyRingEquiv 2).symm.injective.comp
      (dyadicThreeElemTwo_detection_two F hq4)
  have hcomp : res2.comp (dyadicThreeTwoInvMap F hq4) = dyadicOddQToElemTwo 2 :=
    res2_comp_dyadicThreeTwoInvMap F hq4
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · apply dyadicOddQToElemTwo_injective 2
    rw [← hcomp]
    dsimp only [AlgHom.comp_apply]
    rw [hab]
  · have hx_mem : res2 x ∈ Set.range (dyadicOddQToElemTwo 2) := by
      refine DirectSum.induction_on x ?_ (fun d c ↦ ?_) (fun a b ha hb ↦ ?_)
      · exact ⟨0, by simp⟩
      · exact (dyadicThreeElemTwo_detection_two_and_range F hq4 d).2 c
      · rcases ha with ⟨pa, hpa⟩; rcases hb with ⟨pb, hpb⟩
        exact ⟨pa + pb, by rw [map_add, hpa, hpb, map_add]⟩
    rcases hx_mem with ⟨p, hp⟩
    refine ⟨p, hres2_inj ?_⟩
    rw [← AlgHom.comp_apply, hcomp, hp]

/-- **Quillen (1972) §7 Rank-2 Mod-`2` Cohomology Ring Isomorphism (`4 ∣ q + 1`)**:
`CohomologyRing (ZMod 2) (GL (Fin 2) F) ≃ₐ[ZMod 2] DyadicOddQAlg 2`, compatible with
`dyadicOddQToElemTwo 2` on `E_2`! -/
def glCohomologyRingEquivDyadicThreeTwo (hq4 : 4 ∣ Fintype.card F + 1) :
    groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) ≃ₐ[ZMod 2]
      DyadicOddQAlg 2 :=
  (AlgEquiv.ofBijective (dyadicThreeTwoInvMap F hq4) (dyadicThreeTwoInvMap_bijective F hq4)).symm

@[simp]
theorem glCohomologyRingEquivDyadicThreeTwo_compat (hq4 : 4 ∣ Fintype.card F + 1)
    (x : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F)) :
    dyadicOddQToElemTwo 2 (glCohomologyRingEquivDyadicThreeTwo F hq4 x) =
      (elemAbelianTwoCohomologyRingEquiv 2).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) x) := by
  let e := glCohomologyRingEquivDyadicThreeTwo F hq4
  have h1 := AlgHom.congr_fun (res2_comp_dyadicThreeTwoInvMap F hq4) (e x)
  have hsymm : dyadicThreeTwoInvMap F hq4 (e x) = x := by
    change e.symm (e x) = x
    exact e.symm_apply_apply x
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
  rw [hsymm] at h1
  exact h1.symm

end GLTwoIsomorphism

end PaperLib.Algebra.KTheory.QuillenFiniteField
