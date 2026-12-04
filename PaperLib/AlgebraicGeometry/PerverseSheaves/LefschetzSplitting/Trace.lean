/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import PaperLib.AlgebraicGeometry.PerverseSheaves.LefschetzSplitting.Basic

import PaperLib.AlgebraicGeometry.PerverseSheaves.LefschetzSplitting.Splitting

/-!
# Trace Direct-Summand Splitting, Right-Adjoint Truncation Invariance, and Witnesses

Under standard Lean axioms, splitting, truncation invariance, weight-gap surjectivity, and
concrete witnesses
accompanying Deligne's Hard Lefschetz Splitting Theorem:
1. Abelian trace direct-summand splitting: `Abelian.splitMonoOfCompEqNsmul`,
   `Abelian.splitEpiOfCompEqNsmul`, `Abelian.traceKernelProj`, `Abelian.traceDirectSummandIso`,
   `Abelian.hasDirectSummand_of_comp_eq_nsmul`.
2. Right-adjoint `H^0_t` truncation invariance: `TStructure.isGE_zero_rightAdjoint`,
   `TStructure.truncLEZeroRightAdjointIso`, `TStructure.heartCohomology₀RightAdjointTruncLEIso`,
   `TStructure.heartCohomology₀RightAdjointHeartCohomology₀Iso`.
3. Weight-gap surjectivity and pure non-semisimple `2 × 2` Jordan block witness in `Module.End`.
4. Concrete `[Nontrivial]` $\mathbb{P}^1$-cohomology Hard Lefschetz witnesses in
   `DerivedCategory (ModuleCat ℚ)`.

## Main declarations

* `CategoryTheory.Abelian.splitMonoOfCompEqNsmul`,
  `CategoryTheory.Abelian.splitEpiOfCompEqNsmul`,
  `CategoryTheory.Abelian.traceKernelProj`,
  `CategoryTheory.Abelian.traceDirectSummandIso`,
  `CategoryTheory.Abelian.hasDirectSummand_of_comp_eq_nsmul`
* `CategoryTheory.Triangulated.TStructure.isGE_zero_rightAdjoint`,
  `CategoryTheory.Triangulated.TStructure.truncLEZeroRightAdjointIso`,
  `CategoryTheory.Triangulated.TStructure.heartCohomology₀RightAdjointTruncLEIso`,
  `CategoryTheory.Triangulated.TStructure.heartCohomology₀RightAdjointHeartCohomology₀Iso`
* `Module.End.eq_zero_of_hasIotaWeightsLE_of_hasIotaWeightsGE_of_lt`,
  `Module.End.surjective_of_exact_of_hasIotaWeightsLE_of_hasIotaWeightsGE`,
  `Module.End.jordanBlockTwo`,
  `Module.End.hasEigenvalue_jordanBlockTwo_iff`,
  `Module.End.jordanBlock_two_isIotaPunctuallyPure_zero`,
  `Module.End.not_exists_invariant_compl_eigenspace_jordanBlock_two`
* `CategoryTheory.Triangulated.TStructure.p1Model`,
  `CategoryTheory.Triangulated.TStructure.p1Lefschetz`,
  `CategoryTheory.Triangulated.TStructure.satisfiesHardLefschetz_p1Model`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_p1Model`,
  `CategoryTheory.Triangulated.TStructure.not_satisfiesHardLefschetz_p1Model_zero`
-/

public section
universe u v u₁ v₁ u₂ v₂ w

/-! ### 1. Abelian Trace Direct-Summand Splitting -/

namespace CategoryTheory.Abelian
open CategoryTheory Category Limits Preadditive
section TraceSplitting
variable {A : Type u} [Category.{v} A] [Abelian A] {U M : A} (a : U ⟶ M) (b : M ⟶ U) {d : ℕ}
  (hab : a ≫ b = d • 𝟙 U) [hIso : IsIso (d • 𝟙 U)]

/-- Explicit `SplitMono` witness for `a : U ⟶ M` when `a ≫ b = d • 𝟙 U` and `IsIso (d • 𝟙 U)`. -/
@[expose] noncomputable def splitMonoOfCompEqNsmul : SplitMono a where
  retraction := b ≫ inv (d • 𝟙 U); id := by rw [← assoc, hab, IsIso.hom_inv_id]

/-- The retraction of `splitMonoOfCompEqNsmul a b hab` is `b ≫ inv (d • 𝟙 U)`. -/
@[simp, grind =] lemma splitMonoOfCompEqNsmul_retraction :
    (splitMonoOfCompEqNsmul a b hab).retraction = b ≫ inv (d • 𝟙 U) := rfl

/-- Explicit `SplitEpi` witness for `b : M ⟶ U` when `a ≫ b = d • 𝟙 U` and `IsIso (d • 𝟙 U)`. -/
@[expose] noncomputable def splitEpiOfCompEqNsmul : SplitEpi b where
  section_ := inv (d • 𝟙 U) ≫ a; id := by rw [assoc, hab, IsIso.inv_hom_id]

/-- The section of `splitEpiOfCompEqNsmul a b hab` is `inv (d • 𝟙 U) ≫ a`. -/
@[simp, grind =] lemma splitEpiOfCompEqNsmul_section_ :
    (splitEpiOfCompEqNsmul a b hab).section_ = inv (d • 𝟙 U) ≫ a := rfl

/-- Canonical retraction `M ⟶ kernel (b ≫ inv (d • 𝟙 U))` complementary to `a : U ⟶ M`. -/
@[expose] noncomputable def traceKernelProj : M ⟶ kernel (b ≫ inv (d • 𝟙 U)) :=
  kernel.lift (b ≫ inv (d • 𝟙 U)) (𝟙 M - (b ≫ inv (d • 𝟙 U)) ≫ a) <| by
    rw [sub_comp, id_comp, assoc, ← assoc a, hab, IsIso.hom_inv_id, comp_id, sub_self]

/-- Composing `traceKernelProj a b hab` with `kernel.ι` yields `𝟙 M - (b ≫ inv (d • 𝟙 U)) ≫ a`. -/
@[simp, grind =] lemma traceKernelProj_ι :
    traceKernelProj a b hab ≫ kernel.ι (b ≫ inv (d • 𝟙 U)) = 𝟙 M - (b ≫ inv (d • 𝟙 U)) ≫ a :=
  kernel.lift_ι _ _ _

/-- Canonical biproduct decomposition `M ≅ U ⊞ kernel (b ≫ inv (d • 𝟙 U))`. -/
@[expose] noncomputable def traceDirectSummandIso : M ≅ U ⊞ kernel (b ≫ inv (d • 𝟙 U)) where
  hom := biprod.lift (b ≫ inv (d • 𝟙 U)) (traceKernelProj a b hab)
  inv := biprod.desc a (kernel.ι (b ≫ inv (d • 𝟙 U)))
  hom_inv_id := by rw [biprod.lift_desc, traceKernelProj_ι]; abel
  inv_hom_id := by
    have hs : a ≫ (b ≫ inv (d • 𝟙 U)) = 𝟙 U := by rw [← assoc, hab, IsIso.hom_inv_id]
    have hιK : kernel.ι (b ≫ inv (d • 𝟙 U)) ≫ traceKernelProj a b hab = 𝟙 _ :=
      (cancel_mono (kernel.ι _)).1 <| by
        rw [assoc, traceKernelProj_ι, id_comp, comp_sub, comp_id,
          ← assoc (kernel.ι _) (b ≫ inv (d • 𝟙 U)), kernel.condition, zero_comp, sub_zero]
    have haK : a ≫ traceKernelProj a b hab = 0 := (cancel_mono (kernel.ι _)).1 <| by
      rw [assoc, traceKernelProj_ι, zero_comp, comp_sub, comp_id, ← assoc a, hs, id_comp, sub_self]
    ext <;> simp [hs, haK, hιK]

/-- Forward morphism of `traceDirectSummandIso a b hab` into `U ⊞ kernel (b ≫ inv (d • 𝟙 U))`. -/
@[simp, grind =] lemma traceDirectSummandIso_hom :
    (traceDirectSummandIso a b hab).hom =
      biprod.lift (b ≫ inv (d • 𝟙 U)) (traceKernelProj a b hab) := rfl

/-- Inverse morphism of `traceDirectSummandIso a b hab` from `U ⊞ kernel (b ≫ inv (d • 𝟙 U))`. -/
@[simp, grind =] lemma traceDirectSummandIso_inv :
    (traceDirectSummandIso a b hab).inv = biprod.desc a (kernel.ι (b ≫ inv (d • 𝟙 U))) := rfl

include hab hIso in
/-- **Abelian trace direct-summand splitting**: if `a ≫ b = d • 𝟙 U` with `IsIso (d • 𝟙 U)`, then
`IsSplitMono a`, `IsSplitEpi b`, and `U` splits off as a direct biproduct summand of `M`. -/
theorem hasDirectSummand_of_comp_eq_nsmul :
    IsSplitMono a ∧ IsSplitEpi b ∧ ∃ K : A, Nonempty (M ≅ U ⊞ K) :=
  ⟨⟨⟨splitMonoOfCompEqNsmul a b hab⟩⟩, ⟨⟨splitEpiOfCompEqNsmul a b hab⟩⟩,
    kernel (b ≫ inv (d • 𝟙 U)), ⟨traceDirectSummandIso a b hab⟩⟩
end TraceSplitting
end CategoryTheory.Abelian

/-! ### 2. Right-Adjoint `H^0_t` Truncation Invariance -/

namespace CategoryTheory.Triangulated.TStructure
open CategoryTheory Category Limits Pretriangulated Triangulated
section RightAdjointTruncation
variable {CX : Type u₁} {CZ : Type u₂} [Category.{v₁} CX] [Category.{v₂} CZ]
  [Preadditive CX] [Preadditive CZ] [HasZeroObject CX] [HasZeroObject CZ]
  [HasShift CX ℤ] [HasShift CZ ℤ] [∀ (n : ℤ), (shiftFunctor CX n).Additive]
  [∀ (n : ℤ), (shiftFunctor CZ n).Additive] [Pretriangulated CX] [Pretriangulated CZ]
  {tX : TStructure CX} {tZ : TStructure CZ} {L : CZ ⥤ CX} {R : CX ⥤ CZ}

/-- For `adj : L ⊣ R` with `L` commuting with `ℤ`-shifts and preserving `IsLE · 0`, the right
adjoint `R` preserves `IsGE · 0` (left `t`-exactness). -/
theorem isGE_zero_rightAdjoint [L.CommShift ℤ] (adj : L ⊣ R)
    (hL : ∀ Y : CZ, tZ.IsLE Y 0 → tX.IsLE (L.obj Y) 0) (K : CX) [tX.IsGE K 0] :
    tZ.IsGE (R.obj K) 0 := by
  rw [tZ.isGE_iff_orthogonal (-1) 0 (by lia)]; intro Y f _
  have := tZ.isLE_shift Y (-1) (-1) 0 (by lia)
  have : tX.IsLE ((shiftFunctor CZ (-1 : ℤ) ⋙ L).obj Y) 0 := hL _ inferInstance
  have : tX.IsLE ((L.obj Y)⟦(-1 : ℤ)⟧) 0 := tX.isLE_of_iso ((L.commShiftIso (-1 : ℤ)).app Y) 0
  have := tX.isLE_of_shift (L.obj Y) (-1) (-1) 0 (by lia)
  exact (adj.homEquiv Y K).symm.injective ((tX.zero _ (-1) 0).trans (tX.zero _ (-1) 0).symm)

variable (adj : L ⊣ R) (hL : ∀ Y : CZ, tZ.IsLE Y 0 → tX.IsLE (L.obj Y) 0) (K : CX)

/-- Canonical truncation isomorphism `(tZ.truncLE 0).obj (R.obj ((tX.truncLE 0).obj K)) ≅
(tZ.truncLE 0).obj (R.obj K)` for `adj : L ⊣ R` with `L` preserving `IsLE · 0`. -/
@[expose] noncomputable def truncLEZeroRightAdjointIso :
    (tZ.truncLE 0).obj (R.obj ((tX.truncLE 0).obj K)) ≅ (tZ.truncLE 0).obj (R.obj K) :=
  let lift := have : tX.IsLE (L.obj ((tZ.truncLE 0).obj (R.obj K))) 0 := hL _ inferInstance
    (adj.homEquiv _ _) (tX.liftTruncLE ((adj.homEquiv _ K).symm ((tZ.truncLEι 0).app (R.obj K))) 0)
  have hlift : lift ≫ R.map ((tX.truncLEι 0).app K) = (tZ.truncLEι 0).app (R.obj K) := by
    have : tX.IsLE (L.obj ((tZ.truncLE 0).obj (R.obj K))) 0 := hL _ inferInstance
    exact (adj.homEquiv _ K).symm.injective <| by
      rw [Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply, tX.liftTruncLE_ι]
  { hom := (tZ.truncLE 0).map (R.map ((tX.truncLEι 0).app K)), inv := tZ.liftTruncLE lift 0
    hom_inv_id := by
      have : tX.IsLE (L.obj ((tZ.truncLE 0).obj (R.obj ((tX.truncLE 0).obj K)))) 0 :=
        hL _ inferInstance
      refine tZ.to_truncLE_obj_ext ?_; rw [assoc, tZ.liftTruncLE_ι, id_comp]
      apply (adj.homEquiv _ ((tX.truncLE 0).obj K)).symm.injective; apply tX.to_truncLE_obj_ext
      have h2 := congrArg (adj.homEquiv _ K).symm (show ((tZ.truncLE 0).map
          (R.map ((tX.truncLEι 0).app K)) ≫ lift) ≫ R.map ((tX.truncLEι 0).app K) =
          (tZ.truncLEι 0).app _ ≫ R.map ((tX.truncLEι 0).app K) by
        rw [assoc, hlift]; exact (tZ.truncLEι 0).naturality _)
      rwa [Adjunction.homEquiv_naturality_right_symm,
        Adjunction.homEquiv_naturality_right_symm] at h2
    inv_hom_id := tZ.to_truncLE_obj_ext <| by
      rw [assoc, (tZ.truncLEι 0).naturality, Functor.id_map, ← assoc, tZ.liftTruncLE_ι, hlift,
        id_comp] }

/-- The forward morphism of `truncLEZeroRightAdjointIso adj hL K` is
`(tZ.truncLE 0).map (R.map ((tX.truncLEι 0).app K))`. -/
@[simp, grind =] lemma truncLEZeroRightAdjointIso_hom :
    (truncLEZeroRightAdjointIso adj hL K).hom =
      (tZ.truncLE 0).map (R.map ((tX.truncLEι 0).app K)) := rfl

variable [IsTriangulated CZ]

/-- **Right-adjoint `H^0_t` truncation invariance**:
`tZ.heartCohomology₀.obj (R.obj ((tX.truncLE 0).obj K)) ≅ tZ.heartCohomology₀.obj (R.obj K)`. -/
@[expose] noncomputable def heartCohomology₀RightAdjointTruncLEIso :
    tZ.heartCohomology₀.obj (R.obj ((tX.truncLE 0).obj K)) ≅ tZ.heartCohomology₀.obj (R.obj K) :=
  tZ.heart.isoMk ((tZ.truncGE 0).mapIso (truncLEZeroRightAdjointIso adj hL K))

/-- The forward morphism of `heartCohomology₀RightAdjointTruncLEIso adj hL K` is
`tZ.heartCohomology₀.map (R.map ((tX.truncLEι 0).app K))`. -/
@[simp, grind =] lemma heartCohomology₀RightAdjointTruncLEIso_hom :
    (heartCohomology₀RightAdjointTruncLEIso adj hL K).hom =
      tZ.heartCohomology₀.map (R.map ((tX.truncLEι 0).app K)) := rfl

/-- For `K ∈ CX^{≥ 0}`, explicit heart isomorphism `H^0_{tZ}(R(H^0_{tX} K)) ≅ H^0_{tZ}(R K)`. -/
@[expose] noncomputable def heartCohomology₀RightAdjointHeartCohomology₀Iso [IsTriangulated CX]
    [tX.IsGE K 0] :
    tZ.heartCohomology₀.obj (R.obj (tX.heart.ι.obj (tX.heartCohomology₀.obj K))) ≅
      tZ.heartCohomology₀.obj (R.obj K) :=
  tZ.heartCohomology₀.mapIso (R.mapIso (asIso ((tX.truncGEπ 0).app ((tX.truncLE 0).obj K))).symm) ≪≫
    heartCohomology₀RightAdjointTruncLEIso adj hL K

/-- Definitional unfolding of `heartCohomology₀RightAdjointHeartCohomology₀Iso adj hL K` via
the inverse of `(tX.truncGEπ 0).app ((tX.truncLE 0).obj K)` and
`heartCohomology₀RightAdjointTruncLEIso adj hL K`. -/
lemma heartCohomology₀RightAdjointHeartCohomology₀Iso_def [IsTriangulated CX] [tX.IsGE K 0] :
    heartCohomology₀RightAdjointHeartCohomology₀Iso adj hL K =
      tZ.heartCohomology₀.mapIso
        (R.mapIso (asIso ((tX.truncGEπ 0).app ((tX.truncLE 0).obj K))).symm) ≪≫
          heartCohomology₀RightAdjointTruncLEIso adj hL K := rfl

/-- The forward morphism of `heartCohomology₀RightAdjointHeartCohomology₀Iso adj hL K`. -/
@[simp, grind =] lemma heartCohomology₀RightAdjointHeartCohomology₀Iso_hom [IsTriangulated CX]
    [tX.IsGE K 0] :
    (heartCohomology₀RightAdjointHeartCohomology₀Iso adj hL K).hom =
      tZ.heartCohomology₀.map (R.map (inv ((tX.truncGEπ 0).app ((tX.truncLE 0).obj K)))) ≫
        tZ.heartCohomology₀.map (R.map ((tX.truncLEι 0).app K)) := rfl
end RightAdjointTruncation
end CategoryTheory.Triangulated.TStructure

/-! ### 3. Weight-Gap Exact-Sequence Surjectivity and Pure Non-Semisimple Jordan Block -/

namespace Module.End
section WeightGapSurjectivity
variable {E A B C : Type*} [Field E] [IsAlgClosed E] [AddCommGroup A] [Module E A]
  [AddCommGroup B] [Module E B] [FiniteDimensional E B] [AddCommGroup C] [Module E C]

private lemma exists_common_eig {F_B : B →ₗ[E] B} {F_C : C →ₗ[E] C} {φ : B →ₗ[E] C}
    (hφ : φ.comp F_B = F_C.comp φ) (hne : φ ≠ 0) :
    ∃ α : E, HasEigenvalue F_B α ∧ HasEigenvalue F_C α := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : B, φ v ≠ 0 := by by_contra! hall; exact hne (LinearMap.ext hall)
  set K := LinearMap.ker φ; set W := LinearMap.range φ
  have hK : ∀ x ∈ K, F_B x ∈ K := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := LinearMap.congr_fun hφ x; simp only [LinearMap.comp_apply] at h; rw [h, hx, map_zero]
  have hW : ∀ y ∈ W, F_C y ∈ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨F_B x, by simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hφ x⟩
  have : Nontrivial W := ⟨⟨0, W.zero_mem⟩, ⟨φ v₀, LinearMap.mem_range_self φ v₀⟩,
    fun h ↦ hv₀ (congrArg Subtype.val h).symm⟩
  let FW : Module.End E W := F_C.restrict hW
  obtain ⟨α, hαW⟩ := exists_eigenvalue FW; obtain ⟨⟨w, _⟩, hw⟩ := hαW.exists_hasEigenvector
  let Fq : (B ⧸ K) →ₗ[E] (B ⧸ K) := K.mapQ K F_B hK
  have heq : φ.quotKerEquivRange.toLinearMap.comp Fq = FW.comp φ.quotKerEquivRange.toLinearMap :=
    LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q; apply Subtype.ext
      have h := LinearMap.congr_fun hφ x
      simp only [LinearMap.comp_apply, Fq, Submodule.mapQ_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivRange_apply_mk, FW, LinearMap.restrict_apply] at h ⊢; exact h
  let FK : K →ₗ[E] K := F_B.restrict hK
  exact ⟨α, (hasEigenvalue_shortExact_iff K.injective_subtype K.mkQ_surjective
    (LinearMap.exact_subtype_mkQ K).linearMap_ker_eq.symm
    (LinearMap.ext fun _ ↦ rfl : K.subtype.comp FK = F_B.comp K.subtype)
    (LinearMap.ext fun _ ↦ rfl : K.mkQ.comp F_B = Fq.comp K.mkQ) α).2
    (Or.inr ((hasEigenvalue_iff_of_linearEquiv φ.quotKerEquivRange heq α).2 hαW)),
    hasEigenvalue_of_hasEigenvector (x := w)
      ⟨mem_eigenspace_iff.2 (congrArg Subtype.val hw.apply_eq_smul), fun h ↦ hw.2 (Subtype.ext h)⟩⟩

variable {ι : E →+* ℂ} {q d : ℕ} (hq : 1 < q) (hd : 1 ≤ d) {w₁ w₂ : ℤ} (hw : w₁ < w₂)
  {F_B : B →ₗ[E] B} {F_C : C →ₗ[E] C}
  (hB : HasIotaWeightsLE ι q d w₁ F_B) (hC : HasIotaWeightsGE ι q d w₂ F_C)

include hq hd hw hB hC in
/-- **Deligne weight-gap vanishing (`≤ w₁` to `≥ w₂` with `w₁ < w₂`)**. -/
theorem eq_zero_of_hasIotaWeightsLE_of_hasIotaWeightsGE_of_lt {φ : B →ₗ[E] C}
    (hφ : φ.comp F_B = F_C.comp φ) : φ = 0 := by
  by_contra hne; obtain ⟨α, hαB, hαC⟩ := exists_common_eig hφ hne
  exact not_lt_of_ge ((hC α hαC).trans (hB α hαB)) <|
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq) <|
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Int.cast_lt.2 hw)
        (Nat.cast_pos.2 (by lia))) (by positivity)

include hq hd hw hB hC in
/-- **Weight-gap exact-sequence surjectivity**: in an exact sequence `A →[f] B →[g] C` where `g`
intertwines `F_B` (weights `≤ w₁`) with `F_C` (weights `≥ w₂`) and `w₁ < w₂`, `g = 0` and
`Function.Surjective f`. -/
theorem surjective_of_exact_of_hasIotaWeightsLE_of_hasIotaWeightsGE {f : A →ₗ[E] B}
    {g : B →ₗ[E] C} (hg : g.comp F_B = F_C.comp g) (hexact : Function.Exact f g) :
    g = 0 ∧ Function.Surjective f :=
  have hg0 : g = 0 := eq_zero_of_hasIotaWeightsLE_of_hasIotaWeightsGE_of_lt hq hd hw hB hC hg
  ⟨hg0, fun b ↦ (hexact b).1 (by rw [hg0, LinearMap.zero_apply])⟩
end WeightGapSurjectivity

section JordanBlockTwo
variable (E : Type*) [Field E]

/-- The unipotent `2 × 2` Jordan block `[[1, 1], [0, 1]]` acting on `Fin 2 → E`. -/
@[expose] def jordanBlockTwo : (Fin 2 → E) →ₗ[E] (Fin 2 → E) where
  toFun v i := if i = 0 then v 0 + v 1 else v 1
  map_add' u v := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add]

/-- Definitional unfolding of `jordanBlockTwo E` as an `E`-linear endomorphism of `Fin 2 → E`. -/
lemma jordanBlockTwo_def : jordanBlockTwo E =
    { toFun := fun v i ↦ if i = 0 then v 0 + v 1 else v 1
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_add_add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_add] } := rfl

/-- Coordinate formula for `jordanBlockTwo E v i`: `v 0 + v 1` if `i = 0` and `v 1` otherwise. -/
@[simp, grind =] lemma jordanBlockTwo_apply (v : Fin 2 → E) (i : Fin 2) :
    jordanBlockTwo E v i = if i = 0 then v 0 + v 1 else v 1 := rfl

/-- The sole eigenvalue of `jordanBlockTwo E` is `1`. -/
theorem hasEigenvalue_jordanBlockTwo_iff (α : E) : HasEigenvalue (jordanBlockTwo E) α ↔ α = 1 := by
  rw [hasEigenvalue_iff, Submodule.ne_bot_iff]; constructor
  · rintro ⟨v, hv_mem, hv_ne⟩; rw [mem_eigenspace_iff] at hv_mem
    have h0 : v 0 + v 1 = α * v 0 := by simpa using congr_fun hv_mem 0
    have h1 : v 1 = α * v 1 := by simpa using congr_fun hv_mem 1
    by_cases hv1 : v 1 = 0
    · rw [hv1, add_zero] at h0
      exact mul_right_cancel₀ (fun h ↦ hv_ne (by ext i; fin_cases i <;> assumption))
        (h0.symm.trans (one_mul (v 0)).symm)
    · exact mul_right_cancel₀ hv1 (h1.symm.trans (one_mul (v 1)).symm)
  · rintro rfl; exact ⟨fun i ↦ if i = 0 then 1 else 0,
      by rw [mem_eigenspace_iff]; ext i; fin_cases i <;> simp,
      fun h ↦ (one_ne_zero (α := E)) (by simpa using congr_fun h 0)⟩

/-- **Punctual purity of `jordanBlockTwo E`**: $\iota$-punctually pure of weight `0`. -/
theorem jordanBlock_two_isIotaPunctuallyPure_zero (ι : E →+* ℂ) (q d : ℕ) :
    IsIotaPunctuallyPure ι q d 0 (jordanBlockTwo E) := fun α hα ↦ by
  rw [(hasEigenvalue_jordanBlockTwo_iff E α).1 hα]; simp

/-- **Non-semisimplicity of `jordanBlockTwo E`**: its `1`-eigenspace has no invariant complement. -/
theorem not_exists_invariant_compl_eigenspace_jordanBlock_two :
    ¬ ∃ W : Submodule E (Fin 2 → E),
      (∀ w ∈ W, jordanBlockTwo E w ∈ W) ∧ IsCompl (eigenspace (jordanBlockTwo E) 1) W := by
  rintro ⟨W, hWinv, hcompl⟩; let e₁ : Fin 2 → E := fun i ↦ if i = 1 then 1 else 0
  obtain ⟨u, hu, w, hw, heq⟩ :=
    Submodule.mem_sup.1 (Codisjoint.top_le hcompl.codisjoint (Submodule.mem_top : e₁ ∈ ⊤))
  have hu1 : u 1 = 0 := by simpa using congr_fun (mem_eigenspace_iff.1 hu) 0
  have hw1 : w 1 = 1 := by
    simpa only [Pi.add_apply, hu1, zero_add, e₁, ↓reduceIte] using congr_fun heq 1
  have hvEig : jordanBlockTwo E w - w ∈ eigenspace (jordanBlockTwo E) 1 := by
    rw [mem_eigenspace_iff]; ext i; fin_cases i <;> simp
  have h0 := congr_fun ((Submodule.mem_bot E).1
    (Disjoint.le_bot hcompl.disjoint ⟨hvEig, W.sub_mem (hWinv w hw) hw⟩)) 0
  simp [hw1] at h0
end JordanBlockTwo
end Module.End

/-! ### 4. Concrete `[Nontrivial]` $\mathbb{P}^1$-Cohomology Hard Lefschetz Witnesses -/

namespace CategoryTheory.Triangulated.TStructure
open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject
section P1LefschetzWitnesses
variable [HasDerivedCategory.{w} (ModuleCat.{0} ℚ)]

/-- Centered $\mathbb{P}^1$-cohomology model `ℚ[1] ⊞ ℚ[-1]` in `DerivedCategory (ModuleCat ℚ)`. -/
@[expose] noncomputable def p1Model : DerivedCategory (ModuleCat.{0} ℚ) :=
  let Q₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  Q₀⟦(1 : ℤ)⟧ ⊞ Q₀⟦(-1 : ℤ)⟧

/-- Definitional unfolding of `p1Model` as `ℚ[1] ⊞ ℚ[-1]` in `DerivedCategory (ModuleCat ℚ)`. -/
lemma p1Model_def : p1Model =
    (((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ))⟦(1 : ℤ)⟧ ⊞
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ))⟦(-1 : ℤ)⟧) :=
  rfl

/-- Standard Lefschetz operator `p1Model ⟶ p1Model⟦(2 : ℤ)⟧` mapping `ℚ[1] ≃ (ℚ[-1])[2]`. -/
@[expose] noncomputable def p1Lefschetz :
    p1Model ⟶ (p1Model : DerivedCategory (ModuleCat.{0} ℚ))⟦(2 : ℤ)⟧ :=
  let Q₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  biprod.fst ≫ (shiftFunctorAdd' _ (-1) 2 1 (by lia)).hom.app Q₀ ≫
    (biprod.inr : Q₀⟦(-1 : ℤ)⟧ ⟶ p1Model)⟦(2 : ℤ)⟧'

/-- Definitional unfolding of `p1Lefschetz : p1Model ⟶ p1Model⟦(2 : ℤ)⟧`. -/
lemma p1Lefschetz_def : p1Lefschetz =
    (let Q₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
     biprod.fst ≫ (shiftFunctorAdd' _ (-1) 2 1 (by lia)).hom.app Q₀ ≫
       (biprod.inr : Q₀⟦(-1 : ℤ)⟧ ⟶ p1Model)⟦(2 : ℤ)⟧') := rfl

private lemma p1Model_isGE_isLE : DerivedCategory.TStructure.t.IsGE p1Model (-1) ∧
    DerivedCategory.TStructure.t.IsLE p1Model 1 := by
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
  let Q₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  obtain ⟨_, _⟩ := (t.mem_heart_iff Q₀).1 (derivedCategory_singleFunctor_zero_self_mem_heart ℚ)
  have := t.isGE_shift Q₀ 0 1 (-1) (by lia); have := t.isLE_shift Q₀ 0 1 (-1) (by lia)
  have := t.isLE_of_le (Q₀⟦(1 : ℤ)⟧) (-1) 1 (by lia); have := t.isGE_shift Q₀ 0 (-1) 1 (by lia)
  have := t.isGE_of_ge (Q₀⟦(-1 : ℤ)⟧) (-1) 1 (by lia); have := t.isLE_shift Q₀ 0 (-1) 1 (by lia)
  refine ⟨(t.isGE_iff_orthogonal (-2) (-1) (by lia) p1Model).2 fun Z f _ ↦
      biprod.hom_ext (f : Z ⟶ Q₀⟦(1 : ℤ)⟧ ⊞ Q₀⟦(-1 : ℤ)⟧) 0
        (by rw [zero_comp]; exact t.zero _ (-2) (-1) (by lia))
        (by rw [zero_comp]; exact t.zero _ (-2) (-1) (by lia)),
    (t.isLE_iff_orthogonal 1 2 rfl p1Model).2 fun Z f _ ↦
      biprod.hom_ext' (f : Q₀⟦(1 : ℤ)⟧ ⊞ Q₀⟦(-1 : ℤ)⟧ ⟶ Z) 0
        (by rw [comp_zero]; exact t.zero _ 1 2 (by lia))
        (by rw [comp_zero]; exact t.zero _ 1 2 (by lia))⟩

/-- **Positive Hard Lefschetz witness**: `(p1Model, p1Lefschetz)` satisfies `SatisfiesHardLefschetz`
for `DerivedCategory.TStructure.t` with `E = 𝟭`. -/
theorem satisfiesHardLefschetz_p1Model :
    DerivedCategory.TStructure.t.SatisfiesHardLefschetz
      (𝟭 (DerivedCategory (ModuleCat.{0} ℚ))) p1Model p1Lefschetz := by
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
  let Q₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hQ₀ : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  have hQ₁ : t.heart ((Q₀⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
    t.heart.prop_of_iso ((shiftFunctorCompIsoId _ 1 (-1) (by lia)).symm.app Q₀) hQ₀
  have hQ₂ : t.heart ((Q₀⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) :=
    t.heart.prop_of_iso ((shiftFunctorCompIsoId _ (-1) 1 (by lia)).symm.app Q₀) hQ₀
  intro i; match i with
  | 0 =>
    rw [iteratedLefschetzHeartMap_def, iteratedLefschetz_zero]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (((t.heartCohomology (-((0 : ℕ) : ℤ))).mapIso
        ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by lia)).app p1Model)).isIso_inv)
      ((t.heartCohomology₀.mapIso
        ((shiftFunctorAdd' _ (2 * ((0 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)
          (by lia)).app ((functorPow (𝟭 _) 0).obj p1Model))).isIso_inv)
  | 1 =>
    let H1 := t.heartCohomology (-1)
    have hzR : IsZero (H1.obj (Q₀⟦(-1 : ℤ)⟧)) :=
      isZero_heartCohomology_of_heart_shift_ne t hQ₂ (by lia)
    have : IsIso (H1.map (biprod.fst : p1Model ⟶ Q₀⟦(1 : ℤ)⟧)) :=
      ⟨⟨H1.map (biprod.inl : Q₀⟦(1 : ℤ)⟧ ⟶ p1Model),
        by rw [← H1.map_id, ← biprod.total, H1.map_add, H1.map_comp, H1.map_comp,
            hzR.eq_of_tgt (H1.map (biprod.snd : p1Model ⟶ Q₀⟦(-1 : ℤ)⟧)) 0, zero_comp, add_zero],
        by rw [← H1.map_comp, biprod.inl_fst, H1.map_id]⟩⟩
    have hzL : IsZero (H1.obj ((Q₀⟦(1 : ℤ)⟧)⟦(2 : ℤ)⟧)) :=
      (isZero_heartCohomology_of_heart_shift_ne t hQ₁ (by lia)).of_iso
        (t.heartCohomology₀.mapIso ((shiftFunctorAdd' _ 2 (-1) 1 (by lia)).symm.app _))
    have : IsIso (H1.map ((biprod.inr : Q₀⟦(-1 : ℤ)⟧ ⟶ p1Model)⟦(2 : ℤ)⟧')) :=
      ⟨⟨H1.map ((biprod.snd : p1Model ⟶ Q₀⟦(-1 : ℤ)⟧)⟦(2 : ℤ)⟧'),
        by rw [← H1.map_comp, ← (shiftFunctor _ 2).map_comp, biprod.inr_snd,
            (shiftFunctor _ 2).map_id, H1.map_id],
        by rw [← H1.map_id, ← (shiftFunctor _ 2).map_id, ← biprod.total, (shiftFunctor _ 2).map_add,
            (shiftFunctor _ 2).map_comp, (shiftFunctor _ 2).map_comp, H1.map_add, H1.map_comp,
            H1.map_comp, hzL.eq_of_tgt (H1.map ((biprod.fst : p1Model ⟶ Q₀⟦(1 : ℤ)⟧)⟦(2 : ℤ)⟧')) 0,
            zero_comp, zero_add]⟩⟩
    have hL : IsIso (H1.map p1Lefschetz) := by
      change IsIso (H1.map ((biprod.fst : p1Model ⟶ Q₀⟦(1 : ℤ)⟧) ≫
        (shiftFunctorAdd' _ (-1) 2 1 (by lia)).hom.app Q₀ ≫
        (biprod.inr : Q₀⟦(-1 : ℤ)⟧ ⟶ p1Model)⟦(2 : ℤ)⟧'))
      rw [H1.map_comp, H1.map_comp]; exact IsIso.comp_isIso
    have h0 : IsIso (H1.map ((shiftFunctorZero' (DerivedCategory (ModuleCat.{0} ℚ))
        (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app p1Model)) :=
      (H1.mapIso ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by lia)).app p1Model)).isIso_inv
    have hLshift : IsIso (H1.map (p1Lefschetz⟦2 * ((0 : ℕ) : ℤ)⟧')) := by
      have hnat := (shiftFunctorZero' (DerivedCategory (ModuleCat.{0} ℚ)) (2 * ((0 : ℕ) : ℤ))
        (by lia)).inv.naturality p1Lefschetz
      dsimp only [Functor.id_map] at hnat
      have hcomp : H1.map ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app p1Model) ≫
          H1.map (p1Lefschetz⟦2 * ((0 : ℕ) : ℤ)⟧') = H1.map p1Lefschetz ≫
            H1.map ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app
              (p1Model⟦(2 : ℤ)⟧)) := by rw [← H1.map_comp, ← H1.map_comp, hnat]
      have h0' : IsIso (H1.map ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app
          (p1Model⟦(2 : ℤ)⟧))) :=
        (H1.mapIso ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by lia)).app _)).isIso_inv
      have hRHS : IsIso (H1.map p1Lefschetz ≫ H1.map ((shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ))
          (by lia)).inv.app (p1Model⟦(2 : ℤ)⟧))) := @IsIso.comp_isIso _ _ _ _ _ _ _ hL h0'
      rw [← hcomp] at hRHS
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h0 hRHS
    have hL0 : IsIso (H1.map (iteratedLefschetz (𝟭 _) p1Lefschetz 1)) := by
      let eTail : (((functorPow (𝟭 (DerivedCategory (ModuleCat.{0} ℚ))) 0).obj
          ((𝟭 _).obj p1Model)⟦(2 : ℤ)⟧)⟦2 * ((0 : ℕ) : ℤ)⟧) ≅
          ((functorPow (𝟭 _) 1).obj p1Model)⟦2 * ((0 + 1 : ℕ) : ℤ)⟧ :=
        (shiftFunctor _ (2 * ((0 : ℕ) : ℤ))).mapIso
          (((functorPow (𝟭 _) 0).commShiftIso (2 : ℤ)).app ((𝟭 _).obj p1Model)) ≪≫
        (shiftFunctorAdd' _ 2 (2 * ((0 : ℕ) : ℤ)) (2 * ((0 + 1 : ℕ) : ℤ)) (by lia)).symm.app
          ((functorPow (𝟭 _) 1).obj p1Model)
      rw [iteratedLefschetz_succ, H1.map_comp, H1.map_comp, iteratedLefschetz_zero]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h0
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hLshift (H1.mapIso eTail).isIso_hom)
    rw [iteratedLefschetzHeartMap_def]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (by simpa [H1] using hL0)
      ((t.heartCohomology₀.mapIso
        ((shiftFunctorAdd' _ (2 * ((1 : ℕ) : ℤ)) (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)
          (by lia)).app ((functorPow (𝟭 _) 1).obj p1Model))).isIso_inv)
  | i + 2 =>
    obtain ⟨_, _⟩ := p1Model_isGE_isLE.{w}
    let n : ℤ := -((i + 2 : ℕ) : ℤ); let m : ℤ := ((i + 2 : ℕ) : ℤ)
    have := t.isGE_shift p1Model (-1) n (-1 - n) (by lia)
    have := t.isGE_of_ge (p1Model⟦n⟧) 1 (-1 - n) (by lia)
    have := t.isLE_shift p1Model 1 m (1 - m) (by lia)
    have := t.isLE_of_le (p1Model⟦m⟧) (1 - m) (-1) (by lia)
    have hzM : IsZero ((t.heartCohomology m).obj p1Model) := t.isZero_heartCohomology₀_obj_of_isLE _
    exact ⟨⟨0, (t.isZero_heartCohomology₀_obj_of_isGE _).eq_of_src _ _,
      (by simpa only [functorPow_id, Functor.id_obj] using hzM :
        IsZero ((t.heartCohomology m).obj ((functorPow (𝟭 _) (i + 2)).obj p1Model))).eq_of_src _ _⟩⟩

/-- Applying `isFormallySplit_of_hardLefschetz_id` to `(p1Model, p1Lefschetz)` yields formal
splitting of `p1Model`. -/
theorem isFormallySplit_p1Model : DerivedCategory.TStructure.t.IsFormallySplit p1Model := by
  obtain ⟨_, _⟩ := p1Model_isGE_isLE.{w}
  exact DerivedCategory.TStructure.t.isFormallySplit_of_hardLefschetz_id 1 p1Model p1Lefschetz
    satisfiesHardLefschetz_p1Model

/-- **Negative Hard Lefschetz witness**: `0 : p1Model ⟶ p1Model⟦(2 : ℤ)⟧` fails
`SatisfiesHardLefschetz` at `i = 1`. -/
theorem not_satisfiesHardLefschetz_p1Model_zero :
    ¬ DerivedCategory.TStructure.t.SatisfiesHardLefschetz
        (𝟭 (DerivedCategory (ModuleCat.{0} ℚ))) p1Model 0 := by
  intro hHL; let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
  let Q₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hzero : t.iteratedLefschetzHeartMap (𝟭 _) (0 : p1Model ⟶ p1Model⟦(2 : ℤ)⟧) 1 = 0 := by
    rw [iteratedLefschetzHeartMap_def, iteratedLefschetz_succ,
      show (functorPow (𝟭 _) 0).map (0 : p1Model ⟶ p1Model⟦(2 : ℤ)⟧) = 0 from rfl,
      Functor.map_zero, zero_comp, comp_zero, Functor.map_zero]; exact zero_comp
  obtain ⟨g, hg, _⟩ := (hHL 1).out; rw [hzero, zero_comp] at hg
  have hzP1 : IsZero ((t.heartCohomology (-1)).obj p1Model) := (IsZero.iff_id_eq_zero _).2 hg.symm
  have hzQ1 : IsZero ((t.heartCohomology (-1)).obj (Q₀⟦(1 : ℤ)⟧)) := by
    have hinl : (t.heartCohomology (-1)).map (biprod.inl : Q₀⟦(1 : ℤ)⟧ ⟶ p1Model) = 0 :=
      hzP1.eq_of_tgt _ 0
    rw [IsZero.iff_id_eq_zero, ← (t.heartCohomology (-1)).map_id,
      ← biprod.inl_fst (X := Q₀⟦(1 : ℤ)⟧) (Y := Q₀⟦(-1 : ℤ)⟧), Functor.map_comp, hinl, zero_comp]
  have hQ₁ : t.heart ((Q₀⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
    t.heart.prop_of_iso ((shiftFunctorCompIsoId _ 1 (-1) (by lia)).symm.app Q₀)
      (derivedCategory_singleFunctor_zero_self_mem_heart ℚ)
  exact derivedCategory_singleFunctor_zero_self_not_isZero ℚ <|
    ((shiftFunctor _ (-1 : ℤ)).map_isZero <|
      ((shiftFunctor _ (-(-1 : ℤ))).map_isZero (t.heart.ι.map_isZero hzQ1)).of_iso
        (isoShiftHeartCohomology t hQ₁)).of_iso
          ((shiftFunctorCompIsoId _ 1 (-1) (by lia)).symm.app Q₀)
end P1LefschetzWitnesses
end CategoryTheory.Triangulated.TStructure
