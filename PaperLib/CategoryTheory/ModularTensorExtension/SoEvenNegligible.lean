/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenSimple
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Negligible Objects and Tilting Predicate for $U_q(\mathfrak{so}_{2r})$

For every rank $r \ge 4$ and positive integer level $k \ge 1$, this module defines the ambient
ribbon category `SoEvenRibbonAt r k hr` at $t = 1 / (k + 2r - 2)$, negligible objects
(`IsNegligibleObj`), matrix idempotent splitting in `RibbonSoEvenMod`, the canonical alcove
direct sum `alcoveSum`, and the tilting object predicate `isTiltingObj`, proving closure under
isomorphisms, zero, unit, finite biproducts, and retracts.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CategoryTheory

open MonoidalCategory BraidedCategory Limits
open scoped MonoidalCategory ZeroObject

/-! ### Section 1: Ambient Ribbon Category and Canonical Objects -/

/-- The ambient spherical ribbon category `RibbonSoEvenMod` at $t = 1 / (k + 2r - 2)$. -/
abbrev SoEvenRibbonAt (r k : ℕ) (hr : 4 ≤ r) : Type 1 :=
  RibbonSoEvenMod r (by omega) (1 / (soEvenModulus r k : ℝ))
    (qDiff_soEvenModulus_inv_ne_zero hr)

/-- Binary biproducts on `RibbonSoEvenMod`, obtained from `HasFiniteBiproducts`. -/
instance instHasBinaryBiproductsRibbonSoEvenMod
    {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0} :
    HasBinaryBiproducts (RibbonSoEvenMod r hr t ht) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- Canonical ribbon alcove object associated to $v \in P_+^k(\mathfrak{so}_{2r})$. -/
noncomputable def alcoveRibbonMod (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenRibbonAt r k hr :=
  ⟨alcoveMod r k hr hk v, (alcoveFamily r k hr hk v).isRibbonObj
    (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)⟩

/-- Vector minuscule object $V$ in `SoEvenRibbonAt r k hr`. -/
noncomputable def vecRibbonMod (r k : ℕ) (hr : 4 ≤ r) : SoEvenRibbonAt r k hr :=
  (vecRep r (by omega)).toRibbonSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
    (qDiff_soEvenModulus_inv_ne_zero hr)

/-- Half-spin minuscule object $S_s$ in `SoEvenRibbonAt r k hr`. -/
noncomputable def spinRibbonMod (r k : ℕ) (hr : 4 ≤ r) (s : Bool) : SoEvenRibbonAt r k hr :=
  (spinRep r (by omega) s).toRibbonSoEvenMod (by omega) (1 / (soEvenModulus r k : ℝ))
    (qDiff_soEvenModulus_inv_ne_zero hr)

/-- Ribbon object associated to a `WordIdemFamily` at $t = 1 / (k + 2r - 2)$. -/
noncomputable def wordFamilyRibbonMod {r k : ℕ} (hr : 4 ≤ r) {L : List (MinusculeRep r)}
    {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν) :
    SoEvenRibbonAt r k hr :=
  ⟨F.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr),
    F.isRibbonObj (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr)⟩

/-- Lift an isomorphism in `SoEvenMod` to an isomorphism in `RibbonSoEvenMod`. -/
noncomputable def ribbonIsoMk {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : RibbonSoEvenMod r hr t ht} (e : X.obj ≅ Y.obj) : X ≅ Y :=
  (SoEvenMod.isRibbonObj r hr t ht).isoMk e

lemma alcoveRibbonMod_end_eq_smul {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k)
    (f : alcoveRibbonMod r k hr hk v ⟶ alcoveRibbonMod r k hr hk v) :
    ∃ c : ℂ, f = c • 𝟙 (alcoveRibbonMod r k hr hk v) := by
  obtain ⟨c, hc⟩ := (alcoveMod_isSimple r k hr hk v).end_eq_smul f.hom
  exact ⟨c, ObjectProperty.hom_ext _ hc⟩

lemma alcoveRibbonMod_hom_eq_zero_of_ne {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    {u v : soEvenAlcove r k} (hne : u ≠ v)
    (f : alcoveRibbonMod r k hr hk u ⟶ alcoveRibbonMod r k hr hk v) : f = 0 :=
  ObjectProperty.hom_ext _ (alcoveMod_hom_eq_zero_of_ne r k hr hk hne f.hom)

lemma soEvenSMatrix_unit_left_ne_zero {r k : ℕ} (hr : 4 ≤ r) (v : soEvenAlcove r k) :
    soEvenSMatrix r k (soEvenUnit r k) v ≠ 0 := by
  obtain ⟨d, hd, hEq⟩ := soEvenSMatrix_unit_left_eq_real_pos hr v
  rw [hEq]
  exact Complex.ofReal_ne_zero.mpr hd.ne'

lemma alcoveRibbonMod_rightDim {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenMod.unitScalar (TauCeti.rightDim (alcoveRibbonMod r k hr hk v)).hom =
      soEvenSMatrix r k (soEvenUnit r k) v := by
  have hq : (TauCeti.rightDim (alcoveRibbonMod r k hr hk v)).hom =
      TauCeti.rightDim (alcoveRibbonMod r k hr hk v).obj := by
    rw [← TauCeti.quantumDim_eq_rightDim, RibbonSoEvenMod.quantumDim_hom]
  rw [hq]
  exact alcoveFamily_rightDim hr hk v

lemma alcoveRibbonMod_rightTrace_smul {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v : soEvenAlcove r k) (c : ℂ) :
    SoEvenMod.unitScalar
        (TauCeti.rightTrace (c • 𝟙 (alcoveRibbonMod r k hr hk v))).hom =
      c * soEvenSMatrix r k (soEvenUnit r k) v := by
  rw [RibbonSoEvenMod.rightTrace_hom]
  have h1 : (c • 𝟙 (alcoveRibbonMod r k hr hk v)).hom =
      c • 𝟙 (alcoveRibbonMod r k hr hk v).obj := rfl
  rw [h1, SoEvenMod.rightTrace_apply_one, SoEvenMod.smul_toLinearMap, SoEvenMod.id_toLinearMap,
    LinearMap.comp_smul, map_smul, LinearMap.comp_id, smul_eq_mul,
    ← SoEvenMod.rightDim_apply_one]
  congr 1
  exact alcoveFamily_rightDim hr hk v

lemma alcoveRibbonMod_smul_id_inj {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v : soEvenAlcove r k) {c d : ℂ}
    (h : c • 𝟙 (alcoveRibbonMod r k hr hk v) = d • 𝟙 (alcoveRibbonMod r k hr hk v)) :
    c = d := by
  have ht := congrArg
    (fun g : alcoveRibbonMod r k hr hk v ⟶ alcoveRibbonMod r k hr hk v ↦
      SoEvenMod.unitScalar (TauCeti.rightTrace g).hom) h
  rw [alcoveRibbonMod_rightTrace_smul, alcoveRibbonMod_rightTrace_smul] at ht
  exact mul_right_cancel₀ (soEvenSMatrix_unit_left_ne_zero hr v) ht

/-- Scalar trace extraction on `End (alcoveRibbonMod r k hr hk v)`. -/
noncomputable def alcoveEndScalar {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k)
    (f : alcoveRibbonMod r k hr hk v ⟶ alcoveRibbonMod r k hr hk v) : ℂ :=
  SoEvenMod.unitScalar (TauCeti.rightTrace f).hom / soEvenSMatrix r k (soEvenUnit r k) v

lemma alcoveEndScalar_smul {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k)
    (f : alcoveRibbonMod r k hr hk v ⟶ alcoveRibbonMod r k hr hk v) :
    f = alcoveEndScalar hr hk v f • 𝟙 (alcoveRibbonMod r k hr hk v) := by
  obtain ⟨c, rfl⟩ := alcoveRibbonMod_end_eq_smul hr hk v f
  congr 1
  dsimp only [alcoveEndScalar]
  rw [alcoveRibbonMod_rightTrace_smul,
    mul_div_cancel_right₀ _ (soEvenSMatrix_unit_left_ne_zero hr v)]

@[simp] lemma alcoveEndScalar_smul_id {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k)
    (c : ℂ) : alcoveEndScalar hr hk v (c • 𝟙 (alcoveRibbonMod r k hr hk v)) = c := by
  dsimp only [alcoveEndScalar]
  rw [alcoveRibbonMod_rightTrace_smul,
    mul_div_cancel_right₀ _ (soEvenSMatrix_unit_left_ne_zero hr v)]

lemma alcoveRibbonMod_unit_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    Nonempty (alcoveRibbonMod r k hr hk (soEvenUnit r k) ≅ 𝟙_ (SoEvenRibbonAt r k hr)) := by
  obtain ⟨e⟩ := alcoveMod_unit_iso r k hr hk
  exact ⟨ribbonIsoMk e⟩

lemma vecRibbonMod_rightDual_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    Nonempty ((vecRibbonMod r k hr)ᘁ ≅ vecRibbonMod r k hr) := by
  obtain ⟨e⟩ := vecRep_rightDual_iso r k hr hk
  exact ⟨ribbonIsoMk e⟩

lemma spinRibbonMod_rightDual_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (s : Bool) :
    Nonempty ((spinRibbonMod r k hr s)ᘁ ≅
      spinRibbonMod r k hr (if r % 2 = 0 then s else !s)) := by
  obtain ⟨e⟩ := spinRep_rightDual_iso r k hr hk s
  exact ⟨ribbonIsoMk e⟩

/-! ### Section 2: Negligible Objects and Closure Properties -/

/-- A ribbon object is negligible if every endomorphism has vanishing right trace. -/
def IsNegligibleObj {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (N : RibbonSoEvenMod r hr t ht) : Prop :=
  ∀ g : N ⟶ N, TauCeti.rightTrace g = 0

namespace IsNegligibleObj

section
variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

lemma of_retract {N Y : RibbonSoEvenMod r hr t ht} (hN : IsNegligibleObj N)
    (i : Y ⟶ N) (p : N ⟶ Y) (hip : i ≫ p = 𝟙 Y) : IsNegligibleObj Y := by
  intro g
  have hg : g = i ≫ (p ≫ g) := by rw [← Category.assoc, hip, Category.id_comp]
  rw [hg, ← TauCeti.trace_eq_rightTrace, TauCeti.trace_comm, TauCeti.trace_eq_rightTrace]
  exact hN ((p ≫ g) ≫ i)

lemma of_iso {N Y : RibbonSoEvenMod r hr t ht} (hN : IsNegligibleObj N) (e : N ≅ Y) :
    IsNegligibleObj Y :=
  hN.of_retract e.inv e.hom e.inv_hom_id

lemma zero : IsNegligibleObj (0 : RibbonSoEvenMod r hr t ht) := by
  intro g
  have hg : g = 0 := Subsingleton.elim _ _
  rw [hg, ← TauCeti.trace_eq_rightTrace, TauCeti.trace_zero]

lemma biprod {N₁ N₂ : RibbonSoEvenMod r hr t ht}
    (h₁ : IsNegligibleObj N₁) (h₂ : IsNegligibleObj N₂) :
    IsNegligibleObj (N₁ ⊞ N₂) := by
  intro g
  rw [TauCeti.rightTrace_biprod, h₁ _, h₂ _, add_zero]

lemma biproduct {J : Type} [Finite J] {F : J → RibbonSoEvenMod r hr t ht}
    (hF : ∀ j, IsNegligibleObj (F j)) : IsNegligibleObj (⨁ F) := by
  intro g
  have : Fintype J := Fintype.ofFinite J
  rw [TauCeti.rightTrace_biproduct]
  exact Finset.sum_eq_zero fun j _ ↦ hF j _

lemma tensor_right {N : RibbonSoEvenMod r hr t ht} (hN : IsNegligibleObj N)
    (X : RibbonSoEvenMod r hr t ht) : IsNegligibleObj (N ⊗ X) := by
  intro g
  rw [TauCeti.rightTrace_tensorObj]
  exact hN _

lemma tensor_left (X : RibbonSoEvenMod r hr t ht) {N : RibbonSoEvenMod r hr t ht}
    (hN : IsNegligibleObj N) : IsNegligibleObj (X ⊗ N) :=
  (hN.tensor_right X).of_iso (β_ N X)

lemma rightDual {N : RibbonSoEvenMod r hr t ht} (hN : IsNegligibleObj N) :
    IsNegligibleObj (Nᘁ : RibbonSoEvenMod r hr t ht) := by
  intro g
  rw [← TauCeti.trace_eq_rightTrace, ← TauCeti.trace_rightAdjointMate]
  have h := TauCeti.trace_conj (TauCeti.pivotalIsoApp N).symm (gᘁ)
  rw [← h, TauCeti.trace_eq_rightTrace]
  exact hN _

end

lemma wallFamily {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) {L : List (MinusculeRep r)}
    {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν)
    (hwall : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ = 2 * (k : ℤ) + 2) :
    IsNegligibleObj (wordFamilyRibbonMod hr F) := by
  intro g
  apply ObjectProperty.hom_ext
  rw [RibbonSoEvenMod.rightTrace_hom]
  exact wallFamily_negligible hr hk F hwall g.hom

lemma alcove_comp_eq_zero {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k)
    {N : SoEvenRibbonAt r k hr} (hN : IsNegligibleObj N)
    (f : alcoveRibbonMod r k hr hk v ⟶ N) (g : N ⟶ alcoveRibbonMod r k hr hk v) :
    f ≫ g = 0 := by
  have htr : TauCeti.rightTrace (f ≫ g) = 0 := by
    rw [← TauCeti.trace_eq_rightTrace, TauCeti.trace_comm, TauCeti.trace_eq_rightTrace]
    exact hN (g ≫ f)
  rw [alcoveEndScalar_smul hr hk v (f ≫ g)]
  have hc : alcoveEndScalar hr hk v (f ≫ g) = 0 := by
    dsimp only [alcoveEndScalar]
    rw [htr]
    have h0 : SoEvenMod.unitScalar
        (0 : 𝟙_ (SoEvenRibbonAt r k hr) ⟶ 𝟙_ (SoEvenRibbonAt r k hr)).hom = 0 := rfl
    rw [h0, zero_div]
  rw [hc, zero_smul]

end IsNegligibleObj

/-! ### Section 3: Idempotent Splitting in `RibbonSoEvenMod` and Matrix Helpers -/

private lemma matrix_idem_split {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (hE : E * E = E) :
    ∃ (m : ℕ) (R : Matrix (Fin m) (Fin n) ℂ) (J : Matrix (Fin n) (Fin m) ℂ),
      R * J = 1 ∧ J * R = E := by
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' E
  have hTT : T ∘ₗ T = T := by
    rw [← Matrix.toLin'_mul, hE]
  let U : Submodule ℂ (Fin n → ℂ) := LinearMap.range T
  let m : ℕ := Module.finrank ℂ U
  let b : Module.Basis (Fin m) ℂ U := Module.finBasis ℂ U
  let φ : (Fin m → ℂ) ≃ₗ[ℂ] U := b.equivFun.symm
  let j : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) := U.subtype ∘ₗ φ.toLinearMap
  let r : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x ↦ φ.symm ⟨T x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (map_add T x y)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (map_smul T c x) }
  have hrj : r ∘ₗ j = LinearMap.id := by
    apply LinearMap.ext; intro y
    change φ.symm ⟨T (φ y).1, _⟩ = y
    obtain ⟨z, hz⟩ := (φ y).2
    have hT : T (φ y).1 = (φ y).1 := by
      rw [← hz]
      exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g z) hTT
    have hsub : (⟨T (φ y).1, LinearMap.mem_range.mpr ⟨(φ y).1, rfl⟩⟩ : U) = φ y :=
      Subtype.ext hT
    rw [hsub, LinearEquiv.symm_apply_apply]
  have hjr : j ∘ₗ r = T := by
    apply LinearMap.ext; intro x
    change (φ (φ.symm ⟨T x, _⟩)).1 = T x
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨m, LinearMap.toMatrix' r, LinearMap.toMatrix' j, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hrj, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hjr, LinearMap.toMatrix'_toLin']

private noncomputable def matToBiprodHom {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (v : soEvenAlcove r k) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (⨁ fun _ : Fin m ↦ alcoveRibbonMod r k hr hk v) ⟶
      (⨁ fun _ : Fin n ↦ alcoveRibbonMod r k hr hk v) :=
  biproduct.matrix fun i j ↦ A i j • 𝟙 (alcoveRibbonMod r k hr hk v)

private lemma ι_matToBiprodHom_π {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (v : soEvenAlcove r k) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) :
    biproduct.ι (fun _ : Fin m ↦ alcoveRibbonMod r k hr hk v) i ≫
      matToBiprodHom (hr := hr) (hk := hk) v A ≫
      biproduct.π (fun _ : Fin n ↦ alcoveRibbonMod r k hr hk v) j =
    A i j • 𝟙 (alcoveRibbonMod r k hr hk v) := by
  simp only [matToBiprodHom, biproduct.matrix_π, biproduct.ι_desc]

private lemma matToBiprodHom_one {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (v : soEvenAlcove r k) (n : ℕ) :
    matToBiprodHom (hr := hr) (hk := hk) v (1 : Matrix (Fin n) (Fin n) ℂ) = 𝟙 _ := by
  apply biproduct.hom_ext'; intro i
  apply biproduct.hom_ext; intro j
  rw [Category.assoc, ι_matToBiprodHom_π, Category.comp_id, biproduct.ι_π, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma matToBiprodHom_mul {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    (v : soEvenAlcove r k) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    matToBiprodHom (hr := hr) (hk := hk) v (A * B) =
      matToBiprodHom (hr := hr) (hk := hk) v A ≫
        matToBiprodHom (hr := hr) (hk := hk) v B := by
  apply biproduct.hom_ext'; intro i
  apply biproduct.hom_ext; intro k'
  rw [Category.assoc, Category.assoc]
  calc biproduct.ι (fun _ : Fin l ↦ alcoveRibbonMod r k hr hk v) i ≫
        matToBiprodHom (hr := hr) (hk := hk) v (A * B) ≫
        biproduct.π (fun _ : Fin n ↦ alcoveRibbonMod r k hr hk v) k'
      = (∑ j : Fin m, A i j * B j k') • 𝟙 (alcoveRibbonMod r k hr hk v) := by
        rw [ι_matToBiprodHom_π, Matrix.mul_apply]
    _ = ∑ j : Fin m, (A i j • 𝟙 (alcoveRibbonMod r k hr hk v)) ≫
          (B j k' • 𝟙 (alcoveRibbonMod r k hr hk v)) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]
    _ = ∑ j : Fin m,
          (biproduct.ι (fun _ : Fin l ↦ alcoveRibbonMod r k hr hk v) i ≫
            matToBiprodHom (hr := hr) (hk := hk) v A ≫
            biproduct.π (fun _ : Fin m ↦ alcoveRibbonMod r k hr hk v) j) ≫
          (biproduct.ι (fun _ : Fin m ↦ alcoveRibbonMod r k hr hk v) j ≫
            matToBiprodHom (hr := hr) (hk := hk) v B ≫
            biproduct.π (fun _ : Fin n ↦ alcoveRibbonMod r k hr hk v) k') := by
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [ι_matToBiprodHom_π, ι_matToBiprodHom_π]
    _ = biproduct.ι (fun _ : Fin l ↦ alcoveRibbonMod r k hr hk v) i ≫
          matToBiprodHom (hr := hr) (hk := hk) v A ≫
          (∑ j : Fin m,
            biproduct.π (fun _ : Fin m ↦ alcoveRibbonMod r k hr hk v) j ≫
              biproduct.ι (fun _ : Fin m ↦ alcoveRibbonMod r k hr hk v) j) ≫
          matToBiprodHom (hr := hr) (hk := hk) v B ≫
          biproduct.π (fun _ : Fin n ↦ alcoveRibbonMod r k hr hk v) k' := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = biproduct.ι (fun _ : Fin l ↦ alcoveRibbonMod r k hr hk v) i ≫
          (matToBiprodHom (hr := hr) (hk := hk) v A ≫
            matToBiprodHom (hr := hr) (hk := hk) v B) ≫
          biproduct.π (fun _ : Fin n ↦ alcoveRibbonMod r k hr hk v) k' := by
        rw [biproduct.total, Category.id_comp, Category.assoc]

private lemma split_ribbon_idempotent {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X : RibbonSoEvenMod r hr t ht} (f : X ⟶ X) (hf : f ≫ f = f) :
    ∃ (Y : RibbonSoEvenMod r hr t ht) (ι : Y ⟶ X) (ρ : X ⟶ Y),
      ι ≫ ρ = 𝟙 Y ∧ ρ ≫ ι = f := by
  let sub : SoEvenMod.SoEvenSubmod X.obj :=
    { toSubmodule := LinearMap.range f.hom.toLinearMap
      wtProj_mem := fun w _ ⟨x, hx⟩ ↦ by
        rw [← hx]
        refine ⟨X.obj.wtProj w x, ?_⟩
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (f.hom.map_wtProj w)
      opE_mem := fun i _ ⟨x, hx⟩ ↦ by
        rw [← hx]
        refine ⟨X.obj.opE i x, ?_⟩
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (f.hom.map_opE i)
      opF_mem := fun i _ ⟨x, hx⟩ ↦ by
        rw [← hx]
        refine ⟨X.obj.opF i x, ?_⟩
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (f.hom.map_opF i) }
  let ι₀ : sub.toSubMod ⟶ X.obj := sub.subtypeHom
  let ρ₀ : X.obj ⟶ sub.toSubMod :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨f.hom.toLinearMap x, ⟨x, rfl⟩⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x) }
      map_wtProj := fun w ↦ by
        apply LinearMap.ext; intro x; apply Subtype.ext
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (f.hom.map_wtProj w)
      map_opE := fun i ↦ by
        apply LinearMap.ext; intro x; apply Subtype.ext
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (f.hom.map_opE i)
      map_opF := fun i ↦ by
        apply LinearMap.ext; intro x; apply Subtype.ext
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) (f.hom.map_opF i) }
  have hιρ : ι₀ ≫ ρ₀ = 𝟙 sub.toSubMod := by
    apply SoEvenModHom.ext; apply LinearMap.ext; rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    have hff := congrArg (fun g : X ⟶ X ↦ g.hom.toLinearMap x) hf
    exact hff
  have hρι : ρ₀ ≫ ι₀ = f.hom := by
    apply SoEvenModHom.ext; apply LinearMap.ext; intro x; rfl
  let Y : RibbonSoEvenMod r hr t ht :=
    ⟨sub.toSubMod, SoEvenMod.isRibbonObj_of_retract X.property ι₀ ρ₀ hιρ⟩
  refine ⟨Y, ObjectProperty.homMk ι₀, ObjectProperty.homMk ρ₀, ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ hιρ
  · exact ObjectProperty.hom_ext _ hρι

/-! ### Section 4: Tilting Objects `isTiltingObj` and Closure Properties -/

/-- Canonical semisimple model `⨁ fun v ↦ ⨁ fun _ : Fin (n v) ↦ alcoveRibbonMod v`. -/
noncomputable abbrev alcoveSum (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k)
    (n : soEvenAlcove r k → ℕ) : SoEvenRibbonAt r k hr :=
  ⨁ fun v : soEvenAlcove r k ↦ ⨁ fun _ : Fin (n v) ↦ alcoveRibbonMod r k hr hk v

/-- An object of `SoEvenRibbonAt r k hr` is *tilting* if it is isomorphic to the direct sum of
copies of alcove modules `alcoveRibbonMod v` and a negligible object. -/
def isTiltingObj (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    ObjectProperty (SoEvenRibbonAt r k hr) :=
  fun X ↦ ∃ (n : soEvenAlcove r k → ℕ) (N : SoEvenRibbonAt r k hr),
    IsNegligibleObj N ∧ Nonempty (X ≅ alcoveSum r k hr hk n ⊞ N)

lemma isTiltingObj_of_iso {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {X Y : SoEvenRibbonAt r k hr} (hX : isTiltingObj r k hr hk X) (e : X ≅ Y) :
    isTiltingObj r k hr hk Y := by
  obtain ⟨n, N, hN, ⟨i⟩⟩ := hX
  exact ⟨n, N, hN, ⟨e.symm ≪≫ i⟩⟩

private noncomputable def biproductZeroIso {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {J : Type} [Finite J] (F : J → RibbonSoEvenMod r hr t ht)
    (hJ : IsEmpty J) : (⨁ F) ≅ (0 : RibbonSoEvenMod r hr t ht) :=
  { hom := 0
    inv := 0
    hom_inv_id := by
      apply biproduct.hom_ext; intro j; exact hJ.elim j
    inv_hom_id := Subsingleton.elim _ _ }

private noncomputable def alcoveSum_zero_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    alcoveSum r k hr hk 0 ≅ (0 : SoEvenRibbonAt r k hr) :=
  { hom := 0
    inv := 0
    hom_inv_id := by
      apply biproduct.hom_ext; intro v
      apply biproduct.hom_ext; intro i
      exact i.elim0
    inv_hom_id := Subsingleton.elim _ _ }

private noncomputable def biprodZeroLeftIso {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : (0 : C) ⊞ X ≅ X :=
  { hom := biprod.snd
    inv := biprod.inr
    hom_inv_id := by
      apply biprod.hom_ext'
      · exact Subsingleton.elim _ _
      · simp
    inv_hom_id := by simp }

private noncomputable def biprodZeroRightIso {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : X ⊞ (0 : C) ≅ X :=
  { hom := biprod.fst
    inv := biprod.inl
    hom_inv_id := by
      apply biprod.hom_ext'
      · simp
      · exact Subsingleton.elim _ _
    inv_hom_id := by simp }

lemma isTiltingObj_negligible {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {N : SoEvenRibbonAt r k hr} (hN : IsNegligibleObj N) :
    isTiltingObj r k hr hk N := by
  refine ⟨0, N, hN, ⟨?_⟩⟩
  exact (biprodZeroLeftIso N).symm ≪≫
    biprod.mapIso (alcoveSum_zero_iso r k hr hk).symm (Iso.refl N)

lemma isTiltingObj_zero (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    isTiltingObj r k hr hk (0 : SoEvenRibbonAt r k hr) :=
  isTiltingObj_negligible IsNegligibleObj.zero

private noncomputable def alcoveSum_single_iso {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v : soEvenAlcove r k) :
    alcoveRibbonMod r k hr hk v ≅
      alcoveSum r k hr hk (fun u ↦ if u = v then 1 else 0) := by
  let M := alcoveRibbonMod r k hr hk
  let n : soEvenAlcove r k → ℕ := fun u ↦ if u = v then 1 else 0
  have hnv : n v = 1 := by simp [n]
  let i0 : Fin (n v) := ⟨0, by omega⟩
  refine
    { hom := biproduct.ι (fun _ : Fin (n v) ↦ M v) i0 ≫
        biproduct.ι (fun u ↦ ⨁ fun _ : Fin (n u) ↦ M u) v
      inv := biproduct.π (fun u ↦ ⨁ fun _ : Fin (n u) ↦ M u) v ≫
        biproduct.π (fun _ : Fin (n v) ↦ M v) i0
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc (biproduct.ι _ v), biproduct.ι_π]
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, biproduct.ι_π]; rfl
      inv_hom_id := by
        apply biproduct.hom_ext'; intro u
        apply biproduct.hom_ext; intro w
        by_cases huv : u = v
        · subst u
          by_cases hwv : w = v
          · subst w
            apply biproduct.hom_ext'; intro a
            apply biproduct.hom_ext; intro b
            have ha : a = i0 := Fin.ext (by
              have hlt : a.1 < n v := a.isLt
              change a.1 = 0; omega)
            have hb : b = i0 := Fin.ext (by
              have hlt : b.1 < n v := b.isLt
              change b.1 = 0; omega)
            subst a; subst b
            dsimp only [M, n]
            simp only [Category.assoc, biproduct.ι_π_assoc, ↓reduceDIte, eqToHom_refl,
              Category.id_comp, Category.comp_id, biproduct.ι_π]
          · simp only [Category.assoc, Category.comp_id]
            dsimp only [M, n]
            rw [biproduct.ι_π]
            simp only [Ne.symm hwv, ↓reduceDIte, comp_zero]
        · have hempty : IsEmpty (Fin (n u)) := by
            refine ⟨fun a ↦ ?_⟩
            have := a.isLt; simp [n, huv] at this
          apply biproduct.hom_ext'; intro a; exact hempty.elim a }

lemma isTiltingObj_alcove {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    isTiltingObj r k hr hk (alcoveRibbonMod r k hr hk v) := by
  refine ⟨fun u ↦ if u = v then 1 else 0, 0, IsNegligibleObj.zero, ⟨?_⟩⟩
  exact alcoveSum_single_iso hr hk v ≪≫ (biprodZeroRightIso _).symm

lemma isTiltingObj_unit (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    isTiltingObj r k hr hk (𝟙_ (SoEvenRibbonAt r k hr)) := by
  obtain ⟨e⟩ := alcoveRibbonMod_unit_iso r k hr hk
  exact isTiltingObj_of_iso (isTiltingObj_alcove hr hk (soEvenUnit r k)) e

private noncomputable def biproductFinAddIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] (X : C) (a b : ℕ) :
    (⨁ fun _ : Fin a ↦ X) ⊞ (⨁ fun _ : Fin b ↦ X) ≅ (⨁ fun _ : Fin (a + b) ↦ X) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  refine
    { hom := biprod.desc
        (biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (a + b) ↦ X) (e (.inl i)))
        (biproduct.desc fun j ↦ biproduct.ι (fun _ : Fin (a + b) ↦ X) (e (.inr j)))
      inv := biproduct.desc fun k ↦ match e.symm k with
        | .inl i => biproduct.ι (fun _ : Fin a ↦ X) i ≫ biprod.inl
        | .inr j => biproduct.ι (fun _ : Fin b ↦ X) j ≫ biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biproduct.hom_ext'; intro i
          simp [Equiv.symm_apply_apply]
        · apply biproduct.hom_ext'; intro j
          simp [Equiv.symm_apply_apply]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro k
        rw [Category.comp_id, biproduct.ι_desc_assoc]
        cases h : e.symm k with
        | inl i =>
          have hk : e (.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
          simp [hk]
        | inr j =>
          have hk : e (.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
          simp [hk] }

private noncomputable def biproductBiprodDistrib {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {J : Type} [Finite J] (F G : J → C) :
    (⨁ F) ⊞ (⨁ G) ≅ ⨁ fun j ↦ F j ⊞ G j :=
  { hom := biprod.desc
      (biproduct.desc fun j ↦ biprod.inl ≫ biproduct.ι (fun j ↦ F j ⊞ G j) j)
      (biproduct.desc fun j ↦ biprod.inr ≫ biproduct.ι (fun j ↦ F j ⊞ G j) j)
    inv := biproduct.desc fun j ↦ biprod.desc
      (biproduct.ι F j ≫ biprod.inl) (biproduct.ι G j ≫ biprod.inr)
    hom_inv_id := by
      apply biprod.hom_ext'
      · apply biproduct.hom_ext'; intro j; simp [Category.assoc]
      · apply biproduct.hom_ext'; intro j; simp [Category.assoc]
    inv_hom_id := by
      apply biproduct.hom_ext'; intro j
      apply biprod.hom_ext' <;> simp [Category.assoc] }

private noncomputable def alcoveSum_add_iso {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (n₁ n₂ : soEvenAlcove r k → ℕ) :
    alcoveSum r k hr hk n₁ ⊞ alcoveSum r k hr hk n₂ ≅
      alcoveSum r k hr hk (n₁ + n₂) :=
  biproductBiprodDistrib _ _ ≪≫
    biproduct.mapIso fun v ↦ biproductFinAddIso (alcoveRibbonMod r k hr hk v) (n₁ v) (n₂ v)

private noncomputable def biprodSwapMid {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] (A B D E : C) :
    (A ⊞ B) ⊞ (D ⊞ E) ≅ (A ⊞ D) ⊞ (B ⊞ E) :=
  { hom := biprod.desc
      (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
      (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
    inv := biprod.desc
      (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
      (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
    hom_inv_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [Category.assoc]
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [Category.assoc] }

lemma isTiltingObj_biprod {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {X Y : SoEvenRibbonAt r k hr}
    (hX : isTiltingObj r k hr hk X) (hY : isTiltingObj r k hr hk Y) :
    isTiltingObj r k hr hk (X ⊞ Y) := by
  obtain ⟨n₁, N₁, hN₁, ⟨e₁⟩⟩ := hX
  obtain ⟨n₂, N₂, hN₂, ⟨e₂⟩⟩ := hY
  refine ⟨n₁ + n₂, N₁ ⊞ N₂, hN₁.biprod hN₂, ⟨?_⟩⟩
  exact biprod.mapIso e₁ e₂ ≪≫ biprodSwapMid _ _ _ _ ≪≫
    biprod.mapIso (alcoveSum_add_iso hr hk n₁ n₂) (Iso.refl _)

private noncomputable def biproductFinSuccIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {n : ℕ} (F : Fin (n + 1) → C) :
    (⨁ F) ≅ F 0 ⊞ (⨁ fun i : Fin n ↦ F i.succ) :=
  { hom := biproduct.desc (Fin.cases biprod.inl fun i ↦
      biproduct.ι (fun j : Fin n ↦ F j.succ) i ≫ biprod.inr)
    inv := biprod.desc (biproduct.ι F 0)
      (biproduct.desc fun i : Fin n ↦ biproduct.ι F i.succ)
    hom_inv_id := by
      apply biproduct.hom_ext'; intro k
      refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
    inv_hom_id := by
      apply biprod.hom_ext'
      · simp
      · apply biproduct.hom_ext'; intro i; simp }

lemma isTiltingObj_biproduct_fin {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {n : ℕ} {F : Fin n → SoEvenRibbonAt r k hr}
    (hF : ∀ i, isTiltingObj r k hr hk (F i)) :
    isTiltingObj r k hr hk (⨁ F) := by
  induction n with
  | zero =>
    exact isTiltingObj_of_iso (isTiltingObj_zero r k hr hk)
      (biproductZeroIso F inferInstance).symm
  | succ n ih =>
    have h0 := hF 0
    have htail := ih (F := fun i : Fin n ↦ F i.succ) (fun i ↦ hF i.succ)
    exact isTiltingObj_of_iso (isTiltingObj_biprod h0 htail) (biproductFinSuccIso F).symm

private noncomputable def biproductEquivIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {J K : Type} [Finite J] [Finite K] (e : J ≃ K) (F : K → C) :
    (⨁ fun i : J ↦ F (e i)) ≅ ⨁ F :=
  { hom := biproduct.desc fun i ↦ biproduct.ι F (e i)
    inv := biproduct.lift fun i ↦ biproduct.π F (e i)
    hom_inv_id := by
      classical
      apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      rw [Category.assoc, Category.assoc, Category.comp_id, biproduct.ι_desc_assoc,
        biproduct.lift_π, biproduct.ι_π, biproduct.ι_π]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
        simp only [hij, hne, ↓reduceDIte]
    inv_hom_id := by
      have : Fintype J := Fintype.ofFinite J
      have : Fintype K := Fintype.ofFinite K
      rw [biproduct.lift_desc]
      calc ∑ i : J, biproduct.π F (e i) ≫ biproduct.ι F (e i)
          = ∑ k : K, biproduct.π F k ≫ biproduct.ι F k :=
            Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = 𝟙 (⨁ F) := biproduct.total }

lemma isTiltingObj_biproduct {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {J : Type} [Finite J] {F : J → SoEvenRibbonAt r k hr}
    (hF : ∀ j, isTiltingObj r k hr hk (F j)) :
    isTiltingObj r k hr hk (⨁ F) := by
  have : Fintype J := Fintype.ofFinite J
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  exact isTiltingObj_of_iso (isTiltingObj_biproduct_fin fun i ↦ hF (e.symm i))
    (biproductEquivIso e.symm F)

/-! ### Section 5: Closure of `isTiltingObj` under Retracts -/

private lemma alcoveSum_comp_negligible_eq_zero {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {n : soEvenAlcove r k → ℕ} {N : SoEvenRibbonAt r k hr} (hN : IsNegligibleObj N)
    (a : alcoveSum r k hr hk n ⟶ N) (b : N ⟶ alcoveSum r k hr hk n) :
    a ≫ b = 0 := by
  apply biproduct.hom_ext'; intro u
  apply biproduct.hom_ext; intro v
  apply biproduct.hom_ext'; intro i
  apply biproduct.hom_ext; intro j
  simp only [comp_zero, zero_comp]
  by_cases huv : u = v
  · subst huv
    let M := alcoveRibbonMod r k hr hk
    have h := hN.alcove_comp_eq_zero hr hk u
      (biproduct.ι (fun _ : Fin (n u) ↦ M u) i ≫
        biproduct.ι (fun w ↦ ⨁ fun _ : Fin (n w) ↦ M w) u ≫ a)
      (b ≫ biproduct.π (fun w ↦ ⨁ fun _ : Fin (n w) ↦ M w) u ≫
        biproduct.π (fun _ : Fin (n u) ↦ M u) j)
    simpa only [Category.assoc] using h
  · exact alcoveRibbonMod_hom_eq_zero_of_ne hr hk huv _

private lemma split_alcoveSum_idem {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {n : soEvenAlcove r k → ℕ}
    (e : alcoveSum r k hr hk n ⟶ alcoveSum r k hr hk n) (he : e ≫ e = e) :
    ∃ (m : soEvenAlcove r k → ℕ)
      (s : alcoveSum r k hr hk m ⟶ alcoveSum r k hr hk n)
      (q : alcoveSum r k hr hk n ⟶ alcoveSum r k hr hk m),
      s ≫ q = 𝟙 _ ∧ q ≫ s = e := by
  let M := alcoveRibbonMod r k hr hk
  let F : soEvenAlcove r k → SoEvenRibbonAt r k hr := fun w ↦ ⨁ fun _ : Fin (n w) ↦ M w
  let ev : ∀ v : soEvenAlcove r k, F v ⟶ F v :=
    fun v ↦ biproduct.ι F v ≫ e ≫ biproduct.π F v
  have hoff : ∀ u v : soEvenAlcove r k, u ≠ v →
      biproduct.ι F u ≫ e ≫ biproduct.π F v = 0 := by
    intro u v huv
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    simp only [comp_zero, zero_comp]
    exact alcoveRibbonMod_hom_eq_zero_of_ne hr hk huv _
  have hev_idem : ∀ v, ev v ≫ ev v = ev v := by
    intro v
    dsimp only [ev]
    calc (biproduct.ι F v ≫ e ≫ biproduct.π F v) ≫
            (biproduct.ι F v ≫ e ≫ biproduct.π F v)
        = ∑ w : soEvenAlcove r k,
            (biproduct.ι F v ≫ e ≫ biproduct.π F w) ≫
              (biproduct.ι F w ≫ e ≫ biproduct.π F v) := by
          rw [Finset.sum_eq_single v]
          · intro w _ hwv; rw [hoff v w hwv.symm, zero_comp]
          · intro h; exact (h (Finset.mem_univ v)).elim
      _ = biproduct.ι F v ≫ e ≫ (∑ w, biproduct.π F w ≫ biproduct.ι F w) ≫ e ≫
            biproduct.π F v := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = biproduct.ι F v ≫ (e ≫ e) ≫ biproduct.π F v := by
          rw [biproduct.total, Category.id_comp, Category.assoc]
      _ = biproduct.ι F v ≫ e ≫ biproduct.π F v := by rw [he]
  have hsplit_v : ∀ v : soEvenAlcove r k,
      ∃ (mv : ℕ) (sv : (⨁ fun _ : Fin mv ↦ M v) ⟶ F v)
        (qv : F v ⟶ (⨁ fun _ : Fin mv ↦ M v)),
        sv ≫ qv = 𝟙 _ ∧ qv ≫ sv = ev v := by
    intro v
    let Ev : Matrix (Fin (n v)) (Fin (n v)) ℂ := fun i j ↦
      alcoveEndScalar hr hk v
        (biproduct.ι (fun _ : Fin (n v) ↦ M v) i ≫ ev v ≫
          biproduct.π (fun _ : Fin (n v) ↦ M v) j)
    have hmat : matToBiprodHom (hr := hr) (hk := hk) v Ev = ev v := by
      apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      rw [Category.assoc, Category.assoc, ι_matToBiprodHom_π]
      exact (alcoveEndScalar_smul hr hk v _).symm
    have hEv_idem : Ev * Ev = Ev := by
      ext i j
      have hm := congrArg
        (fun f ↦ biproduct.ι (fun _ : Fin (n v) ↦ M v) i ≫ f ≫
          biproduct.π (fun _ : Fin (n v) ↦ M v) j)
        ((matToBiprodHom_mul v Ev Ev).trans (by rw [hmat, hev_idem v, ← hmat]))
      rw [ι_matToBiprodHom_π, ι_matToBiprodHom_π] at hm
      exact alcoveRibbonMod_smul_id_inj hr hk v hm
    obtain ⟨mv, Rv, Jv, hRJ, hJR⟩ := matrix_idem_split Ev hEv_idem
    refine ⟨mv, matToBiprodHom (hr := hr) (hk := hk) v Rv,
      matToBiprodHom (hr := hr) (hk := hk) v Jv, ?_, ?_⟩
    · rw [← matToBiprodHom_mul, hRJ, matToBiprodHom_one]
    · rw [← matToBiprodHom_mul, hJR, hmat]
  choose mv sv qv hsq hqs using hsplit_v
  refine ⟨mv, biproduct.map sv, biproduct.map qv, ?_, ?_⟩
  · apply biproduct.hom_ext'; intro v
    simp only [biproduct.ι_map_assoc, biproduct.ι_map, Category.comp_id]
    rw [← Category.assoc, hsq v, Category.id_comp]
  · apply biproduct.hom_ext'; intro u
    apply biproduct.hom_ext; intro v
    simp only [biproduct.ι_map_assoc, biproduct.map_π, Category.assoc]
    by_cases huv : u = v
    · subst huv
      rw [biproduct.ι_π_assoc]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
      exact hqs u
    · rw [biproduct.ι_π_assoc]
      simp only [huv, ↓reduceDIte, zero_comp, comp_zero]
      exact (hoff u v huv).symm

/-- `isTiltingObj` is closed under retracts (direct summands). -/
theorem isTiltingObj_of_retract {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {T X : SoEvenRibbonAt r k hr} (hT : isTiltingObj r k hr hk T)
    (i : X ⟶ T) (p : T ⟶ X) (hip : i ≫ p = 𝟙 X) :
    isTiltingObj r k hr hk X := by
  obtain ⟨n, N, hN, ⟨eT⟩⟩ := hT
  let S := alcoveSum r k hr hk n
  let i' : X ⟶ S ⊞ N := i ≫ eT.hom
  let p' : S ⊞ N ⟶ X := eT.inv ≫ p
  have hip' : i' ≫ p' = 𝟙 X := by
    simp only [i', p', Category.assoc, Iso.hom_inv_id_assoc, hip]
  let e : S ⊞ N ⟶ S ⊞ N := p' ≫ i'
  have he : e ≫ e = e := by
    simp only [e, Category.assoc]; rw [← Category.assoc i' p' i', hip', Category.id_comp]
  let eSS : S ⟶ S := biprod.inl ≫ e ≫ biprod.fst
  let eSN : S ⟶ N := biprod.inl ≫ e ≫ biprod.snd
  let eNS : N ⟶ S := biprod.inr ≫ e ≫ biprod.fst
  have hSNS : eSN ≫ eNS = 0 := alcoveSum_comp_negligible_eq_zero hN eSN eNS
  have heSS : eSS ≫ eSS = eSS := by
    have h1 : biprod.inl ≫ (e ≫ e) ≫ biprod.fst = eSS := by rw [he]
    calc eSS ≫ eSS = eSS ≫ eSS + eSN ≫ eNS := by rw [hSNS, add_zero]
      _ = biprod.inl ≫ e ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e ≫ biprod.fst := by
          dsimp only [eSS, eSN, eNS]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = biprod.inl ≫ (e ≫ e) ≫ biprod.fst := by
          rw [biprod.total, Category.id_comp]
          simp only [Category.assoc]
      _ = eSS := h1
  obtain ⟨m, s, q, hsq, hqs⟩ := split_alcoveSum_idem eSS heSS
  let S' := alcoveSum r k hr hk m
  let α : S' ⟶ X := s ≫ biprod.inl ≫ p'
  let β : X ⟶ S' := i' ≫ biprod.fst ≫ q
  have hαβ : α ≫ β = 𝟙 S' := by
    calc α ≫ β = s ≫ (biprod.inl ≫ (p' ≫ i') ≫ biprod.fst) ≫ q := by
          simp only [α, β, Category.assoc]
      _ = s ≫ eSS ≫ q := rfl
      _ = (s ≫ q) ≫ (s ≫ q) := by rw [← hqs]; simp only [Category.assoc]
      _ = 𝟙 S' := by rw [hsq, Category.id_comp]
  let f : X ⟶ X := 𝟙 X - β ≫ α
  have hf : f ≫ f = f := by
    dsimp only [f]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc]
    rw [← Category.assoc α β α, hαβ, Category.id_comp]
    abel
  obtain ⟨N', ιN, ρN, hιρ, hρι⟩ := split_ribbon_idempotent f hf
  have hιNβ : ιN ≫ β = 0 := by
    have h0 : ρN ≫ ιN ≫ β = 0 := by
      rw [← Category.assoc, hρι]
      dsimp only [f]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hαβ, Category.comp_id, sub_self]
    calc ιN ≫ β = (ιN ≫ ρN) ≫ ιN ≫ β := by rw [hιρ, Category.id_comp]
      _ = ιN ≫ (ρN ≫ ιN ≫ β) := by simp only [Category.assoc]
      _ = 0 := by rw [h0, comp_zero]
  have hαρN : α ≫ ρN = 0 := by
    have h0 : α ≫ ρN ≫ ιN = 0 := by
      rw [hρι]
      dsimp only [f]
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hαβ,
        Category.id_comp, sub_self]
    calc α ≫ ρN = (α ≫ ρN) ≫ (ιN ≫ ρN) := by rw [hιρ, Category.comp_id]
      _ = (α ≫ ρN ≫ ιN) ≫ ρN := by simp only [Category.assoc]
      _ = 0 := by rw [h0, zero_comp]
  have hXiso : X ≅ S' ⊞ N' :=
    { hom := biprod.lift β ρN
      inv := biprod.desc α ιN
      hom_inv_id := by
        rw [biprod.lift_desc, hρι]
        dsimp only [f]; abel
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [Category.assoc, hαβ, hιNβ, hαρN, hιρ] }
  have hi_fst : i' ≫ biprod.fst = i' ≫ biprod.fst ≫ eSS + i' ≫ biprod.snd ≫ eNS := by
    have hie : i' ≫ e = i' := by
      dsimp only [e]; rw [← Category.assoc, hip', Category.id_comp]
    calc i' ≫ biprod.fst = (i' ≫ 𝟙 (S ⊞ N) ≫ e) ≫ biprod.fst := by
          rw [Category.id_comp, hie]
      _ = i' ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e ≫ biprod.fst := by
          rw [biprod.total]; simp only [Category.assoc]
      _ = i' ≫ biprod.fst ≫ eSS + i' ≫ biprod.snd ≫ eNS := by
          dsimp only [eSS, eNS]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  let u : N' ⟶ N := ιN ≫ i' ≫ biprod.snd
  let wN : N ⟶ X := eNS ≫ biprod.inl ≫ p' + biprod.inr ≫ p'
  let v : N ⟶ N' := wN ≫ ρN
  have huv : u ≫ v = 𝟙 N' := by
    have hid : 𝟙 X = β ≫ α + (i' ≫ biprod.snd) ≫ wN := by
      calc 𝟙 X = i' ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ p' := by
            rw [biprod.total, Category.id_comp, hip']
        _ = (i' ≫ biprod.fst) ≫ biprod.inl ≫ p' +
              i' ≫ biprod.snd ≫ biprod.inr ≫ p' := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        _ = (i' ≫ biprod.fst ≫ eSS + i' ≫ biprod.snd ≫ eNS) ≫ biprod.inl ≫ p' +
              i' ≫ biprod.snd ≫ biprod.inr ≫ p' := by rw [hi_fst]
        _ = β ≫ α + (i' ≫ biprod.snd) ≫ wN := by
            rw [← hqs]
            dsimp only [β, α, wN]
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
            abel
    have hzero : ιN ≫ (β ≫ α) ≫ ρN = 0 := by
      rw [Category.assoc, ← Category.assoc ιN β, hιNβ, zero_comp]
    calc u ≫ v = ιN ≫ ((i' ≫ biprod.snd) ≫ wN) ≫ ρN := by
          simp only [u, v, Category.assoc]
      _ = ιN ≫ (β ≫ α) ≫ ρN + ιN ≫ ((i' ≫ biprod.snd) ≫ wN) ≫ ρN := by
          rw [hzero, zero_add]
      _ = ιN ≫ (β ≫ α + (i' ≫ biprod.snd) ≫ wN) ≫ ρN := by
          rw [← Preadditive.comp_add, ← Preadditive.add_comp]
      _ = ιN ≫ 𝟙 X ≫ ρN := by rw [← hid]
      _ = 𝟙 N' := by rw [Category.id_comp, hιρ]
  exact ⟨m, N', hN.of_retract u v huv, ⟨hXiso⟩⟩

end CategoryTheory
