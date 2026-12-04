module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.GolayCovering
import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
import PaperLib.LinearAlgebra.IntegralLattice.LeechDeepHole
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessComposite
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessGolay
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessSmall
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.RootSystemClassification
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.VenkovDesign
import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Golay.Roots
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionB.Golay
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.HalfLattice
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ModTwo
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.ReferenceLattices

/-!
# Coarse Covering Bound for the Leech Lattice

This file establishes `O(Λ)`-transitivity on Type-4 half-lattice cosets and uses a pure-`ℚ`
halving contraction via the standard cross `2 e₀ ± 2 eᵢ ∈ Λ` to prove the coarse covering
bound `∀ v : Fin 24 → ℚ, ∃ x ∈ Λ, ‖v - x‖² ≤ 11 / 5 < 9 / 4`.

## Main results

* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.existsUnique_rootfulNiemeierType_of_hasRoot`
* `exists_isometry_leechLattice_sub_piSingle_zero_two`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.leechLattice_coarse_covering`

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane,
  *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.DeepHole

open TauCeti TauCeti.IntegralLattice TauCeti.BinaryGolay

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  revert x; decide

private lemma mem_constructionALattice_exists (w : BinaryGolay.constructionALattice) :
    ∃ z : Fin 24 → ℤ, (fun i ↦ (z i : ZMod 2)) ∈ BinaryGolay.code ∧
      (fun i ↦ (z i : ℚ)) = w.1 := by
  let v : Fin 24 → ℚ := w.1
  have h : v ∈ BinaryGolay.constructionALattice.carrier := w.2
  rw [constructionALattice_carrier, ConstructionA.mem_lattice] at h
  exact h

/-! ## Rootful rank-24 Niemeier classification helper -/

/-- Every positive definite even unimodular rank-`24` integral lattice with at least one root is
isometric to `r.lattice` for a unique `r : TauCeti.RootfulNiemeierType`. -/
theorem existsUnique_rootfulNiemeierType_of_hasRoot {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hpos : L.IsPosDef) (heven : L.IsEven) (huni : L.IsUnimodular)
    (hrk : Module.finrank ℤ L = 24) (hR : (L.vectorsOfNorm 2).Nonempty) :
    ∃! r : RootfulNiemeierType, Nonempty (Isometry L r.lattice) := by
  have hVenkov := PaperLib.IntegralLattice.sum_form_sq_vectorsOfNorm_two_eq L hpos heven huni hrk
  obtain ⟨r, H, hH, hmin, ⟨eGL⟩⟩ :=
    PaperLib.IntegralLattice.exists_gluedLattice_isometry_of_venkov L hpos heven huni hrk hR hVenkov
  have hglued : Nonempty (Isometry
      (DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
        r.valid_componentType H hH.isIsotropic) r.lattice) := by
    cases r <;> first
    | exact PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isSmall
        _ (by decide) H hH hmin
    | exact PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isMedium
        _ (by decide) H hH hmin
    | exact PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isGolay
        _ (by decide) H hH hmin
  obtain ⟨eN⟩ := hglued
  refine ⟨r, ⟨eGL.trans eN⟩, fun s ⟨eS⟩ ↦ ?_⟩
  have h : Nonempty (Isometry (NiemeierType.rootful s).lattice
      (NiemeierType.rootful r).lattice) := by
    rw [NiemeierType.lattice_rootful, NiemeierType.lattice_rootful]
    exact ⟨eS.symm.trans (eGL.trans eN)⟩
  exact NiemeierType.rootful.inj ((NiemeierType.nonempty_isometry_lattice_iff).mp h)

/-! ## `O(Λ)`-transitivity on Type-4 half-lattice cosets -/

/-- Every `NiemeierType.a1TwentyFourth` lattice is isometric to
`BinaryGolay.constructionALattice`. -/
private theorem nonempty_isometry_constructionALattice_a1TwentyFourth :
    Nonempty (Isometry BinaryGolay.constructionALattice
      RootfulNiemeierType.a1TwentyFourth.lattice) := by
  have hR : (BinaryGolay.constructionALattice.vectorsOfNorm 2).Nonempty := by
    refine ⟨BinaryGolay.coordinateRoot 0, ?_⟩
    rw [mem_vectorsOfNorm]
    exact BinaryGolay.norm_coordinateRoot 0
  obtain ⟨r, ⟨er⟩, -⟩ := existsUnique_rootfulNiemeierType_of_hasRoot
    BinaryGolay.constructionALattice isPosDef_constructionALattice isEven_constructionALattice
    isUnimodular_constructionALattice finrank_constructionALattice hR
  have hcnt : r.rootCount = 48 := by
    have h1 := er.representationNumber_eq 2
    rw [representationNumber_constructionALattice_two,
      RootfulNiemeierType.representationNumber_lattice_two] at h1
    exact h1.symm
  have hr : r = .a1TwentyFourth := by
    revert hcnt; cases r <;> decide
  exact hr ▸ ⟨er⟩

/-- Coordinate sign flips along any binary vector preserve `BinaryGolay.constructionALattice`. -/
private noncomputable def constructionASignFlipIsometry (S : Fin 24 → ZMod 2) :
    Isometry BinaryGolay.constructionALattice BinaryGolay.constructionALattice where
  toIsometryEquiv :=
    { toLinearEquiv := golaySignFlipMap S
      map_app' := fun x y ↦ by
        rw [constructionALattice_form, ConstructionA.form_apply, ConstructionA.form_apply,
          dotProduct, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : S i = 1 <;> simp [golaySignFlipMap_apply, hi] }
  map_carrier := by
    have hmem : ∀ x ∈ BinaryGolay.constructionALattice.carrier,
        golaySignFlipMap S x ∈ BinaryGolay.constructionALattice.carrier := by
      intro x hx
      rw [constructionALattice_carrier, ConstructionA.mem_lattice] at hx ⊢
      obtain ⟨z, hz, rfl⟩ := hx
      refine ⟨fun i ↦ if S i = 1 then -z i else z i, ?_, ?_⟩
      · have hmod : (fun i ↦ ((if S i = 1 then -z i else z i : ℤ) : ZMod 2)) =
            fun i ↦ (z i : ZMod 2) := by
          ext i
          by_cases hi : S i = 1 <;> simp [hi, CharTwo.neg_eq]
        simpa [hmod] using hz
      · ext i
        by_cases hi : S i = 1 <;> simp [golaySignFlipMap_apply, hi]
    ext x
    simp only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hmem y hy
    · intro hx
      refine ⟨golaySignFlipMap S x, hmem x hx, ?_⟩
      ext i; by_cases hi : S i = 1 <;> simp [golaySignFlipMap_apply, hi]

private lemma sum_even_of_mem_golay (z : Fin 24 → ℤ)
    (hz : (fun i ↦ (z i : ZMod 2)) ∈ BinaryGolay.code) : Even (∑ i : Fin 24, z i) := by
  have h0 : ∑ i : Fin 24, (z i : ZMod 2) = 0 :=
    (mem_singleParityCheckCode (ZMod 2) (Fin 24)).mp (BinaryGolay.code_le_singleParityCheckCode hz)
  rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact even_iff_two_dvd.mpr h0

private noncomputable def constructionAParityChar :
    BinaryGolay.constructionALattice →+ ZMod 2 where
  toFun w := (((∑ i : Fin 24, (w.1 i).num) / 2 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' w₁ w₂ := by
    obtain ⟨z₁, hz₁, hw₁⟩ := mem_constructionALattice_exists w₁
    obtain ⟨z₂, hz₂, hw₂⟩ := mem_constructionALattice_exists w₂
    have hnum1 : ∀ i, (w₁.1 i).num = z₁ i := fun i ↦ by rw [← hw₁]; simp
    have hnum2 : ∀ i, (w₂.1 i).num = z₂ i := fun i ↦ by rw [← hw₂]; simp
    have hnum12 : ∀ i, ((w₁ + w₂).1 i).num = z₁ i + z₂ i := fun i ↦ by
      change (w₁.1 i + w₂.1 i).num = _
      rw [← hw₁, ← hw₂, ← Int.cast_add, Rat.num_intCast]
    simp only [hnum1, hnum2, hnum12, Finset.sum_add_distrib]
    obtain ⟨k₁, hk₁⟩ := even_iff_two_dvd.mp (sum_even_of_mem_golay z₁ hz₁)
    obtain ⟨k₂, hk₂⟩ := even_iff_two_dvd.mp (sum_even_of_mem_golay z₂ hz₂)
    rw [hk₁, hk₂, ← mul_add, Int.mul_ediv_cancel_left (k₁ + k₂) (by decide),
      Int.mul_ediv_cancel_left k₁ (by decide), Int.mul_ediv_cancel_left k₂ (by decide),
      Int.cast_add]

private lemma constructionAParityChar_eq_zero_iff (w : BinaryGolay.constructionALattice) :
    constructionAParityChar w = 0 ↔ (w : Fin 24 → ℚ) ∈ constructionBLattice.carrier := by
  obtain ⟨z, hz, hw⟩ := mem_constructionALattice_exists w
  have hnum : ∀ i, (w.1 i).num = z i := fun i ↦ by rw [← hw]; simp
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (sum_even_of_mem_golay z hz)
  change (((∑ i : Fin 24, (w.1 i).num) / 2 : ℤ) : ZMod 2) = 0 ↔ _
  simp only [hnum, hk, Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0),
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← hw, constructionBLattice_carrier, ConstructionB.intCast_mem_lattice]
  simp only [hz, true_and]
  constructor <;> intro h <;> omega

private lemma constructionAParityChar_coordinateRoot (i : Fin 24) :
    constructionAParityChar (BinaryGolay.coordinateRoot i) = 1 := by
  have hne : (BinaryGolay.coordinateRoot i : Fin 24 → ℚ) ∉ constructionBLattice.carrier := by
    intro hmem
    have h4 := four_le_norm_constructionBLattice hmem (by
      intro h0
      have h := congrFun h0 i
      simp [BinaryGolay.coe_coordinateRoot] at h)
    have h2 := BinaryGolay.norm_coordinateRoot i
    rw [norm_apply, constructionBLattice_form, ← constructionALattice_form] at h4
    rw [norm_apply] at h2
    linarith
  rcases zmod2_eq_zero_or_one (constructionAParityChar (BinaryGolay.coordinateRoot i)) with h0 | h1
  · exact absurd ((constructionAParityChar_eq_zero_iff _).mp h0) hne
  · exact h1

private lemma exists_signFlip_matching_char
    (ψ : BinaryGolay.constructionALattice →+ ZMod 2)
    (hψ_root : ∀ i : Fin 24, ψ (BinaryGolay.coordinateRoot i) = 1) :
    ∃ S : Fin 24 → ZMod 2, ∀ w : BinaryGolay.constructionALattice,
      ψ w = 0 ↔ constructionASignFlipIsometry S w ∈ constructionBLattice.carrier := by
  let ψ₀ := constructionAParityChar
  let lift : BinaryGolay.code → BinaryGolay.constructionALattice := fun c ↦
    ⟨fun i ↦ ((c.1 i).val : ℚ), by
      rw [constructionALattice_carrier, ConstructionA.mem_lattice]
      refine ⟨fun i ↦ ((c.1 i).val : ℤ), ?_, by ext i; simp⟩
      simp⟩
  have hδ_mod2 : ∀ w₁ w₂ : BinaryGolay.constructionALattice,
      (∀ i, ((w₁.1 i).num : ZMod 2) = ((w₂.1 i).num : ZMod 2)) →
      ψ w₁ - ψ₀ w₁ = ψ w₂ - ψ₀ w₂ := by
    intro w₁ w₂ hmod
    obtain ⟨z₁, hz₁, hw₁⟩ := mem_constructionALattice_exists w₁
    obtain ⟨z₂, hz₂, hw₂⟩ := mem_constructionALattice_exists w₂
    have hnum1 : ∀ i, (w₁.1 i).num = z₁ i := fun i ↦ by rw [← hw₁]; simp
    have hnum2 : ∀ i, (w₂.1 i).num = z₂ i := fun i ↦ by rw [← hw₂]; simp
    have heven : ∀ i, 2 ∣ z₁ i - z₂ i := fun i ↦ by
      have h := hmod i
      rw [hnum1, hnum2] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact sub_eq_zero.mpr h)
    let k : Fin 24 → ℤ := fun i ↦ (z₁ i - z₂ i) / 2
    have hw_diff : w₁ - w₂ = ∑ i : Fin 24, k i • BinaryGolay.coordinateRoot i := by
      apply Subtype.ext; ext j
      change w₁.1 j - w₂.1 j = _
      rw [← hw₁, ← hw₂]
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        BinaryGolay.coe_coordinateRoot, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hk : 2 * k j = z₁ j - z₂ j := Int.mul_ediv_cancel' (heven j)
      have hkq : (2 : ℚ) * (k j : ℚ) = (z₁ j : ℚ) - (z₂ j : ℚ) := by exact_mod_cast hk
      linarith
    have hδ_zero : (ψ - ψ₀) (w₁ - w₂) = 0 := by
      rw [hw_diff, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_zsmul]
      have h0 : (ψ - ψ₀) (BinaryGolay.coordinateRoot i) = 0 := by
        simp [ψ₀, hψ_root i, constructionAParityChar_coordinateRoot i]
      rw [h0, smul_zero]
    have hsub : (ψ - ψ₀) w₁ - (ψ - ψ₀) w₂ = 0 := by rwa [map_sub] at hδ_zero
    exact sub_eq_zero.mp hsub
  let f : BinaryGolay.code →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c ↦ ψ (lift c) - ψ₀ (lift c)
      map_add' := fun c₁ c₂ ↦ by
        have h1 := hδ_mod2 (lift (c₁ + c₂)) (lift c₁ + lift c₂) fun i ↦ by
          change (((((c₁ + c₂).1 i).val : ℤ) : ℚ).num : ZMod 2) =
            ((((((c₁.1 i).val : ℤ) : ℚ) + (((c₂.1 i).val : ℤ) : ℚ)).num : ℤ) : ZMod 2)
          rw [← Int.cast_add, Rat.num_intCast, Rat.num_intCast]
          push_cast
          simp
        rw [h1, map_add, map_add]
        ring
      map_smul' := fun r c ↦ by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · have h0 := hδ_mod2 (lift 0) 0 fun i ↦ by
            change (((((0 : ZMod 2).val : ℤ) : ℚ).num : ℤ) : ZMod 2) = _
            simp
          simp [h0]
        · simp }
  let proj12 : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
    { toFun := fun v i ↦ v (Fin.castAdd 12 i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let F : (Fin 24 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    f.comp (BinaryGolay.encodingEquiv.toLinearMap.comp proj12)
  have hF_ext : ∀ c : BinaryGolay.code, F c.1 = f c := by
    intro c
    change f (BinaryGolay.encodingEquiv (fun i : Fin 12 ↦ c.1 (i.castAdd 12))) = f c
    congr 1
    apply Subtype.ext
    refine BinaryGolay.eq_of_mem_code_of_forall_castAdd_eq (BinaryGolay.encodingEquiv _).2 c.2
      fun i ↦ ?_
    simp [BinaryGolay.encodingEquiv_apply]
  let S : Fin 24 → ZMod 2 := fun i ↦ F (Pi.single i 1)
  have hS_dot : ∀ c : BinaryGolay.code, ∑ i : Fin 24, S i * c.1 i = f c := by
    intro c
    rw [← hF_ext c]
    have hexp : c.1 = ∑ i : Fin 24, c.1 i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨S, fun w ↦ ?_⟩
  let w' : BinaryGolay.constructionALattice :=
    ⟨constructionASignFlipIsometry S w,
      ((constructionASignFlipIsometry S).apply_mem_carrier_iff w.1).mpr w.2⟩
  rw [← constructionAParityChar_eq_zero_iff w']
  obtain ⟨z, hz, hw⟩ := mem_constructionALattice_exists w
  have hnum_w : ∀ i, (w.1 i).num = z i := fun i ↦ by rw [← hw]; simp
  let z' : Fin 24 → ℤ := fun i ↦ if S i = 1 then -z i else z i
  have hw' : (fun i ↦ (z' i : ℚ)) = w'.1 := by
    ext i
    have hcoe : w'.1 i = golaySignFlipMap S w.1 i := rfl
    rw [hcoe, ← hw]
    by_cases hi : S i = 1 <;> simp [z', golaySignFlipMap_apply, hi]
  have hnum_w' : ∀ i, (w'.1 i).num = z' i := fun i ↦ by rw [← hw']; simp
  have hdiff_sum : ∑ i : Fin 24, z' i =
      (∑ i : Fin 24, z i) - 2 * ∑ i : Fin 24, if S i = 1 then z i else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : S i = 1
    · simp [z', hi]; ring
    · simp [z', hi]
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (sum_even_of_mem_golay z hz)
  have hψ₀_w' : ψ₀ w' = ψ₀ w + ∑ i : Fin 24, S i * (z i : ZMod 2) := by
    change (((∑ i : Fin 24, (w'.1 i).num) / 2 : ℤ) : ZMod 2) =
      (((∑ i : Fin 24, (w.1 i).num) / 2 : ℤ) : ZMod 2) + _
    simp only [hnum_w, hnum_w', hdiff_sum, hk]
    have hdiv : (2 * k - 2 * ∑ i : Fin 24, if S i = 1 then z i else 0) / 2 =
        k - ∑ i : Fin 24, if S i = 1 then z i else 0 := by omega
    rw [hdiv, Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0), Int.cast_sub,
      CharTwo.sub_eq_add, Int.cast_sum]
    have hsum_eq : (∑ i : Fin 24, ((if S i = 1 then z i else 0 : ℤ) : ZMod 2)) =
        ∑ i : Fin 24, S i * (z i : ZMod 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_eq_zero_or_one (S i) with h | h <;> simp [h]
    rw [hsum_eq]
  have hdot_eq : ∑ i : Fin 24, S i * (z i : ZMod 2) = ψ w - ψ₀ w := by
    let c : BinaryGolay.code := ⟨fun i ↦ (z i : ZMod 2), hz⟩
    rw [show (∑ i : Fin 24, S i * (z i : ZMod 2)) = f c from hS_dot c]
    exact (hδ_mod2 w (lift c) fun i ↦ by
      rw [hnum_w]
      change (z i : ZMod 2) = (((((z i : ZMod 2).val : ℤ) : ℚ).num : ℤ) : ZMod 2)
      rw [Rat.num_intCast]
      simp).symm
  have hψ_eq : ψ₀ w' = ψ w := by
    rw [hψ₀_w', hdot_eq, add_sub_cancel]
  rw [show constructionAParityChar w' = ψ w from hψ_eq]

/-- **Transitivity of `O(Λ)` on Type-4 half-lattice cosets**: every vector `y ∈ (1/2) Λ` of
norm `2` with `∀ x ∈ Λ, ‖x - y‖² ≥ 2` is mapped by some `g ∈ O(Λ)` into `2 e₀ + Λ`. -/
theorem exists_isometry_leechLattice_sub_piSingle_zero_two {y : Fin 24 → ℚ}
    (h2y : (2 : ℚ) • y ∈ leechLattice.carrier)
    (hnorm : leechLattice.form y y = 2)
    (hmin : ∀ x ∈ leechLattice.carrier, 2 ≤ leechLattice.form (x - y) (x - y)) :
    ∃ g : Isometry leechLattice leechLattice,
      g y - Pi.single 0 (2 : ℚ) ∈ leechLattice.carrier := by
  classical
  have hy_not_mem : y ∉ leechLattice.carrier := by
    intro hy
    have h0 := hmin y hy
    simp at h0
    linarith
  have h2y_z : (2 : ℤ) • y ∈ leechLattice.carrier := by
    have h2eq : (2 : ℤ) • y = (2 : ℚ) • y := by ext i; simp
    rwa [h2eq]
  have hmin_ord : ∀ k : ℕ, 0 < k → k < 2 → (k : ℤ) • y ∉ leechLattice.carrier := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    simpa using hy_not_mem
  let hy_int : ∃ m : ℤ, (m : ℚ) = leechLattice.form y y := ⟨2, by exact_mod_cast hnorm.symm⟩
  let N := vectorNeighbor leechLattice y hy_int
  have hN_pos : N.IsPosDef := by
    rw [isPosDef_iff]
    intro v hv
    rw [vectorNeighbor_form]
    exact (isPosDef_iff leechLattice).mp isPosDef_leechLattice v hv
  have hN_even : N.IsEven :=
    isEven_vectorNeighbor isEven_leechLattice hy_int ⟨1, by rw [hnorm]; norm_num⟩
  have hN_uni : N.IsUnimodular :=
    isUnimodular_vectorNeighbor (n := 2) (by norm_num) h2y_z hmin_ord
      isUnimodular_leechLattice hy_int
  have hN_rk : Module.finrank ℤ N = 24 := by
    rw [N.finrank_carrier, Module.finrank_fin_fun]
  have hyN : y ∈ N.carrier := by
    rw [vectorNeighbor_carrier, mem_vectorNeighborCarrier_iff]
    exact ⟨0, zero_mem _, 1, by simp⟩
  have hR_nonempty : (N.vectorsOfNorm 2).Nonempty := by
    refine ⟨⟨y, hyN⟩, ?_⟩
    rw [mem_vectorsOfNorm, norm_apply, vectorNeighbor_form]
    exact hnorm
  -- Every root of `N` lies in `y + Λ_y`, and distinct non-antipodal roots are orthogonal.
  have hroot_mem : ∀ α : N, α ∈ N.vectorsOfNorm 2 →
      (α : Fin 24 → ℚ) - y ∈ leechLattice.carrier := by
    intro α hα
    have hα_mem : (α : Fin 24 → ℚ) ∈ vectorNeighborCarrier leechLattice y :=
      vectorNeighbor_carrier leechLattice y hy_int ▸ α.2
    rw [mem_vectorNeighborCarrier_iff] at hα_mem
    obtain ⟨u, hu, k, hk⟩ := hα_mem
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exfalso
      have hαL : (α : Fin 24 → ℚ) ∈ leechLattice.carrier := by
        rw [← hk, ← two_mul, mul_comm, mul_smul]
        exact add_mem (kerPairingSubmodule_le_carrier leechLattice y hu)
          (Submodule.smul_mem _ q h2y_z)
      have hα_ne : (α : Fin 24 → ℚ) ≠ 0 := by
        intro h0
        have h2 : N.norm α = 2 := mem_vectorsOfNorm.mp hα
        rw [norm_apply, vectorNeighbor_form, h0, map_zero] at h2
        norm_num at h2
      have h4 := four_le_norm_leechLattice hαL hα_ne
      have h2 : N.norm α = 2 := mem_vectorsOfNorm.mp hα
      rw [norm_apply, vectorNeighbor_form] at h2
      rw [norm_apply] at h4
      linarith
    · have heq : (α : Fin 24 → ℚ) - y = u + q • ((2 : ℤ) • y) := by
        rw [← hk, add_smul, one_smul, mul_comm, mul_smul]; abel
      rw [heq]
      exact add_mem (kerPairingSubmodule_le_carrier leechLattice y hu)
        (Submodule.smul_mem _ q h2y_z)
  have hroot_orth : ∀ α β : N, α ∈ N.vectorsOfNorm 2 → β ∈ N.vectorsOfNorm 2 →
      α ≠ β → α ≠ -β → N.form α β = 0 := by
    intro α β hα hβ hne1 hne2
    have hsubL : (α : Fin 24 → ℚ) - β ∈ leechLattice.carrier := by
      have h := sub_mem (hroot_mem α hα) (hroot_mem β hβ)
      simpa only [sub_sub_sub_cancel_right] using h
    have haddL : (α : Fin 24 → ℚ) + β ∈ leechLattice.carrier := by
      have h := add_mem (add_mem (hroot_mem α hα) (hroot_mem β hβ)) h2y_z
      have heq : ((α : Fin 24 → ℚ) - y) + ((β : Fin 24 → ℚ) - y) + (2 : ℤ) • y =
          (α : Fin 24 → ℚ) + β := by
        rw [two_zsmul]; abel
      rwa [heq] at h
    have hsub_ne : (α : Fin 24 → ℚ) - β ≠ 0 := fun h ↦ hne1 (Subtype.ext (sub_eq_zero.mp h))
    have hadd_ne : (α : Fin 24 → ℚ) + β ≠ 0 :=
      fun h ↦ hne2 (Subtype.ext (eq_neg_of_add_eq_zero_left h))
    have h4sub := four_le_norm_leechLattice hsubL hsub_ne
    have h4add := four_le_norm_leechLattice haddL hadd_ne
    have hα2 : leechLattice.form α α = 2 := by
      have h := mem_vectorsOfNorm.mp hα
      rwa [norm_apply, vectorNeighbor_form] at h
    have hβ2 : leechLattice.form β β = 2 := by
      have h := mem_vectorsOfNorm.mp hβ
      rwa [norm_apply, vectorNeighbor_form] at h
    have hsymm : leechLattice.form β α = leechLattice.form α β := leechLattice.isSymm.eq _ _
    simp only [norm_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      hsymm, hα2, hβ2] at h4sub h4add
    rw [vectorNeighbor_form]
    linarith
  -- Classify `N` via `existsUnique_rootfulNiemeierType_of_hasRoot`.
  obtain ⟨r, ⟨er⟩, -⟩ := existsUnique_rootfulNiemeierType_of_hasRoot N hN_pos hN_even hN_uni hN_rk
    hR_nonempty
  -- Non-antipodal roots of `N` are orthogonal, so every component has rank 1 (`r = A₁²⁴`).
  have hr_eq : r = .a1TwentyFourth := by
    -- If `r ≠ .a1TwentyFourth`, some component has rank ≥ 2, hence two roots with pairing `-1 ≠ 0`.
    by_contra hne
    have hex : ∃ i, 2 ≤ (r.componentType i).rank := by
      cases r with
      | a1TwentyFourth => exact absurd rfl hne
      | _ =>
        refine ⟨⟨0, by decide⟩, by decide⟩
    obtain ⟨i, hi⟩ := hex
    -- Two adjacent simple roots in component `i` (with Cartan entry `-1`):
    have hadj_gen : ∀ t : DynkinType, t.IsSimplyLaced → t.Valid → 2 ≤ t.rank →
        ∃ j₁ j₂ : Fin t.rank, j₁ ≠ j₂ ∧ t.cartanMatrix j₁ j₂ = -1 := by
      intro t ht hv hcard
      cases t with
      | A n =>
        simp only [DynkinType.rank_A] at hcard
        refine ⟨⟨0, by rw [DynkinType.rank_A]; omega⟩, ⟨1, by rw [DynkinType.rank_A]; omega⟩,
          by simp [Fin.ext_iff], ?_⟩
        rw [DynkinType.cartanMatrix_A]
        simp [CartanMatrix.A, Fin.ext_iff]
      | D n =>
        have hn4 : 4 ≤ n := DynkinType.valid_D.mp hv
        refine ⟨⟨0, by rw [DynkinType.rank_D]; omega⟩, ⟨1, by rw [DynkinType.rank_D]; omega⟩,
          by simp [Fin.ext_iff], ?_⟩
        rw [DynkinType.cartanMatrix_D]
        simp [CartanMatrix.D, Fin.ext_iff, show 2 < n by omega, show 3 < n by omega]
      | E6 =>
        refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, ?_⟩
        rw [DynkinType.cartanMatrix_E6]; decide
      | E7 =>
        refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, ?_⟩
        rw [DynkinType.cartanMatrix_E7]; decide
      | E8 =>
        refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, ?_⟩
        rw [DynkinType.cartanMatrix_E8]; decide
      | B n => exact absurd ht (DynkinType.not_isSimplyLaced_B n)
      | C n => exact absurd ht (DynkinType.not_isSimplyLaced_C n)
      | F4 => exact absurd ht DynkinType.not_isSimplyLaced_F4
      | G2 => exact absurd ht DynkinType.not_isSimplyLaced_G2
    obtain ⟨j₁, j₂, hjne, hcart⟩ :=
      hadj_gen (r.componentType i) (r.isSimplyLaced_componentType i) (r.valid_componentType i) hi
    let v₁ : ∀ k, Fin (r.componentType k).rank → ℚ := Pi.single i (Pi.single j₁ 1)
    let v₂ : ∀ k, Fin (r.componentType k).rank → ℚ := Pi.single i (Pi.single j₂ 1)
    have hv₁R : v₁ ∈ r.rootLattice.carrier := by
      rw [mem_pi_carrier_iff]
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [v₁, Pi.single_eq_same, DynkinType.mem_rootLattice_carrier_iff]
        intro j; by_cases hj : j = j₁ <;> simp [hj]
      · simp [v₁, hk]
    have hv₂R : v₂ ∈ r.rootLattice.carrier := by
      rw [mem_pi_carrier_iff]
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [v₂, Pi.single_eq_same, DynkinType.mem_rootLattice_carrier_iff]
        intro j; by_cases hj : j = j₂ <;> simp [hj]
      · simp [v₂, hk]
    have hv₁L : v₁ ∈ r.lattice.carrier := r.rootLattice_carrier_le_lattice_carrier hv₁R
    have hv₂L : v₂ ∈ r.lattice.carrier := r.rootLattice_carrier_le_lattice_carrier hv₂R
    have hform_v₁ : r.lattice.form v₁ v₁ = 2 := by
      rw [r.lattice_form, pi_form, piForm_apply, Finset.sum_eq_single i]
      · simp [v₁, DynkinType.rootLattice_form_single_single]
      · intro k _ hk; simp [v₁, hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hform_v₂ : r.lattice.form v₂ v₂ = 2 := by
      rw [r.lattice_form, pi_form, piForm_apply, Finset.sum_eq_single i]
      · simp [v₂, DynkinType.rootLattice_form_single_single]
      · intro k _ hk; simp [v₂, hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hform_12 : r.lattice.form v₁ v₂ = -1 := by
      rw [r.lattice_form, pi_form, piForm_apply, Finset.sum_eq_single i]
      · simp [v₁, v₂, DynkinType.rootLattice_form_single_single, hcart]
      · intro k _ hk; simp [v₁, hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    let α₁ : N := ⟨er.symm v₁, (er.symm.apply_mem_carrier_iff v₁).mpr hv₁L⟩
    let α₂ : N := ⟨er.symm v₂, (er.symm.apply_mem_carrier_iff v₂).mpr hv₂L⟩
    have hα₁ : α₁ ∈ N.vectorsOfNorm 2 := by
      rw [mem_vectorsOfNorm, norm_apply]; simpa [α₁] using (er.symm.map_app v₁ v₁).trans hform_v₁
    have hα₂ : α₂ ∈ N.vectorsOfNorm 2 := by
      rw [mem_vectorsOfNorm, norm_apply]; simpa [α₂] using (er.symm.map_app v₂ v₂).trans hform_v₂
    have hpair : N.form α₁ α₂ = -1 := by
      simpa [α₁, α₂] using (er.symm.map_app v₁ v₂).trans hform_12
    have hne1 : α₁ ≠ α₂ := fun h ↦ by
      rw [h] at hpair
      have h2 : N.form α₂ α₂ = 2 := by rw [← norm_apply]; exact mem_vectorsOfNorm.mp hα₂
      linarith
    have hne2 : α₁ ≠ -α₂ := fun h ↦ by
      rw [h] at hpair
      have h2 : N.form α₂ α₂ = 2 := by rw [← norm_apply]; exact mem_vectorsOfNorm.mp hα₂
      simp at hpair
      linarith
    have h0 := hroot_orth α₁ α₂ hα₁ hα₂ hne1 hne2
    linarith
  -- Transport `N` to `BinaryGolay.constructionALattice`!
  obtain ⟨eA⟩ := nonempty_isometry_constructionALattice_a1TwentyFourth
  let e : Isometry N BinaryGolay.constructionALattice := er.trans (hr_eq ▸ eA.symm)
  -- Define the `ZMod 2` character `ψ : constructionALattice →+ ZMod 2` with kernel `e(Λ_y)`.
  -- For `w ∈ constructionALattice`, `e.symm w = u + k • y` (`u ∈ Λ_y`), and `ψ w = k mod 2`.
  have hker_mem_iff : ∀ x : N, (x : Fin 24 → ℚ) ∈ kerPairingSubmodule leechLattice y ↔
      (x : Fin 24 → ℚ) ∈ leechLattice.carrier := by
    intro x
    have hinf := carrier_inf_vectorNeighborCarrier (L := leechLattice) (n := 2) (by norm_num)
      h2y_z hmin_ord hy_int
    constructor
    · intro hx; exact kerPairingSubmodule_le_carrier leechLattice y hx
    · intro hx
      have : (x : Fin 24 → ℚ) ∈ leechLattice.carrier ⊓ vectorNeighborCarrier leechLattice y :=
        ⟨hx, by simpa [N] using x.2⟩
      rwa [hinf] at this
  -- Define `ψ : constructionALattice →+ ZMod 2` with kernel `e(Λ_y)`.
  let ψ : BinaryGolay.constructionALattice →+ ZMod 2 :=
    { toFun := fun w ↦ if e.symm w.1 ∈ leechLattice.carrier then 0 else 1
      map_zero' := by simp [zero_mem]
      map_add' := fun w₁ w₂ ↦ by
        have hstep (w : BinaryGolay.constructionALattice) :
            e.symm w.1 ∈ leechLattice.carrier ∨ e.symm w.1 - y ∈ leechLattice.carrier := by
          have hmem : e.symm w.1 ∈ N.carrier := (e.symm.apply_mem_carrier_iff w.1).mpr w.2
          rw [vectorNeighbor_carrier, mem_vectorNeighborCarrier_iff] at hmem
          obtain ⟨u, hu, k, hk⟩ := hmem
          rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · left
            rw [← hk, ← two_mul, mul_comm, mul_smul]
            exact add_mem (kerPairingSubmodule_le_carrier leechLattice y hu)
              (Submodule.smul_mem _ q h2y_z)
          · right
            have : e.symm w.1 - y = u + q • ((2 : ℤ) • y) := by
              rw [← hk, add_smul, one_smul, mul_comm, mul_smul]; abel
            rw [this]
            exact add_mem (kerPairingSubmodule_le_carrier leechLattice y hu)
              (Submodule.smul_mem _ q h2y_z)
        change (if e.symm (w₁.1 + w₂.1) ∈ leechLattice.carrier then (0 : ZMod 2) else 1) = _
        rw [map_add]
        rcases hstep w₁ with h1 | h1 <;> rcases hstep w₂ with h2 | h2
        · simp [h1, h2, add_mem h1 h2]
        · have h2n : e.symm w₂.1 ∉ leechLattice.carrier := fun hm ↦
            hy_not_mem (by simpa using sub_mem hm h2)
          have h12n : e.symm w₁.1 + e.symm w₂.1 ∉ leechLattice.carrier := fun hm ↦
            h2n (by simpa using sub_mem hm h1)
          simp [h1, h2n, h12n]
        · have h1n : e.symm w₁.1 ∉ leechLattice.carrier := fun hm ↦
            hy_not_mem (by simpa using sub_mem hm h1)
          have h12n : e.symm w₁.1 + e.symm w₂.1 ∉ leechLattice.carrier := fun hm ↦
            h1n (by simpa using sub_mem hm h2)
          simp [h1n, h2, h12n]
        · have h1n : e.symm w₁.1 ∉ leechLattice.carrier := fun hm ↦
            hy_not_mem (by simpa using sub_mem hm h1)
          have h2n : e.symm w₂.1 ∉ leechLattice.carrier := fun hm ↦
            hy_not_mem (by simpa using sub_mem hm h2)
          have h12 : e.symm w₁.1 + e.symm w₂.1 ∈ leechLattice.carrier := by
            have h := add_mem (add_mem h1 h2) h2y_z
            have heq : (e.symm w₁.1 - y) + (e.symm w₂.1 - y) + (2 : ℤ) • y =
                e.symm w₁.1 + e.symm w₂.1 := by rw [two_zsmul]; abel
            rwa [heq] at h
          simp [h1n, h2n, h12, CharTwo.add_self_eq_zero] }
  have hψ_root : ∀ i : Fin 24, ψ (BinaryGolay.coordinateRoot i) = 1 := by
    intro i
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ite_eq_right_iff, zero_ne_one]
    intro hmem
    have hnorm2 : leechLattice.form (e.symm (BinaryGolay.coordinateRoot i))
        (e.symm (BinaryGolay.coordinateRoot i)) = 2 := by
      have h := e.symm.map_app (BinaryGolay.coordinateRoot i) (BinaryGolay.coordinateRoot i)
      rw [vectorNeighbor_form] at h
      rw [h, ← norm_apply]
      exact BinaryGolay.norm_coordinateRoot i
    have hne0 : e.symm (BinaryGolay.coordinateRoot i : Fin 24 → ℚ) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hnorm2; norm_num at hnorm2
    have h4 := four_le_norm_leechLattice hmem hne0
    rw [norm_apply] at h4
    linarith
  obtain ⟨S, hS⟩ := exists_signFlip_matching_char ψ hψ_root
  -- Compose `e` with `constructionASignFlipIsometry S`: now `e' (Λ_y) = K`!
  let e' : Isometry N BinaryGolay.constructionALattice := e.trans (constructionASignFlipIsometry S)
  have he'_K : ∀ x : N, (x : Fin 24 → ℚ) ∈ leechLattice.carrier ↔
      e' x ∈ constructionBLattice.carrier := by
    intro x
    let w : BinaryGolay.constructionALattice := ⟨e x, (e.apply_mem_carrier_iff x).mpr x.2⟩
    have hψ_w : ψ w = 0 ↔ (x : Fin 24 → ℚ) ∈ leechLattice.carrier := by
      simp only [ψ, w, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e.symm_apply_apply]
      split_ifs with h <;> simp [h]
    rw [← hψ_w]
    simpa [e', w, Isometry.trans_apply] using hS w
  -- Transport `leechLattice` along `e'.toLinearEquiv`: an even unimodular overlattice of `K`
  -- distinct from `constructionALattice`, hence equal to `leechLattice`.
  let L' : IntegralLattice (Fin 24 → ℚ) := leechLattice.transport e'.toLinearEquiv
  have hL'_form : L'.form = constructionBLattice.form := by
    refine LinearMap.ext₂ fun u v ↦ ?_
    let a : Fin 24 → ℚ := e'.toLinearEquiv.symm u
    let b : Fin 24 → ℚ := e'.toLinearEquiv.symm v
    have h : BinaryGolay.constructionALattice.form (e' a) (e' b) = N.form a b := e'.map_app a b
    have hN : N.form a b = leechLattice.form a b := by rw [vectorNeighbor_form]
    have ha : e' a = u := e'.toLinearEquiv.apply_symm_apply u
    have hb : e' b = v := e'.toLinearEquiv.apply_symm_apply v
    rw [hN, ha, hb] at h
    rw [transport_form, LinearMap.BilinForm.comp_apply, constructionBLattice_form,
      ← constructionALattice_form]
    exact h.symm
  have hK_le_L' : constructionBLattice.carrier ≤ L'.carrier := by
    intro w hw
    have hwA : w ∈ BinaryGolay.constructionALattice.carrier := constructionBLattice_carrier_le hw
    let x : N := ⟨e'.symm w, (e'.symm.apply_mem_carrier_iff w).mpr hwA⟩
    have hxL : (x : Fin 24 → ℚ) ∈ leechLattice.carrier := (he'_K x).mpr (by simpa [x] using hw)
    rw [transport_carrier]
    exact ⟨x.1, hxL, e'.apply_symm_apply w⟩
  have hL'_le_dual : L'.carrier ≤ constructionBLattice.dualCarrier := by
    intro w hw u hu
    rw [← hL'_form]
    exact L'.form_mem_one ⟨w, hw⟩ ⟨u, hK_le_L' hu⟩
  have hL'_even : L'.IsEven :=
    (IntegralLattice.transportIsometry leechLattice e'.toLinearEquiv).isEven_iff.mp
      isEven_leechLattice
  have hL'_ne_K : ∃ w ∈ L'.carrier, w ∉ constructionBLattice.carrier := by
    -- `Λ_y` has index 2 in `Λ`, so `∃ u ∈ Λ \ Λ_y`; then `e' u ∈ L' \ K`!
    have hrel : (kerPairingSubmodule leechLattice y).toAddSubgroup.relIndex
        leechLattice.carrier.toAddSubgroup = 2 :=
      relIndex_kerPairingSubmodule_left (n := 2) (by norm_num) h2y_z hmin_ord
        isUnimodular_leechLattice
    have hne : kerPairingSubmodule leechLattice y ≠ leechLattice.carrier := by
      intro heq
      rw [heq, AddSubgroup.relIndex_self] at hrel
      norm_num at hrel
    have hnotle : ¬ leechLattice.carrier ≤ kerPairingSubmodule leechLattice y := fun h ↦
      hne (le_antisymm (kerPairingSubmodule_le_carrier leechLattice y) h)
    obtain ⟨u, huL, huK⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    refine ⟨e' u, ?_, fun hmem ↦ huK ?_⟩
    · rw [transport_carrier]; exact ⟨u, huL, rfl⟩
    · have huN : u ∈ N.carrier := by
        have : e' u ∈ BinaryGolay.constructionALattice.carrier :=
          constructionBLattice_carrier_le hmem
        simpa using (e'.symm.apply_mem_carrier_iff (e' u)).mpr this
      exact (hker_mem_iff ⟨u, huN⟩).mpr huL
  obtain ⟨w, hwL', hwK⟩ := hL'_ne_K
  let q : constructionBLattice.DiscriminantGroup :=
    Submodule.Quotient.mk ⟨w, hL'_le_dual hwL'⟩
  have hq_ne0 : q ≠ 0 := by
    intro h0
    exact hwK (by simpa [q, Submodule.Quotient.mk_eq_zero] using h0)
  have hq_iso :
      constructionBLattice.discriminantQuadraticMap isEven_constructionBLattice q = 0 := by
    rw [discriminantQuadraticMap_mk]
    obtain ⟨k, hk⟩ := hL'_even.exists_norm_eq_two_mul ⟨w, hwL'⟩
    have hnormw : constructionBLattice.form w w = 2 * (k : ℚ) := by
      rw [← hL'_form, ← norm_apply]; exact hk
    change ((((constructionBLattice.form w w) / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) = 0
    rw [hnormw]
    have : (2 * (k : ℚ) / 2 : ℚ) = (k : ℚ) := by ring
    rw [this]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, by simp⟩
  obtain ⟨⟨a, b⟩, hab⟩ := constructionBDiscriminantEquiv.surjective q
  have hq_val : q = leechShiftClass := by
    rw [← hab] at hq_ne0 hq_iso ⊢
    rw [discriminantQuadraticMap_constructionBDiscriminantEquiv] at hq_iso
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exfalso; exact hq_ne0 (by simp)
    · exact constructionBDiscriminantEquiv_zero_one
    · -- `(1, 0)` puts `2 e₀ ∈ L'`, hence `constructionALattice ≤ L'`, contradicting `e' y ∉ L'`.
      exfalso
      have h2e0 : Pi.single 0 (2 : ℚ) ∈ L'.carrier := by
        have hdiff : w - Pi.single 0 (2 : ℚ) ∈ constructionBLattice.carrier := by
          have hq1 : q = constructionBVectorClass :=
            hab.symm.trans constructionBDiscriminantEquiv_one_zero
          rw [constructionBVectorClass_def, constructionBLattice.discriminantGroup_mk_eq_iff] at hq1
          exact hq1
        have : Pi.single 0 (2 : ℚ) = w - (w - Pi.single 0 (2 : ℚ)) := by abel
        rw [this]
        exact sub_mem hwL' (hK_le_L' hdiff)
      have hA_le_L' : BinaryGolay.constructionALattice.carrier ≤ L'.carrier := by
        intro v hv
        by_cases hvK : v ∈ constructionBLattice.carrier
        · exact hK_le_L' hvK
        · have hv2 : v - Pi.single 0 (2 : ℚ) ∈ constructionBLattice.carrier := by
            have h0 := (constructionAParityChar_eq_zero_iff ⟨v, hv⟩).not.mpr hvK
            have h1 : constructionAParityChar ⟨v, hv⟩ = 1 := (zmod2_ne_zero_iff _).mp h0
            have h2 : constructionAParityChar (BinaryGolay.coordinateRoot 0) = 1 :=
              constructionAParityChar_coordinateRoot 0
            have hsub : constructionAParityChar (⟨v, hv⟩ - BinaryGolay.coordinateRoot 0) = 0 := by
              rw [map_sub, h1, h2, sub_self]
            simpa [BinaryGolay.coe_coordinateRoot] using
              (constructionAParityChar_eq_zero_iff _).mp hsub
          have : v = (v - Pi.single 0 (2 : ℚ)) + Pi.single 0 (2 : ℚ) := by abel
          rw [this]
          exact add_mem (hK_le_L' hv2) h2e0
      have heyL' : e' y ∈ L'.carrier := hA_le_L' ((e'.apply_mem_carrier_iff y).mpr hyN)
      rw [transport_carrier] at heyL'
      obtain ⟨u, huL, hueq⟩ := heyL'
      have huy : u = y := e'.injective hueq
      exact hy_not_mem (huy ▸ huL)
    · exfalso
      simp only [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hq_iso
      obtain ⟨k, hk⟩ := hq_iso
      have hcast1 : (ZMod.cast (1 : ZMod 2) : ℚ) = 1 := by decide
      have hk1 : (k : ℚ) = 1 / 2 := by
        have hk' : (k : ℚ) = (ZMod.cast (1 : ZMod 2) : ℚ) * (ZMod.cast (1 : ZMod 2) : ℚ) / 2 := by
          simpa using hk
        rw [hcast1] at hk'
        linarith
      have hk2 : (2 * k : ℤ) = 1 := by
        exact_mod_cast (show (2 : ℚ) * (k : ℚ) = 1 by linarith)
      omega
  -- Therefore `leechShift ∈ L'.carrier`, so `Λ ≤ L'`, and by unimodularity `L' = Λ`.
  have hs_mem : leechShift ∈ L'.carrier := by
    have hdiff : w - leechShift ∈ constructionBLattice.carrier := by
      rw [leechShiftClass_def, constructionBLattice.discriminantGroup_mk_eq_iff] at hq_val
      exact hq_val
    have : leechShift = w - (w - leechShift) := by abel
    rw [this]
    exact sub_mem hwL' (hK_le_L' hdiff)
  have hL_le_L' : leechLattice.carrier ≤ L'.carrier := by
    intro v hv
    rcases (mem_leechLattice_carrier_iff v).mp hv with hvK | hvS
    · exact hK_le_L' hvK
    · have : v = (v - leechShift) + leechShift := by abel
      rw [this]
      exact add_mem (hK_le_L' hvS) hs_mem
  have hL'_eq : L'.carrier = leechLattice.carrier := by
    apply le_antisymm _ hL_le_L'
    intro v hv
    rw [(isUnimodular_def leechLattice).mp isUnimodular_leechLattice]
    intro u hu
    have hu' : u ∈ L'.carrier := hL_le_L' hu
    have hform_eq : leechLattice.form v u = L'.form v u := by
      rw [hL'_form, constructionBLattice_form, leechLattice_form]
    rw [hform_eq]
    exact L'.form_mem_one ⟨v, hv⟩ ⟨u, hu'⟩
  -- Hence `e'` restricts to `g : Isometry leechLattice leechLattice`!
  let g : Isometry leechLattice leechLattice :=
    { toIsometryEquiv :=
        { toLinearEquiv := e'.toLinearEquiv
          map_app' := fun u v ↦ by
            have h := e'.map_app u v
            rw [constructionALattice_form, vectorNeighbor_form, leechLattice_form] at h
            rw [leechLattice_form]
            exact h }
      map_carrier := by
        simpa [L', transport_carrier] using hL'_eq }
  refine ⟨g, ?_⟩
  have hgyA : g y ∈ BinaryGolay.constructionALattice.carrier :=
    (e'.apply_mem_carrier_iff y).mpr hyN
  have hgyK : g y ∉ constructionBLattice.carrier := by
    intro hmem
    exact hy_not_mem ((he'_K ⟨y, hyN⟩).mpr hmem)
  have hsubK : g y - Pi.single 0 (2 : ℚ) ∈ constructionBLattice.carrier := by
    have h0 := (constructionAParityChar_eq_zero_iff ⟨g y, hgyA⟩).not.mpr hgyK
    have h1 : constructionAParityChar ⟨g y, hgyA⟩ = 1 := (zmod2_ne_zero_iff _).mp h0
    have h2 : constructionAParityChar (BinaryGolay.coordinateRoot 0) = 1 :=
      constructionAParityChar_coordinateRoot 0
    have hsub : constructionAParityChar (⟨g y, hgyA⟩ - BinaryGolay.coordinateRoot 0) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    simpa [BinaryGolay.coe_coordinateRoot] using (constructionAParityChar_eq_zero_iff _).mp hsub
  exact constructionBLattice_carrier_le_leechLattice_carrier hsubK

/-! ## Halving contraction via the standard cross `±2 eᵢ` -/

private theorem two_piSingle_add_mem_leechLattice (i : Fin 24) (s : ℚ) (hs : s = 2 ∨ s = -2) :
    Pi.single 0 (2 : ℚ) + Pi.single i s ∈ leechLattice.carrier := by
  apply constructionBLattice_carrier_le_leechLattice_carrier
  rw [constructionBLattice_carrier]
  let z : Fin 24 → ℤ := fun j ↦
    (if j = 0 then 2 else 0) + (if j = i then (if s = 2 then 2 else -2) else 0)
  have hz_eq : (fun j ↦ (z j : ℚ)) = Pi.single 0 (2 : ℚ) + Pi.single i s := by
    ext j
    rcases hs with rfl | rfl <;> by_cases h0 : j = 0 <;> by_cases hi : j = i <;>
      simp [z, h0, hi, Pi.single_apply] <;> norm_num
  rw [← hz_eq, ConstructionB.intCast_mem_lattice]
  refine ⟨?_, ?_⟩
  · have hzero : (fun j : Fin 24 ↦ (z j : ZMod 2)) = 0 := by
      ext j
      simp only [z, Pi.zero_apply]
      rcases hs with rfl | rfl <;> split_ifs <;> decide
    rw [hzero]
    exact BinaryGolay.code.zero_mem
  · have hsum : ∑ j : Fin 24, z j = 2 + (if s = 2 then 2 else -2) := by
      simp [z, Finset.sum_add_distrib]
    rw [hsum]
    rcases hs with rfl | rfl <;> decide

private theorem leechLattice_covering_base (v : Fin 24 → ℚ) :
    ∃ x ∈ leechLattice.carrier, leechLattice.form (v - x) (v - x) ≤ 48 := by
  let q : Fin 24 → ℤ := fun i ↦ round (v i / 4)
  let x : Fin 24 → ℚ := fun i ↦ ((4 * q i : ℤ) : ℚ)
  have hx : x ∈ leechLattice.carrier := by
    apply constructionBLattice_carrier_le_leechLattice_carrier
    rw [constructionBLattice_carrier, ConstructionB.intCast_mem_lattice]
    refine ⟨?_, ?_⟩
    · have h0 : (fun i : Fin 24 ↦ ((4 * q i : ℤ) : ZMod 2)) = 0 := by
        ext i; push_cast; simp [show (4 : ZMod 2) = 0 by decide]
      rw [h0]; exact BinaryGolay.code.zero_mem
    · rw [← Finset.mul_sum]; exact dvd_mul_right 4 _
  refine ⟨x, hx, ?_⟩
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
  have hterm : ∀ i : Fin 24, (v i - x i) * (v i - x i) ≤ 4 := by
    intro i
    have h := abs_sub_round (v i / 4)
    have hdiff : |v i - x i| ≤ 2 := by
      have heq : v i - x i = 4 * (v i / 4 - (q i : ℚ)) := by
        simp [x, q]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4)]
      linarith
    have hsq : (v i - x i) ^ 2 ≤ (2 : ℚ) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)])
    nlinarith
  have hsum : ∑ i : Fin 24, (v i - x i) * (v i - x i) ≤ ∑ _i : Fin 24, (4 : ℚ) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsum' : ∑ i : Fin 24, (v - x) i * (v - x) i ≤ 96 := by
    simpa [Pi.sub_apply] using hsum.trans (by norm_num)
  linarith

/-- One halving step: any covering bound `M ≥ 19 / 9` contracts to `(M + 19 / 9) / 2`. -/
private theorem leechLattice_covering_step {M : ℚ} (hM : 19 / 9 ≤ M)
    (hcov : ∀ v : Fin 24 → ℚ, ∃ x ∈ leechLattice.carrier, leechLattice.form (v - x) (v - x) ≤ M) :
    ∀ v : Fin 24 → ℚ, ∃ x ∈ leechLattice.carrier,
      leechLattice.form (v - x) (v - x) ≤ (M + 19 / 9) / 2 := by
  intro v
  obtain ⟨z, hz, hvz⟩ := hcov ((2 : ℚ) • v)
  obtain ⟨x₀, hx₀, hzx₀⟩ := exists_norm_sub_two_smul_le_eight hz
  let y : Fin 24 → ℚ := (1 / 2 : ℚ) • (z - (2 : ℚ) • x₀)
  have h2y : (2 : ℚ) • y = z - (2 : ℚ) • x₀ := by
    simp [y, smul_smul]
  have h2y_mem : (2 : ℚ) • y ∈ leechLattice.carrier := by
    rw [h2y]
    have h2x₀ : (2 : ℚ) • x₀ = (2 : ℤ) • x₀ := by ext i; simp
    rw [h2x₀]
    exact sub_mem hz (Submodule.smul_mem _ (2 : ℤ) hx₀)
  let δ : Fin 24 → ℚ := v - x₀ - y
  have hδ_eq : (2 : ℚ) • δ = (2 : ℚ) • v - z := by
    ext i; simp [δ, y]; ring
  have hδ_le : leechLattice.form δ δ ≤ M / 4 := by
    have h4 : leechLattice.form ((2 : ℚ) • δ) ((2 : ℚ) • δ) = 4 * leechLattice.form δ δ := by
      simp [map_smul]; ring
    rw [hδ_eq] at h4
    linarith
  have hy_le : leechLattice.form y y ≤ 2 := by
    have h4 : leechLattice.form ((2 : ℚ) • y) ((2 : ℚ) • y) = 4 * leechLattice.form y y := by
      simp [map_smul]; ring
    rw [h2y] at h4
    linarith
  -- Split on whether `y` is a Type-4 half-lattice point (`∀ x ∈ Λ, ‖x - y‖² ≥ 2`).
  by_cases htype4 : ∀ x ∈ leechLattice.carrier, 2 ≤ leechLattice.form (x - y) (x - y)
  · have hy_norm : leechLattice.form y y = 2 := by
      have h0 := htype4 0 (zero_mem _)
      simp only [zero_sub, map_neg, LinearMap.neg_apply, neg_neg] at h0
      exact le_antisymm hy_le h0
    obtain ⟨g, hgy⟩ := exists_isometry_leechLattice_sub_piSingle_zero_two h2y_mem hy_norm htype4
    let δ' : Fin 24 → ℚ := g δ
    have hδ'_norm : leechLattice.form δ' δ' = leechLattice.form δ δ := g.map_app δ δ
    -- By pigeonhole on `Fin 24`, some coordinate satisfies `12 * (δ' i)^2 ≥ ‖δ'‖²`.
    have hsum_sq : ∑ i : Fin 24, δ' i ^ 2 = 2 * leechLattice.form δ' δ' := by
      rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
      have : ∑ i : Fin 24, δ' i * δ' i = ∑ i : Fin 24, δ' i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (sq (δ' i)).symm
      rw [this]; ring
    have hex_i : ∃ i : Fin 24, leechLattice.form δ δ / 12 ≤ δ' i ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin 24, δ' i ^ 2 < ∑ _i : Fin 24, (leechLattice.form δ δ / 12) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      linarith
    obtain ⟨i, hi⟩ := hex_i
    let s : ℚ := if 0 ≤ δ' i then 2 else -2
    have hs : s = 2 ∨ s = -2 := by by_cases h : 0 ≤ δ' i <;> simp [s, h]
    let u_std : Fin 24 → ℚ := Pi.single 0 (2 : ℚ) + Pi.single i s
    have hu_std : u_std ∈ leechLattice.carrier := two_piSingle_add_mem_leechLattice i s hs
    -- Set `x := x₀ + g.symm (u_std + (g y - 2 e₀)) ∈ Λ` so `v - x = g.symm (δ' - s e_i)`!
    let x_shift : Fin 24 → ℚ := g.symm (u_std + (g y - Pi.single 0 (2 : ℚ)))
    have hx_shift : x_shift ∈ leechLattice.carrier :=
      (g.symm.apply_mem_carrier_iff _).mpr (add_mem hu_std hgy)
    refine ⟨x₀ + x_shift, add_mem hx₀ hx_shift, ?_⟩
    have hdiff : v - (x₀ + x_shift) = g.symm (δ' - Pi.single i s) := by
      have h1 : g (v - (x₀ + x_shift)) = δ' - Pi.single i s := by
        have hvx : v - (x₀ + x_shift) = δ + y - x_shift := by simp [δ]; abel
        rw [hvx, map_sub, map_add, show g x_shift = u_std + (g y - Pi.single 0 (2 : ℚ)) from
          g.apply_symm_apply _]
        simp only [δ', u_std]
        abel
      calc v - (x₀ + x_shift) = g.symm (g (v - (x₀ + x_shift))) := (g.symm_apply_apply _).symm
        _ = g.symm (δ' - Pi.single i s) := by rw [h1]
    rw [hdiff, g.symm.map_app]
    have hcalc : leechLattice.form (δ' - Pi.single i s) (δ' - Pi.single i s) =
        leechLattice.form δ δ + 2 - 2 * |δ' i| := by
      simp only [map_sub, LinearMap.sub_apply, hδ'_norm, leechLattice.isSymm.eq (Pi.single i s) δ']
      have hnorm_s : leechLattice.form (Pi.single i s) (Pi.single i s) = 2 := by
        rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
        simp only [Pi.single_apply, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rcases hs with hs | hs <;> rw [hs] <;> norm_num
      have hdot_s : leechLattice.form δ' (Pi.single i s) = |δ' i| := by
        rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
        simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        by_cases h0 : 0 ≤ δ' i
        · simp [s, h0, abs_of_nonneg h0]
        · simp [s, h0, abs_of_neg (lt_of_not_ge h0)]; ring
      rw [hnorm_s, hdot_s]
      ring
    rw [hcalc]
    set D := leechLattice.form δ δ
    set M' := (M + 19 / 9) / 2
    have hD0 : 0 ≤ D := (isPosDef_iff leechLattice).mp isPosDef_leechLattice |> fun h ↦ by
      by_cases h0 : δ = 0
      · simp [D, h0]
      · exact (h δ h0).le
    by_cases hle0 : D + 2 ≤ M'
    · have : 0 ≤ |δ' i| := abs_nonneg _
      linarith
    · push Not at hle0
      have hsq_bound : (D + 2 - M') ^ 2 ≤ D / 3 := by
        -- Convex quadratic in `D` on `[M' - 2, M / 4]`: nonpositive at both endpoints!
        have h_end1 : (M / 4 + 2 - M') ^ 2 ≤ M / 12 := by
          have : M / 4 + 2 - M' = 17 / 18 - M / 4 := by dsimp [M']; ring
          rw [this]
          nlinarith
        have h_nonneg : 0 ≤ D - (M' - 2) := by linarith
        have h_le : D ≤ M / 4 := hδ_le
        have hquad : (D + 2 - M') ^ 2 - D / 3 ≤
            ((M / 4 + 2 - M') ^ 2 - M / 12) * ((D - (M' - 2)) / (M / 4 - (M' - 2))) +
            (0 - (M' - 2) / 3) * ((M / 4 - D) / (M / 4 - (M' - 2))) := by
          have hden : 0 < M / 4 - (M' - 2) := by linarith
          have hrhs :
              ((M / 4 + 2 - M') ^ 2 - M / 12) * ((D - (M' - 2)) / (M / 4 - (M' - 2))) +
              (0 - (M' - 2) / 3) * ((M / 4 - D) / (M / 4 - (M' - 2))) =
              (((M / 4 + 2 - M') ^ 2 - M / 12) * (D - (M' - 2)) +
              (0 - (M' - 2) / 3) * (M / 4 - D)) / (M / 4 - (M' - 2)) := by ring
          rw [hrhs, le_div_iff₀ hden]
          have hfac : ((D + 2 - M') ^ 2 - D / 3) * (M / 4 - (M' - 2)) -
              (((M / 4 + 2 - M') ^ 2 - M / 12) * (D - (M' - 2)) +
              (0 - (M' - 2) / 3) * (M / 4 - D)) =
              -(M / 4 - D) * (D - (M' - 2)) * (M / 4 - (M' - 2)) := by ring
          have hprod : 0 ≤ (M / 4 - D) * (D - (M' - 2)) * (M / 4 - (M' - 2)) :=
            mul_nonneg (mul_nonneg (by linarith) h_nonneg) hden.le
          linarith
        have hden : 0 < M / 4 - (M' - 2) := by linarith
        have hM'2 : 0 ≤ M' - 2 := by dsimp [M']; linarith
        have ht1 : ((M / 4 + 2 - M') ^ 2 - M / 12) * ((D - (M' - 2)) / (M / 4 - (M' - 2))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg h_nonneg hden.le)
        have ht2 : (0 - (M' - 2) / 3) * ((M / 4 - D) / (M / 4 - (M' - 2))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (by linarith) hden.le)
        linarith
      have h4a : (D + 2 - M') ^ 2 ≤ (2 * |δ' i|) ^ 2 := by
        have hsqa : (2 * |δ' i|) ^ 2 = 4 * δ' i ^ 2 := by rw [mul_pow, sq_abs]; ring
        rw [hsqa]
        linarith
      nlinarith [abs_nonneg (δ' i)]
  · -- Not Type 4: `∃ x₁ ∈ Λ, ‖x₁ - y‖² < 2`, hence `‖x₁ - y‖² ≤ 3 / 2`!
    push Not at htype4
    obtain ⟨x₁, hx₁, hlt2⟩ := htype4
    let y' : Fin 24 → ℚ := y - x₁
    have h2y' : (2 : ℚ) • y' ∈ leechLattice.carrier := by
      rw [smul_sub]
      have h2x₁ : (2 : ℚ) • x₁ = (2 : ℤ) • x₁ := by ext i; simp
      rw [h2x₁]
      exact sub_mem h2y_mem (Submodule.smul_mem _ (2 : ℤ) hx₁)
    have hy'_le32 : leechLattice.form y' y' ≤ 3 / 2 := by
      obtain ⟨k, hk⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨(2 : ℚ) • y', h2y'⟩
      have h4 : leechLattice.form ((2 : ℚ) • y') ((2 : ℚ) • y') = 4 * leechLattice.form y' y' := by
        simp [map_smul]; ring
      rw [norm_apply] at hk
      have hsym : leechLattice.form (x₁ - y) (x₁ - y) = leechLattice.form y' y' := by
        have : x₁ - y = -y' := by simp [y']
        rw [this]
        simp only [map_neg, LinearMap.neg_apply, neg_neg]
      have hk_lt : (k : ℚ) < 4 := by linarith
      have hk_le3 : k ≤ 3 := by
        have : k < 4 := by exact_mod_cast hk_lt
        omega
      have hk_le3q : (k : ℚ) ≤ 3 := by exact_mod_cast hk_le3
      linarith
    -- Now `v - (x₀ + x₁) = δ + y'` and `v - (x₀ + x₁ + 2 y') = δ - y'`;
    -- one of the two has norm `≤ ‖δ‖² + ‖y'‖²`.
    have havg : leechLattice.form (δ + y') (δ + y') + leechLattice.form (δ - y') (δ - y') =
        2 * (leechLattice.form δ δ + leechLattice.form y' y') := by
      have hsymm := leechLattice.isSymm.eq y' δ
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm]
      ring
    have hbound : leechLattice.form δ δ + leechLattice.form y' y' ≤ (M + 19 / 9) / 2 := by
      linarith
    by_cases h1 :
        leechLattice.form (δ + y') (δ + y') ≤ leechLattice.form δ δ + leechLattice.form y' y'
    · refine ⟨x₀ + x₁, add_mem hx₀ hx₁, ?_⟩
      have heq : v - (x₀ + x₁) = δ + y' := by simp [δ, y']; abel
      rw [heq]; linarith
    · refine ⟨x₀ + x₁ + (2 : ℚ) • y', add_mem (add_mem hx₀ hx₁) h2y', ?_⟩
      have heq : v - (x₀ + x₁ + (2 : ℚ) • y') = δ - y' := by
        ext i; simp [δ, y']; ring
      rw [heq]; linarith

/-- **Coarse covering bound for the Leech lattice**: every rational vector `v : Fin 24 → ℚ` lies
within squared distance `11 / 5` (strictly less than `9 / 4`) of some vector of
`TauCeti.leechLattice`. -/
theorem leechLattice_coarse_covering (v : Fin 24 → ℚ) :
    ∃ x ∈ leechLattice.carrier, leechLattice.form (v - x) (v - x) ≤ 11 / 5 := by
  have hiter : ∀ n : ℕ, ∀ u : Fin 24 → ℚ, ∃ x ∈ leechLattice.carrier,
      leechLattice.form (u - x) (u - x) ≤ 19 / 9 + (48 - 19 / 9) / (2 : ℚ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro u
      obtain ⟨x, hx, hle⟩ := leechLattice_covering_base u
      exact ⟨x, hx, by linarith⟩
    | succ k ih =>
      have hMk : (19 / 9 : ℚ) ≤ 19 / 9 + (48 - 19 / 9) / (2 : ℚ) ^ k := by
        have : (0 : ℚ) ≤ (48 - 19 / 9) / (2 : ℚ) ^ k :=
          div_nonneg (by norm_num) (pow_nonneg (by norm_num) k)
        linarith
      intro u
      obtain ⟨x, hx, hle⟩ := leechLattice_covering_step hMk ih u
      refine ⟨x, hx, hle.trans (le_of_eq ?_)⟩
      rw [pow_succ]
      ring
  obtain ⟨x, hx, hle⟩ := hiter 10 v
  exact ⟨x, hx, hle.trans (by norm_num)⟩

end PaperLib.LinearAlgebra.IntegralLattice.DeepHole
