module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ExtendedDemazure
public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineCoxeter
public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyCoweight
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Wall

/-!
# Extended Affine Weyl Group and Iwahori–Matsumoto Length Formula

Constructs the extended affine Weyl group `W_D` associated to a `ChevalleyDatum D` as a subgroup
of `(Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)` and establishes its semidirect product decomposition
and Iwahori–Matsumoto length formula:

1. **Extended affine Weyl semidirect product**: `D.extAffineWeylSubgroup` (`W_D`),
   `D.alcoveStabSubgroup` (`Ω_D`), the diagram-automorphism action `D.alcoveStabToPerm`, and
   `D.extAffineWeylEquiv : W_D ≃* P.affineWeylGroup ⋊ Ω_D`.
2. **Length, Bruhat order, and Demazure product**: `D.extLength`, `D.ExtBruhatLE`, and
   `D.extDemazureMul`, together with `extLength_eq_alcoveLength`.
3. **Iwahori–Matsumoto length formula**: proves `extLength_transAff_mul_finWeylAff`,
   `extLength_finWeylAff`, and length additivity for dominant/anti-dominant translations.
-/

public section

open TauCeti
open RootPairing.AffineCoxeter
open AlgebraicGeometry.Parahoric

namespace TauCeti.DynkinType.ChevalleyDatum

/-! ### Part 1: Extended Affine Weyl Subgroup `W_D` and Semidirect Product `W_aff ⋊ Ω_D` -/

section ExtendedAffineWeyl

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Nonemptiness of the root index set `Fin t.numRoots` for a valid Dynkin type. -/
theorem nonempty_fin_numRoots (t : DynkinType) (ht : t.Valid) : Nonempty (Fin t.numRoots) :=
  ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩

/-- The affine Coxeter matrix attached to the rational root system of `(t, ht)`. -/
noncomputable abbrev affineCoxeterMatrixD (t : DynkinType) (ht : t.Valid) :
    CoxeterMatrix (Option (t.rationalBase ht).support) :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  RootPairing.AffineCoxeter.affineCoxeterMatrix (t.rationalRootSystem ht) (t.rationalBase ht)

/-- The affine Coxeter system on `(t.rationalRootSystem ht).affineWeylGroup`. -/
noncomputable abbrev affineCoxeterSystemD (t : DynkinType) (ht : t.Valid) :
    CoxeterSystem (affineCoxeterMatrixD t ht) (t.rationalRootSystem ht).affineWeylGroup :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  RootPairing.AffineCoxeter.affineCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)

theorem coroot_rationalRootSystem_simpleIndex (i : Fin t.rank) :
    (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) = Pi.single i (1 : ℚ) := by
  ext k
  rw [t.coroot_rationalRootSystem ht, t.coroot_simpleIndex ht]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem mem_coweightEmbed_range_of_mem_corootSpan {v : Fin t.rank → ℚ}
    (hv : v ∈ (t.rationalRootSystem ht).corootSpan ℤ) :
    v ∈ D.coweightEmbed.range := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    refine ⟨∑ i : Fin t.rank,
      ((t.simplyConnectedRootDatum ht).coroot γ i) • D.simpleCorootCoord i, ?_⟩
    rw [map_sum]
    simp_rw [map_zsmul, D.coweightEmbed_simpleCorootCoord,
      coroot_rationalRootSystem_simpleIndex (ht := ht)]
    ext k
    simp [t.coroot_rationalRootSystem ht, Pi.single_apply]
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨μ, rfl⟩ := hx
    obtain ⟨ν, rfl⟩ := hy
    exact ⟨μ + ν, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨μ, rfl⟩ := hx
    exact ⟨c • μ, map_zsmul _ _ _⟩

theorem mem_posCorootCone_of_mem_corootSpan_of_nonneg {μ : Fin t.rank → ℤ}
    (hspan : D.coweightEmbed μ ∈ (t.rationalRootSystem ht).corootSpan ℤ)
    (hnn : ∀ i : Fin t.rank, 0 ≤ D.coweightEmbed μ i) :
    μ ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) := by
  have hint : ∀ v ∈ (t.rationalRootSystem ht).corootSpan ℤ,
      ∀ i : Fin t.rank, ∃ c : ℤ, v i = (c : ℚ) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      intro i
      exact ⟨(t.simplyConnectedRootDatum ht).coroot γ i, t.coroot_rationalRootSystem ht γ i⟩
    | zero => intro _; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      exact ⟨a + b, by simp [ha, hb]⟩
    | smul z x _ hx =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      exact ⟨z * a, by simp [ha]⟩
  choose c hc using hint _ hspan
  have hcn : ∀ i : Fin t.rank, 0 ≤ c i := fun i => by
    have hq : (0 : ℚ) ≤ (c i : ℚ) := by rw [← hc i]; exact hnn i
    exact_mod_cast hq
  rw [D.mem_posCorootCone_iff_exists_nat_sum]
  refine ⟨fun i => (c i).toNat, D.coweightEmbed_injective ?_⟩
  rw [map_sum]
  simp_rw [map_zsmul, D.coweightEmbed_simpleCorootCoord,
    coroot_rationalRootSystem_simpleIndex (ht := ht)]
  ext k
  simp [hc k, Pi.single_apply, hcn k]

/-- The extended affine Weyl group `W_D = X_*(T) ⋊ W_0` of the Chevalley datum `D`, realized inside
`(Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)`. -/
noncomputable def extAffineWeylSubgroup :
    Subgroup ((Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) where
  carrier := {f | f ∈ (t.rationalRootSystem ht).extendedAffineWeylGroup ∧
    f 0 ∈ D.coweightEmbed.range}
  one_mem' := ⟨one_mem _, ⟨0, by simp⟩⟩
  mul_mem' {f g} hf hg := by
    refine ⟨mul_mem hf.1 hg.1, ?_⟩
    have hflin := ((t.rationalRootSystem ht).mem_extendedAffineWeylGroup_iff.mp hf.1).1
    obtain ⟨w, hw⟩ := (mem_closure_coreflection_iff_mem_range_ratWeylCoweightHom (ht := ht)
      f.linear).mp hflin
    obtain ⟨μ, hμ⟩ := hf.2
    obtain ⟨ν, hν⟩ := hg.2
    obtain ⟨ν', hν'⟩ := D.ratWeylCoweightHom_maps_coweightEmbed w ν
    refine ⟨ν' + μ, ?_⟩
    rw [map_add, hν', hw, hν, hμ]
    change f.linear (g 0) + f 0 = f (g 0)
    exact (AffineEquiv.apply_eq_linear_add f (g 0)).symm
  inv_mem' {f} hf := by
    refine ⟨inv_mem hf.1, ?_⟩
    have hflin := ((t.rationalRootSystem ht).mem_extendedAffineWeylGroup_iff.mp (inv_mem hf.1)).1
    obtain ⟨w, hw⟩ := (mem_closure_coreflection_iff_mem_range_ratWeylCoweightHom (ht := ht)
      f⁻¹.linear).mp hflin
    obtain ⟨μ, hμ⟩ := hf.2
    obtain ⟨ν, hν⟩ := D.ratWeylCoweightHom_maps_coweightEmbed w (-μ)
    refine ⟨ν, ?_⟩
    have h0 : f⁻¹ 0 = f⁻¹.linear (-f 0) := by
      have h1 := AffineEquiv.apply_eq_linear_add f⁻¹ (f 0)
      have h00 : f⁻¹ (f 0) = 0 := f.symm_apply_apply 0
      rw [h00] at h1
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right h1.symm
    rw [hν, hw, map_neg, hμ, ← h0]

@[simp]
theorem mem_extAffineWeylSubgroup_iff {f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)} :
    f ∈ D.extAffineWeylSubgroup ↔
      f ∈ (t.rationalRootSystem ht).extendedAffineWeylGroup ∧ f 0 ∈ D.coweightEmbed.range :=
  Iff.rfl

theorem affineWeylGroup_le_extAffineWeylSubgroup :
    (t.rationalRootSystem ht).affineWeylGroup ≤ D.extAffineWeylSubgroup := fun _ hf =>
  ⟨(t.rationalRootSystem ht).affineWeylGroup_le_extendedAffineWeylGroup hf,
    D.mem_coweightEmbed_range_of_mem_corootSpan
      (((t.rationalRootSystem ht).mem_affineWeylGroup_iff.mp hf).2)⟩

/-- Translation `t_μ : x ↦ x + D.coweightEmbed μ` in `D.extAffineWeylSubgroup`. -/
noncomputable def transAff (μ : Fin t.rank → ℤ) : D.extAffineWeylSubgroup :=
  ⟨AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (D.coweightEmbed μ),
    ((t.rationalRootSystem ht).constVAdd_mem_extendedAffineWeylGroup_iff.mpr
      (D.coweightEmbed_mem_coweightLattice μ)),
    ⟨μ, by simp⟩⟩

@[simp]
theorem coe_transAff (μ : Fin t.rank → ℤ) :
    (D.transAff μ : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) =
      AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (D.coweightEmbed μ) := (rfl)

@[simp]
theorem transAff_zero : D.transAff 0 = 1 := by
  apply Subtype.ext
  ext x
  simp

@[simp]
theorem transAff_add (μ ν : Fin t.rank → ℤ) :
    D.transAff (μ + ν) = D.transAff μ * D.transAff ν := by
  apply Subtype.ext
  ext x
  simp

@[simp]
theorem transAff_neg (μ : Fin t.rank → ℤ) :
    D.transAff (-μ) = (D.transAff μ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.transAff_add, neg_add_cancel, D.transAff_zero]

/-- Embedding of the finite Weyl group `(t.rationalRootSystem ht).weylGroup` into
`D.extAffineWeylSubgroup`. -/
noncomputable def finWeylAff :
    (t.rationalRootSystem ht).weylGroup →* D.extAffineWeylSubgroup where
  toFun w := ⟨(ratWeylCoweightHom (ht := ht) w).toAffineEquiv,
    (t.rationalRootSystem ht).toAffineEquiv_mem_extendedAffineWeylGroup
      (ratWeylCoweightHom_mem_closure_coreflection w),
    ⟨0, by simp⟩⟩
  map_one' := by
    apply Subtype.ext
    ext x
    simp
  map_mul' w₁ w₂ := by
    apply Subtype.ext
    ext x
    simp [mul_apply_eq_comp]

@[simp]
theorem coe_finWeylAff (w : (t.rationalRootSystem ht).weylGroup) :
    (D.finWeylAff w : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) =
      (ratWeylCoweightHom (ht := ht) w).toAffineEquiv := (rfl)

theorem finWeylAff_injective : Function.Injective D.finWeylAff := by
  intro w₁ w₂ h
  apply ratWeylCoweightHom_injective (ht := ht)
  ext x k
  exact congrFun (congrArg (fun f : D.extAffineWeylSubgroup => f.1 x) h) k

theorem finWeylAff_mem_affineWeylGroup (w : (t.rationalRootSystem ht).weylGroup) :
    (D.finWeylAff w).1 ∈ (t.rationalRootSystem ht).affineWeylGroup :=
  (t.rationalRootSystem ht).toAffineEquiv_mem_affineWeylGroup
    (ratWeylCoweightHom_mem_closure_coreflection w)

theorem finWeylAff_mul_transAff_mul_inv (w : (t.rationalRootSystem ht).weylGroup)
    (μ : Fin t.rank → ℤ) :
    D.finWeylAff w * D.transAff μ * (D.finWeylAff w)⁻¹ =
      D.transAff (D.weylActCoweight w μ) := by
  apply Subtype.ext
  ext x
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_finWeylAff, coe_transAff,
    AffineEquiv.coe_mul, Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
    AffineEquiv.constVAdd_apply, vadd_eq_add, map_add, D.coweightEmbed_weylActCoweight]
  have hinv : (ratWeylCoweightHom (ht := ht) w)
      (((ratWeylCoweightHom (ht := ht) w).toAffineEquiv)⁻¹ x) = x := by
    change (ratWeylCoweightHom (ht := ht) w).toAffineEquiv
      ((ratWeylCoweightHom (ht := ht) w).toAffineEquiv.symm x) = x
    exact AffineEquiv.apply_symm_apply _ x
  rw [hinv]

theorem finWeylAff_mul_transAff (w : (t.rationalRootSystem ht).weylGroup) (μ : Fin t.rank → ℤ) :
    D.finWeylAff w * D.transAff μ =
      D.transAff (D.weylActCoweight w μ) * D.finWeylAff w := by
  rw [← D.finWeylAff_mul_transAff_mul_inv w μ, mul_assoc, inv_mul_cancel, mul_one]

/-- Every element of `D.extAffineWeylSubgroup` decomposes uniquely as `t_μ * w`. -/
theorem existsUnique_transAff_mul_finWeylAff (x : D.extAffineWeylSubgroup) :
    ∃! p : (Fin t.rank → ℤ) × (t.rationalRootSystem ht).weylGroup,
      x = D.transAff p.1 * D.finWeylAff p.2 := by
  obtain ⟨μ, hμ⟩ := x.2.2
  have hlin := ((t.rationalRootSystem ht).mem_extendedAffineWeylGroup_iff.mp x.2.1).1
  obtain ⟨w, hw⟩ := (mem_closure_coreflection_iff_mem_range_ratWeylCoweightHom (ht := ht)
    x.1.linear).mp hlin
  refine ⟨(μ, w), ?_, ?_⟩
  · apply Subtype.ext
    ext z
    simp only [Subgroup.coe_mul, coe_transAff, coe_finWeylAff, AffineEquiv.coe_mul,
      Function.comp_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, LinearEquiv.coe_toAffineEquiv,
      hw, hμ]
    rw [AffineEquiv.apply_eq_linear_add x.1 z, add_comm]
  · rintro ⟨μ', w'⟩ h'
    have h0 : D.coweightEmbed μ = D.coweightEmbed μ' := by
      have := congrArg (fun g : D.extAffineWeylSubgroup => g.1 0) h'
      simpa [hμ] using this
    have hμeq : μ' = μ := (D.coweightEmbed_injective h0).symm
    have hweq : w' = w := by
      apply ratWeylCoweightHom_injective (ht := ht)
      ext v k
      have hv := congrArg (fun g : D.extAffineWeylSubgroup => g.1 v - g.1 0) h'
      have hx_sub : x.1 v - x.1 0 = ratWeylCoweightHom (ht := ht) w v := by
        rw [AffineEquiv.apply_eq_linear_add x.1 v, add_sub_cancel_right, hw]
      have hrhs_sub : (D.transAff μ' * D.finWeylAff w').1 v -
          (D.transAff μ' * D.finWeylAff w').1 0 = ratWeylCoweightHom (ht := ht) w' v := by
        simp [Subgroup.coe_mul, coe_transAff, coe_finWeylAff]
      rw [hx_sub, hrhs_sub] at hv
      exact congrFun hv.symm k
    exact Prod.ext hμeq hweq

/-- The alcove stabilizer `Ω_D = Ω ∩ W_D` in `D.extAffineWeylSubgroup`. -/
noncomputable def alcoveStabSubgroup : Subgroup ((Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  (t.rationalRootSystem ht).fundamentalAlcoveStabilizer (t.rationalBase ht) ⊓
    D.extAffineWeylSubgroup

theorem alcoveStabSubgroup_le_fundamentalAlcoveStabilizer :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    D.alcoveStabSubgroup ≤
      (t.rationalRootSystem ht).fundamentalAlcoveStabilizer (t.rationalBase ht) :=
  inf_le_left

theorem alcoveStabSubgroup_le_extAffineWeylSubgroup :
    D.alcoveStabSubgroup ≤ D.extAffineWeylSubgroup :=
  inf_le_right

/-- Action of `Ω_D` on the affine Dynkin diagram nodes `Option (t.rationalBase ht).support`. -/
noncomputable def alcoveStabToPerm :
    D.alcoveStabSubgroup →* Equiv.Perm (Option (t.rationalBase ht).support) :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  (RootPairing.fundamentalAlcoveStabilizerToPerm (t.rationalBase ht)).comp
    (Subgroup.inclusion (D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer))

theorem affineSimpleRoot_alcoveStabToPerm (ω : D.alcoveStabSubgroup)
    (a : Option (t.rationalBase ht).support) (x : Fin t.rank → ℚ) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    (t.rationalBase ht).affineSimpleRoot (D.alcoveStabToPerm ω a) (ω.1 x) =
      (t.rationalBase ht).affineSimpleRoot a x := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  exact RootPairing.affineSimpleRoot_fundamentalAlcoveStabilizerToPerm_apply
    (t.rationalBase ht) ⟨ω.1, D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer ω.2⟩ a x

private theorem affineSimpleRoot_eq_wallPosRoot_sub (a : Option (t.rationalBase ht).support)
    (x : Fin t.rank → ℚ) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let b := t.rationalBase ht
    b.affineSimpleRoot a x = P.root' (wallPosRoot P b a).1 x - ((wallPosRoot P b a).2 : ℚ) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  rcases a with _ | i
  · simp only [RootPairing.Base.affineSimpleRoot_none, wallPosRoot_none,
      RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg, Int.cast_one]
    ring
  · simp [wallPosRoot_some]

/-- Conjugating an affine simple reflection `s_a` by `ω ∈ Ω_D` yields `s_{σ a}`. -/
theorem conj_affineSimpleRefl_alcoveStab (ω : D.alcoveStabSubgroup)
    (a : Option (t.rationalBase ht).support) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    ω.1 * (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a).1 * ω.1⁻¹ =
      (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht)
        (D.alcoveStabToPerm ω a)).1 := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have hωext : ω.1 ∈ P.extendedAffineWeylGroup :=
    (D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2).1
  set q := affRootAct P hωext (wallPosRoot P b a)
  set r := wallPosRoot P b (D.alcoveStabToPerm ω a)
  have hsub : ∀ y : Fin t.rank → ℚ,
      P.root' q.1 y - (q.2 : ℚ) = P.root' r.1 y - (r.2 : ℚ) := by
    intro y
    obtain ⟨x, rfl⟩ := ω.1.surjective y
    rw [root'_affRootAct_sub P hωext (wallPosRoot P b a) x,
      ← affineSimpleRoot_eq_wallPosRoot_sub (ht := ht) a x,
      ← D.affineSimpleRoot_alcoveStabToPerm ω a x,
      affineSimpleRoot_eq_wallPosRoot_sub (ht := ht)]
  have hk : q.2 = r.2 := by
    have h0 := hsub 0
    simp only [map_zero, zero_sub, neg_inj] at h0
    exact_mod_cast h0
  have hj : q.1 = r.1 := by
    have hlin : P.root' q.1 = P.root' r.1 := LinearMap.ext fun y => by
      have hy := hsub y
      rw [hk] at hy
      exact sub_left_inj.mp hy
    exact P.root.injective (P.toPerfPair.injective hlin)
  have hqr : q = r := Prod.ext hj hk
  calc
    ω.1 * (affineSimpleRefl P b a).1 * ω.1⁻¹
        = ω.1 * P.affineCoreflection (wallPosRoot P b a).1 (wallPosRoot P b a).2 * ω.1⁻¹ := by
          rw [coe_affineSimpleRefl, affineCoreflection_wallPosRoot]
    _ = P.affineCoreflection q.1 q.2 :=
          conj_affineCoreflection_eq_affRootAct P hωext (wallPosRoot P b a)
    _ = P.affineCoreflection r.1 r.2 := by rw [hqr]
    _ = (affineSimpleRefl P b (D.alcoveStabToPerm ω a)).1 := by
          rw [coe_affineSimpleRefl, affineCoreflection_wallPosRoot]

/-- Each `ω ∈ Ω_D` acts as a diagram automorphism of `affineCoxeterMatrixD t ht`. -/
theorem isDiagramAutomorphism_alcoveStabToPerm (ω : D.alcoveStabSubgroup) :
    (affineCoxeterMatrixD t ht).IsDiagramAutomorphism (D.alcoveStabToPerm ω) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  intro a₁ a₂
  change affineCoxeterMatrix P b (D.alcoveStabToPerm ω a₁) (D.alcoveStabToPerm ω a₂) =
    affineCoxeterMatrix P b a₁ a₂
  rw [affineCoxeterMatrix_apply, affineCoxeterMatrix_apply,
    ← orderOf_injective P.affineWeylGroup.subtype Subtype.val_injective,
    ← orderOf_injective P.affineWeylGroup.subtype Subtype.val_injective]
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul]
  rw [← D.conj_affineSimpleRefl_alcoveStab ω a₁, ← D.conj_affineSimpleRefl_alcoveStab ω a₂]
  have hprod : (ω.1 * (affineSimpleRefl P b a₁).1 * ω.1⁻¹) *
      (ω.1 * (affineSimpleRefl P b a₂).1 * ω.1⁻¹) =
      MulAut.conj ω.1 ((affineSimpleRefl P b a₁).1 * (affineSimpleRefl P b a₂).1) := by
    simp only [MulAut.conj_apply]; group
  rw [hprod, MulEquiv.orderOf_eq]

/-- Semidirect product model `W_aff ⋊ Ω_D` for the extended affine Weyl group of `D`. -/
abbrev ExtAffineSemidirect (D : ChevalleyDatum t ht) :=
  (t.rationalRootSystem ht).affineWeylGroup ⋊[diagramAutHom (affineCoxeterSystemD t ht)
    D.alcoveStabToPerm D.isDiagramAutomorphism_alcoveStabToPerm] D.alcoveStabSubgroup

theorem diagramAutHom_alcoveStab_coe (ω : D.alcoveStabSubgroup)
    (g : (t.rationalRootSystem ht).affineWeylGroup) :
    (diagramAutHom (affineCoxeterSystemD t ht) D.alcoveStabToPerm
      D.isDiagramAutomorphism_alcoveStabToPerm ω g).1 = ω.1 * g.1 * ω.1⁻¹ := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  obtain ⟨u, hu, rfl⟩ := (affineCoxeterSystemD t ht).exists_isReduced g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      diagramAutHom_simple, affineCoxeterSystem_simple, affineCoxeterSystem_simple,
      ← D.conj_affineSimpleRefl_alcoveStab ω a]
    have ih' := ih (by
      rw [CoxeterSystem.IsReduced] at hu ⊢
      have h1 := (affineCoxeterSystemD t ht).length_simple_mul
        ((affineCoxeterSystemD t ht).wordProd u) a
      have h2 := (affineCoxeterSystemD t ht).length_wordProd_le u
      rw [CoxeterSystem.wordProd_cons, List.length_cons] at hu
      rcases h1 with h1 | h1 <;> omega)
    rw [ih']
    group

private noncomputable def extAffineFromSemidirect :
    D.ExtAffineSemidirect →* D.extAffineWeylSubgroup where
  toFun p := ⟨p.left.1 * p.right.1,
    mul_mem (D.affineWeylGroup_le_extAffineWeylSubgroup p.left.2)
      (D.alcoveStabSubgroup_le_extAffineWeylSubgroup p.right.2)⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' p q := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      D.diagramAutHom_alcoveStab_coe]
    group

private theorem extAffineFromSemidirect_bijective :
    Function.Bijective D.extAffineFromSemidirect := by
  refine ⟨fun p q hpq => ?_, fun x => ?_⟩
  · let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    have hval : p.left.1 * p.right.1 = q.left.1 * q.right.1 := congrArg Subtype.val hpq
    have hrel : (p.right * q.right⁻¹).1 = (p.left⁻¹ * q.left).1 := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        p.right.1 * q.right.1⁻¹ = p.left.1⁻¹ * (p.left.1 * p.right.1) * q.right.1⁻¹ := by group
        _ = p.left.1⁻¹ * (q.left.1 * q.right.1) * q.right.1⁻¹ := by rw [hval]
        _ = p.left.1⁻¹ * q.left.1 := by group
    have hmem : (⟨(p.right * q.right⁻¹).1,
        D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer (p.right * q.right⁻¹).2⟩ :
        (t.rationalRootSystem ht).fundamentalAlcoveStabilizer (t.rationalBase ht)) ∈
        (t.rationalRootSystem ht).affineWeylGroup.subgroupOf
          ((t.rationalRootSystem ht).fundamentalAlcoveStabilizer (t.rationalBase ht)) := by
      rw [Subgroup.mem_subgroupOf, hrel]
      exact (p.left⁻¹ * q.left).2
    rw [RootPairing.affineWeylGroup_subgroupOf_fundamentalAlcoveStabilizer_eq_bot] at hmem
    have hreq : p.right = q.right := by
      have h1 : (p.right * q.right⁻¹).1 = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
      exact mul_inv_eq_one.mp (Subtype.ext h1)
    have hleq : p.left = q.left := by
      apply Subtype.ext
      rw [hreq] at hval
      exact mul_right_cancel hval
    exact SemidirectProduct.ext hleq hreq
  · let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    obtain ⟨g, hg, hgx⟩ :=
      RootPairing.exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer
        (t.rationalBase ht) x.2.1
    have hgxD : g * x.1 ∈ D.alcoveStabSubgroup :=
      ⟨hgx, mul_mem (D.affineWeylGroup_le_extAffineWeylSubgroup hg) x.2⟩
    refine ⟨⟨⟨g⁻¹, inv_mem hg⟩, ⟨g * x.1, hgxD⟩⟩, ?_⟩
    apply Subtype.ext
    change g⁻¹ * (g * x.1) = x.1
    group

/-- Canonical isomorphism `D.extAffineWeylSubgroup ≃* W_aff ⋊ Ω_D`. -/
noncomputable def extAffineWeylEquiv : D.extAffineWeylSubgroup ≃* D.ExtAffineSemidirect :=
  (MulEquiv.ofBijective D.extAffineFromSemidirect D.extAffineFromSemidirect_bijective).symm

@[simp]
theorem coe_extAffineWeylEquiv_symm (p : D.ExtAffineSemidirect) :
    (D.extAffineWeylEquiv.symm p).1 = p.left.1 * p.right.1 := (rfl)

theorem extAffineWeylEquiv_coe_mul (x : D.extAffineWeylSubgroup) :
    (D.extAffineWeylEquiv x).left.1 * (D.extAffineWeylEquiv x).right.1 = x.1 := by
  rw [← D.coe_extAffineWeylEquiv_symm, MulEquiv.symm_apply_apply]

@[simp]
theorem extAffineWeylEquiv_inl_of_mem_affineWeylGroup
    (g : (t.rationalRootSystem ht).affineWeylGroup) :
    D.extAffineWeylEquiv ⟨g.1, D.affineWeylGroup_le_extAffineWeylSubgroup g.2⟩ =
      SemidirectProduct.inl g := by
  apply D.extAffineWeylEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [coe_extAffineWeylEquiv_symm]
  simp

@[simp]
theorem extAffineWeylEquiv_inr_of_mem_alcoveStab (ω : D.alcoveStabSubgroup) :
    D.extAffineWeylEquiv ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ =
      SemidirectProduct.inr ω := by
  apply D.extAffineWeylEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [coe_extAffineWeylEquiv_symm]
  simp

/-- Extended length on `D.extAffineWeylSubgroup`, transported via `D.extAffineWeylEquiv`. -/
noncomputable def extLength (x : D.extAffineWeylSubgroup) : ℕ :=
  extendedLength (affineCoxeterSystemD t ht) D.alcoveStabToPerm
    D.isDiagramAutomorphism_alcoveStabToPerm (D.extAffineWeylEquiv x)

theorem extLength_def (x : D.extAffineWeylSubgroup) :
    D.extLength x =
      extendedLength (affineCoxeterSystemD t ht) D.alcoveStabToPerm
        D.isDiagramAutomorphism_alcoveStabToPerm (D.extAffineWeylEquiv x) := (rfl)

/-- Extended Bruhat order on `D.extAffineWeylSubgroup`. -/
def ExtBruhatLE (x y : D.extAffineWeylSubgroup) : Prop :=
  ExtendedBruhatLE (affineCoxeterSystemD t ht) D.alcoveStabToPerm
    D.isDiagramAutomorphism_alcoveStabToPerm (D.extAffineWeylEquiv x) (D.extAffineWeylEquiv y)

theorem extBruhatLE_iff (x y : D.extAffineWeylSubgroup) :
    D.ExtBruhatLE x y ↔
      ExtendedBruhatLE (affineCoxeterSystemD t ht) D.alcoveStabToPerm
        D.isDiagramAutomorphism_alcoveStabToPerm
        (D.extAffineWeylEquiv x) (D.extAffineWeylEquiv y) := Iff.rfl

/-- Extended Demazure (`0`-Hecke) product on `D.extAffineWeylSubgroup`. -/
noncomputable def extDemazureMul (x y : D.extAffineWeylSubgroup) : D.extAffineWeylSubgroup :=
  D.extAffineWeylEquiv.symm (extendedDemazureMul (affineCoxeterSystemD t ht) D.alcoveStabToPerm
    D.isDiagramAutomorphism_alcoveStabToPerm (D.extAffineWeylEquiv x) (D.extAffineWeylEquiv y))

@[simp]
theorem extAffineWeylEquiv_extDemazureMul (x y : D.extAffineWeylSubgroup) :
    D.extAffineWeylEquiv (D.extDemazureMul x y) =
      extendedDemazureMul (affineCoxeterSystemD t ht) D.alcoveStabToPerm
        D.isDiagramAutomorphism_alcoveStabToPerm
        (D.extAffineWeylEquiv x) (D.extAffineWeylEquiv y) :=
  D.extAffineWeylEquiv.apply_symm_apply _

theorem extDemazureMul_eq_mul_of_extLength_add {x y : D.extAffineWeylSubgroup}
    (h : D.extLength (x * y) = D.extLength x + D.extLength y) :
    D.extDemazureMul x y = x * y := by
  apply D.extAffineWeylEquiv.injective
  rw [extAffineWeylEquiv_extDemazureMul, map_mul]
  exact extendedDemazureMul_eq_mul_of_extendedLength_add _ _ _ (by
    simpa [extLength, map_mul] using h)

theorem extDemazureMul_assoc (x y z : D.extAffineWeylSubgroup) :
    D.extDemazureMul (D.extDemazureMul x y) z = D.extDemazureMul x (D.extDemazureMul y z) := by
  apply D.extAffineWeylEquiv.injective
  simp [extendedDemazureMul_assoc]

theorem extLength_inv (x : D.extAffineWeylSubgroup) : D.extLength x⁻¹ = D.extLength x := by
  rw [extLength, extLength, map_inv, extendedLength_inv]

theorem extLength_eq_alcoveLength (x : D.extAffineWeylSubgroup) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    D.extLength x = alcoveLength (t.rationalRootSystem ht) (t.rationalBase ht) x.1 := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  set g := (D.extAffineWeylEquiv x).left
  set ω := (D.extAffineWeylEquiv x).right
  have hgx : g.1 * ω.1 = x.1 := D.extAffineWeylEquiv_coe_mul x
  have hlen : D.extLength x = alcoveLength P b g.1 := by
    rw [extLength, extendedLength_def, length_affineCoxeterSystem]
  change D.extLength x = alcoveLength P b x.1
  rw [hlen, ← hgx, alcoveLength_def, alcoveLength_def]
  congr 1
  ext ⟨j, k⟩
  have hx₀ := alcoveBasepoint_mem P b
  have hωx₀ : ω.1 (alcoveBasepoint P b) ∈ RootPairing.fundamentalAlcove P b :=
    ((P.mem_fundamentalAlcoveStabilizer b).mp
      (D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer ω.2)).2 ▸ Set.mem_image_of_mem _ hx₀
  have hsame := (RootPairing.mem_fundamentalAlcove_iff_of_mem hx₀).mp hωx₀
  have hreg1 := P.root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup
    (P.affineWeylGroup_le_extendedAffineWeylGroup g.2) (alcoveBasepoint_regular P b) j k
  have hreg2 := P.root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup
    (P.affineWeylGroup_le_extendedAffineWeylGroup g.2)
    (RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove hωx₀) j k
  have hiff := P.intCast_lt_root'_apply_iff_of_mem_extendedAffineWeylGroup
    (P.affineWeylGroup_le_extendedAffineWeylGroup g.2) (fun j' m => (hsame j' m).1) j k
  simp only [mem_affineSepSet_iff_lt_lt, AffineEquiv.coe_mul, Function.comp_apply]
  refine and_congr_right fun _ => ?_
  constructor <;> intro hlt
  · exact lt_of_le_of_ne (not_lt.mp fun hgt => (hiff.mp hgt).not_gt hlt) hreg2
  · exact lt_of_le_of_ne (not_lt.mp fun hgt => (hiff.mpr hgt).not_gt hlt) hreg1

/-! ### Part 2: Iwahori–Matsumoto Length Formula and Dominant Translations -/

private theorem card_int_Icc_le_zero_eq (m : ℤ) :
    (Finset.Icc (m + 1) 0).card = (-m).toNat := by
  rw [Int.card_Icc]
  have h : (0 : ℤ) + 1 - (m + 1) = -m := by ring
  rw [h]

private theorem card_int_Icc_le_zero_of_neg_eq (m : ℤ) :
    (Finset.Icc m 0).card = (1 - m).toNat := by
  rw [Int.card_Icc]
  have h : (0 : ℤ) + 1 - m = 1 - m := by ring
  rw [h]

private theorem card_int_Icc_neg_one_eq (m : ℤ) :
    (Finset.Icc (-m) (-1)).card = m.toNat := by
  rw [Int.card_Icc]
  have h : (-1 : ℤ) + 1 - -m = m := by ring
  rw [h]

private theorem card_int_Icc_neg_one_add_one_eq (m : ℤ) :
    (Finset.Icc (-m + 1) (-1)).card = (m - 1).toNat := by
  rw [Int.card_Icc]
  have h : (-1 : ℤ) + 1 - (-m + 1) = m - 1 := by ring
  rw [h]

private theorem toNat_neg_add_toNat (m : ℤ) : (-m).toNat + m.toNat = m.natAbs := by
  omega

private theorem toNat_one_sub_add_toNat_sub_one (m : ℤ) :
    (1 - m).toNat + (m - 1).toNat = (m - 1).natAbs := by
  omega

/-- **Iwahori–Matsumoto length formula** for `t_μ * w` in `D.extAffineWeylSubgroup`. -/
theorem extLength_transAff_mul_finWeylAff (μ : Fin t.rank → ℤ)
    (w : (t.rationalRootSystem ht).weylGroup) :
    D.extLength (D.transAff μ * D.finWeylAff w) =
      ∑ γ ∈ posRootFinset (ht := ht),
        if 0 < (t.rationalBase ht).height ((t.rationalRootSystem ht).weylGroupToPerm w⁻¹ γ) then
          (D.coordinateRoot γ ⬝ᵥ μ).natAbs
        else
          (D.coordinateRoot γ ⬝ᵥ μ - 1).natAbs := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  set x₀ := alcoveBasepoint P b
  have hx₀ := alcoveBasepoint_mem P b
  set y := (D.transAff μ * D.finWeylAff w).1 x₀
  have hyeval : ∀ j : Fin t.numRoots,
      P.root' j y =
        P.root' (P.weylGroupToPerm w⁻¹ j) x₀ + ((D.coordinateRoot j ⬝ᵥ μ : ℤ) : ℚ) := by
    intro j
    simp only [y, Subgroup.coe_mul, coe_transAff, coe_finWeylAff, AffineEquiv.coe_mul,
      Function.comp_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, LinearEquiv.coe_toAffineEquiv,
      map_add]
    change (t.rationalRootSystem ht).root' j (D.coweightEmbed μ) +
        (t.rationalRootSystem ht).root' j (ratWeylCoweightHom (ht := ht) w x₀) = _
    rw [D.root'_coweightEmbed, root'_ratWeylCoweightHom (ht := ht)]
    ring
  let fiber : Fin t.numRoots → Finset ℤ := fun j =>
    let m : ℤ := D.coordinateRoot j ⬝ᵥ μ
    if 0 < b.height j then
      if 0 < b.height (P.weylGroupToPerm w⁻¹ j) then Finset.Icc (m + 1) 0 else Finset.Icc m 0
    else
      if 0 < b.height (P.weylGroupToPerm w⁻¹ j) then Finset.Icc (m + 1) (-1) else Finset.Icc m (-1)
  have hfiber : ∀ (j : Fin t.numRoots) (k : ℤ),
      (j, k) ∈ affineSepSet P b y ↔ k ∈ fiber j := by
    intro j k
    rw [mem_affineSepSet_iff_lt_lt, hyeval]
    set m : ℤ := D.coordinateRoot j ⬝ᵥ μ
    have hlt_x₀ : ((k : ℚ) < P.root' j x₀) ↔ if 0 < b.height j then k ≤ 0 else k ≤ -1 := by
      by_cases hj : 0 < b.height j
      · have h01 := RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ j (b.isPos_iff.mpr hj)
        simp only [hj, ↓reduceIte]
        constructor
        · intro h; exact Int.lt_add_one_iff.mp (by exact_mod_cast h.trans h01.2)
        · intro h; exact lt_of_le_of_lt (by exact_mod_cast h) h01.1
      · have hneg : b.IsPos (P.reflectionPerm j j) := by
          have hh : b.height (P.reflectionPerm j j) = -b.height j := by
            rw [b.height_reflectionPerm, P.pairingIn_same]; ring
          rw [b.isPos_iff]
          have hne := b.height_ne_zero j
          omega
        have h01 := RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _ hneg
        simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply] at h01
        simp only [hj, ↓reduceIte]
        constructor
        · intro h
          have : (k : ℚ) < 0 := h.trans (by linarith)
          have hk0 : k < 0 := by exact_mod_cast this
          omega
        · intro h
          have : (k : ℚ) ≤ -1 := by exact_mod_cast h
          linarith
    have hlt_y : (P.root' (P.weylGroupToPerm w⁻¹ j) x₀ + (m : ℚ) < (k : ℚ)) ↔
        if 0 < b.height (P.weylGroupToPerm w⁻¹ j) then m + 1 ≤ k else m ≤ k := by
      by_cases hwj : 0 < b.height (P.weylGroupToPerm w⁻¹ j)
      · have h01 := RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _
          (b.isPos_iff.mpr hwj)
        simp only [hwj, ↓reduceIte]
        constructor
        · intro h
          have : (m : ℚ) < (k : ℚ) := by linarith
          have hmk : m < k := by exact_mod_cast this
          omega
        · intro h
          have : (m : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast h
          linarith
      · have hneg : b.IsPos (P.reflectionPerm (P.weylGroupToPerm w⁻¹ j)
            (P.weylGroupToPerm w⁻¹ j)) := by
          have hh : b.height (P.reflectionPerm (P.weylGroupToPerm w⁻¹ j)
              (P.weylGroupToPerm w⁻¹ j)) = -b.height (P.weylGroupToPerm w⁻¹ j) := by
            rw [b.height_reflectionPerm, P.pairingIn_same]; ring
          rw [b.isPos_iff]
          have hne := b.height_ne_zero (P.weylGroupToPerm w⁻¹ j)
          omega
        have h01 := RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _ hneg
        simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply] at h01
        simp only [hwj, ↓reduceIte]
        constructor
        · intro h
          have : (m : ℚ) - 1 < (k : ℚ) := by linarith
          have hmk : m - 1 < k := by exact_mod_cast this
          omega
        · intro h
          have : (m : ℚ) ≤ (k : ℚ) := by exact_mod_cast h
          linarith
    rw [hlt_x₀, hlt_y]
    simp only [fiber]
    split_ifs <;> simp [m, Finset.mem_Icc, and_comm]
  have hset : affineSepSet P b y =
      ↑(Finset.univ.sigma fiber |>.image (fun p => (p.1, p.2))) := by
    ext ⟨j, k⟩
    simp [hfiber]
  rw [D.extLength_eq_alcoveLength, alcoveLength_def,
    show (D.transAff μ * D.finWeylAff w).1 x₀ = y from rfl, hset, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl),
    Finset.card_sigma]
  have hpart : (Finset.univ : Finset (Fin t.numRoots)) =
      posRootFinset (ht := ht) ∪
        (posRootFinset (ht := ht)).image (fun γ => P.reflectionPerm γ γ) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, mem_posRootFinset_iff,
      true_iff]
    by_cases hj : b.IsPos j
    · exact Or.inl hj
    · right
      refine ⟨P.reflectionPerm j j, ?_, RootPairing.reflectionPerm_reflectionPerm_self P j⟩
      have hh : b.height (P.reflectionPerm j j) = -b.height j := by
        rw [b.height_reflectionPerm, P.pairingIn_same]; ring
      rw [b.isPos_iff] at hj ⊢
      have hne := b.height_ne_zero j
      omega
  have hdisj : Disjoint (posRootFinset (ht := ht))
      ((posRootFinset (ht := ht)).image (fun γ => P.reflectionPerm γ γ)) := by
    rw [Finset.disjoint_left]
    intro γ hγ hmem
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hmem
    rw [mem_posRootFinset_iff, b.isPos_iff] at hγ hβ
    have hh : b.height (P.reflectionPerm β β) = -b.height β := by
      rw [b.height_reflectionPerm, P.pairingIn_same]; ring
    omega
  have hinj_neg : Set.InjOn (fun γ => P.reflectionPerm γ γ) (posRootFinset (ht := ht)) := by
    intro γ₁ _ γ₂ _ h
    have := congrArg (fun r => P.reflectionPerm r r) h
    simpa [RootPairing.reflectionPerm_reflectionPerm_self] using this
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj_neg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγpos : 0 < b.height γ := b.isPos_iff.mp ((mem_posRootFinset_iff (ht := ht) γ).mp hγ)
  have hnegγ : ¬ 0 < b.height (P.reflectionPerm γ γ) := by
    have hh : b.height (P.reflectionPerm γ γ) = -b.height γ := by
      rw [b.height_reflectionPerm, P.pairingIn_same]; ring
    omega
  have hdot_neg : D.coordinateRoot (P.reflectionPerm γ γ) ⬝ᵥ μ = -(D.coordinateRoot γ ⬝ᵥ μ) := by
    have hq : ((D.coordinateRoot (P.reflectionPerm γ γ) ⬝ᵥ μ : ℤ) : ℚ) =
        -((D.coordinateRoot γ ⬝ᵥ μ : ℤ) : ℚ) := by
      rw [← D.root'_coweightEmbed, ← D.root'_coweightEmbed, RootPairing.root'_reflectionPerm_self,
        LinearMap.neg_apply]
    exact_mod_cast hq
  have hperm_neg : P.weylGroupToPerm w⁻¹ (P.reflectionPerm γ γ) =
      P.reflectionPerm (P.weylGroupToPerm w⁻¹ γ) (P.weylGroupToPerm w⁻¹ γ) := by
    apply P.root.injective
    rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self, smul_neg,
      P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self]
  have hpos_neg_iff : 0 < b.height (P.weylGroupToPerm w⁻¹ (P.reflectionPerm γ γ)) ↔
      ¬ 0 < b.height (P.weylGroupToPerm w⁻¹ γ) := by
    rw [hperm_neg]
    have hh : b.height (P.reflectionPerm (P.weylGroupToPerm w⁻¹ γ) (P.weylGroupToPerm w⁻¹ γ)) =
        -b.height (P.weylGroupToPerm w⁻¹ γ) := by
      rw [b.height_reflectionPerm, P.pairingIn_same]; ring
    have hne := b.height_ne_zero (P.weylGroupToPerm w⁻¹ γ)
    omega
  change (fiber γ).card + (fiber (P.reflectionPerm γ γ)).card =
    if 0 < b.height (P.weylGroupToPerm w⁻¹ γ) then
      (D.coordinateRoot γ ⬝ᵥ μ).natAbs
    else
      (D.coordinateRoot γ ⬝ᵥ μ - 1).natAbs
  by_cases hwγ : 0 < b.height (P.weylGroupToPerm w⁻¹ γ)
  · have hwn : ¬ 0 < b.height (P.weylGroupToPerm w⁻¹ (P.reflectionPerm γ γ)) := by
      rw [hpos_neg_iff]; exact not_not.mpr hwγ
    simp only [fiber, hγpos, hnegγ, hwγ, hwn, ↓reduceIte, hdot_neg, card_int_Icc_le_zero_eq,
      card_int_Icc_neg_one_eq, toNat_neg_add_toNat]
  · have hwn : 0 < b.height (P.weylGroupToPerm w⁻¹ (P.reflectionPerm γ γ)) := hpos_neg_iff.mpr hwγ
    simp only [fiber, hγpos, hnegγ, hwγ, hwn, ↓reduceIte, hdot_neg, card_int_Icc_le_zero_of_neg_eq,
      card_int_Icc_neg_one_add_one_eq, toNat_one_sub_add_toNat_sub_one]

theorem coordinateRoot_dotProduct_nonneg_of_dominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    {γ : Fin t.numRoots} (hγ : (t.rationalBase ht).IsPos γ) :
    0 ≤ D.coordinateRoot γ ⬝ᵥ μ := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨f, _, hsum⟩ :=
    TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b _).mpr hγ)
  have hq : (0 : ℚ) ≤ ((D.coordinateRoot γ ⬝ᵥ μ : ℤ) : ℚ) := by
    rw [← D.root'_coweightEmbed]
    change (0 : ℚ) ≤ P.toLinearMap (P.root γ) (D.coweightEmbed μ)
    rw [hsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun j hj => ?_
    obtain ⟨k, rfl⟩ := t.exists_simpleIndex_eq_of_mem_support (ht := ht) hj
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    change (0 : ℚ) ≤ P.root' (t.simpleIndex ht k) (D.coweightEmbed μ)
    rw [D.root'_coweightEmbed]
    exact_mod_cast hμ k
  exact_mod_cast hq

theorem coordinateRoot_dotProduct_nonpos_of_antiDominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0)
    {γ : Fin t.numRoots} (hγ : (t.rationalBase ht).IsPos γ) :
    D.coordinateRoot γ ⬝ᵥ μ ≤ 0 := by
  have h := D.coordinateRoot_dotProduct_nonneg_of_dominant
    (μ := -μ) (fun i => by rw [dotProduct_neg]; linarith [hμ i]) hγ
  rw [dotProduct_neg] at h
  linarith

theorem extLength_finWeylAff (w : (t.rationalRootSystem ht).weylGroup) :
    D.extLength (D.finWeylAff w) =
      (TauCeti.inversions (t.rationalRootSystem ht) (t.rationalBase ht) w).ncard := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have hlen : D.extLength (D.finWeylAff w⁻¹) =
      ∑ γ ∈ posRootFinset (ht := ht),
        if 0 < b.height (P.weylGroupToPerm w γ) then 0 else 1 := by
    rw [show D.finWeylAff w⁻¹ = D.transAff 0 * D.finWeylAff w⁻¹ by simp,
      D.extLength_transAff_mul_finWeylAff, inv_inv]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [dotProduct_zero, zero_sub, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_one]
    rfl
  rw [← D.extLength_inv, ← map_inv, hlen]
  have hset : TauCeti.inversions P b w =
      ↑((posRootFinset (ht := ht)).filter fun γ => ¬ 0 < b.height (P.weylGroupToPerm w γ)) := by
    ext γ
    simp only [TauCeti.mem_inversions, Finset.mem_coe, Finset.mem_filter, mem_posRootFinset_iff]
    rw [b.isPos_iff]
    rfl
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  refine Finset.sum_congr rfl fun γ _ => by split_ifs <;> rfl

theorem extLength_finWeylAff_longestElement :
    D.extLength (D.finWeylAff (TauCeti.longestElement (t.rationalRootSystem ht)
      (t.rationalBase ht))) = (posRootFinset (ht := ht)).card := by
  rw [D.extLength_finWeylAff, TauCeti.inversions_longestElement]
  have hset : TauCeti.posRoots (t.rationalRootSystem ht) (t.rationalBase ht) =
      ↑(posRootFinset (ht := ht)) := by
    ext γ; simp [TauCeti.mem_posRoots, mem_posRootFinset_iff]
  rw [hset, Set.ncard_coe_finset]

theorem extLength_transAff_of_dominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) :
    D.extLength (D.transAff μ) =
      ∑ γ ∈ posRootFinset (ht := ht), (D.coordinateRoot γ ⬝ᵥ μ).toNat := by
  have h1 : D.transAff μ = D.transAff μ * D.finWeylAff 1 := by simp
  rw [h1, D.extLength_transAff_mul_finWeylAff]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγpos := (mem_posRootFinset_iff (ht := ht) γ).mp hγ
  have hγht : 0 < (t.rationalBase ht).height γ := (t.rationalBase ht).isPos_iff.mp hγpos
  have hnn := D.coordinateRoot_dotProduct_nonneg_of_dominant hμ hγpos
  simp only [inv_one, map_one, Equiv.Perm.one_apply, hγht, ↓reduceIte]
  omega

theorem extLength_transAff_add_of_dominant {μ ν : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (hν : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν) :
    D.extLength (D.transAff (μ + ν)) =
      D.extLength (D.transAff μ) + D.extLength (D.transAff ν) := by
  have hadd : ∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (μ + ν) := fun i => by
    rw [dotProduct_add]; linarith [hμ i, hν i]
  rw [D.extLength_transAff_of_dominant hadd, D.extLength_transAff_of_dominant hμ,
    D.extLength_transAff_of_dominant hν, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγpos := (mem_posRootFinset_iff (ht := ht) γ).mp hγ
  have h1 := D.coordinateRoot_dotProduct_nonneg_of_dominant hμ hγpos
  have h2 := D.coordinateRoot_dotProduct_nonneg_of_dominant hν hγpos
  rw [dotProduct_add]
  omega

theorem extLength_transAff_mul_finWeylAff_of_antiDominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0)
    (w : (t.rationalRootSystem ht).weylGroup) :
    D.extLength (D.transAff μ * D.finWeylAff w) =
      D.extLength (D.transAff μ) + D.extLength (D.finWeylAff w) := by
  rw [D.extLength_transAff_mul_finWeylAff,
    show D.transAff μ = D.transAff μ * D.finWeylAff 1 by simp,
    D.extLength_transAff_mul_finWeylAff,
    show D.finWeylAff w = D.transAff 0 * D.finWeylAff w by simp,
    D.extLength_transAff_mul_finWeylAff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγpos := (mem_posRootFinset_iff (ht := ht) γ).mp hγ
  have hγht : 0 < (t.rationalBase ht).height γ := (t.rationalBase ht).isPos_iff.mp hγpos
  have hnp := D.coordinateRoot_dotProduct_nonpos_of_antiDominant hμ hγpos
  simp only [inv_one, map_one, Equiv.Perm.one_apply, hγht, ↓reduceIte, dotProduct_zero]
  split_ifs <;> omega

theorem extLength_finWeylAff_mul_transAff_of_dominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (w : (t.rationalRootSystem ht).weylGroup) :
    D.extLength (D.finWeylAff w * D.transAff μ) =
      D.extLength (D.finWeylAff w) + D.extLength (D.transAff μ) := by
  have hanti : ∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-μ) ≤ 0 := fun i => by
    rw [dotProduct_neg]; linarith [hμ i]
  have hinv : (D.finWeylAff w * D.transAff μ)⁻¹ = D.transAff (-μ) * D.finWeylAff w⁻¹ := by
    rw [mul_inv_rev, ← D.transAff_neg, ← map_inv]
  rw [← D.extLength_inv, hinv, D.extLength_transAff_mul_finWeylAff_of_antiDominant hanti w⁻¹,
    D.transAff_neg, map_inv, D.extLength_inv, D.extLength_inv, add_comm]

end ExtendedAffineWeyl

end TauCeti.DynkinType.ChevalleyDatum
