module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.ModularFree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.PunctureExtend
public import PaperLib.Topology.SurfaceMappingClass.Torus

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.BigonReduction
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.StripReduction
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusStraighten
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.VerticalReduction

/-!
# Torus Dehn–Nielsen–Baer Isotopy Theorem and Low-Complexity Genus-1 Mapping Class Groups

This module combines the `ℤ²`-equivariant covering lift, Carathéodory curve smoothing, periodic
bigon reduction, and rectangle crosscut straightening machinery to establish:

1. `Homeomorph.torusDehnNielsenBaerProperty_zfc`: pure-proof under standard Lean axioms of
   `Homeomorph.TorusDehnNielsenBaerProperty` — every self-homeomorphism of `Circle × Circle`
   homotopic to the identity is ambiently isotopic to the identity.
2. `Group.fg_and_isVirtuallyFree_mappingClassGroup_torus`: Case `(1, 0, 0)`, showing
   `MappingClassGroup (Circle × Circle) ≃* GL (Fin 2) ℤ` is finitely generated and virtually free.
3. `Group.fg_and_isVirtuallyFree_mappingClassGroup_torus_compl_one`: Case `(1, 0, 1)`, showing
   puncture extension yields `MappingClassGroup ↥({((1 : Circle), (1 : Circle))}ᶜ) ≃*
   MappingClassGroup (Circle × Circle)`, which is therefore finitely generated and virtually free.
-/

public section

open scoped unitInterval
open Set PaperLib

namespace Homeomorph

/-- **Torus Dehn–Nielsen–Baer isotopy theorem (under standard Lean axioms)**: every
self-homeomorphism of
`Circle × Circle` homotopic to the identity is ambiently isotopic to the identity. -/
theorem torusDehnNielsenBaerProperty_zfc : TorusDehnNielsenBaerProperty := by
  rw [torusDehnNielsenBaerProperty_iff]
  intro h hhom
  obtain ⟨H₀, hH₀_eq, hcov₀⟩ := LowComplexityTorus.exists_z2Equiv_lift_of_homotopic_id h hhom
  -- Step 1: Smooth H₀(ℝ) and choose a regular horizontal level y₀.
  obtain ⟨Ψ₁, y₀, hΨ₁_eq, hH₁_trans⟩ :=
    LowComplexityTorus.exists_z2Equiv_transverse_horiz_of_smooth hH₀_eq
  let H₁ : ℂ ≃ₜ ℂ := H₀.trans Ψ₁.finalHomeomorph
  have hH₁_eq : LowComplexityTorus.IsZ2Equiv H₁ := hH₀_eq.trans hΨ₁_eq.finalHomeomorph
  obtain ⟨h₁, hmk₁, hcov₁⟩ := LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy hcov₀ hΨ₁_eq
  -- Step 2: Eliminate all horizontal bigons against ℝ × (y₀ + ℤ).
  obtain ⟨Ψ₂, hΨ₂_eq, hH₂_disj⟩ :=
    LowComplexityTorus.exists_z2Equiv_disjoint_horiz_of_transverse hH₁_eq y₀ hH₁_trans
  let H₂ : ℂ ≃ₜ ℂ := H₁.trans Ψ₂.finalHomeomorph
  have hH₂_eq : LowComplexityTorus.IsZ2Equiv H₂ := hH₁_eq.trans hΨ₂_eq.finalHomeomorph
  obtain ⟨h₂, hmk₂, hcov₂⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₁) hcov₁ hΨ₂_eq
  -- Step 3: Shift H₂(ℝ) vertically into ℝ × (-1/2, 1/2).
  obtain ⟨Ψ₃, hΨ₃_eq, hH₃_strip⟩ :=
    LowComplexityTorus.exists_z2Equiv_strip_of_disjoint_horiz hH₂_eq fun t k => by
      simpa only [H₂, Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using
        hH₂_disj t k
  let H₃ : ℂ ≃ₜ ℂ := H₂.trans Ψ₃.finalHomeomorph
  have hH₃_eq : LowComplexityTorus.IsZ2Equiv H₃ := hH₂_eq.trans hΨ₃_eq.finalHomeomorph
  obtain ⟨h₃, hmk₃, hcov₃⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₂) hcov₂ hΨ₃_eq
  -- Step 4: Smooth H₃(ℝ) inside the strip and choose a regular vertical level x₀.
  obtain ⟨Ψ₄, x₀, hΨ₄_eq, hH₄_strip, hH₄_trans⟩ :=
    LowComplexityTorus.exists_z2Equiv_transverse_vert_in_strip_of_smooth hH₃_eq hH₃_strip
  let H₄ : ℂ ≃ₜ ℂ := H₃.trans Ψ₄.finalHomeomorph
  have hH₄_eq : LowComplexityTorus.IsZ2Equiv H₄ := hH₃_eq.trans hΨ₄_eq.finalHomeomorph
  obtain ⟨h₄, hmk₄, hcov₄⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₃) hcov₃ hΨ₄_eq
  -- Step 5: Eliminate vertical bigons in the strip down to one crossing per period.
  obtain ⟨Ψ₅, hΨ₅_eq, hH₅_strip, t₀, k₀, hH₅_t₀, hH₅_oo⟩ :=
    LowComplexityTorus.exists_z2Equiv_single_vert_in_strip_of_transverse hH₄_eq hH₄_strip x₀
      hH₄_trans
  let H₅ : ℂ ≃ₜ ℂ := H₄.trans Ψ₅.finalHomeomorph
  have hH₅_eq : LowComplexityTorus.IsZ2Equiv H₅ := hH₄_eq.trans hΨ₅_eq.finalHomeomorph
  obtain ⟨h₅, hmk₅, hcov₅⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₄) hcov₄ hΨ₅_eq
  -- Step 6: Straighten H₅ so that ℝ × ℤ is fixed pointwise.
  obtain ⟨Ψ₆, hΨ₆_eq, hH₆_fix⟩ :=
    LowComplexityTorus.exists_z2Equiv_fix_horiz_lines_of_single_vert hH₅_eq
      (fun t => by
        simpa only [H₅, Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using
          hH₅_strip t)
      (by
        simpa only [H₅, Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using
          hH₅_t₀)
      (fun t ht => by
        simpa only [H₅, Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using
          hH₅_oo t ht)
  let H₆ : ℂ ≃ₜ ℂ := H₅.trans Ψ₆.finalHomeomorph
  have hH₆_eq : LowComplexityTorus.IsZ2Equiv H₆ := hH₅_eq.trans hΨ₆_eq.finalHomeomorph
  obtain ⟨h₆, hmk₆, hcov₆⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₅) hcov₅ hΨ₆_eq
  -- Step 7: Smooth H₆((0, 1) * I) fixing ℝ × ℤ and choose a regular vertical level x₁ ∈ (0, 1).
  obtain ⟨Ψ₇, x₁, hΨ₇_eq, hΨ₇_fix, hH₇_strip, hx₁, hH₇_trans⟩ :=
    LowComplexityTorus.exists_z2Equiv_transverse_vert_of_fix_lines hH₆_eq hH₆_fix
  let H₇ : ℂ ≃ₜ ℂ := H₆.trans Ψ₇.finalHomeomorph
  have hH₇_eq : LowComplexityTorus.IsZ2Equiv H₇ := hH₆_eq.trans hΨ₇_eq.finalHomeomorph
  have hH₇_fix : ∀ (x : ℝ) (n : ℤ),
      H₇ ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I := fun x n => by
    change Ψ₇.finalHomeomorph (Ψ₆.finalHomeomorph (H₅ ((x : ℂ) + (n : ℂ) * Complex.I))) = _
    rw [hH₆_fix x n, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΨ₇_fix 1 x n]
  obtain ⟨h₇, hmk₇, hcov₇⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₆) hcov₆ hΨ₇_eq
  -- Step 8: Eliminate vertical bigons of H₇((0, 1) * I) fixing ℝ × ℤ.
  obtain ⟨Ψ₈, hΨ₈_eq, hΨ₈_fix, hH₈_arc⟩ :=
    LowComplexityTorus.exists_z2Equiv_strip_arc_disjoint_vert_of_transverse hH₇_eq hH₇_fix
      hH₇_strip hx₁ hH₇_trans
  let H₈ : ℂ ≃ₜ ℂ := H₇.trans Ψ₈.finalHomeomorph
  have hH₈_eq : LowComplexityTorus.IsZ2Equiv H₈ := hH₇_eq.trans hΨ₈_eq.finalHomeomorph
  have hH₈_fix : ∀ (x : ℝ) (n : ℤ),
      H₈ ((x : ℂ) + (n : ℂ) * Complex.I) = (x : ℂ) + (n : ℂ) * Complex.I := fun x n => by
    change Ψ₈.finalHomeomorph (H₇ ((x : ℂ) + (n : ℂ) * Complex.I)) = _
    rw [hH₇_fix x n, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΨ₈_fix 1 x n]
  obtain ⟨h₈, hmk₈, hcov₈⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₇) hcov₇ hΨ₈_eq
  -- Step 9: Straighten H₈ so that both ℝ × ℤ and ℤ × ℝ are fixed pointwise.
  obtain ⟨Ψ₉, hΨ₉_eq, hH₉_horiz, hH₉_vert⟩ :=
    LowComplexityTorus.exists_z2Equiv_fix_grid_of_strip_arc hH₈_eq hH₈_fix hx₁ fun s hs => by
      simpa only [H₈, Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply] using
        hH₈_arc s hs
  let H₉ : ℂ ≃ₜ ℂ := H₈.trans Ψ₉.finalHomeomorph
  obtain ⟨h₉, hmk₉, hcov₉⟩ :=
    LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy (H := H₈) hcov₈ hΨ₉_eq
  have hcov₉' : ∀ z : ℂ,
      LowComplexityTorus.torusCover (H₉ z) = h₉ (LowComplexityTorus.torusCover z) := hcov₉
  -- Step 10: Deduce that h₉ fixes the coordinate bouquet and apply the Alexander trick on T².
  have hfix_bq : ∀ p ∈ Circle.torusCoordBouquet, h₉ p = p := by
    intro p hp
    obtain ⟨z, hz⟩ := LowComplexityTorus.torusCover_surjective p
    rcases Circle.mem_torusCoordBouquet_iff.mp hp with hp2 | hp1
    · have hp_eq : LowComplexityTorus.torusCover (z.re : ℂ) = p := by
        apply Prod.ext
        · simpa only [LowComplexityTorus.torusCover_apply, Complex.ofReal_re] using
            congrArg Prod.fst hz
        · simp [LowComplexityTorus.torusCover_apply, hp2]
      have hfix_z : H₉ (z.re : ℂ) = (z.re : ℂ) := by
        simpa [H₉] using hH₉_horiz z.re 0
      rw [← hp_eq, ← hcov₉' (z.re : ℂ), hfix_z]
    · have hp_eq : LowComplexityTorus.torusCover ((z.im : ℂ) * Complex.I) = p := by
        apply Prod.ext
        · simp [LowComplexityTorus.torusCover_apply, hp1]
        · simpa only [LowComplexityTorus.torusCover_apply, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using
            congrArg Prod.snd hz
      have hfix_z : H₉ ((z.im : ℂ) * Complex.I) = (z.im : ℂ) * Complex.I := by
        simpa [H₉] using hH₉_vert z.im 0
      rw [← hp_eq, ← hcov₉' ((z.im : ℂ) * Complex.I), hfix_z]
  have hmk : MappingClassGroup.mk h = MappingClassGroup.mk h₉ :=
    hmk₁.trans (hmk₂.trans (hmk₃.trans (hmk₄.trans (hmk₅.trans
      (hmk₆.trans (hmk₇.trans (hmk₈.trans hmk₉)))))))
  have h1 : MappingClassGroup.mk h = 1 :=
    MappingClassGroup.mk_eq_one_of_ambientIsotopy_fixing_torusCoordBouquet hmk hfix_bq
  exact mem_isotopyIdentitySubgroup_iff.mpr (MappingClassGroup.mk_eq_one_iff.mp h1)

end Homeomorph

namespace Group

/-- **Case `(1, 0, 0)`**: the mapping class group of the closed torus `Circle × Circle` is
isomorphic to `GL (Fin 2) ℤ` and hence finitely generated and virtually free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_torus :
    Group.FG (Homeomorph.MappingClassGroup (Circle × Circle)) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup (Circle × Circle)) :=
  fg_and_isVirtuallyFree_of_mulEquiv
    Homeomorph.torusDehnNielsenBaerProperty_zfc.torusMappingClassMulEquiv.symm
    fg_and_isVirtuallyFree_gl2_int

/-- **Case `(1, 0, 1)`**: the mapping class group of the once-punctured torus
`(Circle × Circle) \ {(1, 1)}` is isomorphic to `MappingClassGroup (Circle × Circle)` via
puncture extension and hence finitely generated and virtually free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_torus_compl_one :
    Group.FG (Homeomorph.MappingClassGroup
        ↥(({((1 : Circle), (1 : Circle))}ᶜ : Set (Circle × Circle)))) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup
        ↥(({((1 : Circle), (1 : Circle))}ᶜ : Set (Circle × Circle)))) := by
  let S : Set (Circle × Circle) := {((1 : Circle), (1 : Circle))}
  have hS : S.Finite := Set.finite_singleton _
  have hB := TopologicalSpace.hasPuncturedConnectedBasis_torus
  let φ := Homeomorph.MappingClassGroup.punctureExtendHom hB hS
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ x
    rw [MonoidHom.mem_ker, Homeomorph.MappingClassGroup.punctureExtendHom_mk,
      Homeomorph.MappingClassGroup.mk_eq_one_iff] at hx
    obtain ⟨Φ, hΦ_fin⟩ := hx
    have hf1 : Homeomorph.punctureExtend hB hS f 1 = 1 := by
      have hmem : Homeomorph.punctureExtend hB hS f 1 ∈ S :=
        (Homeomorph.punctureExtend_mem_iff hB hS f 1).mpr rfl
      exact mem_singleton_iff.mp hmem
    let fwd : C(I × (Circle × Circle), Circle × Circle) :=
      { toFun := fun p => (Φ.toContinuousMap (p.1, 1))⁻¹ * Φ.toContinuousMap p
        continuous_toFun :=
          ((Φ.toContinuousMap.continuous.comp
            (continuous_fst.prodMk continuous_const)).inv).mul Φ.toContinuousMap.continuous }
    let bwd : C(I × (Circle × Circle), Circle × Circle) :=
      { toFun := fun p => Φ.symm.toContinuousMap (p.1, Φ.toContinuousMap (p.1, 1) * p.2)
        continuous_toFun :=
          Φ.symm.toContinuousMap.continuous.comp
            (continuous_fst.prodMk
              ((Φ.toContinuousMap.continuous.comp
                (continuous_fst.prodMk continuous_const)).mul continuous_snd)) }
    let totalH : I × (Circle × Circle) ≃ₜ I × (Circle × Circle) :=
      { toFun := fun p => (p.1, fwd p)
        invFun := fun p => (p.1, bwd p)
        left_inv := fun ⟨t, w⟩ => by
          ext1
          · rfl
          · change Φ.symm.toContinuousMap
              (t, Φ.toContinuousMap (t, 1) * ((Φ.toContinuousMap (t, 1))⁻¹ *
                Φ.toContinuousMap (t, w))) = w
            rw [mul_inv_cancel_left, Φ.symm_apply_apply_slice t w]
        right_inv := fun ⟨t, w⟩ => by
          ext1
          · rfl
          · change (Φ.toContinuousMap (t, 1))⁻¹ *
              Φ.toContinuousMap (t, Φ.symm.toContinuousMap (t, Φ.toContinuousMap (t, 1) * w)) = w
            rw [Φ.apply_symm_apply_slice t (Φ.toContinuousMap (t, 1) * w), inv_mul_cancel_left]
        continuous_toFun := continuous_fst.prodMk fwd.continuous
        continuous_invFun := continuous_fst.prodMk bwd.continuous }
    let Ψ : TauCeti.AmbientIsotopy (Circle × Circle) :=
      { toContinuousMap := fwd
        isHomeomorph_total' := totalH.isHomeomorph
        map_zero_left' := fun w => by
          change (Φ.toContinuousMap (0, 1))⁻¹ * Φ.toContinuousMap (0, w) = w
          rw [Φ.map_zero_left 1, Φ.map_zero_left w, inv_one, one_mul] }
    have hΨ_fix : ∀ (t : I) (s : Circle × Circle), s ∈ S → Ψ.toContinuousMap (t, s) = s := by
      intro t s hs
      have hs1 : s = 1 := mem_singleton_iff.mp hs
      subst hs1
      change (Φ.toContinuousMap (t, 1))⁻¹ * Φ.toContinuousMap (t, 1) = 1
      exact inv_mul_cancel _
    have hΨ_fin : Ψ.finalHomeomorph = Homeomorph.punctureExtend hB hS f := by
      refine Homeomorph.ext fun w => ?_
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      change (Φ.toContinuousMap (1, 1))⁻¹ * Φ.toContinuousMap (1, w) =
        Homeomorph.punctureExtend hB hS f w
      have h1 : Φ.toContinuousMap (1, 1) = Homeomorph.punctureExtend hB hS f 1 := by
        rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          hΦ_fin]
      have hw : Φ.toContinuousMap (1, w) = Homeomorph.punctureExtend hB hS f w := by
        rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          hΦ_fin]
      rw [h1, hw, hf1, inv_one, one_mul]
    exact Homeomorph.MappingClassGroup.mk_eq_one_of_ambientIsotopy_fixing hB hS Ψ hΨ_fix hΨ_fin
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨g, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ y
    let q : Circle × Circle := (g 1)⁻¹
    obtain ⟨z, hz⟩ := LowComplexityTorus.torusCover_surjective q
    let γ : C(I, Circle × Circle) :=
      { toFun := fun t => LowComplexityTorus.torusCover (((t : ℝ) : ℂ) * z)
        continuous_toFun :=
          LowComplexityTorus.continuous_torusCover.comp
            ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) }
    have hγ0 : γ 0 = 1 := by
      change LowComplexityTorus.torusCover (((0 : ℝ) : ℂ) * z) = 1
      simp [LowComplexityTorus.torusCover_apply]
    have hγ1 : γ 1 = q := by
      change LowComplexityTorus.torusCover (((1 : ℝ) : ℂ) * z) = q
      simpa using hz
    let fwd : C(I × (Circle × Circle), Circle × Circle) :=
      { toFun := fun p => γ p.1 * p.2
        continuous_toFun := (γ.continuous.comp continuous_fst).mul continuous_snd }
    let bwd : C(I × (Circle × Circle), Circle × Circle) :=
      { toFun := fun p => (γ p.1)⁻¹ * p.2
        continuous_toFun := (γ.continuous.comp continuous_fst).inv.mul continuous_snd }
    let totalH : I × (Circle × Circle) ≃ₜ I × (Circle × Circle) :=
      { toFun := fun p => (p.1, fwd p)
        invFun := fun p => (p.1, bwd p)
        left_inv := fun ⟨t, w⟩ => by
          ext1
          · rfl
          · change (γ t)⁻¹ * (γ t * w) = w; exact inv_mul_cancel_left _ _
        right_inv := fun ⟨t, w⟩ => by
          ext1
          · rfl
          · change γ t * ((γ t)⁻¹ * w) = w; exact mul_inv_cancel_left _ _
        continuous_toFun := continuous_fst.prodMk fwd.continuous
        continuous_invFun := continuous_fst.prodMk bwd.continuous }
    let Φ : TauCeti.AmbientIsotopy (Circle × Circle) :=
      { toContinuousMap := fwd
        isHomeomorph_total' := totalH.isHomeomorph
        map_zero_left' := fun w => by
          change γ 0 * w = w; rw [hγ0, one_mul] }
    let g' : Circle × Circle ≃ₜ Circle × Circle := g.trans (Homeomorph.mulLeft q)
    have hΦ_fin : Φ.finalHomeomorph = Homeomorph.mulLeft q := by
      refine Homeomorph.ext fun w => ?_
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      change γ 1 * w = q * w
      rw [hγ1]
    have hmk_g' : Homeomorph.MappingClassGroup.mk g' = Homeomorph.MappingClassGroup.mk g := by
      have hmul : g' = Φ.finalHomeomorph * g := by
        refine Homeomorph.ext fun w => ?_
        change (Homeomorph.mulLeft q) (g w) = Φ.finalHomeomorph (g w)
        rw [hΦ_fin]
      rw [hmul, map_mul, Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ, rfl⟩, one_mul]
    have hg'1 : g' 1 = 1 := by
      change (g 1)⁻¹ * g 1 = 1; exact inv_mul_cancel _
    have hg'_symm1 : g'.symm 1 = 1 := g'.symm_apply_eq.mpr hg'1.symm
    let f : ↥Sᶜ ≃ₜ ↥Sᶜ :=
      { toFun := fun w => ⟨g' w.1, fun hw => w.2 (by
          have h1 : g' w.1 = 1 := mem_singleton_iff.mp hw
          exact mem_singleton_iff.mpr (g'.injective (h1.trans hg'1.symm)))⟩
        invFun := fun w => ⟨g'.symm w.1, fun hw => w.2 (by
          have h1 : g'.symm w.1 = 1 := mem_singleton_iff.mp hw
          exact mem_singleton_iff.mpr (g'.symm.injective (h1.trans hg'_symm1.symm)))⟩
        left_inv := fun w => Subtype.ext (g'.symm_apply_apply w.1)
        right_inv := fun w => Subtype.ext (g'.apply_symm_apply w.1)
        continuous_toFun := (g'.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (g'.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hext : Homeomorph.punctureExtend hB hS f = g' :=
      Homeomorph.ext (congrFun
        (Homeomorph.punctureExtend_eq_of_continuous hB hS f g'.continuous fun _ => rfl).symm)
    refine ⟨Homeomorph.MappingClassGroup.mk f, ?_⟩
    rw [Homeomorph.MappingClassGroup.punctureExtendHom_mk, hext, hmk_g']
  exact fg_and_isVirtuallyFree_of_mulEquiv (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
    fg_and_isVirtuallyFree_mappingClassGroup_torus

end Group

end
