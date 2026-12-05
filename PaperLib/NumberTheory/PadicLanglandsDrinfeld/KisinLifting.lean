/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.KisinCohomology

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Trace-Zero Adjoint Representation and Small-Extension `GL₂`-Lifting

This module defines the trace-zero adjoint representation `Ad0Rep ρ₀` (`sl₂(k)`) attached to a
residual representation `ρ₀ : G →* GL₂(k)` and proves unobstructed small-extension fixed-determinant
lifting (`exists_gl2_lift_of_small_extension`) whenever `H²(G, Ad0Rep ρ₀) = 0`.
-/

public section

open scoped MatrixGroups

namespace PadicLanglands

section Ad0AndLifting

/-- The trace-zero `2 × 2` matrices `sl₂(k)` equipped with the adjoint `G`-action via `ρ₀`. -/
@[ext]
structure Ad0Rep {G k : Type*} [Group G] [CommRing k] (_ρ₀ : G →* GL (Fin 2) k) where
  /-- The underlying trace-zero `2 × 2` matrix. -/
  val : Matrix (Fin 2) (Fin 2) k
  /-- The trace vanishes. -/
  trace_eq_zero : val.trace = 0

section Ad0Instances

variable {G k : Type*} [Group G] [CommRing k] {ρ₀ : G →* GL (Fin 2) k}

instance : Zero (Ad0Rep ρ₀) := ⟨⟨0, Matrix.trace_zero _ _⟩⟩

instance : Add (Ad0Rep ρ₀) :=
  ⟨fun X Y ↦ ⟨X.val + Y.val, by rw [Matrix.trace_add, X.trace_eq_zero, Y.trace_eq_zero, add_zero]⟩⟩

instance : Neg (Ad0Rep ρ₀) :=
  ⟨fun X ↦ ⟨-X.val, by rw [Matrix.trace_neg, X.trace_eq_zero, neg_zero]⟩⟩

instance : Sub (Ad0Rep ρ₀) :=
  ⟨fun X Y ↦ ⟨X.val - Y.val, by rw [Matrix.trace_sub, X.trace_eq_zero, Y.trace_eq_zero, sub_zero]⟩⟩

instance : SMul ℕ (Ad0Rep ρ₀) :=
  ⟨fun n X ↦ ⟨n • X.val, by rw [Matrix.trace_smul, X.trace_eq_zero, smul_zero]⟩⟩

instance : SMul ℤ (Ad0Rep ρ₀) :=
  ⟨fun n X ↦ ⟨n • X.val, by rw [Matrix.trace_smul, X.trace_eq_zero, smul_zero]⟩⟩

instance : AddCommGroup (Ad0Rep ρ₀) :=
  Function.Injective.addCommGroup Ad0Rep.val (fun _ _ h ↦ Ad0Rep.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] lemma Ad0Rep.val_zero : (0 : Ad0Rep ρ₀).val = 0 := rfl

@[simp] lemma Ad0Rep.val_add (X Y : Ad0Rep ρ₀) : (X + Y).val = X.val + Y.val := rfl

@[simp] lemma Ad0Rep.val_sub (X Y : Ad0Rep ρ₀) : (X - Y).val = X.val - Y.val := rfl

@[simp] lemma Ad0Rep.val_neg (X : Ad0Rep ρ₀) : (-X).val = -X.val := rfl

instance : Module k (Ad0Rep ρ₀) where
  smul c X := ⟨c • X.val, by rw [Matrix.trace_smul, X.trace_eq_zero, smul_zero]⟩
  one_smul _ := Ad0Rep.ext (one_smul _ _)
  mul_smul _ _ _ := Ad0Rep.ext (mul_smul _ _ _)
  smul_zero _ := Ad0Rep.ext (smul_zero _)
  smul_add _ _ _ := Ad0Rep.ext (smul_add _ _ _)
  add_smul _ _ _ := Ad0Rep.ext (add_smul _ _ _)
  zero_smul _ := Ad0Rep.ext (zero_smul _ _)

@[simp] lemma Ad0Rep.val_smul_ring (c : k) (X : Ad0Rep ρ₀) : (c • X).val = c • X.val := rfl

instance : DistribMulAction G (Ad0Rep ρ₀) where
  smul g X :=
    ⟨(ρ₀ g).val * X.val * ((ρ₀ g)⁻¹).val, by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
        X.trace_eq_zero]⟩
  one_smul X := Ad0Rep.ext (by
    change (ρ₀ 1).val * X.val * ((ρ₀ 1)⁻¹).val = X.val
    simp)
  mul_smul g h X := Ad0Rep.ext (by
    change (ρ₀ (g * h)).val * X.val * ((ρ₀ (g * h))⁻¹).val =
      (ρ₀ g).val * ((ρ₀ h).val * X.val * ((ρ₀ h)⁻¹).val) * ((ρ₀ g)⁻¹).val
    simp only [map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc])
  smul_zero g := Ad0Rep.ext (by
    change (ρ₀ g).val * (0 : Matrix (Fin 2) (Fin 2) k) * ((ρ₀ g)⁻¹).val = 0
    simp)
  smul_add g X Y := Ad0Rep.ext (by
    change (ρ₀ g).val * (X.val + Y.val) * ((ρ₀ g)⁻¹).val =
      (ρ₀ g).val * X.val * ((ρ₀ g)⁻¹).val + (ρ₀ g).val * Y.val * ((ρ₀ g)⁻¹).val
    rw [Matrix.mul_add, Matrix.add_mul])

@[simp] lemma Ad0Rep.val_smul_group (g : G) (X : Ad0Rep ρ₀) :
    (g • X).val = (ρ₀ g).val * X.val * ((ρ₀ g)⁻¹).val := rfl

instance : SMulCommClass G k (Ad0Rep ρ₀) :=
  ⟨fun g c X ↦ Ad0Rep.ext (by
    simp only [Ad0Rep.val_smul_group, Ad0Rep.val_smul_ring, Matrix.mul_smul, Matrix.smul_mul])⟩

instance : TopologicalSpace (Ad0Rep ρ₀) := ⊥

instance : DiscreteTopology (Ad0Rep ρ₀) := ⟨rfl⟩

instance : IsTopologicalAddGroup (Ad0Rep ρ₀) := inferInstance

instance [Finite k] : Finite (Ad0Rep ρ₀) :=
  Finite.of_injective Ad0Rep.val fun _ _ h ↦ Ad0Rep.ext h

instance [Nontrivial k] : Nontrivial (Ad0Rep ρ₀) :=
  ⟨⟨⟨Matrix.of ![![0, 1], ![0, 0]], by simp [Matrix.trace]⟩, 0, fun h ↦ by
    have h01 := congrArg (fun X : Ad0Rep ρ₀ ↦ X.val 0 1) h
    exact one_ne_zero h01⟩⟩

/-- When `ρ₀` is locally constant, the adjoint `G`-action on `Ad0Rep ρ₀` is continuous. -/
lemma continuousSMul_ad0Rep [TopologicalSpace G] (hρ₀ : IsLocallyConstant ρ₀) :
    ContinuousSMul G (Ad0Rep ρ₀) := by
  refine ⟨continuous_discrete_rng.mpr fun Y ↦ ?_⟩
  have hpre : (fun p : G × Ad0Rep ρ₀ ↦ p.1 • p.2) ⁻¹' {Y} =
      ⋃ X : Ad0Rep ρ₀, ((fun g : G ↦ g • X) ⁻¹' {Y}) ×ˢ ({X} : Set (Ad0Rep ρ₀)) := by
    ext ⟨g, X⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod]
    exact ⟨fun h ↦ ⟨X, h, rfl⟩, fun ⟨X', h1, h2⟩ ↦ h2 ▸ h1⟩
  rw [hpre]
  refine isOpen_iUnion fun X ↦ IsOpen.prod ?_ (isOpen_discrete _)
  have hlocX : IsLocallyConstant (fun g : G ↦ g • X) :=
    hρ₀.comp fun M : GL (Fin 2) k ↦
      (⟨M.val * X.val * (M⁻¹).val, by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
          X.trace_eq_zero]⟩ : Ad0Rep ρ₀)
  exact hlocX.isOpen_fiber Y

end Ad0Instances

/-- The `GL₂(R)` element `1 + M` attached to a square-zero matrix `M` (`M * M = 0`). -/
@[expose] def oneAddNilGL2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (hM2 : M * M = 0) : GL (Fin 2) R where
  val := 1 + M
  inv := 1 - M
  val_inv := by
    calc (1 + M) * (1 - M) = 1 - M * M := by noncomm_ring
      _ = 1 := by rw [hM2, sub_zero]
  inv_val := by
    calc (1 - M) * (1 + M) = 1 - M * M := by noncomm_ring
      _ = 1 := by rw [hM2, sub_zero]

private lemma module_finite_of_finite' (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Finite M] : Module.Finite R M := by
  let _ : Fintype M := Fintype.ofFinite M
  exact ⟨⟨Finset.univ, by
    rw [eq_top_iff]
    intro x _
    exact Submodule.subset_span (Finset.mem_univ x)⟩⟩

private lemma matrix_mul_eq_zero_of_entries_mul_zero {R : Type*} [CommRing R]
    {I : Ideal R} (hsq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (A B : Matrix (Fin 2) (Fin 2) R)
    (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ I) :
    A * B = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun r _ ↦ hsq _ (hA i r) _ (hB r j)

private lemma det_one_add_of_entries_sq_zero {R : Type*} [CommRing R]
    {I : Ideal R} (hsq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : ∀ i j, M i j ∈ I) :
    (1 + M).det = 1 + M.trace := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    zero_ne_one, not_false_eq_true, one_ne_zero, zero_add]
  have h00 : M 0 0 * M 1 1 = 0 := hsq _ (hM 0 0) _ (hM 1 1)
  have h01 : M 0 1 * M 1 0 = 0 := hsq _ (hM 0 1) _ (hM 1 0)
  linear_combination h00 - h01

private def diagUnitGL2 {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin 2) R where
  val := Matrix.of ![![u.val, 0], ![0, 1]]
  inv := Matrix.of ![![(u⁻¹).val, 0], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_diagUnitGL2 {R : Type*} [CommRing R] (u : Rˣ) :
    (diagUnitGL2 u).val.det = u.val := by
  simp [diagUnitGL2, Matrix.det_fin_two]

/-- **Unobstructed small-extension fixed-determinant `GL₂` lifting**: if `π : B' →+* B` is a
surjective ring homomorphism with finite kernel killed by `ker aug'`, and
`H²(G, Ad0Rep ρ₀) = 0`, then any locally constant fixed-determinant lift `ρB : G →* GL₂(B)` of
`ρ₀` lifts to a locally constant `ρ' : G →* GL₂(B')` with determinant `ζ'`. -/
theorem exists_gl2_lift_of_small_extension
    {G k B' B : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Field k] [CommRing B'] [CommRing B]
    (ρ₀ : G →* GL (Fin 2) k) (hρ₀ : IsLocallyConstant ρ₀)
    (hH2 : @Subsingleton (@TauCeti.ContCohomology.H2 G _ _ _ (Ad0Rep ρ₀) _ _ _ _
      (continuousSMul_ad0Rep hρ₀)))
    (π : B' →+* B) (hπ : Function.Surjective π)
    (aug' : B' →+* k) (haug' : Function.Surjective aug')
    (aug : B →+* k) (haug : aug.comp π = aug')
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker aug', x * y = 0)
    (hfin : Finite (RingHom.ker π))
    (ζ' : G →* B'ˣ) (hζ' : IsLocallyConstant ζ')
    (ρB : G →* GL (Fin 2) B) (hρB : IsLocallyConstant ρB)
    (hρB_res : (Units.map (RingHom.mapMatrix aug).toMonoidHom).comp ρB = ρ₀)
    (hρB_det : ∀ g : G, (ρB g).val.det = π (ζ' g).val) :
    ∃ ρ' : G →* GL (Fin 2) B',
      IsLocallyConstant ρ' ∧
      (Units.map (RingHom.mapMatrix π).toMonoidHom).comp ρ' = ρB ∧
      ∀ g : G, (ρ' g).val.det = (ζ' g).val := by
  let _ : ContinuousSMul G (Ad0Rep ρ₀) := continuousSMul_ad0Rep hρ₀
  set I : Ideal B' := RingHom.ker π
  have hI_le : I ≤ RingHom.ker aug' := by
    intro x hx
    rw [RingHom.mem_ker, ← haug, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have hsq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := fun x hx y hy ↦ hker x hx y (hI_le hy)
  have hsmul_wd (b₁ b₂ : B') (hb : aug' b₁ = aug' b₂) (x : I) : b₁ * x.1 = b₂ * x.1 := by
    have hdiff : b₁ - b₂ ∈ RingHom.ker aug' := by rw [RingHom.mem_ker, map_sub, hb, sub_self]
    have h0 : x.1 * (b₁ - b₂) = 0 := hker x.1 x.2 (b₁ - b₂) hdiff
    linear_combination h0
  let _ : Module k I :=
    { smul := fun c x ↦ ⟨Function.surjInv haug' c * x.1, I.mul_mem_left _ x.2⟩
      one_smul := fun x ↦ Subtype.ext (by
        change Function.surjInv haug' 1 * x.1 = x.1
        have h1 : aug' (Function.surjInv haug' 1) = aug' 1 := by
          rw [Function.surjInv_eq haug' 1, map_one]
        rw [hsmul_wd _ _ h1 x, one_mul])
      mul_smul := fun c₁ c₂ x ↦ Subtype.ext (by
        change Function.surjInv haug' (c₁ * c₂) * x.1 =
          Function.surjInv haug' c₁ * (Function.surjInv haug' c₂ * x.1)
        rw [← mul_assoc]
        exact hsmul_wd _ _ (by rw [Function.surjInv_eq haug', map_mul,
          Function.surjInv_eq haug', Function.surjInv_eq haug']) x)
      smul_zero := fun c ↦ Subtype.ext (mul_zero _)
      smul_add := fun c x y ↦ Subtype.ext (mul_add _ _ _)
      add_smul := fun c₁ c₂ x ↦ Subtype.ext (by
        change Function.surjInv haug' (c₁ + c₂) * x.1 =
          Function.surjInv haug' c₁ * x.1 + Function.surjInv haug' c₂ * x.1
        rw [← add_mul]
        exact hsmul_wd _ _ (by rw [Function.surjInv_eq haug', map_add,
          Function.surjInv_eq haug', Function.surjInv_eq haug']) x)
      zero_smul := fun x ↦ Subtype.ext (by
        change Function.surjInv haug' 0 * x.1 = 0
        have h0 : aug' (Function.surjInv haug' 0) = aug' 0 := by
          rw [Function.surjInv_eq haug' 0, map_zero]
        rw [hsmul_wd _ _ h0 x, zero_mul]) }
  have hsmul_aug' (b : B') (x : I) : (aug' b • x).1 = b * x.1 :=
    hsmul_wd _ _ (Function.surjInv_eq haug' (aug' b)) x
  have hfinI : Module.Finite k I := module_finite_of_finite' k I
  let bI := Module.finBasis k I
  have hgl2_lift (M : GL (Fin 2) B) :
      ∃ M' : GL (Fin 2) B', (Units.map (RingHom.mapMatrix π).toMonoidHom) M' = M := by
    let A : Matrix (Fin 2) (Fin 2) B' :=
      Matrix.of fun i j ↦ Function.surjInv hπ (M.val i j)
    have hAπ : A.map π = M.val := by
      ext i j
      exact Function.surjInv_eq hπ _
    have hdet_u : IsUnit A.det := by
      have hπdet : π A.det = M.val.det := by
        rw [RingHom.map_det π A]
        exact congrArg Matrix.det hAπ
      have hM_u : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
      obtain ⟨v, hv⟩ := hM_u.exists_right_inv
      set u : B' := Function.surjInv hπ v
      set e : B' := A.det * u - 1
      have heI : e ∈ I := by
        rw [RingHom.mem_ker, map_sub, map_mul, map_one, hπdet, Function.surjInv_eq hπ v,
          hv, sub_self]
      have he2 : e * e = 0 := hsq e heI e heI
      refine isUnit_iff_exists_inv.mpr ⟨u * (1 - e), ?_⟩
      have hAu : A.det * u = 1 + e := by simp [e]
      calc A.det * (u * (1 - e)) = (A.det * u) * (1 - e) := by ring
        _ = (1 + e) * (1 - e) := by rw [hAu]
        _ = 1 - e * e := by ring
        _ = 1 := by rw [he2, sub_zero]
    let M' : GL (Fin 2) B' := ((Matrix.isUnit_iff_isUnit_det A).mpr hdet_u).unit
    refine ⟨M', Units.ext ?_⟩
    exact hAπ
  set liftM : GL (Fin 2) B → GL (Fin 2) B' := fun M ↦ Classical.choose (hgl2_lift M)
  have hliftM_π (M : GL (Fin 2) B) :
      (Units.map (RingHom.mapMatrix π).toMonoidHom) (liftM M) = M :=
    Classical.choose_spec (hgl2_lift M)
  set s₀ : G → GL (Fin 2) B' := fun g ↦ liftM (ρB g)
  set detU : G → B'ˣ := fun g ↦ ζ' g * (Matrix.GeneralLinearGroup.det (s₀ g))⁻¹
  set s : G → GL (Fin 2) B' := fun g ↦ diagUnitGL2 (detU g) * s₀ g
  have hdetU_π (g : G) : π (detU g).val = 1 := by
    have hs₀_det : π (s₀ g).val.det = π (ζ' g).val := by
      rw [RingHom.map_det π (s₀ g).val]
      have hmap : (s₀ g).val.map π = (ρB g).val := congrArg Units.val (hliftM_π (ρB g))
      exact (congrArg Matrix.det hmap).trans (hρB_det g)
    have hmul : π (detU g).val * π (s₀ g).val.det = π (ζ' g).val := by
      rw [← map_mul]
      change π ((ζ' g).val * ((Matrix.GeneralLinearGroup.det (s₀ g))⁻¹).val *
        (Matrix.GeneralLinearGroup.det (s₀ g)).val) = π (ζ' g).val
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hunit : IsUnit (π (ζ' g).val) := (ζ' g).isUnit.map π
    rw [hs₀_det] at hmul
    exact hunit.mul_right_cancel (hmul.trans (one_mul _).symm)
  have hs_π (g : G) : (Units.map (RingHom.mapMatrix π).toMonoidHom) (s g) = ρB g := by
    rw [map_mul, hliftM_π]
    have hdiag : (Units.map (RingHom.mapMatrix π).toMonoidHom) (diagUnitGL2 (detU g)) = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagUnitGL2, hdetU_π g]
    rw [hdiag, one_mul]
  have hs_aug' (g : G) :
      (Units.map (RingHom.mapMatrix aug').toMonoidHom) (s g) = ρ₀ g := by
    have hcomp :
        (Units.map (RingHom.mapMatrix aug').toMonoidHom) (s g) =
          (Units.map (RingHom.mapMatrix aug).toMonoidHom)
            ((Units.map (RingHom.mapMatrix π).toMonoidHom) (s g)) := by
      apply Units.ext
      ext i j
      change aug' ((s g).val i j) = aug (π ((s g).val i j))
      rw [← haug]; rfl
    rw [hcomp, hs_π]
    exact congrArg (fun f : G →* GL (Fin 2) k ↦ f g) hρB_res
  have hs_det (g : G) : (s g).val.det = (ζ' g).val := by
    simp only [s, Units.val_mul, Matrix.det_mul, det_diagUnitGL2]
    change (ζ' g).val * ((Matrix.GeneralLinearGroup.det (s₀ g))⁻¹).val *
      (Matrix.GeneralLinearGroup.det (s₀ g)).val = (ζ' g).val
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hs_loc : IsLocallyConstant s := by
    have hs₀_loc : IsLocallyConstant s₀ := hρB.comp liftM
    have hdetU_loc : IsLocallyConstant detU :=
      hζ'.mul (hs₀_loc.comp fun M ↦ (Matrix.GeneralLinearGroup.det M)⁻¹)
    exact (hdetU_loc.comp diagUnitGL2).mul hs₀_loc
  set Ω : G × G → Matrix (Fin 2) (Fin 2) B' := fun p ↦
    (s p.1).val * (s p.2).val * ((s (p.1 * p.2))⁻¹).val - 1
  have hΩ_mem (p : G × G) (i j : Fin 2) : Ω p i j ∈ I := by
    rw [RingHom.mem_ker]
    have hmap : (Ω p).map π = 0 := by
      have h1 : (s p.1).val.map π = (ρB p.1).val := congrArg Units.val (hs_π p.1)
      have h2 : (s p.2).val.map π = (ρB p.2).val := congrArg Units.val (hs_π p.2)
      have h3 : ((s (p.1 * p.2))⁻¹).val.map π = ((ρB (p.1 * p.2))⁻¹).val := by
        have hinv : (Units.map (RingHom.mapMatrix π).toMonoidHom) ((s (p.1 * p.2))⁻¹) =
            (ρB (p.1 * p.2))⁻¹ := by rw [map_inv, hs_π]
        exact congrArg Units.val hinv
      rw [show Ω p = (s p.1).val * (s p.2).val * ((s (p.1 * p.2))⁻¹).val - 1 from rfl,
        Matrix.map_sub π (map_sub π), Matrix.map_mul, Matrix.map_mul, h1, h2, h3,
        Matrix.map_one π (map_zero π) (map_one π), ← Units.val_mul, ← Units.val_mul,
        ← map_mul ρB, mul_inv_cancel, Units.val_one, sub_self]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) B ↦ M i j) hmap
  have hΩ_tr (p : G × G) : (Ω p).trace = 0 := by
    have hdet1 : (1 + Ω p).det = 1 := by
      have h1 : 1 + Ω p = (s p.1).val * (s p.2).val * ((s (p.1 * p.2))⁻¹).val := by simp [Ω]
      rw [h1, Matrix.det_mul, Matrix.det_mul, hs_det, hs_det]
      have hinv_det : ((s (p.1 * p.2))⁻¹).val.det * (ζ' (p.1 * p.2)).val = 1 := by
        rw [← hs_det (p.1 * p.2), ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
      have hζmul : (ζ' p.1).val * (ζ' p.2).val = (ζ' (p.1 * p.2)).val := by
        rw [map_mul, Units.val_mul]
      rw [hζmul, mul_comm, hinv_det]
    rw [det_one_add_of_entries_sq_zero hsq (Ω p) (hΩ_mem p)] at hdet1
    exact add_left_cancel (hdet1.trans (add_zero 1).symm)
  have hconj_coord (g : G) (M : Matrix (Fin 2) (Fin 2) B') (hM : ∀ i j, M i j ∈ I)
      (t : Fin (Module.finrank k I)) (i j : Fin 2) :
      bI.coord t ⟨((s g).val * M * ((s g)⁻¹).val) i j, by
        simp only [Matrix.mul_apply]
        exact I.sum_mem fun r _ ↦ I.mul_mem_right _
          (I.sum_mem fun u _ ↦ I.mul_mem_left _ (hM u r))⟩ =
        ((ρ₀ g).val * (Matrix.of fun a b ↦ bI.coord t ⟨M a b, hM a b⟩) * ((ρ₀ g)⁻¹).val) i j := by
    have hs1 (a b : Fin 2) : aug' ((s g).val a b) = (ρ₀ g).val a b :=
      congrArg (fun N : GL (Fin 2) k ↦ N.val a b) (hs_aug' g)
    have hs2 (a b : Fin 2) : aug' (((s g)⁻¹).val a b) = ((ρ₀ g)⁻¹).val a b := by
      have hinv : (Units.map (RingHom.mapMatrix aug').toMonoidHom) ((s g)⁻¹) = (ρ₀ g)⁻¹ := by
        rw [map_inv, hs_aug']
      exact congrArg (fun N : GL (Fin 2) k ↦ N.val a b) hinv
    have hmem : ((s g).val * M * ((s g)⁻¹).val) i j ∈ I := by
      simp only [Matrix.mul_apply]
      exact I.sum_mem fun r _ ↦ I.mul_mem_right _
        (I.sum_mem fun u _ ↦ I.mul_mem_left _ (hM u r))
    have hsub :
        (⟨((s g).val * M * ((s g)⁻¹).val) i j, hmem⟩ : I) =
          ∑ r : Fin 2, ∑ u : Fin 2,
            ((ρ₀ g).val i u * ((ρ₀ g)⁻¹).val r j) • (⟨M u r, hM u r⟩ : I) := by
      apply Subtype.ext
      simp only [Matrix.mul_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hs1 i u, ← hs2 r j, ← map_mul aug', hsmul_aug']
      ring
    rw [hsub, map_sum]
    simp only [Matrix.mul_apply, map_sum, map_smul, smul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hΩ_coc (g h j : G) :
      (s g).val * Ω (h, j) * ((s g)⁻¹).val - Ω (g * h, j) + Ω (g, h * j) - Ω (g, h) = 0 := by
    have hrel (a b : G) : (s a).val * (s b).val = (1 + Ω (a, b)) * (s (a * b)).val := by
      simp only [Ω, add_sub_cancel, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hprod_zero (p q : G × G) : Ω p * Ω q = 0 :=
      matrix_mul_eq_zero_of_entries_mul_zero hsq (Ω p) (Ω q) (hΩ_mem p) (hΩ_mem q)
    have hconj_mem (a : G) (p : G × G) (r u : Fin 2) :
        ((s a).val * Ω p * ((s a)⁻¹).val) r u ∈ I := by
      simp only [Matrix.mul_apply]
      exact I.sum_mem fun v _ ↦ I.mul_mem_right _
        (I.sum_mem fun w _ ↦ I.mul_mem_left _ (hΩ_mem p w v))
    have hleft :
        (s g).val * (s h).val * (s j).val =
          (1 + Ω (g, h) + Ω (g * h, j)) * (s (g * h * j)).val := by
      rw [hrel g h, Matrix.mul_assoc, hrel (g * h) j, ← Matrix.mul_assoc]
      congr 1
      calc (1 + Ω (g, h)) * (1 + Ω (g * h, j))
          = 1 + Ω (g, h) + Ω (g * h, j) + Ω (g, h) * Ω (g * h, j) := by noncomm_ring
        _ = 1 + Ω (g, h) + Ω (g * h, j) := by rw [hprod_zero, add_zero]
    have hright :
        (s g).val * ((s h).val * (s j).val) =
          (1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val + Ω (g, h * j)) * (s (g * h * j)).val := by
      rw [hrel h j, ← Matrix.mul_assoc]
      have hcomm_sg :
          (s g).val * (1 + Ω (h, j)) =
            (1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val) * (s g).val := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc, Units.inv_mul]
      rw [hcomm_sg, Matrix.mul_assoc, hrel g (h * j), ← Matrix.mul_assoc, ← mul_assoc g h j]
      congr 1
      have hzero' : ((s g).val * Ω (h, j) * ((s g)⁻¹).val) * Ω (g, h * j) = 0 :=
        matrix_mul_eq_zero_of_entries_mul_zero hsq _ _ (hconj_mem g (h, j)) (hΩ_mem (g, h * j))
      calc (1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val) * (1 + Ω (g, h * j))
          = 1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val + Ω (g, h * j) +
              ((s g).val * Ω (h, j) * ((s g)⁻¹).val) * Ω (g, h * j) := by noncomm_ring
        _ = 1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val + Ω (g, h * j) := by rw [hzero', add_zero]
    have hcancel :
        1 + Ω (g, h) + Ω (g * h, j) =
          1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val + Ω (g, h * j) := by
      have heq : (1 + Ω (g, h) + Ω (g * h, j)) * (s (g * h * j)).val =
          (1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val + Ω (g, h * j)) * (s (g * h * j)).val := by
        rw [← hleft, ← hright, Matrix.mul_assoc]
      have hmul := congrArg (· * ((s (g * h * j))⁻¹).val) heq
      simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using hmul
    have hdiff := congrArg (fun X ↦ X - (1 + Ω (g, h) + Ω (g * h, j))) hcancel.symm
    have hr :
        (1 + (s g).val * Ω (h, j) * ((s g)⁻¹).val + Ω (g, h * j)) -
          (1 + Ω (g, h) + Ω (g * h, j)) =
          (s g).val * Ω (h, j) * ((s g)⁻¹).val - Ω (g * h, j) + Ω (g, h * j) - Ω (g, h) := by
      abel
    rw [← hr]
    exact hdiff.trans (sub_self _)
  have hsplit (t : Fin (Module.finrank k I)) :
      ∃ c : G → Ad0Rep ρ₀, Continuous c ∧
        ∀ g h : G, g • c h - c (g * h) + c g =
          ⟨Matrix.of fun i j ↦ bI.coord t ⟨Ω (g, h) i j, hΩ_mem (g, h) i j⟩, by
            rw [Matrix.trace_fin_two]
            simp only [Matrix.of_apply, ← map_add]
            have hz : (⟨Ω (g, h) 0 0, hΩ_mem (g, h) 0 0⟩ : I) +
                ⟨Ω (g, h) 1 1, hΩ_mem (g, h) 1 1⟩ = 0 :=
              Subtype.ext (by simpa [Matrix.trace_fin_two] using hΩ_tr (g, h))
            rw [hz, map_zero]⟩ := by
    let ωt : G × G → Ad0Rep ρ₀ := fun p ↦
      ⟨Matrix.of fun i j ↦ bI.coord t ⟨Ω p i j, hΩ_mem p i j⟩, by
        rw [Matrix.trace_fin_two]
        simp only [Matrix.of_apply, ← map_add]
        have hz : (⟨Ω p 0 0, hΩ_mem p 0 0⟩ : I) + ⟨Ω p 1 1, hΩ_mem p 1 1⟩ = 0 :=
          Subtype.ext (by simpa [Matrix.trace_fin_two] using hΩ_tr p)
        rw [hz, map_zero]⟩
    have hωt_cont : Continuous ωt := by
      have hloc_prod : IsLocallyConstant (fun p : G × G ↦ (s p.1, s p.2, s (p.1 * p.2))) := by
        have h1 : IsLocallyConstant (fun p : G × G ↦ s p.1) := hs_loc.comp_continuous continuous_fst
        have h2 : IsLocallyConstant (fun p : G × G ↦ s p.2) := hs_loc.comp_continuous continuous_snd
        have h3 : IsLocallyConstant (fun p : G × G ↦ s (p.1 * p.2)) :=
          hs_loc.comp_continuous continuous_mul
        exact h1.prodMk (h2.prodMk h3)
      have hloc_ω : IsLocallyConstant ωt := by
        refine (IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun p ↦ ?_)
        refine isOpen_iff_mem_nhds.mpr fun q hq ↦ ?_
        have hq' := hloc_prod.isOpen_fiber (s q.1, s q.2, s (q.1 * q.2))
        refine Filter.mem_of_superset (hq'.mem_nhds rfl) fun r hr ↦ ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hr hq ⊢
        have hΩeq : Ω r = Ω q := by simp only [Ω, hr.1, hr.2.1, hr.2.2]
        have hωeq : ωt r = ωt q := Ad0Rep.ext (by ext i j; simp [ωt, hΩeq])
        exact hωeq.trans hq
      exact hloc_ω.continuous
    have hωt_Z2 : ωt ∈ TauCeti.ContCohomology.Z2 G (Ad0Rep ρ₀) := by
      refine TauCeti.ContCohomology.mem_Z2_iff.mpr ⟨hωt_cont, fun g h j ↦ ?_⟩
      apply Ad0Rep.ext
      ext i l
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) B' ↦ M i l) (hΩ_coc g h j)
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at h0
      have hmem0 : ((s g).val * Ω (h, j) * ((s g)⁻¹).val) i l ∈ I := by
        simp only [Matrix.mul_apply]
        exact I.sum_mem fun r _ ↦ I.mul_mem_right _
          (I.sum_mem fun u _ ↦ I.mul_mem_left _ (hΩ_mem (h, j) u r))
      have hIeq :
          (⟨((s g).val * Ω (h, j) * ((s g)⁻¹).val) i l, hmem0⟩ : I) +
            ⟨Ω (g, h * j) i l, hΩ_mem (g, h * j) i l⟩ =
          ⟨Ω (g, h) i l, hΩ_mem (g, h) i l⟩ +
            ⟨Ω (g * h, j) i l, hΩ_mem (g * h, j) i l⟩ := by
        apply Subtype.ext
        change ((s g).val * Ω (h, j) * ((s g)⁻¹).val) i l + Ω (g, h * j) i l =
          Ω (g, h) i l + Ω (g * h, j) i l
        linear_combination h0
      have hcoord := congrArg (bI.coord t) hIeq
      simp only [map_add] at hcoord
      rw [hconj_coord g (Ω (h, j)) (hΩ_mem (h, j)) t i l] at hcoord
      change Matrix.of (fun a b ↦ bI.coord t ⟨Ω (g * h, j) a b, hΩ_mem (g * h, j) a b⟩) i l +
          Matrix.of (fun a b ↦ bI.coord t ⟨Ω (g, h) a b, hΩ_mem (g, h) a b⟩) i l =
        ((ρ₀ g).val *
          Matrix.of (fun a b ↦ bI.coord t ⟨Ω (h, j) a b, hΩ_mem (h, j) a b⟩) *
          ((ρ₀ g)⁻¹).val) i l +
          Matrix.of (fun a b ↦ bI.coord t ⟨Ω (g, h * j) a b, hΩ_mem (g, h * j) a b⟩) i l
      simp only [Matrix.of_apply]
      rw [add_comm, ← hcoord]
    have hωt_B2 : ωt ∈ TauCeti.ContCohomology.B2 G (Ad0Rep ρ₀) := by
      have hzero : ((⟨ωt, hωt_Z2⟩ : TauCeti.ContCohomology.Z2 G (Ad0Rep ρ₀)) :
          TauCeti.ContCohomology.H2 G (Ad0Rep ρ₀)) = 0 := Subsingleton.elim _ 0
      exact TauCeti.ContCohomology.H2pi_eq_zero_iff.mp hzero
    exact TauCeti.ContCohomology.mem_B2_iff'.mp hωt_B2
  set c : Fin (Module.finrank k I) → G → Ad0Rep ρ₀ := fun t ↦ Classical.choose (hsplit t)
  have hc_cont (t : Fin (Module.finrank k I)) : Continuous (c t) :=
    (Classical.choose_spec (hsplit t)).1
  have hc_eq (t : Fin (Module.finrank k I)) (g h : G) :
      g • c t h - c t (g * h) + c t g =
        ⟨Matrix.of fun i j ↦ bI.coord t ⟨Ω (g, h) i j, hΩ_mem (g, h) i j⟩, by
          rw [Matrix.trace_fin_two]
          simp only [Matrix.of_apply, ← map_add]
          have hz : (⟨Ω (g, h) 0 0, hΩ_mem (g, h) 0 0⟩ : I) +
              ⟨Ω (g, h) 1 1, hΩ_mem (g, h) 1 1⟩ = 0 :=
            Subtype.ext (by simpa [Matrix.trace_fin_two] using hΩ_tr (g, h))
          rw [hz, map_zero]⟩ :=
    (Classical.choose_spec (hsplit t)).2 g h
  set C : G → Matrix (Fin 2) (Fin 2) B' := fun g ↦
    Matrix.of fun i j ↦ (∑ t : Fin (Module.finrank k I), (c t g).val i j • bI t : I).1
  have hC_mem (g : G) (i j : Fin 2) : C g i j ∈ I :=
    (∑ t : Fin (Module.finrank k I), (c t g).val i j • bI t : I).2
  have hC_tr (g : G) : (C g).trace = 0 := by
    rw [Matrix.trace_fin_two]
    simp only [C, Matrix.of_apply, Submodule.coe_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have htr := (c t g).trace_eq_zero
    rw [Matrix.trace_fin_two] at htr
    have hsum : (c t g).val 0 0 • bI t + (c t g).val 1 1 • bI t = 0 := by
      rw [← add_smul, htr, zero_smul]
    exact congrArg Subtype.val hsum
  have hC_sq (g : G) : (-C g) * (-C g) = 0 :=
    matrix_mul_eq_zero_of_entries_mul_zero hsq (-C g) (-C g)
      (fun i j ↦ I.neg_mem (hC_mem g i j)) (fun i j ↦ I.neg_mem (hC_mem g i j))
  have hC_coboundary (g h : G) :
      (s g).val * C h * ((s g)⁻¹).val - C (g * h) + C g = Ω (g, h) := by
    ext i j
    have hlhs_mem : ((s g).val * C h * ((s g)⁻¹).val - C (g * h) + C g) i j ∈ I := by
      refine I.add_mem (I.sub_mem ?_ (hC_mem (g * h) i j)) (hC_mem g i j)
      simp only [Matrix.mul_apply]
      exact I.sum_mem fun r _ ↦ I.mul_mem_right _
        (I.sum_mem fun u _ ↦ I.mul_mem_left _ (hC_mem h u r))
    suffices hsub :
        (⟨((s g).val * C h * ((s g)⁻¹).val - C (g * h) + C g) i j, hlhs_mem⟩ : I) =
          ⟨Ω (g, h) i j, hΩ_mem (g, h) i j⟩ from congrArg Subtype.val hsub
    apply bI.ext_elem
    intro t
    have hcoordC (a : G) (r u : Fin 2) :
        bI.coord t ⟨C a r u, hC_mem a r u⟩ = (c t a).val r u := by
      have h1 : (⟨C a r u, hC_mem a r u⟩ : I) =
          ∑ w : Fin (Module.finrank k I), (c w a).val r u • bI w := Subtype.ext rfl
      rw [h1, map_sum]
      simp [bI.coord_apply, Finsupp.single_apply]
    have hmap_lhs :
        bI.coord t ⟨((s g).val * C h * ((s g)⁻¹).val - C (g * h) + C g) i j, hlhs_mem⟩ =
          bI.coord t ⟨((s g).val * C h * ((s g)⁻¹).val) i j, by
            simp only [Matrix.mul_apply]
            exact I.sum_mem fun r _ ↦ I.mul_mem_right _
              (I.sum_mem fun u _ ↦ I.mul_mem_left _ (hC_mem h u r))⟩ -
            bI.coord t ⟨C (g * h) i j, hC_mem (g * h) i j⟩ +
            bI.coord t ⟨C g i j, hC_mem g i j⟩ := by
      rw [← map_sub, ← map_add]
      rfl
    change bI.coord t _ = bI.coord t _
    rw [hmap_lhs, hconj_coord g (C h) (hC_mem h) t i j, hcoordC (g * h) i j, hcoordC g i j]
    have hmat_eq : (Matrix.of fun a b ↦ bI.coord t ⟨C h a b, hC_mem h a b⟩) = (c t h).val := by
      ext a b
      exact hcoordC h a b
    rw [hmat_eq]
    exact congrArg (fun X : Ad0Rep ρ₀ ↦ X.val i j) (hc_eq t g h)
  set ρFun : G → GL (Fin 2) B' := fun g ↦ oneAddNilGL2 (-C g) (hC_sq g) * s g
  have hρ_mul (g h : G) : ρFun (g * h) = ρFun g * ρFun h := by
    apply Units.ext
    change (1 + (-C (g * h))) * (s (g * h)).val =
      (1 + (-C g)) * (s g).val * ((1 + (-C h)) * (s h).val)
    have hrel : (s g).val * (s h).val = (1 + Ω (g, h)) * (s (g * h)).val := by
      simp only [Ω, add_sub_cancel, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hcomm_sg :
        (s g).val * (1 + (-C h)) = (1 - (s g).val * C h * ((s g)⁻¹).val) * (s g).val := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc ((s g).val * C h), Units.inv_mul, Matrix.mul_one, sub_eq_add_neg]
    have hconj_mem (r u : Fin 2) : ((s g).val * C h * ((s g)⁻¹).val) r u ∈ I := by
      simp only [Matrix.mul_apply]
      exact I.sum_mem fun v _ ↦ I.mul_mem_right _
        (I.sum_mem fun w _ ↦ I.mul_mem_left _ (hC_mem h w v))
    have hZ1 : C g * ((s g).val * C h * ((s g)⁻¹).val) = 0 :=
      matrix_mul_eq_zero_of_entries_mul_zero hsq _ _ (hC_mem g) hconj_mem
    have hZ2 : C g * Ω (g, h) = 0 :=
      matrix_mul_eq_zero_of_entries_mul_zero hsq _ _ (hC_mem g) (hΩ_mem (g, h))
    have hZ3 : ((s g).val * C h * ((s g)⁻¹).val) * Ω (g, h) = 0 :=
      matrix_mul_eq_zero_of_entries_mul_zero hsq _ _ hconj_mem (hΩ_mem (g, h))
    calc (1 + (-C (g * h))) * (s (g * h)).val
        = (1 - C g - (s g).val * C h * ((s g)⁻¹).val + Ω (g, h)) * (s (g * h)).val := by
          congr 1
          have hc := hC_coboundary g h
          rw [← hc]
          abel
      _ = ((1 + (-C g)) * (1 - (s g).val * C h * ((s g)⁻¹).val) * (1 + Ω (g, h))) *
            (s (g * h)).val := by
          congr 1
          calc 1 - C g - (s g).val * C h * ((s g)⁻¹).val + Ω (g, h)
              = (1 - C g - (s g).val * C h * ((s g)⁻¹).val +
                  C g * ((s g).val * C h * ((s g)⁻¹).val)) * (1 + Ω (g, h)) := by
                rw [hZ1, add_zero]
                have hmul_rhs :
                    (1 - C g - (s g).val * C h * ((s g)⁻¹).val) * (1 + Ω (g, h)) =
                      1 - C g - (s g).val * C h * ((s g)⁻¹).val + Ω (g, h) -
                        C g * Ω (g, h) - ((s g).val * C h * ((s g)⁻¹).val) * Ω (g, h) := by
                  noncomm_ring
                rw [hmul_rhs, hZ2, hZ3, sub_zero, sub_zero]
            _ = (1 + (-C g)) * (1 - (s g).val * C h * ((s g)⁻¹).val) * (1 + Ω (g, h)) := by
                noncomm_ring
      _ = (1 + (-C g)) * (s g).val * ((1 + (-C h)) * (s h).val) := by
          calc (1 + -C g) * (1 - (s g).val * C h * ((s g)⁻¹).val) * (1 + Ω (g, h)) *
                (s (g * h)).val
              = (1 + -C g) * ((1 - (s g).val * C h * ((s g)⁻¹).val) * (s g).val) *
                  (s h).val := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hrel]
                simp only [Matrix.mul_assoc]
            _ = (1 + -C g) * ((s g).val * (1 + -C h)) * (s h).val := by rw [← hcomm_sg]
            _ = (1 + -C g) * (s g).val * ((1 + -C h) * (s h).val) := by
                simp only [Matrix.mul_assoc]
  let ρ' : G →* GL (Fin 2) B' := MonoidHom.mk' ρFun hρ_mul
  refine ⟨ρ', ?_, ?_, ?_⟩
  · have hC_loc : IsLocallyConstant C := by
      have hct_loc :
          IsLocallyConstant (fun g : G ↦ fun t : Fin (Module.finrank k I) ↦ c t g) := by
        refine (IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun g ↦ ?_)
        have hpre :
            (fun x : G ↦ fun t ↦ c t x) ⁻¹' {fun t ↦ c t g} =
              ⋂ t : Fin (Module.finrank k I), (c t) ⁻¹' {c t g} := by
          ext x
          simp [funext_iff]
        rw [hpre]
        exact isOpen_iInter_of_finite fun t ↦ (hc_cont t).isOpen_preimage _ (isOpen_discrete _)
      exact hct_loc.comp fun f ↦
        Matrix.of fun i j ↦ (∑ t : Fin (Module.finrank k I), (f t).val i j • bI t : I).1
    refine (IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun g ↦ ?_)
    have hpair : IsLocallyConstant (fun x : G ↦ (C x, s x)) := hC_loc.prodMk hs_loc
    refine isOpen_iff_mem_nhds.mpr fun h hh ↦ ?_
    have hopen := hpair.isOpen_fiber (C h, s h)
    refine Filter.mem_of_superset (hopen.mem_nhds rfl) fun x hx ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hx hh ⊢
    have heq : ρ' x = ρ' h := Units.ext (by
      change (1 + (-C x)) * (s x).val = (1 + (-C h)) * (s h).val
      rw [hx.1, hx.2])
    exact heq.trans hh
  · ext g i j
    have hCπ : (C g).map π = 0 := by
      ext r u
      exact RingHom.mem_ker.mp (hC_mem g r u)
    have hsπ : (s g).val.map π = (ρB g).val := congrArg Units.val (hs_π g)
    change (((1 + (-C g)) * (s g).val).map π) i j = (ρB g).val i j
    rw [Matrix.map_mul, Matrix.map_add π (map_add π), Matrix.map_neg π (map_neg π),
      Matrix.map_one π (map_zero π) (map_one π), hCπ, neg_zero, add_zero, Matrix.one_mul, hsπ]
  · intro g
    change ((1 + (-C g)) * (s g).val).det = (ζ' g).val
    rw [Matrix.det_mul, det_one_add_of_entries_sq_zero hsq (-C g)
        (fun i j ↦ I.neg_mem (hC_mem g i j)),
      Matrix.trace_neg, hC_tr g, neg_zero, add_zero, one_mul, hs_det g]

end Ad0AndLifting

end PadicLanglands
