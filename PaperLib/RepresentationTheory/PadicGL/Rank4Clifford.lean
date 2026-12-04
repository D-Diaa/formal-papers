/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.CliffordFourier
public import PaperLib.RepresentationTheory.PadicGL.FrobeniusReciprocity
public import PaperLib.RepresentationTheory.PadicGL.KlingenInduction

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Rank-4 Smooth Clifford Exact Sequence and Torus Intertwining Formula

Under standard Lean axioms, unconditional proof of Dijols--Prasad's rank-4 smooth Clifford exact
sequence and
$a_t$-intertwining formula (Dijols--Prasad 2019, Prop. 1 & Rem. 2):

1. **Closedness and unimodularity of the rank-4 middle $\mathrm{SL}_2$ and $N$ subgroups**:
   `PadicGL.isClosed_gl4MiddleSL2`, `PadicGL.isUnimodularGroup_gl4MiddleSL2`,
   `PadicGL.isClosed_gl4SubgroupNInS`, and `PadicGL.isUnimodularGroup_gl4SubgroupNInS`.
2. **Unconditional rank-4 smooth Clifford exact sequence & $a_t$-intertwining**:
   `PadicGL.dijolsPrasad_gl4_clifford_exact_of_isSmooth`.

## Main declarations

* `PadicGL.isClosed_gl4MiddleSL2`, `PadicGL.isUnimodularGroup_gl4MiddleSL2`,
  `PadicGL.isClosed_gl4SubgroupNInS`, `PadicGL.isUnimodularGroup_gl4SubgroupNInS`
* `PadicGL.dijolsPrasad_gl4_clifford_exact_of_isSmooth`
* `PadicGL.gl4MiddleSL2_nontrivial_witness`
-/

@[expose] public section

open Matrix Finset MeasureTheory ValuativeRel
open scoped NNReal Pointwise Topology

namespace PadicGL

open scoped PaperLib.ZelevinskyLanglands

universe u v

private abbrev mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | _, _ => d

/-! ### Section 1: Closedness and unimodularity of rank-4 middle subgroups -/

section Rank4Unimodularity

/-- Closedness of the middle $\mathrm{SL}_2(F)$ subgroup `gl4MiddleSL2 F` in $\mathrm{GL}_4(F)$. -/
theorem isClosed_gl4MiddleSL2 (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsClosed ((gl4MiddleSL2 F : Subgroup (GL (Fin 4) F)) : Set (GL (Fin 4) F)) := by
  have heq : ((gl4MiddleSL2 F : Subgroup (GL (Fin 4) F)) : Set (GL (Fin 4) F)) =
      {g : GL (Fin 4) F |
        g.val 0 0 = 1 ∧ g.val 0 1 = 0 ∧ g.val 0 2 = 0 ∧ g.val 0 3 = 0 ∧
        g.val 1 0 = 0 ∧ g.val 1 3 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 3 = 0 ∧
        g.val 3 0 = 0 ∧ g.val 3 1 = 0 ∧ g.val 3 2 = 0 ∧ g.val 3 3 = 1 ∧
        g.val 1 1 * g.val 2 2 - g.val 1 2 * g.val 2 1 = 1} := by
    ext g; constructor
    · rintro ⟨s, rfl⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      change s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1
      rw [← Matrix.det_fin_two]; exact s.2
    · rintro ⟨h00, h01, h02, h03, h10, h13, h20, h23, h30, h31, h32, h33, hdet⟩
      let M : Matrix.SpecialLinearGroup (Fin 2) F :=
        ⟨mat2 (g.val 1 1) (g.val 1 2) (g.val 2 1) (g.val 2 2),
          by rw [Matrix.det_fin_two]; exact hdet⟩
      refine ⟨M, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
      rw [gl4MiddleSL2Hom_val]
      fin_cases i <;> fin_cases j <;>
        simp [M, mat2, h00, h01, h02, h03, h10, h13, h20, h23, h30, h31, h32, h33]
  rw [heq]
  have hentry : ∀ i j : Fin 4, Continuous (fun g : GL (Fin 4) F ↦ g.val i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val (M := Matrix (Fin 4) (Fin 4) F)))
  have hc : ∀ (i j : Fin 4) (v : F), IsClosed {g : GL (Fin 4) F | g.val i j = v} :=
    fun i j _ ↦ isClosed_eq (hentry i j) continuous_const
  exact (hc 0 0 1).inter <| (hc 0 1 0).inter <| (hc 0 2 0).inter <| (hc 0 3 0).inter <|
    (hc 1 0 0).inter <| (hc 1 3 0).inter <| (hc 2 0 0).inter <| (hc 2 3 0).inter <|
    (hc 3 0 0).inter <| (hc 3 1 0).inter <| (hc 3 2 0).inter <| (hc 3 3 1).inter <|
    isClosed_eq (((hentry 1 1).mul (hentry 2 2)).sub ((hentry 1 2).mul (hentry 2 1)))
      continuous_const

/-- Unimodularity of `gl4MiddleSL2 F` over a nonarchimedean local field $F$. -/
theorem isUnimodularGroup_gl4MiddleSL2 (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    let _ : LocallyCompactSpace (gl4MiddleSL2 F) :=
      (isClosed_gl4MiddleSL2 F).locallyCompactSpace
    MeasureTheory.IsUnimodularGroup (gl4MiddleSL2 F) := by
  intro _ s
  obtain ⟨a, ha0, hasq⟩ := exists_unit_sq_ne_one_local F
  rcases s.2 with ⟨M, hM⟩
  let φ : Matrix.SpecialLinearGroup (Fin 2) F →* gl4MiddleSL2 F :=
    (gl4MiddleSL2Hom F).rangeRestrict
  have hmem : M ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [Matrix.SpecialLinearGroup.commutator_eq_top ha0 hasq]; trivial
  have hs_eq : φ M = s := Subtype.ext hM
  rw [← hs_eq]
  exact modularChar_eq_one_of_mem_commutator φ hmem

/-- Closedness of $N = \{I_4 + t E_{2,3}\}$ inside `gl4MiddleSL2 F`. -/
theorem isClosed_gl4SubgroupNInS (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsClosed ((gl4SubgroupNInS F : Subgroup (gl4MiddleSL2 F)) : Set (gl4MiddleSL2 F)) := by
  have heq : ((gl4SubgroupNInS F : Subgroup (gl4MiddleSL2 F)) : Set (gl4MiddleSL2 F)) =
      {s : gl4MiddleSL2 F |
        s.1.val 1 1 = 1 ∧ s.1.val 2 1 = 0 ∧ s.1.val 2 2 = 1} := by
    ext s; constructor
    · rintro ⟨t, ht⟩
      have hval := congrArg (fun g : GL (Fin 4) F ↦ g.val) ht.symm
      exact ⟨by simpa [gl4MiddleUnipotentUnit_val] using congrFun (congrFun hval 1) 1,
        by simpa [gl4MiddleUnipotentUnit_val] using congrFun (congrFun hval 2) 1,
        by simpa [gl4MiddleUnipotentUnit_val] using congrFun (congrFun hval 2) 2⟩
    · rintro ⟨h11, h21, h22⟩
      rcases s.2 with ⟨M, hM⟩
      have hM00 : M.1 0 0 = 1 := by
        simpa [gl4MiddleSL2Hom_val] using
          (congrFun (congrFun (congrArg (fun g : GL (Fin 4) F ↦ g.val) hM) 1) 1).trans h11
      have hM10 : M.1 1 0 = 0 := by
        simpa [gl4MiddleSL2Hom_val] using
          (congrFun (congrFun (congrArg (fun g : GL (Fin 4) F ↦ g.val) hM) 2) 1).trans h21
      have hM11 : M.1 1 1 = 1 := by
        simpa [gl4MiddleSL2Hom_val] using
          (congrFun (congrFun (congrArg (fun g : GL (Fin 4) F ↦ g.val) hM) 2) 2).trans h22
      refine ⟨M.1 0 1, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
      change (gl4MiddleUnipotentUnit (M.1 0 1)).val i j = s.1.val i j
      rw [← hM]; fin_cases i <;> fin_cases j <;>
        simp [gl4MiddleUnipotentUnit_val, gl4MiddleSL2Hom_val, hM00, hM10, hM11]
  rw [heq]
  have hentry : ∀ i j : Fin 4, Continuous (fun s : gl4MiddleSL2 F ↦ s.1.val i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp
      ((Units.continuous_val (M := Matrix (Fin 4) (Fin 4) F)).comp continuous_subtype_val))
  exact (isClosed_eq (hentry 1 1) continuous_const).inter <|
    (isClosed_eq (hentry 2 1) continuous_const).inter
      (isClosed_eq (hentry 2 2) continuous_const)

/-- Unimodularity of `gl4SubgroupNInS F` over a nonarchimedean local field $F$. -/
theorem isUnimodularGroup_gl4SubgroupNInS (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    let _ : LocallyCompactSpace (gl4MiddleSL2 F) :=
      (isClosed_gl4MiddleSL2 F).locallyCompactSpace
    let _ : LocallyCompactSpace (gl4SubgroupNInS F) :=
      (isClosed_gl4SubgroupNInS F).locallyCompactSpace
    MeasureTheory.IsUnimodularGroup (gl4SubgroupNInS F) := by
  intro _ _ n
  rcases n.2 with ⟨b, hb⟩
  let uHom : Multiplicative F →* gl4SubgroupNInS F :=
    { toFun t :=
        let c : F := Multiplicative.toAdd t
        ⟨⟨gl4MiddleUnipotentUnit (c * b),
            gl4MiddleUnipotent_le_gl4MiddleSL2 F ⟨c * b, rfl⟩⟩,
          ⟨c * b, rfl⟩⟩
      map_one' := Subtype.ext <| Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [toAdd_one, gl4MiddleUnipotentUnit_val]
      map_mul' t₁ t₂ := Subtype.ext <| Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        change (gl4MiddleUnipotentUnit (Multiplicative.toAdd (t₁ * t₂) * b)).val i j =
          ((gl4MiddleUnipotentUnit (Multiplicative.toAdd t₁ * b)).val *
            (gl4MiddleUnipotentUnit (Multiplicative.toAdd t₂ * b)).val) i j
        rw [toAdd_mul, add_mul]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four, gl4MiddleUnipotentUnit_val, add_comm] }
  have huHom_cont : Continuous (fun t : F ↦ uHom (Multiplicative.ofAdd t)) := by
    have hmat : ∀ sgn : F → F, Continuous sgn →
        Continuous (fun t : F ↦
          Matrix.of fun i j : Fin 4 ↦
            if i = j then (1 : F) else if i = 1 ∧ j = 2 then sgn t else 0) := fun sgn hsgn ↦ by
      refine continuous_matrix fun i j ↦ ?_
      change Continuous (fun t ↦ if i = j then (1 : F) else if i = 1 ∧ j = 2 then sgn t else 0)
      split_ifs <;> first | exact continuous_const | exact hsgn
    refine Continuous.subtype_mk (Continuous.subtype_mk (Units.continuous_iff.mpr
      ⟨hmat (· * b) (continuous_id.mul continuous_const),
        hmat (fun t ↦ -(t * b)) ((continuous_id.mul continuous_const).neg)⟩) _) _
  let L0 : Subgroup (Multiplicative F) := 𝒪[F].toAddSubgroup.toSubgroup
  have hcomp : IsCompact ((L0.map uHom : Subgroup (gl4SubgroupNInS F)) :
      Set (gl4SubgroupNInS F)) := by
    have himg : ((L0.map uHom : Subgroup (gl4SubgroupNInS F)) : Set (gl4SubgroupNInS F)) =
        (fun t : F ↦ uHom (Multiplicative.ofAdd t)) '' (𝒪[F] : Set F) := by
      ext p; exact ⟨fun ⟨t, ht, hp⟩ ↦ ⟨Multiplicative.toAdd t, ht, hp⟩,
        fun ⟨t, ht, hp⟩ ↦ ⟨Multiplicative.ofAdd t, ht, hp⟩⟩
    rw [himg]; exact (IsNonarchimedeanLocalField.isCompact_closedBall F 1).image huHom_cont
  have hn_eq : uHom (Multiplicative.ofAdd 1) = n := by
    apply Subtype.ext; apply Subtype.ext
    change gl4MiddleUnipotentUnit (1 * b) = (gl4MiddleSL2 F).subtype n.1
    rw [one_mul, hb]
  rw [← hn_eq]
  exact modularCharacter_eq_one_of_mem_compactSubgroup hcomp
    ⟨Multiplicative.ofAdd 1, (1 : 𝒪[F]).2, rfl⟩

end Rank4Unimodularity

/-! ### Section 2: Rank-4 Clifford setup and $a_t$-equivariant exact sequence -/

section Rank4CliffordExact

private lemma gl4U121Unit_mul {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ z x₁' x₂' y₁' y₂' z' : R) :
    gl4U121Unit x₁ x₂ y₁ y₂ z * gl4U121Unit x₁' x₂' y₁' y₂' z' =
      gl4U121Unit (x₁ + x₁') (x₂ + x₂') (y₁ + y₁') (y₂ + y₂')
        (z + z' + x₁ * y₁' + x₂ * y₂') := by
  apply Units.ext; ext i j
  change ((gl4U121Unit x₁ x₂ y₁ y₂ z).val * (gl4U121Unit x₁' x₂' y₁' y₂' z').val) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, gl4U121Unit_val] <;> ring

private lemma gl4U121Unit_inv {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ z : R) :
    (gl4U121Unit x₁ x₂ y₁ y₂ z)⁻¹ =
      gl4U121Unit (-x₁) (-x₂) (-y₁) (-y₂) (x₁ * y₁ + x₂ * y₂ - z) :=
  Units.ext rfl

private lemma gl4U121Unit_decomp {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ z : R) :
    gl4U121Unit x₁ x₂ y₁ y₂ z =
      gl4U121Unit (x₁ + y₂) (x₂ - y₁) 0 0 0 *
        gl4U121Unit (-y₂) y₁ y₁ y₂ (z - (x₁ + y₂) * y₁ - (x₂ - y₁) * y₂) ∧
    gl4U121Unit (-y₂) y₁ y₁ y₂ (z - (x₁ + y₂) * y₁ - (x₂ - y₁) * y₂) ∈
      gl4U121CapMirabolic R := by
  refine ⟨?_, (gl4U121Unit_mem_gl4U121CapMirabolic_iff _ _ _ _ _).mpr ⟨rfl, (neg_neg y₂).symm⟩⟩
  rw [gl4U121Unit_mul]
  congr 1 <;> ring

private def gl4RowUnit {F : Type*} [CommRing F] (a : Fin 2 → F) : GL (Fin 4) F :=
  gl4U121Unit (a 0) (a 1) 0 0 0

private lemma gl4RowUnit_zero {F : Type*} [CommRing F] :
    gl4RowUnit (0 : Fin 2 → F) = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [gl4RowUnit, gl4U121Unit_val]

private lemma gl4RowUnit_add {F : Type*} [CommRing F] (a₁ a₂ : Fin 2 → F) :
    gl4RowUnit (a₁ + a₂) = gl4RowUnit a₁ * gl4RowUnit a₂ := by
  simp only [gl4RowUnit, Pi.add_apply, gl4U121Unit_mul]; congr 1 <;> ring

private lemma continuous_gl4RowUnit {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] : Continuous (gl4RowUnit (F := F)) := by
  have hmat : ∀ f₁ f₂ : (Fin 2 → F) → F, Continuous f₁ → Continuous f₂ →
      Continuous (fun a : Fin 2 → F ↦ Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => (1 : F) | 0, 1 => f₁ a | 0, 2 => f₂ a | 0, 3 => 0
        | 1, 1 => 1 | 1, 3 => 0 | 2, 2 => 1 | 2, 3 => 0 | 3, 3 => 1 | _, _ => 0) :=
    fun _ _ c₁ c₂ ↦ continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact continuous_const | exact c₁ | exact c₂
  refine Units.continuous_iff.mpr ⟨hmat _ _ (continuous_apply 0) (continuous_apply 1), ?_⟩
  refine (hmat _ _ (continuous_apply 0).neg (continuous_apply 1).neg).congr fun a ↦ ?_
  ext i j
  change _ = ((gl4RowUnit a)⁻¹).val i j
  rw [gl4RowUnit, gl4U121Unit_inv]
  fin_cases i <;> fin_cases j <;> simp [gl4U121Unit_val]

private lemma gl4RowUnit_comm_UPrime {F : Type*} [Field F] (a : Fin 2 → F)
    (u' : gl4U121CapMirabolic F) :
    gl4RowUnit a * u'.1 * (gl4RowUnit a)⁻¹ ∈ gl4U121CapMirabolic F := by
  rcases mem_gl4U121_iff_eq_unit.mp u'.2.1 with ⟨x₁, x₂, y₁, y₂, z, hu'⟩
  have hrel := (gl4U121Unit_mem_gl4U121CapMirabolic_iff x₁ x₂ y₁ y₂ z).mp (hu' ▸ u'.2)
  rw [hu', gl4RowUnit, gl4U121Unit_inv, gl4U121Unit_mul, gl4U121Unit_mul]
  exact (gl4U121Unit_mem_gl4U121CapMirabolic_iff _ _ _ _ _).mpr
    ⟨by linear_combination hrel.1, by linear_combination hrel.2⟩

private lemma gl4RowUnit_inv_KUPrime {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) (a : Fin 2 → F) :
    twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ ≤
      (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).comap (σ (gl4RowUnit a)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u', v, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, MonoidHom.one_apply, one_smul]
  have hact : σ (gl4RowUnit a) (σ u'.1 v) =
      σ (gl4RowUnit a * u'.1 * (gl4RowUnit a)⁻¹) (σ (gl4RowUnit a) v) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]
  rw [hact]
  have hmem := sub_mem_twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ
    ⟨_, gl4RowUnit_comm_UPrime a u'⟩ (σ (gl4RowUnit a) v)
  rwa [MonoidHom.one_apply, one_smul] at hmem

private def gl4RowAction {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin 4) F) V) (a : Fin 2 → F) :
    twistedCoinvariants (gl4U121CapMirabolic F) 1 σ →ₗ[ℂ]
      twistedCoinvariants (gl4U121CapMirabolic F) 1 σ :=
  Submodule.mapQ _ _ (σ (gl4RowUnit a)) (gl4RowUnit_inv_KUPrime σ a)

private lemma gl4RowAction_zero {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin 4) F) V) :
    gl4RowAction σ 0 = LinearMap.id := by
  apply Submodule.linearMap_qext; ext v
  change Submodule.Quotient.mk (σ (gl4RowUnit 0) v) = Submodule.Quotient.mk v
  rw [gl4RowUnit_zero, map_one]; rfl

private lemma gl4RowAction_add {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin 4) F) V) (a₁ a₂ : Fin 2 → F) :
    gl4RowAction σ (a₁ + a₂) = (gl4RowAction σ a₁).comp (gl4RowAction σ a₂) := by
  apply Submodule.linearMap_qext; ext v
  change Submodule.Quotient.mk (σ (gl4RowUnit (a₁ + a₂)) v) =
    Submodule.Quotient.mk (σ (gl4RowUnit a₁) (σ (gl4RowUnit a₂) v))
  rw [gl4RowUnit_add, map_mul, mul_apply_eq_comp]

private def gl4MidInvSub {F : Type*} [CommRing F] (g : GL (Fin 4) F) :
    Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦ g.inv ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩

private def gl4Beta {F : Type*} [Field F] (s : gl4MiddleSL2 F) :
    (Fin 2 → F) →ₗ[F] (Fin 2 → F) :=
  Matrix.mulVecLin (gl4MidInvSub s.1)ᵀ

private lemma gl4Beta_apply {F : Type*} [Field F] (s : gl4MiddleSL2 F) (a : Fin 2 → F) :
    gl4Beta s a 0 = s.1.inv 1 1 * a 0 + s.1.inv 2 1 * a 1 ∧
      gl4Beta s a 1 = s.1.inv 1 2 * a 0 + s.1.inv 2 2 * a 1 := by
  refine ⟨?_, ?_⟩
  · change ((gl4MidInvSub s.1)ᵀ *ᵥ a) 0 = _
    simp [gl4MidInvSub, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change ((gl4MidInvSub s.1)ᵀ *ᵥ a) 1 = _
    simp [gl4MidInvSub, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma gl4Beta_one {F : Type*} [Field F] :
    gl4Beta (1 : gl4MiddleSL2 F) = LinearMap.id :=
  LinearMap.ext fun a ↦ funext fun i ↦ by
    change ((gl4MidInvSub (1 : GL (Fin 4) F))ᵀ *ᵥ a) i = a i
    fin_cases i <;>
      simp [gl4MidInvSub, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

private lemma gl4MiddleSL2Hom_inv_eq {F : Type*} [Field F]
    (s : Matrix.SpecialLinearGroup (Fin 2) F) :
    (gl4MiddleSL2Hom F s).inv = Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
      | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => s.1 1 1 | 1, 2 => -s.1 0 1
      | 2, 1 => -s.1 1 0 | 2, 2 => s.1 0 0 | _, _ => 0 := rfl

private lemma gl4MiddleSL2Hom_inv_mk {F : Type*} [Field F] (a b c d : F)
    (hd : (mat2 a b c d).det = 1) (i j : Fin 4) :
    (gl4MiddleSL2Hom F ⟨mat2 a b c d, hd⟩).inv i j = match i.1, j.1 with
      | 0, 0 => 1 | 3, 3 => 1 | 1, 1 => d | 1, 2 => -b
      | 2, 1 => -c | 2, 2 => a | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma gl4Beta_mul {F : Type*} [Field F] (s₁ s₂ : gl4MiddleSL2 F) :
    gl4Beta (s₁ * s₂) = (gl4Beta s₁).comp (gl4Beta s₂) := by
  have hmid : gl4MidInvSub (s₁ * s₂).1 = gl4MidInvSub s₂.1 * gl4MidInvSub s₁.1 := by
    rcases s₁.2 with ⟨M₁, hM₁⟩; rcases s₂.2 with ⟨M₂, hM₂⟩
    have hinv : (s₁ * s₂).1.inv = (gl4MiddleSL2Hom F M₂).inv * (gl4MiddleSL2Hom F M₁).inv := by
      have hmul : (s₁ * s₂).1 = gl4MiddleSL2Hom F M₁ * gl4MiddleSL2Hom F M₂ := by
        change s₁.1 * s₂.1 = _; rw [← hM₁, ← hM₂]
      exact congrArg Units.inv hmul
    ext i j
    change (s₁ * s₂).1.inv ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
      (gl4MidInvSub s₂.1 * gl4MidInvSub s₁.1) i j
    dsimp only [gl4MidInvSub]
    rw [hinv, ← hM₁, ← hM₂, gl4MiddleSL2Hom_inv_eq, gl4MiddleSL2Hom_inv_eq]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  exact LinearMap.ext fun a ↦ funext fun i ↦ by
    change ((gl4MidInvSub (s₁ * s₂).1)ᵀ *ᵥ a) i =
      ((gl4MidInvSub s₁.1)ᵀ *ᵥ ((gl4MidInvSub s₂.1)ᵀ *ᵥ a)) i
    rw [hmid, Matrix.transpose_mul, Matrix.mulVec_mulVec]

private lemma continuous_gl4Beta {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (a : Fin 2 → F) :
    Continuous (fun s : gl4MiddleSL2 F ↦ gl4Beta s a) := by
  have hentry : ∀ r c : Fin 4, Continuous (fun s : gl4MiddleSL2 F ↦ s.1.inv r c) := fun r c ↦
    (continuous_apply c).comp ((continuous_apply r).comp
      ((Units.continuous_coe_inv (M := Matrix (Fin 4) (Fin 4) F)).comp continuous_subtype_val))
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · refine (((hentry 1 1).mul continuous_const).add ((hentry 2 1).mul continuous_const)).congr
      fun s ↦ (gl4Beta_apply s a).1.symm
  · refine (((hentry 1 2).mul continuous_const).add ((hentry 2 2).mul continuous_const)).congr
      fun s ↦ (gl4Beta_apply s a).2.symm

private lemma gl4MiddleSL2Hom_mul_rowUnit {F : Type*} [Field F]
    (M : Matrix.SpecialLinearGroup (Fin 2) F) (a : Fin 2 → F) :
    gl4MiddleSL2Hom F M * gl4RowUnit a =
      gl4RowUnit (gl4Beta ⟨gl4MiddleSL2Hom F M, ⟨M, rfl⟩⟩ a) * gl4MiddleSL2Hom F M := by
  have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  let s : gl4MiddleSL2 F := ⟨gl4MiddleSL2Hom F M, ⟨M, rfl⟩⟩
  obtain ⟨hb0, hb1⟩ := gl4Beta_apply s a
  have hi11 : s.1.inv 1 1 = M.1 1 1 := rfl
  have hi21 : s.1.inv 2 1 = -M.1 1 0 := rfl
  have hi12 : s.1.inv 1 2 = -M.1 0 1 := rfl
  have hi22 : s.1.inv 2 2 = M.1 0 0 := rfl
  rw [hi11, hi21] at hb0; rw [hi12, hi22] at hb1
  apply Units.ext; ext i j
  change ((gl4MiddleSL2Hom F M).val * (gl4RowUnit a).val) i j =
    ((gl4RowUnit (gl4Beta s a)).val * (gl4MiddleSL2Hom F M).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, gl4MiddleSL2Hom_val,
      gl4RowUnit, gl4U121Unit_val, hb0, hb1]
  · linear_combination -(a 0) * hd
  · linear_combination -(a 1) * hd

private lemma gl4RowAction_intertwine {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (s : gl4MiddleSL2 F) (a : Fin 2 → F)
    (w : twistedCoinvariants (gl4U121CapMirabolic F) 1 σ) :
    gl4UPrimeCoinvRep σ s (gl4RowAction σ a w) =
      gl4RowAction σ (gl4Beta s a) (gl4UPrimeCoinvRep σ s w) := by
  rcases s with ⟨_, ⟨M, rfl⟩⟩
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ) w
  change Submodule.Quotient.mk (σ (gl4MiddleSL2Hom F M) (σ (gl4RowUnit a) v)) =
    Submodule.Quotient.mk (σ (gl4RowUnit _) (σ (gl4MiddleSL2Hom F M) v))
  rw [← mul_apply_eq_comp, ← map_mul, gl4MiddleSL2Hom_mul_rowUnit M a, map_mul, mul_apply_eq_comp]

private def gl4Orb {F : Type*} [Field F] (s : gl4MiddleSL2 F) : Fin 2 → F :=
  ![s.1.inv 1 1, s.1.inv 2 1]

private lemma gl4Orb_pair {F : Type*} [Field F] (s : gl4MiddleSL2 F) (a : Fin 2 → F) :
    dotPair 2 (![1, 0] : Fin 2 → F) (gl4Beta s a) = dotPair 2 (gl4Orb s) a := by
  obtain ⟨hb0, _⟩ := gl4Beta_apply s a
  simp only [dotPair_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero, gl4Orb, hb0]

private lemma mem_gl4SubgroupNInS_iff_orb {F : Type*} [Field F] (s : gl4MiddleSL2 F) :
    s ∈ gl4SubgroupNInS F ↔ gl4Orb s = ![1, 0] := by
  rcases s with ⟨_, ⟨M, rfl⟩⟩
  have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.2
  change (∃ t : F, gl4MiddleUnipotentUnit t = gl4MiddleSL2Hom F M) ↔
    ![M.1 1 1, -M.1 1 0] = ![(1 : F), 0]
  constructor
  · rintro ⟨t, ht⟩
    have hv := congrArg (fun g : GL (Fin 4) F ↦ g.val) ht
    have h11 : M.1 1 1 = 1 := by
      simpa [gl4MiddleUnipotentUnit_val, gl4MiddleSL2Hom_val] using
        (congrFun (congrFun hv 2) 2).symm
    have h10 : M.1 1 0 = 0 := by
      simpa [gl4MiddleUnipotentUnit_val, gl4MiddleSL2Hom_val] using
        (congrFun (congrFun hv 2) 1).symm
    ext k; fin_cases k <;> simp [h11, h10]
  · intro horb
    have h11 : M.1 1 1 = 1 := by simpa using congrFun horb 0
    have h10 : M.1 1 0 = 0 := neg_eq_zero.mp (by simpa using congrFun horb 1)
    have h00 : M.1 0 0 = 1 := by rw [h11, h10] at hd; linear_combination hd
    refine ⟨M.1 0 1, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [gl4MiddleUnipotentUnit_val, gl4MiddleSL2Hom_val, h00, h10, h11]

private lemma gl4MiddleSL2_local_sections (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (b : Fin 2 → F) (hb : b ≠ 0) :
    ∃ (O : Set (Fin 2 → F)) (sec : (Fin 2 → F) → gl4MiddleSL2 F),
      IsOpen O ∧ b ∈ O ∧ ContinuousOn sec O ∧ ∀ b' ∈ O, gl4Orb (sec b') = b' := by
  classical
  have hb01 : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hb (funext fun i ↦ by fin_cases i <;> [exact hnot.1; exact hnot.2])
  have hmat_gen : ∀ {O : Set (Fin 2 → F)} (f₀₀ f₀₁ f₁₀ f₁₁ : O → F),
      Continuous f₀₀ → Continuous f₀₁ → Continuous f₁₀ → Continuous f₁₁ →
      Continuous (fun x : O ↦ Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => (1 : F) | 3, 3 => 1 | 1, 1 => f₀₀ x | 1, 2 => f₀₁ x
        | 2, 1 => f₁₀ x | 2, 2 => f₁₁ x | _, _ => 0) :=
    fun _ _ _ _ c₀₀ c₀₁ c₁₀ c₁₁ ↦ continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact continuous_const | exact c₀₀ | exact c₀₁ | exact c₁₀ | exact c₁₁
  rcases hb01 with hb0 | hb1
  · let O : Set (Fin 2 → F) := {b' | b' 0 ≠ 0}
    let mkSL : (Fin 2 → F) → Matrix.SpecialLinearGroup (Fin 2) F := fun b' ↦
      if h0 : b' 0 ≠ 0 then
        ⟨mat2 (b' 0)⁻¹ 0 (-(b' 1)) (b' 0),
          by rw [Matrix.det_fin_two]; simp [mat2, inv_mul_cancel₀ h0]⟩
      else 1
    let sec : (Fin 2 → F) → gl4MiddleSL2 F := fun b' ↦ ⟨gl4MiddleSL2Hom F (mkSL b'), ⟨_, rfl⟩⟩
    have hmk_eq : ∀ (b' : Fin 2 → F) (h0 : b' 0 ≠ 0),
        mkSL b' = ⟨mat2 (b' 0)⁻¹ 0 (-(b' 1)) (b' 0),
          by rw [Matrix.det_fin_two]; simp [mat2, inv_mul_cancel₀ h0]⟩ := fun b' h0 ↦ by
      change (if h : b' 0 ≠ 0 then _ else 1) = _
      exact dite_eq_left_of_eq_true (eq_true h0)
    refine ⟨O, sec, isOpen_compl_singleton.preimage (continuous_apply 0), hb0, ?_, fun b' hb' ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have c0 : Continuous (fun x : O ↦ x.1 0) := (continuous_apply 0).comp continuous_subtype_val
      have c1 : Continuous (fun x : O ↦ x.1 1) := (continuous_apply 1).comp continuous_subtype_val
      have cinv : Continuous (fun x : O ↦ (x.1 0)⁻¹) := c0.inv₀ fun x ↦ x.2
      refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
      · refine (hmat_gen _ (fun _ ↦ 0) _ _ cinv continuous_const c1.neg c0).congr fun x ↦ ?_
        ext i j
        change Matrix.of _ i j = (gl4MiddleSL2Hom F (mkSL x.1)).val i j
        rw [hmk_eq x.1 x.2]; fin_cases i <;> fin_cases j <;> rfl
      · refine (hmat_gen _ (fun _ ↦ 0) _ _ c0 continuous_const c1 cinv).congr fun x ↦ ?_
        ext i j
        change Matrix.of _ i j = (gl4MiddleSL2Hom F (mkSL x.1)).inv i j
        rw [hmk_eq x.1 x.2]; fin_cases i <;> fin_cases j <;> simp [gl4MiddleSL2Hom_inv_mk]
    · dsimp only [gl4Orb, sec]
      rw [hmk_eq b' hb']
      ext k; fin_cases k <;> simp [gl4MiddleSL2Hom_inv_mk]
  · let O : Set (Fin 2 → F) := {b' | b' 1 ≠ 0}
    let mkSL : (Fin 2 → F) → Matrix.SpecialLinearGroup (Fin 2) F := fun b' ↦
      if h1 : b' 1 ≠ 0 then
        ⟨mat2 0 (b' 1)⁻¹ (-(b' 1)) (b' 0),
          by rw [Matrix.det_fin_two]; simp [mat2, inv_mul_cancel₀ h1]⟩
      else 1
    let sec : (Fin 2 → F) → gl4MiddleSL2 F := fun b' ↦ ⟨gl4MiddleSL2Hom F (mkSL b'), ⟨_, rfl⟩⟩
    have hmk_eq : ∀ (b' : Fin 2 → F) (h1 : b' 1 ≠ 0),
        mkSL b' = ⟨mat2 0 (b' 1)⁻¹ (-(b' 1)) (b' 0),
          by rw [Matrix.det_fin_two]; simp [mat2, inv_mul_cancel₀ h1]⟩ := fun b' h1 ↦ by
      change (if h : b' 1 ≠ 0 then _ else 1) = _
      exact dite_eq_left_of_eq_true (eq_true h1)
    refine ⟨O, sec, isOpen_compl_singleton.preimage (continuous_apply 1), hb1, ?_, fun b' hb' ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have c0 : Continuous (fun x : O ↦ x.1 0) := (continuous_apply 0).comp continuous_subtype_val
      have c1 : Continuous (fun x : O ↦ x.1 1) := (continuous_apply 1).comp continuous_subtype_val
      have cinv : Continuous (fun x : O ↦ (x.1 1)⁻¹) := c1.inv₀ fun x ↦ x.2
      refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
      · refine (hmat_gen (fun _ ↦ 0) _ _ _ continuous_const cinv c1.neg c0).congr fun x ↦ ?_
        ext i j
        change Matrix.of _ i j = (gl4MiddleSL2Hom F (mkSL x.1)).val i j
        rw [hmk_eq x.1 x.2]; fin_cases i <;> fin_cases j <;> rfl
      · refine (hmat_gen _ _ _ (fun _ ↦ 0) c0 cinv.neg c1 continuous_const).congr fun x ↦ ?_
        ext i j
        change Matrix.of _ i j = (gl4MiddleSL2Hom F (mkSL x.1)).inv i j
        rw [hmk_eq x.1 x.2]; fin_cases i <;> fin_cases j <;> simp [gl4MiddleSL2Hom_inv_mk]
    · dsimp only [gl4Orb, sec]
      rw [hmk_eq b' hb']
      ext k; fin_cases k <;> simp [gl4MiddleSL2Hom_inv_mk]

private lemma gl4TwistedSpanZero_eq_ker {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) :
    twistedSpan (gl4RowAction σ) ψ 0 = LinearMap.ker (gl4UPrimeToU σ).toLinearMap := by
  let K_U' := twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ
  let K_U := twistedCoinvariantsSubmodule (gl4U121 F) 1 σ
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, w, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K_U' w
    rw [SetLike.mem_coe, LinearMap.mem_ker, dotPair_zero_left, AddChar.map_zero_eq_one,
      one_smul, map_sub, sub_eq_zero]
    change (Submodule.Quotient.mk (σ (gl4RowUnit a) v) : V ⧸ K_U) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    simpa using sub_mem_twistedCoinvariantsSubmodule (gl4U121 F) 1 σ
      ⟨gl4RowUnit a, mem_gl4U121_iff_eq_unit.mpr ⟨a 0, a 1, 0, 0, 0, rfl⟩⟩ v
  · intro w hw
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K_U' w
    have hv_KU : v ∈ K_U := (Submodule.Quotient.mk_eq_zero K_U).mp hw
    refine Submodule.span_induction ?_
      (by rw [map_zero]; exact (twistedSpan (gl4RowAction σ) ψ 0).zero_mem)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact (twistedSpan (gl4RowAction σ) ψ 0).add_mem hx hy)
      (fun r x _ hx ↦ by rw [map_smul]; exact (twistedSpan (gl4RowAction σ) ψ 0).smul_mem r hx)
      hv_KU
    rintro _ ⟨u, y, rfl⟩
    rcases mem_gl4U121_iff_eq_unit.mp u.2 with ⟨x₁, x₂, y₁, y₂, z, hu_eq⟩
    obtain ⟨hdec, hu'_mem⟩ := gl4U121Unit_decomp x₁ x₂ y₁ y₂ z
    let a : Fin 2 → F := ![x₁ + y₂, x₂ - y₁]
    let u_p : gl4U121CapMirabolic F := ⟨_, hu'_mem⟩
    have hmk_up : K_U'.mkQ (σ u_p.1 y) = K_U'.mkQ y :=
      (Submodule.Quotient.eq K_U').mpr (by
        simpa using sub_mem_twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ u_p y)
    change K_U'.mkQ (σ u.1 y - (1 : gl4U121 F →* ℂ) u • y) ∈ twistedSpan (gl4RowAction σ) ψ 0
    rw [MonoidHom.one_apply, one_smul, map_sub, hu_eq, hdec, map_mul, mul_apply_eq_comp,
      show gl4U121Unit (x₁ + y₂) (x₂ - y₁) 0 0 0 = gl4RowUnit a by dsimp [gl4RowUnit, a],
      show K_U'.mkQ (σ (gl4RowUnit a) (σ u_p.1 y)) = gl4RowAction σ a (K_U'.mkQ (σ u_p.1 y))
        from rfl, hmk_up]
    simpa [dotPair_zero_left, AddChar.map_zero_eq_one, one_smul] using
      sub_mem_twistedSpan (gl4RowAction σ) ψ 0 a (K_U'.mkQ y)

private lemma gl4Stalk_ker_iff {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) (v : V) :
    ((twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
      ((twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ v) = 0) ↔
      v ∈ twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ := by
  let K_U' := twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ
  let K_ξ := twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ
  let e₀ : Fin 2 → F := ![1, 0]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hmem
    have hKU'_le_Kξ : K_U' ≤ K_ξ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u', y, rfl⟩
      have hxi1 := gl4XiChar_eq_one_on_gl4U121CapMirabolic ψ u'
      have hm := sub_mem_twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ
        ⟨u'.1, u'.2.1⟩ y
      simpa [hxi1] using hm
    have himg : twistedSpan (gl4RowAction σ) ψ e₀ ≤ Submodule.map K_U'.mkQ
        (Submodule.span ℂ {t : V | ∃ (a : Fin 2 → F) (y : V),
          t = σ (gl4RowUnit a) y - ψ (a 0) • y}) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, w, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K_U' w
      refine ⟨σ (gl4RowUnit a) y - ψ (a 0) • y, Submodule.subset_span ⟨a, y, rfl⟩, ?_⟩
      have he0a : dotPair 2 e₀ a = a 0 := by simp [dotPair_def, Fin.sum_univ_two, e₀]
      rw [map_sub, map_smul, he0a]; rfl
    rcases himg hmem with ⟨t, ht, htz⟩
    have hdiff : v - t ∈ K_U' := by
      rw [← K_U'.ker_mkQ, LinearMap.mem_ker, map_sub, htz, sub_self]
    have ht_xi : t ∈ K_ξ := by
      refine (Submodule.span_le.mpr ?_) ht
      rintro _ ⟨a, y, rfl⟩
      have ha_xi : gl4XiChar ψ
          ⟨gl4RowUnit a, mem_gl4U121_iff_eq_unit.mpr ⟨a 0, a 1, 0, 0, 0, rfl⟩⟩ = ψ (a 0) := by
        simp [gl4XiChar_apply, gl4RowUnit, gl4U121Unit_val]
      rw [SetLike.mem_coe, ← ha_xi]
      exact sub_mem_twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ
        ⟨gl4RowUnit a, mem_gl4U121_iff_eq_unit.mpr ⟨a 0, a 1, 0, 0, 0, rfl⟩⟩ y
    rw [show v = (v - t) + t by abel]
    exact K_ξ.add_mem (hKU'_le_Kξ hdiff) ht_xi
  · intro hv_xi
    rw [← Submodule.mem_comap]
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun r _ _ hx ↦ Submodule.smul_mem _ r hx) hv_xi
    rintro _ ⟨u, y, rfl⟩
    rcases mem_gl4U121_iff_eq_unit.mp u.2 with ⟨x₁, x₂, y₁, y₂, z, hu_eq⟩
    obtain ⟨hdec, hu'_mem⟩ := gl4U121Unit_decomp x₁ x₂ y₁ y₂ z
    let a : Fin 2 → F := ![x₁ + y₂, x₂ - y₁]
    let u_p : gl4U121CapMirabolic F := ⟨_, hu'_mem⟩
    have hmk_up : K_U'.mkQ (σ u_p.1 y) = K_U'.mkQ y :=
      (Submodule.Quotient.eq K_U').mpr (by
        simpa using sub_mem_twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ u_p y)
    have hxi_eq : gl4XiChar ψ u = ψ (dotPair 2 e₀ a) := by
      rw [gl4XiChar_apply, hu_eq]; simp [gl4U121Unit_val, dotPair_def, Fin.sum_univ_two, e₀, a]
    change K_U'.mkQ (σ u.1 y - gl4XiChar ψ u • y) ∈ twistedSpan (gl4RowAction σ) ψ e₀
    rw [map_sub, map_smul, hxi_eq, hu_eq, hdec, map_mul, mul_apply_eq_comp,
      show gl4U121Unit (x₁ + y₂) (x₂ - y₁) 0 0 0 = gl4RowUnit a by dsimp [gl4RowUnit, a],
      show K_U'.mkQ (σ (gl4RowUnit a) (σ u_p.1 y)) = gl4RowAction σ a (K_U'.mkQ (σ u_p.1 y))
        from rfl, hmk_up]
    exact sub_mem_twistedSpan (gl4RowAction σ) ψ e₀ a (K_U'.mkQ y)

private lemma gl4Stalk_invariant {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (n_s : gl4SubgroupNInS F) :
    twistedSpan (gl4RowAction σ) ψ ![1, 0] ≤
      (twistedSpan (gl4RowAction σ) ψ ![1, 0]).comap
        ((MonoidHom.comp (gl4UPrimeCoinvRep σ) (gl4SubgroupNInS F).subtype) n_s) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
    map_sub, map_smul, gl4RowAction_intertwine]
  have hpair : dotPair 2 (![1, 0] : Fin 2 → F) (gl4Beta n_s.1 a) = dotPair 2 ![1, 0] a := by
    rw [gl4Orb_pair, (mem_gl4SubgroupNInS_iff_orb n_s.1).mp n_s.2]
  rw [← hpair]
  exact sub_mem_twistedSpan (gl4RowAction σ) ψ ![1, 0] (gl4Beta n_s.1 a)
    (gl4UPrimeCoinvRep σ n_s.1 w)

private lemma gl4Ker_invariant {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (s : gl4MiddleSL2 F) :
    twistedSpan (gl4RowAction σ) ψ 0 ≤
      (twistedSpan (gl4RowAction σ) ψ 0).comap (gl4UPrimeCoinvRep σ s) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul, gl4RowAction_intertwine,
    dotPair_zero_left]
  have hm := sub_mem_twistedSpan (gl4RowAction σ) ψ 0 (gl4Beta s a) (gl4UPrimeCoinvRep σ s w)
  rwa [dotPair_zero_left] at hm

private def gl4StalkRep {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation ℂ (gl4SubgroupNInS F)
      (twistedCoinvariants (gl4U121CapMirabolic F) 1 σ ⧸
        twistedSpan (gl4RowAction σ) ψ ![1, 0]) :=
  Representation.quotient (MonoidHom.comp (gl4UPrimeCoinvRep σ) (gl4SubgroupNInS F).subtype)
    (twistedSpan (gl4RowAction σ) ψ ![1, 0]) (gl4Stalk_invariant ψ σ)

private def gl4KerRep {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) :
    Representation ℂ (gl4MiddleSL2 F) (twistedSpan (gl4RowAction σ) ψ 0) :=
  Representation.subrepresentation (gl4UPrimeCoinvRep σ)
    (twistedSpan (gl4RowAction σ) ψ 0) (gl4Ker_invariant ψ σ)

private noncomputable def gl4StalkEquiv {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) :
    (gl4MiddleUnipotentAction ψ σ).Equiv (gl4StalkRep ψ σ) := by
  let stalkSub := twistedSpan (gl4RowAction σ) ψ ![1, 0]
  let toStalkLin : twistedCoinvariants (gl4U121 F) (gl4XiChar ψ) σ →ₗ[ℂ]
      twistedCoinvariants (gl4U121CapMirabolic F) 1 σ ⧸ stalkSub :=
    (twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ).liftQ
      (stalkSub.mkQ.comp (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ)
      fun v hv ↦ (gl4Stalk_ker_iff ψ σ v).mpr hv
  have hbij : Function.Bijective toStalkLin := by
    refine ⟨fun q₁ q₂ heq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨v₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
      obtain ⟨v₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← gl4Stalk_ker_iff ψ σ]
      change toStalkLin ((twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ).mkQ v₁ -
        (twistedCoinvariantsSubmodule (gl4U121 F) (gl4XiChar ψ) σ).mkQ v₂) = 0
      rw [map_sub, heq, sub_self]
    · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective stalkSub q
      obtain ⟨v, rfl⟩ :=
        Submodule.mkQ_surjective (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ) w
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  exact { toLinearEquiv := LinearEquiv.ofBijective toStalkLin hbij
          isIntertwining' _ := by apply Submodule.linearMap_qext; ext v; rfl }

private lemma gl4StalkEquiv_mk {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) (v : V) :
    gl4StalkEquiv ψ σ (Submodule.Quotient.mk v) =
      (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
        ((twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ v) := rfl

private lemma gl4TorusA_mem_ker {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin 4) F) V) (t : Fˣ)
    {w : twistedCoinvariants (gl4U121CapMirabolic F) 1 σ}
    (hw : w ∈ LinearMap.ker (gl4UPrimeToU σ).toLinearMap) :
    gl4TorusAActionUPrime σ t w ∈ LinearMap.ker (gl4UPrimeToU σ).toLinearMap := by
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ) w
  have hv_KU : v ∈ twistedCoinvariantsSubmodule (gl4U121 F) 1 σ :=
    (Submodule.Quotient.mk_eq_zero _).mp hw
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk (σ (gl4TorusA t) v) :
    V ⧸ twistedCoinvariantsSubmodule (gl4U121 F) 1 σ) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hv_KU
  rintro _ ⟨u, y, rfl⟩
  rw [map_sub, MonoidHom.one_apply, one_smul]
  have hact : σ (gl4TorusA t) (σ u.1 y) =
      σ (gl4TorusA t * u.1 * (gl4TorusA t)⁻¹) (σ (gl4TorusA t) y) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]
  rw [hact]
  simpa using sub_mem_twistedCoinvariantsSubmodule (gl4U121 F) 1 σ
    ⟨_, gl4TorusA_normalizes_gl4U121 t u.2⟩ (σ (gl4TorusA t) y)

private lemma gl4TorusA_comm_UPrimeCoinv {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V) (t : Fˣ) (s : gl4MiddleSL2 F)
    (w : twistedCoinvariants (gl4U121CapMirabolic F) 1 σ) :
    gl4UPrimeCoinvRep σ s (gl4TorusAActionUPrime σ t w) =
      gl4TorusAActionUPrime σ t (gl4UPrimeCoinvRep σ s w) := by
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ) w
  change Submodule.Quotient.mk (σ s.1 (σ (gl4TorusA t) v)) =
    Submodule.Quotient.mk (σ (gl4TorusA t) (σ s.1 v))
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    gl4TorusA_comm_gl4MiddleSL2 t s.2]

private lemma gl4TorusA_stalk_intertwine {F : Type*} [Field F] (ψ : AddChar F ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (t : Fˣ) (w : twistedCoinvariants (gl4U121CapMirabolic F) 1 σ) :
    (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ (gl4TorusAActionUPrime σ t w) =
      gl4StalkEquiv ψ σ (gl4TorusDActionXi ψ σ t ((gl4StalkEquiv ψ σ).symm
        ((twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
          (gl4UPrimeCoinvRep σ (gl4TorusSInS t)⁻¹ w)))) := by
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ) w
  let q_s := (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
    (gl4UPrimeCoinvRep σ (gl4TorusSInS t)⁻¹
      ((twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ v))
  have hsymm : (gl4StalkEquiv ψ σ).symm q_s = Submodule.Quotient.mk (σ (gl4TorusS t)⁻¹ v) := by
    apply (gl4StalkEquiv ψ σ).injective
    have happ := (gl4StalkEquiv ψ σ).apply_symm_apply q_s
    exact happ.trans rfl
  change (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
      (gl4TorusAActionUPrime σ t
        ((twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ v)) =
    gl4StalkEquiv ψ σ (gl4TorusDActionXi ψ σ t ((gl4StalkEquiv ψ σ).symm q_s))
  rw [hsymm]
  have hd : gl4TorusDActionXi ψ σ t (Submodule.Quotient.mk (σ (gl4TorusS t)⁻¹ v)) =
      Submodule.Quotient.mk (σ (gl4TorusD t) (σ (gl4TorusS t)⁻¹ v)) := rfl
  rw [hd, gl4StalkEquiv_mk]
  change (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
      ((twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ (σ (gl4TorusA t) v)) =
    (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
      ((twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ
        (σ (gl4TorusD t) (σ (gl4TorusS t)⁻¹ v)))
  have hmul : gl4TorusD t * (gl4TorusS t)⁻¹ = gl4TorusA t := by
    rw [← gl4TorusA_mul_gl4TorusS t, mul_inv_cancel_right]
  rw [← mul_apply_eq_comp, ← map_mul, hmul]

private noncomputable def gl4BuildInclusion {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (Ψ : (gl4KerRep ψ σ).Equiv (Representation.compactSmoothInd (gl4SubgroupNInS F)
      (gl4StalkRep ψ σ))) :
    Representation.IntertwiningMap (gl4CliffordInd ψ σ) (gl4UPrimeCoinvRep σ) :=
  have subInc : Representation.IntertwiningMap (gl4KerRep ψ σ) (gl4UPrimeCoinvRep σ) :=
    { toLinearMap := (twistedSpan (gl4RowAction σ) ψ 0).subtype, isIntertwining' _ := rfl }
  subInc.comp (Ψ.symm.toIntertwiningMap.comp
    (gl4StalkEquiv ψ σ).toIntertwiningMap.compactSmoothIndMap)

private lemma gl4BuildInclusion_injective {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (Ψ : (gl4KerRep ψ σ).Equiv (Representation.compactSmoothInd (gl4SubgroupNInS F)
      (gl4StalkRep ψ σ))) :
    Function.Injective (gl4BuildInclusion ψ σ Ψ) := by
  intro f₁ f₂ h12
  let eIndMap := (gl4StalkEquiv ψ σ).toIntertwiningMap.compactSmoothIndMap
  let eIndInv := (gl4StalkEquiv ψ σ).symm.toIntertwiningMap.compactSmoothIndMap
  have hleft : ∀ f, eIndInv (eIndMap f) = f := fun f ↦
    Subtype.ext <| funext fun s ↦ (gl4StalkEquiv ψ σ).symm_apply_apply (f.1 s)
  have hsub : Ψ.symm (eIndMap f₁) = Ψ.symm (eIndMap f₂) := Subtype.ext h12
  rw [← hleft f₁, Ψ.symm.injective hsub, hleft f₂]

private lemma gl4BuildInclusion_range {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (Ψ : (gl4KerRep ψ σ).Equiv (Representation.compactSmoothInd (gl4SubgroupNInS F)
      (gl4StalkRep ψ σ))) :
    LinearMap.range (gl4BuildInclusion ψ σ Ψ).toLinearMap =
      LinearMap.ker (gl4UPrimeToU σ).toLinearMap := by
  let eIndMap := (gl4StalkEquiv ψ σ).toIntertwiningMap.compactSmoothIndMap
  let eIndInv := (gl4StalkEquiv ψ σ).symm.toIntertwiningMap.compactSmoothIndMap
  have hright : ∀ g, eIndMap (eIndInv g) = g := fun g ↦
    Subtype.ext <| funext fun s ↦ (gl4StalkEquiv ψ σ).apply_symm_apply (g.1 s)
  rw [← gl4TwistedSpanZero_eq_ker ψ σ]; ext w; constructor
  · rintro ⟨f, rfl⟩; exact (Ψ.symm (eIndMap f)).2
  · intro hw
    refine ⟨eIndInv (Ψ ⟨w, hw⟩), ?_⟩
    change (Ψ.symm (eIndMap (eIndInv (Ψ ⟨w, hw⟩)))).1 = w
    rw [hright, Ψ.symm_apply_apply]

private lemma gl4BuildInclusion_torusA {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin 4) F) V)
    (Ψ : (gl4KerRep ψ σ).Equiv (Representation.compactSmoothInd (gl4SubgroupNInS F)
      (gl4StalkRep ψ σ)))
    (hΨ_eval : ∀ (w : twistedSpan (gl4RowAction σ) ψ 0) (s : gl4MiddleSL2 F),
      (Ψ w : gl4MiddleSL2 F →
        twistedCoinvariants (gl4U121CapMirabolic F) 1 σ ⧸
          twistedSpan (gl4RowAction σ) ψ ![1, 0]) s =
        Submodule.Quotient.mk (gl4UPrimeCoinvRep σ s w.1))
    (t : Fˣ) (f : Representation.compactSmoothIndSubmodule (gl4SubgroupNInS F)
      (gl4MiddleUnipotentAction ψ σ)) :
    gl4TorusAActionUPrime σ t (gl4BuildInclusion ψ σ Ψ f) =
      gl4BuildInclusion ψ σ Ψ (gl4CliffordTorusA ψ σ t f) := by
  let ι := gl4BuildInclusion ψ σ Ψ
  let eIndMap := (gl4StalkEquiv ψ σ).toIntertwiningMap.compactSmoothIndMap
  have hlhs_mem : gl4TorusAActionUPrime σ t (ι f) ∈ twistedSpan (gl4RowAction σ) ψ 0 := by
    rw [gl4TwistedSpanZero_eq_ker ψ σ]
    exact gl4TorusA_mem_ker σ t ((gl4BuildInclusion_range ψ σ Ψ) ▸ ⟨f, rfl⟩)
  let lhs_ker : twistedSpan (gl4RowAction σ) ψ 0 := ⟨gl4TorusAActionUPrime σ t (ι f), hlhs_mem⟩
  let rhs_ker : twistedSpan (gl4RowAction σ) ψ 0 := Ψ.symm (eIndMap (gl4CliffordTorusA ψ σ t f))
  suffices hker_eq : lhs_ker = rhs_ker from congrArg Subtype.val hker_eq
  refine Ψ.injective (Subtype.ext <| funext fun s ↦ ?_)
  change (Ψ lhs_ker).1 s = (Ψ rhs_ker).1 s
  rw [hΨ_eval lhs_ker s, show Ψ rhs_ker = eIndMap (gl4CliffordTorusA ψ σ t f) from
    Ψ.apply_symm_apply _]
  have heval_f : ∀ s' : gl4MiddleSL2 F,
      (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ (gl4UPrimeCoinvRep σ s' (ι f)) =
        gl4StalkEquiv ψ σ (f.1 s') := fun s' ↦ by
    have h1 := hΨ_eval (Ψ.symm (eIndMap f)) s'
    rw [Ψ.apply_symm_apply] at h1
    exact h1.symm
  change (twistedSpan (gl4RowAction σ) ψ ![1, 0]).mkQ
      (gl4UPrimeCoinvRep σ s (gl4TorusAActionUPrime σ t (ι f))) =
    gl4StalkEquiv ψ σ (gl4TorusDActionXi ψ σ t (f.1 ((gl4TorusSInS t)⁻¹ * s)))
  rw [gl4TorusA_comm_UPrimeCoinv, gl4TorusA_stalk_intertwine, ← mul_apply_eq_comp, ← map_mul,
    heval_f, (gl4StalkEquiv ψ σ).symm_apply_apply]

/-- **Dijols--Prasad Rank-4 Smooth Clifford Exact Sequence and $a_t$-Intertwining Formula**:
over any nonarchimedean local field $F$, for every smooth
representation $\sigma$ of $\mathrm{GL}_4(F)$, there is an injective $S$-equivariant map
$\iota : \mathrm{c\text{-}Ind}_N^S(\sigma_{U,\xi}) \hookrightarrow \sigma_{U'}$ with image equal to
$\ker(\sigma_{U'} \to \sigma_U)$ and $a_t \cdot \iota(f) = \iota(\tau(d_t) f(s_t^{-1}\cdot))$. -/
theorem dijolsPrasad_gl4_clifford_exact_of_isSmooth
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : AddChar F ℂ} (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin 4) F) V) (hσ : σ.IsSmooth) :
    ∃ ι : Representation.IntertwiningMap (gl4CliffordInd ψ σ) (gl4UPrimeCoinvRep σ),
      Function.Injective ι ∧
      LinearMap.range ι.toLinearMap = LinearMap.ker (gl4UPrimeToU σ).toLinearMap ∧
      ∀ (t : Fˣ) (f : Representation.compactSmoothIndSubmodule (gl4SubgroupNInS F)
          (gl4MiddleUnipotentAction ψ σ)),
        gl4TorusAActionUPrime σ t (ι f) = ι (gl4CliffordTorusA ψ σ t f) := by
  have hρ_smooth : (gl4UPrimeCoinvRep σ).IsSmooth :=
    (hσ.comp_subtype (gl4MiddleSL2 F)).of_surjective
      { toLinearMap := (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ).mkQ
        isIntertwining' _ := rfl }
      (Submodule.mkQ_surjective _)
  have hα_smooth : ∀ w : twistedCoinvariants (gl4U121CapMirabolic F) 1 σ,
      ∃ n : ℤ, ∀ u ∈ TauCeti.localLatticeBox F 2 n, gl4RowAction σ u w = w := fun w ↦ by
    obtain ⟨v, rfl⟩ :=
      Submodule.mkQ_surjective (twistedCoinvariantsSubmodule (gl4U121CapMirabolic F) 1 σ) w
    obtain ⟨U_op, hU_op⟩ := Representation.isSmooth_iff.mp hσ v
    have hnhds : gl4RowUnit ⁻¹' (U_op : Set (GL (Fin 4) F)) ∈ 𝓝 (0 : Fin 2 → F) :=
      continuous_gl4RowUnit.continuousAt.preimage_mem_nhds
        (U_op.isOpen.mem_nhds (by rw [gl4RowUnit_zero]; exact U_op.one_mem))
    obtain ⟨n_lvl, hn_lvl⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hnhds
    exact ⟨n_lvl, fun u hu ↦ by
      change Submodule.Quotient.mk (σ (gl4RowUnit u) v) = Submodule.Quotient.mk v
      rw [hU_op (gl4RowUnit u) (hn_lvl hu)]⟩
  have hS_prof := isLocallyProfinite_of_isClosed_subgroup (isLocallyProfinite_gl F 4)
    (isClosed_gl4MiddleSL2 F)
  have : T2Space (gl4MiddleSL2 F) := hS_prof.1
  have : TotallyDisconnectedSpace (gl4MiddleSL2 F) := hS_prof.totallyDisconnectedSpace
  have he₀ : (![1, 0] : Fin 2 → F) ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := F) (by simpa using congrFun h0 0)
  obtain ⟨Ψ, hΨ_eval⟩ := abstract_clifford_equiv hψ (gl4UPrimeCoinvRep σ) hρ_smooth
    (gl4RowAction σ) (gl4RowAction_zero σ) (gl4RowAction_add σ) hα_smooth
    gl4Beta gl4Beta_one gl4Beta_mul continuous_gl4Beta (gl4RowAction_intertwine σ)
    ![1, 0] he₀ gl4Orb gl4Orb_pair (gl4SubgroupNInS F) mem_gl4SubgroupNInS_iff_orb
    (gl4MiddleSL2_local_sections F) (gl4Stalk_invariant ψ σ) (gl4Ker_invariant ψ σ)
  exact ⟨gl4BuildInclusion ψ σ Ψ, gl4BuildInclusion_injective ψ σ Ψ,
    gl4BuildInclusion_range ψ σ Ψ, gl4BuildInclusion_torusA ψ σ Ψ hΨ_eval⟩

/-- Concrete `[Nontrivial]` witness: over any field $F$, `1 ∈ gl4MiddleSL2 F` and `![1, 0] ≠ 0`. -/
theorem gl4MiddleSL2_nontrivial_witness (F : Type*) [Field F] :
    (gl4MiddleSL2Hom F 1 : GL (Fin 4) F) ∈ gl4MiddleSL2 F ∧ (![(1 : F), 0] : Fin 2 → F) ≠ 0 :=
  ⟨⟨1, rfl⟩, fun h0 ↦ one_ne_zero (α := F) (by simpa using congrFun h0 0)⟩

end Rank4CliffordExact

end PadicGL
