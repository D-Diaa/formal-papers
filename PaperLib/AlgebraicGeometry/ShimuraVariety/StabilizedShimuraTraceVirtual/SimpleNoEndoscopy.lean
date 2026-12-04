/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.Algebra.Subalgebra.Centralizer

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.CentralSimple.Bimodule
import TauCeti.Algebra.CentralSimple.Centralizer.Basic
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.CentralSimple.TensorProduct
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Absence of Proper Endoscopy and Cusps for Simple KHT Division-Algebra Groups

This module establishes the foundational algebraic rigidity underlying the simple
Kottwitz–Harris–Taylor (KHT) Shimura varieties associated with unitary groups that are
inner forms of general linear groups coming from a central division algebra `D` over a
field `K` at a ramified place `v₀` (Kottwitz 1992, Harris–Taylor 2001, Shin 2011).

## Main results

1. **Single-field-extension and division-algebra centralizer rigidity**:
   - `adjoinSingleton_isField`: for any element `γ` in a finite-dimensional division algebra
     `D` over a field `K`, the subalgebra `K[γ] = Algebra.adjoin K {γ}` is a field.
   - `centralizer_singleton_eq_centralizer_adjoin`: `C_D(γ) = C_D(K[γ])`.
   - `centralizer_singleton_isUnit_of_ne_zero` and `centralizerSingletonDivisionRing`:
     the centralizer `C_D(γ)` is a division ring.
   - `centralizer_singleton_isSimpleRing`, `center_centralizer_singleton`, and
     `centralizer_singleton_isCentral_over_adjoin`: `C_D(γ)` is a single central simple
     division algebra over the single field `K[γ]`.
   - `finrank_adjoin_mul_finrank_centralizer` and `finrank_adjoin_dvd_deg`:
     `[K[γ] : K] · dim_K C_D(γ) = (deg_K D)^2` and `[K[γ] : K] ∣ deg_K D`.
   - `eq_zero_or_one_of_isIdempotentElem` and `no_nontrivial_right_direct_sum_decomposition`:
     division rings have no nontrivial idempotents and no proper right direct-sum
     decompositions (anisotropy modulo center / absence of proper parabolic subgroups).
   - `skolemNoether_field_subalgebra` and `exists_conj_of_minpoly_eq`: two `K`-algebra
     embeddings of a field into a finite-dimensional central simple algebra are conjugate,
     so elements of a central division algebra with the same minimal polynomial are
     rationally conjugate in `Dˣ`.
2. **Kottwitz obstruction trivialization and simple endoscopic stabilization**:
   - `KottwitzObstruction`: the canonical quotient `ZI ⧸ centerInclusion.range` modeling
     the character group quotient `X*(Z(Î₀)^Γ) / X*(Z(Ĝ)^Γ)`.
   - `subsingleton_kottwitzObstruction_of_surjective` and
     `kottwitzChar_eq_one_of_surjective`: surjectivity of the center inclusion forces
     trivial Kottwitz obstruction and forces every character `κ` to be trivial.
   - `endoscopicStabilizationSum`, `endoscopicStabilizationSum_eq_principal_of_vanish`,
     `endoscopicStabilizationSum_unique`, `kappaWeightedOrbitalSum`, and
     `kappaWeightedOrbitalSum_eq_stable_of_subsingleton`: collapse of the endoscopic
     stabilization sum and `κ`-orbital integrals to the principal stable term.
   - `simple_trace_formula_elliptic_eq_discrete` and `simple_stabilized_trace_identity`:
     compact-quotient reduction of the Arthur–Selberg trace formula to the discrete
     spectrum and its principal stable endoscopic term.
3. **Instantiated positive and negative sharpness witnesses**:
   - Hamilton's real quaternions `ℍ[ℝ]` (degree `2`, `K[i]` and `C_ℍ(i)` of dimension `2`,
     same minimal polynomial `X^2 + 1` for `i` and `j`, explicit and Noether–Skolem
     conjugacy in `ℍ[ℝ]ˣ`).
   - Negative sharpness on `Matrix (Fin 2) (Fin 2) ℝ` via the nontrivial idempotent
     `!![1, 0; 0, 0]`.
   - Trivial (`id : ℤ →+ ℤ`) and nontrivial (`2 • id : ℤ →+ ℤ`, order-2 endoscopic
     character `κ ≠ 1`) witnesses for `KottwitzObstruction`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual

open scoped TensorProduct _root_.Quaternion

/-! ### Section 1: Single-field-extension and centralizer rigidity in division algebras -/

section DivisionRigidity

/-- The subalgebra `K[γ]` generated by a single element `γ` in an algebra `D` over a field `K`
is commutative. -/
theorem adjoinSingleton_isMulCommutative (K : Type*) {D : Type*} [Field K] [Ring D]
    [Algebra K D] (γ : D) :
    IsMulCommutative (Algebra.adjoin K ({γ} : Set D)) := by
  have hcomm : ∀ x ∈ Algebra.adjoin K ({γ} : Set D), ∀ y ∈ Algebra.adjoin K ({γ} : Set D),
      x * y = y * x := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro x' hx' y hy
      rw [Set.mem_singleton_iff.mp hx']
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · intro y' hy'
        rw [Set.mem_singleton_iff.mp hy']
      · intro r; exact (Algebra.commutes r γ).symm
      · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb]
      · intro a b _ _ ha hb
        calc
          γ * (a * b) = (γ * a) * b := (mul_assoc _ _ _).symm
          _ = (a * γ) * b := by rw [ha]
          _ = a * (γ * b) := mul_assoc _ _ _
          _ = a * (b * γ) := by rw [hb]
          _ = a * b * γ := (mul_assoc _ _ _).symm
    · intro r y _; exact Algebra.commutes r y
    · intro a b _ _ ha hb y hy; rw [add_mul, mul_add, ha y hy, hb y hy]
    · intro a b _ _ ha hb y hy
      calc
        a * b * y = a * (b * y) := mul_assoc _ _ _
        _ = a * (y * b) := by rw [hb y hy]
        _ = (a * y) * b := (mul_assoc _ _ _).symm
        _ = (y * a) * b := by rw [ha y hy]
        _ = y * (a * b) := mul_assoc _ _ _
  exact ⟨⟨fun a b ↦ Subtype.ext (hcomm a.1 a.2 b.1 b.2)⟩⟩

/-- In a finite-dimensional division algebra `D` over a field `K`, the subalgebra `K[γ]`
generated by any single element `γ : D` is a field. -/
theorem adjoinSingleton_isField (K : Type*) {D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] (γ : D) :
    IsField (Algebra.adjoin K ({γ} : Set D)) := by
  have hcomm := adjoinSingleton_isMulCommutative K γ
  have _ : FiniteDimensional K (Algebra.adjoin K ({γ} : Set D)) :=
    FiniteDimensional.of_injective (Algebra.adjoin K ({γ} : Set D)).val.toLinearMap
      Subtype.val_injective
  refine
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := fun a b ↦ hcomm.is_comm.comm a b
      mul_inv_cancel := fun {a} ha ↦ ?_ }
  let mulL : Algebra.adjoin K ({γ} : Set D) →ₗ[K] Algebra.adjoin K ({γ} : Set D) :=
    { toFun := fun b ↦ a * b
      map_add' := fun b c ↦ mul_add a b c
      map_smul' := fun r b ↦ by simp [Algebra.mul_smul_comm] }
  have hinj : Function.Injective mulL := by
    intro b₁ b₂ h
    have hval : (a : D) * (b₁ : D) = (a : D) * (b₂ : D) := congrArg Subtype.val h
    have ha0 : (a : D) ≠ 0 := fun h0 ↦ ha (Subtype.ext h0)
    exact Subtype.ext (mul_left_cancel₀ ha0 hval)
  have hsurj : Function.Surjective mulL := LinearMap.surjective_of_injective hinj
  exact hsurj 1

/-- The centralizer of a single element `γ` equals the centralizer of the subalgebra `K[γ]`
it generates. -/
theorem centralizer_singleton_eq_centralizer_adjoin (K : Type*) {D : Type*} [Field K] [Ring D]
    [Algebra K D] (γ : D) :
    Subalgebra.centralizer K ({γ} : Set D) =
      Subalgebra.centralizer K (Algebra.adjoin K ({γ} : Set D) : Set D) := by
  refine le_antisymm ?_ ?_
  · intro c hc
    rw [Subalgebra.mem_centralizer_iff] at hc ⊢
    have hle : Algebra.adjoin K ({γ} : Set D) ≤ Subalgebra.centralizer K ({c} : Set D) := by
      refine Algebra.adjoin_le ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact (Subalgebra.mem_centralizer_iff K).mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact (hc γ rfl).symm
    intro x hx
    exact ((Subalgebra.mem_centralizer_iff K).mp (hle hx) c rfl).symm
  · intro c hc
    rw [Subalgebra.mem_centralizer_iff] at hc ⊢
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hc γ (Algebra.subset_adjoin rfl)

/-- Every nonzero element of the centralizer `C_D(γ)` in a division ring `D` is a unit
in `C_D(γ)`. -/
theorem centralizer_singleton_isUnit_of_ne_zero (K : Type*) {D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] (γ : D)
    {c : Subalgebra.centralizer K ({γ} : Set D)} (hc : c ≠ 0) :
    IsUnit c := by
  have hc0 : (c : D) ≠ 0 := fun h0 ↦ hc (Subtype.ext h0)
  have hinv_mem : (c : D)⁻¹ ∈ Subalgebra.centralizer K ({γ} : Set D) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hcomm : γ * (c : D) = (c : D) * γ :=
      (Subalgebra.mem_centralizer_iff K).mp c.2 γ rfl
    calc
      γ * (c : D)⁻¹ = (c : D)⁻¹ * ((c : D) * γ) * (c : D)⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      _ = (c : D)⁻¹ * (γ * (c : D)) * (c : D)⁻¹ := by rw [hcomm]
      _ = (c : D)⁻¹ * γ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  refine isUnit_iff_exists.mpr ⟨⟨(c : D)⁻¹, hinv_mem⟩, ?_, ?_⟩
  · exact Subtype.ext (mul_inv_cancel₀ hc0)
  · exact Subtype.ext (inv_mul_cancel₀ hc0)

/-- The canonical division ring structure on the centralizer `C_D(γ)` of an element `γ`
in a division ring `D` over a field `K`. -/
@[instance_reducible]
noncomputable def centralizerSingletonDivisionRing (K : Type*) {D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] (γ : D) :
    DivisionRing (Subalgebra.centralizer K ({γ} : Set D)) :=
  { (inferInstance : Ring (Subalgebra.centralizer K ({γ} : Set D))) with
    inv := fun c ↦
      ⟨(c : D)⁻¹, by
        by_cases hc : (c : D) = 0
        · rw [hc, inv_zero]; exact zero_mem _
        · rw [Subalgebra.mem_centralizer_iff]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          have hcomm : γ * (c : D) = (c : D) * γ :=
            (Subalgebra.mem_centralizer_iff K).mp c.2 γ rfl
          calc
            γ * (c : D)⁻¹ = (c : D)⁻¹ * ((c : D) * γ) * (c : D)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            _ = (c : D)⁻¹ * (γ * (c : D)) * (c : D)⁻¹ := by rw [hcomm]
            _ = (c : D)⁻¹ * γ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    mul_inv_cancel := fun c hc ↦
      Subtype.ext (mul_inv_cancel₀ fun h0 ↦ hc (Subtype.ext h0))
    inv_zero := Subtype.ext inv_zero
    nnqsmul := _
    qsmul := _
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩ }

/-- The centralizer `C_D(γ)` of any element `γ` in a division ring `D` admits a
`DivisionRing` structure. -/
theorem centralizer_singleton_isDivisionRing (K : Type*) {D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] (γ : D) :
    Nonempty (DivisionRing (Subalgebra.centralizer K ({γ} : Set D))) :=
  ⟨centralizerSingletonDivisionRing K γ⟩

/-- The centralizer `C_D(γ)` of any element `γ` in a division ring `D` is a simple ring. -/
theorem centralizer_singleton_isSimpleRing (K : Type*) {D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] (γ : D) :
    IsSimpleRing (Subalgebra.centralizer K ({γ} : Set D)) := by
  let _ : DivisionRing (Subalgebra.centralizer K ({γ} : Set D)) :=
    centralizerSingletonDivisionRing K γ
  infer_instance

/-- In a finite-dimensional central division algebra `D` over `K`, the center of `C_D(γ)`
(viewed as a subalgebra of `D`) equals the single field extension `K[γ]`. -/
theorem center_centralizer_singleton (K : Type*) {D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] (γ : D) :
    (Subalgebra.center K (Subalgebra.centralizer K ({γ} : Set D))).map
        (Subalgebra.centralizer K ({γ} : Set D)).val =
      Algebra.adjoin K ({γ} : Set D) := by
  have hcomm : IsMulCommutative (Algebra.adjoin K ({γ} : Set D)) :=
    adjoinSingleton_isMulCommutative K γ
  have hfield : IsField (Algebra.adjoin K ({γ} : Set D)) := adjoinSingleton_isField K γ
  let _ : Field (Algebra.adjoin K ({γ} : Set D)) := hfield.toField
  have _ : IsSimpleRing (Algebra.adjoin K ({γ} : Set D)) := inferInstance
  have hcent :
      (Subalgebra.center K (Subalgebra.centralizer K
          (Algebra.adjoin K ({γ} : Set D) : Set D))).map
        (Subalgebra.centralizer K (Algebra.adjoin K ({γ} : Set D) : Set D)).val =
      (Subalgebra.center K (Algebra.adjoin K ({γ} : Set D))).map
        (Algebra.adjoin K ({γ} : Set D)).val :=
    Subalgebra.map_center_centralizer_val (Algebra.adjoin K ({γ} : Set D))
  have hmap_eq :
      (Subalgebra.center K (Algebra.adjoin K ({γ} : Set D))).map
        (Algebra.adjoin K ({γ} : Set D)).val = Algebra.adjoin K ({γ} : Set D) := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.2
    · intro hx
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      exact Subalgebra.mem_center_iff.mpr fun y ↦ hcomm.is_comm.comm y ⟨x, hx⟩
  rw [hmap_eq] at hcent
  rw [← hcent]
  have heq := centralizer_singleton_eq_centralizer_adjoin K γ
  exact congrArg (fun S : Subalgebra K D ↦ (Subalgebra.center K S).map S.val) heq

/-- In a finite-dimensional central division algebra `D` over `K`, the centralizer `C_D(K[γ])`
is a central algebra over the single field `K[γ]`. -/
theorem centralizer_singleton_isCentral_over_adjoin (K : Type*) {D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] (γ : D)
    [IsMulCommutative (Algebra.adjoin K ({γ} : Set D))] :
    Algebra.IsCentral (Algebra.adjoin K ({γ} : Set D))
      (Subalgebra.centralizer K (Algebra.adjoin K ({γ} : Set D) : Set D)) := by
  have hfield : IsField (Algebra.adjoin K ({γ} : Set D)) := adjoinSingleton_isField K γ
  let _ : Field (Algebra.adjoin K ({γ} : Set D)) := hfield.toField
  have _ : IsSimpleRing (Algebra.adjoin K ({γ} : Set D)) := inferInstance
  exact Subalgebra.isCentral_centralizer (Algebra.adjoin K ({γ} : Set D))

/-- Dimension identity for the single-element field extension and its centralizer in a
finite-dimensional central division algebra:
`[K[γ] : K] · dim_K C_D(γ) = (deg_K D)^2`. -/
theorem finrank_adjoin_mul_finrank_centralizer (K : Type*) {D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] (γ : D) :
    Module.finrank K (Algebra.adjoin K ({γ} : Set D)) *
      Module.finrank K (Subalgebra.centralizer K ({γ} : Set D)) =
    TauCeti.Algebra.deg K D ^ 2 := by
  rw [centralizer_singleton_eq_centralizer_adjoin K γ,
    TauCeti.finrank_mul_finrank_centralizer_of_isField (Algebra.adjoin K ({γ} : Set D))
      (adjoinSingleton_isField K γ),
    TauCeti.Algebra.deg_sq]

/-- For every element `γ` in a finite-dimensional central division algebra `D` over `K`, the
extension degree `[K[γ] : K]` divides the reduced degree `deg_K D`. -/
theorem finrank_adjoin_dvd_deg (K : Type*) {D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] (γ : D) :
    Module.finrank K (Algebra.adjoin K ({γ} : Set D)) ∣ TauCeti.Algebra.deg K D := by
  let L := Algebra.adjoin K ({γ} : Set D)
  let C := Subalgebra.centralizer K (L : Set D)
  have _ : IsMulCommutative L := adjoinSingleton_isMulCommutative K γ
  have hfield : IsField L := adjoinSingleton_isField K γ
  let _ : Field L := hfield.toField
  have _ : IsSimpleRing L := inferInstance
  have _ : Algebra.IsCentral L C := Subalgebra.isCentral_centralizer L
  have hCeq : Subalgebra.centralizer K ({γ} : Set D) = C :=
    centralizer_singleton_eq_centralizer_adjoin K γ
  have _ : IsSimpleRing C := by
    rw [← hCeq]
    exact centralizer_singleton_isSimpleRing K γ
  have _ : FiniteDimensional K C :=
    FiniteDimensional.of_injective C.val.toLinearMap Subtype.val_injective
  have _ : FiniteDimensional L C := Module.Finite.of_restrictScalars_finite K L C
  have hdegC : TauCeti.Algebra.deg L C ^ 2 = Module.finrank L C := TauCeti.Algebra.deg_sq L C
  have htower : Module.finrank K L * Module.finrank L C = Module.finrank K C :=
    Module.finrank_mul_finrank K L C
  have hprod : Module.finrank K L * Module.finrank K C = TauCeti.Algebra.deg K D ^ 2 := by
    rw [← hCeq]
    exact finrank_adjoin_mul_finrank_centralizer K γ
  have hsq : (Module.finrank K L * TauCeti.Algebra.deg L C) ^ 2 =
      TauCeti.Algebra.deg K D ^ 2 := by
    calc
      (Module.finrank K L * TauCeti.Algebra.deg L C) ^ 2
          = Module.finrank K L * (Module.finrank K L * TauCeti.Algebra.deg L C ^ 2) := by ring
      _ = Module.finrank K L * (Module.finrank K L * Module.finrank L C) := by rw [hdegC]
      _ = Module.finrank K L * Module.finrank K C := by rw [htower]
      _ = TauCeti.Algebra.deg K D ^ 2 := hprod
  refine ⟨TauCeti.Algebra.deg L C, ?_⟩
  exact (Nat.pow_left_injective two_ne_zero hsq).symm

end DivisionRigidity

/-! ### Section 2: Anisotropy modulo center (no proper parabolics) -/

section NoProperParabolics

/-- A division ring has no nontrivial idempotents: every idempotent is `0` or `1`. -/
theorem eq_zero_or_one_of_isIdempotentElem {D : Type*} [DivisionRing D] {e : D}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Every right `D`-submodule of a division ring `D` (modeled as a `Dᵐᵒᵖ`-submodule of `Dᵐᵒᵖ`)
is trivial (`⊥` or `⊤`). -/
theorem right_submodule_eq_bot_or_top {D : Type*} [DivisionRing D] (M : Submodule Dᵐᵒᵖ Dᵐᵒᵖ) :
    M = ⊥ ∨ M = ⊤ := by
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    intro x _
    have hne : ∃ m ∈ M, m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext y
      exact ⟨fun hy ↦ (Submodule.mem_bot Dᵐᵒᵖ).mpr (hall y hy),
        fun hy ↦ by rw [(Submodule.mem_bot Dᵐᵒᵖ).mp hy]; exact M.zero_mem⟩
    obtain ⟨m, hm, hm0⟩ := hne
    have hsmul : (x * m⁻¹) • m ∈ M := M.smul_mem (x * m⁻¹) hm
    have heq : (x * m⁻¹) • m = x := by
      change (x * m⁻¹) * m = x
      rw [mul_assoc, inv_mul_cancel₀ hm0, mul_one]
    rwa [heq] at hsmul

/-- In a division ring `D`, there is no nontrivial right direct-sum decomposition: if
`M ⊔ N = ⊤` and `M ⊓ N = ⊥` for right `D`-submodules `M` and `N`, then one summand is `⊥`
and the other is `⊤`. This reflects the absence of proper parabolic subgroups in `Dˣ`. -/
theorem no_nontrivial_right_direct_sum_decomposition {D : Type*} [DivisionRing D]
    (M N : Submodule Dᵐᵒᵖ Dᵐᵒᵖ) (hsup : M ⊔ N = ⊤) (hinf : M ⊓ N = ⊥) :
    (M = ⊥ ∧ N = ⊤) ∨ (M = ⊤ ∧ N = ⊥) := by
  rcases right_submodule_eq_bot_or_top M with rfl | rfl
  · left
    exact ⟨rfl, by simpa using hsup⟩
  · right
    exact ⟨rfl, by simpa using hinf⟩

end NoProperParabolics

/-! ### Section 3: Noether–Skolem conjugacy for subfields and iso-minimal-polynomial elements -/

section SkolemNoetherConjugacy

/-- **Skolem–Noether theorem for field embeddings into a central simple algebra.** Two
`K`-algebra homomorphisms `f g : L →ₐ[K] D` from a field `L` into a finite-dimensional
central simple `K`-algebra `D` are conjugate by a unit of `D`. -/
theorem skolemNoether_field_subalgebra (K : Type*) {L D : Type*} [Field K] [Field L]
    [Algebra K L] [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    [FiniteDimensional K D] (f g : L →ₐ[K] D) :
    ∃ u : Dˣ, ∀ x : L, g x = (u : D) * f x * (↑u⁻¹ : D) := by
  have hf : Function.Injective f := f.toRingHom.injective
  have _ : FiniteDimensional K L := FiniteDimensional.of_injective f.toLinearMap hf
  have _ : FiniteDimensional K Dᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : IsSimpleRing (L ⊗[K] Dᵐᵒᵖ) :=
    IsSimpleRing.tensorProduct_of_isCentral_right K L Dᵐᵒᵖ
  have hrank : Module.finrank K (TauCeti.Bimodule f) = Module.finrank K (TauCeti.Bimodule g) :=
    ((TauCeti.Bimodule.of f).symm.trans (TauCeti.Bimodule.of g)).finrank_eq
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := L ⊗[K] Dᵐᵒᵖ) K hrank
  set ψ : TauCeti.Bimodule f →ₗ[L ⊗[K] Dᵐᵒᵖ] TauCeti.Bimodule g := φ.toLinearMap with hψ
  have hψsurj : Function.Surjective ψ := by rw [hψ]; simpa using φ.surjective
  obtain ⟨v, huv⟩ := TauCeti.Bimodule.exists_symm_apply_one_mul_eq_one ψ (hψsurj _)
  have _ : IsArtinianRing D := IsArtinianRing.of_finite K D
  set u : D := (TauCeti.Bimodule.of g).symm (ψ (TauCeti.Bimodule.of f 1))
  have hUval : ((Units.mkOfMulEqOne u v huv : Dˣ) : D) = u := Units.val_mkOfMulEqOne huv
  have hUinv : (↑(Units.mkOfMulEqOne u v huv)⁻¹ : D) = v :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hUval]; exact huv)
  have hb : ∀ b : L, u * f b = g b * u :=
    TauCeti.Bimodule.symm_apply_one_mul_eq_mul_symm_apply_one ψ
  refine ⟨Units.mkOfMulEqOne u v huv, fun x ↦ ?_⟩
  rw [hUval, hUinv, hb x, mul_assoc, huv, mul_one]

/-- In a finite-dimensional central division algebra `D` over `K`, any two elements with the
same minimal polynomial over `K` are already rationally conjugate in `Dˣ`. -/
theorem exists_conj_of_minpoly_eq (K : Type*) {D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {γ₁ γ₂ : D}
    (h : minpoly K γ₁ = minpoly K γ₂) :
    ∃ u : Dˣ, (u : D) * γ₁ * (↑u⁻¹ : D) = γ₂ := by
  let L₁ := Algebra.adjoin K ({γ₁} : Set D)
  let L₂ := Algebra.adjoin K ({γ₂} : Set D)
  let _ : Field L₁ := (adjoinSingleton_isField K γ₁).toField
  let _ : Field L₂ := (adjoinSingleton_isField K γ₂).toField
  let γ₁' : L₁ := ⟨γ₁, Algebra.subset_adjoin rfl⟩
  let γ₂' : L₂ := ⟨γ₂, Algebra.subset_adjoin rfl⟩
  have hmin₁ : minpoly K γ₁ = minpoly K γ₁' :=
    minpoly.algHom_eq L₁.val Subtype.val_injective γ₁'
  have hmin₂ : minpoly K γ₂ = minpoly K γ₂' :=
    minpoly.algHom_eq L₂.val Subtype.val_injective γ₂'
  have hint : IsIntegral K γ₁' := Algebra.IsIntegral.isIntegral γ₁'
  have hirr : Irreducible (minpoly K γ₁) := by
    rw [hmin₁]
    exact minpoly.irreducible hint
  have _ : Fact (Irreducible (minpoly K γ₁)) := ⟨hirr⟩
  have haeval₁ : Polynomial.eval₂ (Algebra.ofId K L₁) γ₁' (minpoly K γ₁) = 0 := by
    rw [hmin₁]
    exact minpoly.aeval K γ₁'
  have haeval₂ : Polynomial.eval₂ (Algebra.ofId K L₂) γ₂' (minpoly K γ₁) = 0 := by
    rw [h, hmin₂]
    exact minpoly.aeval K γ₂'
  let f₁ : AdjoinRoot (minpoly K γ₁) →ₐ[K] D :=
    L₁.val.comp (AdjoinRoot.liftAlgHom (minpoly K γ₁) (Algebra.ofId K L₁) γ₁' haeval₁)
  let f₂ : AdjoinRoot (minpoly K γ₁) →ₐ[K] D :=
    L₂.val.comp (AdjoinRoot.liftAlgHom (minpoly K γ₁) (Algebra.ofId K L₂) γ₂' haeval₂)
  obtain ⟨u, hu⟩ := skolemNoether_field_subalgebra K f₁ f₂
  refine ⟨u, ?_⟩
  have hroot := hu (AdjoinRoot.root (minpoly K γ₁))
  simpa [f₁, f₂, γ₁', γ₂'] using hroot.symm

end SkolemNoetherConjugacy

/-! ### Section 4: Kottwitz obstruction group and simple endoscopic stabilization -/

section KottwitzEndoscopy

/-- The algebraic Kottwitz obstruction quotient `ZI ⧸ centerInclusion.range`, modeling the
character-group quotient `X*(Z(Î₀)^Γ) / X*(Z(Ĝ)^Γ)` associated with an inclusion of dual
centers. -/
abbrev KottwitzObstruction {ZG ZI : Type*} [AddCommGroup ZG] [AddCommGroup ZI]
    (centerInclusion : ZG →+ ZI) : Type _ :=
  ZI ⧸ centerInclusion.range

/-- When the center inclusion `ZG →+ ZI` is surjective (as holds at a division-algebra place
where `Z(Î₀,v₀)^{Γ_{v₀}} = Z(Ĝ)^Γ`), the Kottwitz obstruction group is a subsingleton. -/
theorem subsingleton_kottwitzObstruction_of_surjective {ZG ZI : Type*} [AddCommGroup ZG]
    [AddCommGroup ZI] {centerInclusion : ZG →+ ZI}
    (hsurj : Function.Surjective centerInclusion) :
    Subsingleton (KottwitzObstruction centerInclusion) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      rw [QuotientAddGroup.eq]
      obtain ⟨z, hz⟩ := hsurj (-x + y)
      exact ⟨z, hz⟩

/-- When the center inclusion is surjective, every character
`κ : Multiplicative (KottwitzObstruction centerInclusion) →* ℂˣ` is trivial (`κ = 1`). -/
theorem kottwitzChar_eq_one_of_surjective {ZG ZI : Type*} [AddCommGroup ZG] [AddCommGroup ZI]
    {centerInclusion : ZG →+ ZI} (hsurj : Function.Surjective centerInclusion)
    (κ : Multiplicative (KottwitzObstruction centerInclusion) →* ℂˣ) :
    κ = 1 := by
  have _ : Subsingleton (KottwitzObstruction centerInclusion) :=
    subsingleton_kottwitzObstruction_of_surjective hsurj
  apply MonoidHom.ext
  intro x
  have hx : x = 1 := Subsingleton.elim x 1
  rw [hx, map_one, MonoidHom.one_apply]

/-- Conversely, if the center inclusion is not surjective, then the Kottwitz obstruction group
is nontrivial. -/
theorem nontrivial_kottwitzObstruction_of_not_surjective {ZG ZI : Type*} [AddCommGroup ZG]
    [AddCommGroup ZI] {centerInclusion : ZG →+ ZI}
    (hnsurj : ¬ Function.Surjective centerInclusion) :
    Nontrivial (KottwitzObstruction centerInclusion) := by
  rw [Function.Surjective] at hnsurj
  push Not at hnsurj
  obtain ⟨y, hy⟩ := hnsurj
  refine ⟨⟨(y : KottwitzObstruction centerInclusion), 0, fun h ↦ ?_⟩⟩
  have hmem : y ∈ centerInclusion.range := (QuotientAddGroup.eq_zero_iff y).mp h
  obtain ⟨z, hz⟩ := hmem
  exact hy z hz

/-- The general endoscopic stabilization sum `∑ h : E, ι h * st h` over a finite set `E` of
elliptic endoscopic data, with Langlands–Kottwitz coefficients `ι` and stable distributions
`st`. -/
def endoscopicStabilizationSum {E : Type*} [Fintype E] (ι : E → ℂ) (st : E → ℂ) : ℂ :=
  ∑ h : E, ι h * st h

/-- Unfolding lemma for `endoscopicStabilizationSum`. -/
theorem endoscopicStabilizationSum_def {E : Type*} [Fintype E] (ι : E → ℂ) (st : E → ℂ) :
    endoscopicStabilizationSum ι st = ∑ h : E, ι h * st h := by
  rfl

/-- **Simple KHT stabilization collapse (vanishing proper endoscopic terms):** if the
principal endoscopic group `h₀` has coefficient `ι h₀ = 1` and every proper endoscopic
term `h ≠ h₀` satisfies `ι h * st h = 0`, then the stabilization sum equals `st h₀`. -/
theorem endoscopicStabilizationSum_eq_principal_of_vanish {E : Type*} [Fintype E]
    (ι st : E → ℂ) (h₀ : E) (hι : ι h₀ = 1) (hvan : ∀ h ≠ h₀, ι h * st h = 0) :
    endoscopicStabilizationSum ι st = st h₀ := by
  classical
  rw [endoscopicStabilizationSum_def, Finset.sum_eq_single h₀]
  · rw [hι, one_mul]
  · intro h _ hne
    exact hvan h hne
  · intro habs
    exact False.elim (habs (Finset.mem_univ h₀))

/-- **Simple KHT stabilization collapse (unique endoscopic datum):** when `E` has a unique
elliptic endoscopic datum (`[Unique E]`) with `ι default = 1`, the stabilization sum
collapses to `st default`. -/
@[simp]
theorem endoscopicStabilizationSum_unique {E : Type*} [Fintype E] [Unique E]
    (ι st : E → ℂ) (hι : ι default = 1) :
    endoscopicStabilizationSum ι st = st default :=
  endoscopicStabilizationSum_eq_principal_of_vanish ι st default hι
    fun h hne ↦ False.elim (hne (Subsingleton.elim h default))

/-- A `κ`-weighted orbital sum `∑ c : C, (κ c : ℂ) * orb c` over rational conjugacy classes
`C` inside a stable conjugacy class. -/
def kappaWeightedOrbitalSum {C : Type*} [Fintype C] (κ : C → ℂˣ) (orb : C → ℂ) : ℂ :=
  ∑ c : C, (κ c : ℂ) * orb c

/-- Unfolding lemma for `kappaWeightedOrbitalSum`. -/
theorem kappaWeightedOrbitalSum_def {C : Type*} [Fintype C] (κ : C → ℂˣ) (orb : C → ℂ) :
    kappaWeightedOrbitalSum κ orb = ∑ c : C, (κ c : ℂ) * orb c := by
  rfl

/-- When the weighting character `κ` is identically `1`, the `κ`-weighted orbital sum
coincides with the ordinary stable orbital sum `∑ c, orb c`. -/
theorem kappaWeightedOrbitalSum_eq_sum_of_eq_one {C : Type*} [Fintype C]
    (κ : C → ℂˣ) (orb : C → ℂ) (hκ : ∀ c, κ c = 1) :
    kappaWeightedOrbitalSum κ orb = ∑ c : C, orb c := by
  rw [kappaWeightedOrbitalSum_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hκ c, Units.val_one, one_mul]

/-- When the rational conjugacy classes inside a stable class form a `Subsingleton` (as
guaranteed by `exists_conj_of_minpoly_eq` at a division-algebra place) and `κ c₀ = 1`, the
`κ`-weighted orbital sum collapses to the single orbital integral `orb c₀`. -/
theorem kappaWeightedOrbitalSum_eq_stable_of_subsingleton {C : Type*} [Fintype C]
    [Subsingleton C] (κ : C → ℂˣ) (orb : C → ℂ) (c₀ : C) (hκ : κ c₀ = 1) :
    kappaWeightedOrbitalSum κ orb = orb c₀ := by
  classical
  rw [kappaWeightedOrbitalSum_def, Finset.sum_eq_single c₀]
  · rw [hκ, Units.val_one, one_mul]
  · intro c _ hne
    exact False.elim (hne (Subsingleton.elim c c₀))
  · intro habs
    exact False.elim (habs (Finset.mem_univ c₀))

/-- When `κ` factors through a `KottwitzObstruction` with surjective center inclusion, the
resulting `κ`-weighted orbital sum collapses to the stable orbital sum. -/
theorem kappaWeightedOrbitalSum_eq_stable_of_surjective {ZG ZI C : Type*}
    [AddCommGroup ZG] [AddCommGroup ZI] [Fintype C]
    {centerInclusion : ZG →+ ZI} (hsurj : Function.Surjective centerInclusion)
    (inv : C → KottwitzObstruction centerInclusion)
    (κ : Multiplicative (KottwitzObstruction centerInclusion) →* ℂˣ)
    (orb : C → ℂ) :
    kappaWeightedOrbitalSum (fun c ↦ κ (Multiplicative.ofAdd (inv c))) orb =
      ∑ c : C, orb c := by
  refine kappaWeightedOrbitalSum_eq_sum_of_eq_one _ orb fun c ↦ ?_
  rw [kottwitzChar_eq_one_of_surjective hsurj κ, MonoidHom.one_apply]

/-- **Compact-quotient simple Arthur–Selberg trace reduction:** when the hyperbolic
(non-elliptic) geometric side vanishes (`I_hyp = 0`, absence of proper parabolics) and the
continuous spectral side vanishes (`T_cont = 0`, compactness of the automorphic quotient),
the trace identity `I_ell + I_hyp = T_disc + T_cont` reduces to `I_ell = T_disc`. -/
theorem simple_trace_formula_elliptic_eq_discrete {I_ell I_hyp T_disc T_cont : ℂ}
    (htrace : I_ell + I_hyp = T_disc + T_cont) (hhyp : I_hyp = 0) (hcont : T_cont = 0) :
    I_ell = T_disc := by
  simpa [hhyp, hcont] using htrace

/-- **Stabilized simple KHT trace identity:** combining compact-quotient trace reduction
with endoscopic stabilization collapse yields `T_disc = st h₀`. -/
theorem simple_stabilized_trace_identity {E : Type*} [Fintype E]
    {I_ell I_hyp T_disc T_cont : ℂ} (ι st : E → ℂ) (h₀ : E)
    (htrace : I_ell + I_hyp = T_disc + T_cont) (hhyp : I_hyp = 0) (hcont : T_cont = 0)
    (hstab : I_ell = endoscopicStabilizationSum ι st) (hι : ι h₀ = 1)
    (hvan : ∀ h ≠ h₀, ι h * st h = 0) :
    T_disc = st h₀ := by
  have hell : I_ell = T_disc :=
    simple_trace_formula_elliptic_eq_discrete htrace hhyp hcont
  rw [← hell, hstab]
  exact endoscopicStabilizationSum_eq_principal_of_vanish ι st h₀ hι hvan

end KottwitzEndoscopy

/-! ### Section 5: Instantiated positive and negative sharpness witnesses -/

section Witnesses

/-- The imaginary unit `i = ⟨0, 1, 0, 0⟩` in Hamilton's real quaternions `ℍ[ℝ]`. -/
def witnessQuatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The imaginary unit `j = ⟨0, 0, 1, 0⟩` in Hamilton's real quaternions `ℍ[ℝ]`. -/
def witnessQuatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Unfolding lemma for `witnessQuatI`. -/
theorem witnessQuatI_def : witnessQuatI = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by rfl

/-- Unfolding lemma for `witnessQuatJ`. -/
theorem witnessQuatJ_def : witnessQuatJ = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by rfl

private theorem quatI_sq : witnessQuatI ^ 2 = (-1 : ℍ[ℝ]) := by
  rw [sq, witnessQuatI_def]
  ext <;> simp

private theorem quatJ_sq : witnessQuatJ ^ 2 = (-1 : ℍ[ℝ]) := by
  rw [sq, witnessQuatJ_def]
  ext <;> simp

/-- Hamilton's real quaternion algebra `ℍ[ℝ]` has reduced degree `2` over `ℝ`. -/
theorem deg_real_quaternion : TauCeti.Algebra.deg ℝ ℍ[ℝ] = 2 := by
  apply TauCeti.Algebra.deg_eq_of_finrank_eq_sq
  rw [QuaternionAlgebra.finrank_eq_four]
  norm_num

/-- The subalgebra `ℝ[i] ⊆ ℍ[ℝ]` is a field. -/
theorem adjoin_quatI_isField : IsField (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) :=
  adjoinSingleton_isField ℝ witnessQuatI

private theorem irreducible_X_sq_add_one_real :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
    compute_degree!
  have hne : (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hpq; exact hne hpq
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpq; exact hne hpq
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hpdeg : p.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hp0, hpdeg]; rfl)
    · by_cases hqdeg : q.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hq0, hqdeg]; rfl)
      · have hp1 : p.natDegree = 1 := by omega
        have hlc : p.coeff 1 ≠ 0 := by
          rw [← hp1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        let r : ℝ := -(p.coeff 0) / (p.coeff 1)
        have hpeval : p.eval r = 0 := by
          have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
            Polynomial.eq_X_add_C_of_degree_le_one
              (by rw [Polynomial.degree_eq_natDegree hp0, hp1]; rfl)
          rw [hp_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp [hlc]
          ring
        have heval := congrArg (Polynomial.eval r) hpq
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_mul, hpeval, zero_mul] at heval
        nlinarith [sq_nonneg r]

/-- The minimal polynomial of `i ∈ ℍ[ℝ]` over `ℝ` is `X^2 + 1`. -/
theorem minpoly_quatI : minpoly ℝ witnessQuatI = Polynomial.X ^ 2 + 1 := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_real ?_ ?_).symm
  · simp [Polynomial.aeval_def, quatI_sq]
  · exact Polynomial.monic_X_pow_add_C 1 (by decide)

/-- The minimal polynomial of `j ∈ ℍ[ℝ]` over `ℝ` is `X^2 + 1`. -/
theorem minpoly_quatJ : minpoly ℝ witnessQuatJ = Polynomial.X ^ 2 + 1 := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_real ?_ ?_).symm
  · simp [Polynomial.aeval_def, quatJ_sq]
  · exact Polynomial.monic_X_pow_add_C 1 (by decide)

/-- The subfield `ℝ[i] ⊆ ℍ[ℝ]` has `ℝ`-dimension `2`. -/
theorem finrank_adjoin_quatI :
    Module.finrank ℝ (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) = 2 := by
  have hdvd : Module.finrank ℝ (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) ∣ 2 := by
    simpa [deg_real_quaternion] using finrank_adjoin_dvd_deg ℝ witnessQuatI
  have hpos : 0 < Module.finrank ℝ (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) :=
    Module.finrank_pos
  have hne1 : Module.finrank ℝ (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) ≠ 1 := by
    intro h1
    have hle : Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ]) ≤ (⊥ : Subalgebra ℝ ℍ[ℝ]) := by
      have hbot_le : (⊥ : Subalgebra ℝ ℍ[ℝ]) ≤ Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ]) :=
        bot_le
      have hbot_dim : Module.finrank ℝ (⊥ : Subalgebra ℝ ℍ[ℝ]) = 1 :=
        Subalgebra.finrank_bot
      have heq := Subalgebra.eq_of_le_of_finrank_eq hbot_le (by rw [hbot_dim, h1])
      exact heq.ge
    have hmem : witnessQuatI ∈ (⊥ : Subalgebra ℝ ℍ[ℝ]) := hle (Algebra.subset_adjoin rfl)
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
    have him := congrArg QuaternionAlgebra.imI hr
    simp [witnessQuatI_def] at him
  have hle2 : Module.finrank ℝ (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) ≤ 2 :=
    Nat.le_of_dvd (by decide) hdvd
  omega

/-- The centralizer `C_{ℍ[ℝ]}(i)` has `ℝ`-dimension `2`. -/
theorem finrank_centralizer_quatI :
    Module.finrank ℝ (Subalgebra.centralizer ℝ ({witnessQuatI} : Set ℍ[ℝ])) = 2 := by
  have h := finrank_adjoin_mul_finrank_centralizer ℝ witnessQuatI
  rw [finrank_adjoin_quatI, deg_real_quaternion] at h
  omega

/-- On `ℍ[ℝ]`, `[ℝ[i] : ℝ]` divides `deg_ℝ ℍ[ℝ] = 2`. -/
theorem finrank_adjoin_quatI_dvd_deg :
    Module.finrank ℝ (Algebra.adjoin ℝ ({witnessQuatI} : Set ℍ[ℝ])) ∣
      TauCeti.Algebra.deg ℝ ℍ[ℝ] :=
  finrank_adjoin_dvd_deg ℝ witnessQuatI

/-- Positive witness of Noether–Skolem conjugacy on `ℍ[ℝ]`: `i` and `j` have the same minimal
polynomial `X^2 + 1` and are conjugate in `ℍ[ℝ]ˣ`. -/
theorem exists_conj_quatI_quatJ :
    ∃ u : ℍ[ℝ]ˣ, (u : ℍ[ℝ]) * witnessQuatI * (↑u⁻¹ : ℍ[ℝ]) = witnessQuatJ :=
  exists_conj_of_minpoly_eq ℝ (minpoly_quatI.trans minpoly_quatJ.symm)

/-- Explicit conjugator witness in `ℍ[ℝ]ˣ`: `u = i + j` conjugates `i` to `j`. -/
theorem explicit_conj_quatI_quatJ :
    let u : ℍ[ℝ] := witnessQuatI + witnessQuatJ
    u ≠ 0 ∧ u * witnessQuatI * u⁻¹ = witnessQuatJ := by
  intro u
  have hu0 : u ≠ 0 := by
    intro h0
    have hi := congrArg QuaternionAlgebra.imI h0
    simp [u, witnessQuatI_def, witnessQuatJ_def] at hi
  refine ⟨hu0, ?_⟩
  have hmul : u * witnessQuatI = witnessQuatJ * u := by
    ext <;> simp [u, witnessQuatI_def, witnessQuatJ_def]
  rw [hmul, mul_assoc, mul_inv_cancel₀ hu0, mul_one]

/-- The nontrivial idempotent `e = !![1, 0; 0, 0]` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def matTwoIdempotent : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Unfolding lemma for `matTwoIdempotent`. -/
theorem matTwoIdempotent_def : matTwoIdempotent = !![(1 : ℝ), 0; 0, 0] := by rfl

/-- `matTwoIdempotent` is an idempotent in `M₂(ℝ)`. -/
theorem matTwoIdempotent_isIdempotentElem : IsIdempotentElem matTwoIdempotent := by
  rw [IsIdempotentElem, matTwoIdempotent_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `matTwoIdempotent` is nonzero. -/
theorem matTwoIdempotent_ne_zero : matTwoIdempotent ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [matTwoIdempotent_def] at h00

/-- `matTwoIdempotent` is not the identity matrix. -/
theorem matTwoIdempotent_ne_one : matTwoIdempotent ≠ 1 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [matTwoIdempotent_def] at h11

/-- Negative sharpness witness: in the split central simple algebra `M₂(ℝ)` (not a division
ring), the subalgebra `ℝ[e]` generated by `e = !![1, 0; 0, 0]` is not a field. -/
theorem not_isField_adjoin_matTwoIdempotent :
    ¬ IsField (Algebra.adjoin ℝ ({matTwoIdempotent} : Set (Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hf
  let e' : Algebra.adjoin ℝ ({matTwoIdempotent} : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨matTwoIdempotent, Algebra.subset_adjoin rfl⟩
  have he'0 : e' ≠ 0 := fun h ↦ matTwoIdempotent_ne_zero (congrArg Subtype.val h)
  obtain ⟨inv_e, hinv⟩ := hf.mul_inv_cancel he'0
  have hzero : e' * (1 - e') = 0 := by
    apply Subtype.ext
    change matTwoIdempotent * (1 - matTwoIdempotent) = 0
    rw [mul_sub, mul_one, matTwoIdempotent_isIdempotentElem.eq, sub_self]
  have h1e : (1 - e') = 0 := by
    calc
      1 - e' = (inv_e * e') * (1 - e') := by rw [hf.mul_comm inv_e e', hinv, one_mul]
      _ = inv_e * (e' * (1 - e')) := mul_assoc _ _ _
      _ = 0 := by rw [hzero, mul_zero]
  have he1 : e' = 1 := (sub_eq_zero.mp h1e).symm
  exact matTwoIdempotent_ne_one (congrArg Subtype.val he1)

/-- Trivial (single-block) Kottwitz obstruction witness: for the surjective identity inclusion
`id : ℤ →+ ℤ`, `KottwitzObstruction` is a subsingleton. -/
theorem subsingleton_kottwitzObstruction_id_int :
    Subsingleton (KottwitzObstruction (AddMonoidHom.id ℤ)) :=
  subsingleton_kottwitzObstruction_of_surjective Function.surjective_id

/-- Trivial (single-block) character witness: every endoscopic character on
`KottwitzObstruction (AddMonoidHom.id ℤ)` is trivial. -/
theorem kottwitzChar_eq_one_id_int
    (κ : Multiplicative (KottwitzObstruction (AddMonoidHom.id ℤ)) →* ℂˣ) :
    κ = 1 :=
  kottwitzChar_eq_one_of_surjective Function.surjective_id κ

/-- Multiplication by `2` on `ℤ`, modeling a proper-block (non-surjective) dual center
inclusion. -/
def doubleIntHom : ℤ →+ ℤ := (2 : ℤ) • AddMonoidHom.id ℤ

/-- Application formula for `doubleIntHom`. -/
@[simp]
theorem doubleIntHom_apply (n : ℤ) : doubleIntHom n = 2 * n := by
  simp [doubleIntHom]

/-- Nontrivial (proper-block) Kottwitz obstruction witness: for `doubleIntHom`,
`KottwitzObstruction doubleIntHom` is nontrivial. -/
theorem nontrivial_kottwitzObstruction_doubleInt :
    Nontrivial (KottwitzObstruction doubleIntHom) := by
  refine nontrivial_kottwitzObstruction_of_not_surjective fun hsurj ↦ ?_
  obtain ⟨n, hn⟩ := hsurj 1
  simp only [doubleIntHom_apply] at hn
  omega

/-- Explicit order-2 nontrivial endoscopic character `κ ≠ 1` on
`KottwitzObstruction doubleIntHom`. -/
theorem exists_order_two_kottwitzChar_doubleInt :
    ∃ κ : Multiplicative (KottwitzObstruction doubleIntHom) →* ℂˣ,
      κ ≠ 1 ∧ κ ^ 2 = 1 := by
  have hneg1sq : (-1 : ℂˣ) ^ (2 : ℤ) = 1 := by
    ext
    norm_num
  let raw : ℤ →+ Additive ℂˣ :=
    { toFun := fun n ↦ Additive.ofMul ((-1 : ℂˣ) ^ n)
      map_zero' := by simp [ofMul_one]
      map_add' := fun a b ↦ by simp [zpow_add, ofMul_mul] }
  have hker : ∀ x ∈ doubleIntHom.range, raw x = 0 := by
    rintro x ⟨n, rfl⟩
    change Additive.ofMul ((-1 : ℂˣ) ^ (doubleIntHom n)) = 0
    rw [doubleIntHom_apply, zpow_mul, hneg1sq, one_zpow]
    rfl
  let q : KottwitzObstruction doubleIntHom →+ Additive ℂˣ :=
    QuotientAddGroup.lift doubleIntHom.range raw hker
  let κ : Multiplicative (KottwitzObstruction doubleIntHom) →* ℂˣ :=
    { toFun := fun x ↦ Additive.toMul (q (Multiplicative.toAdd x))
      map_one' := by simp [toMul_zero]
      map_mul' := fun a b ↦ by simp [map_add, toMul_add] }
  refine ⟨κ, ?_, ?_⟩
  · intro h1
    have hval := congrArg (fun f : Multiplicative (KottwitzObstruction doubleIntHom) →* ℂˣ ↦
      (f (Multiplicative.ofAdd ((1 : ℤ) : KottwitzObstruction doubleIntHom)) : ℂ)) h1
    change (((-1 : ℂˣ) ^ (1 : ℤ) : ℂˣ) : ℂ) = 1 at hval
    norm_num at hval
  · apply MonoidHom.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd a =>
      induction a using QuotientAddGroup.induction_on with
      | H n =>
        rw [sq, MonoidHom.mul_apply, MonoidHom.one_apply]
        change ((-1 : ℂˣ) ^ n) * ((-1 : ℂˣ) ^ n) = 1
        rw [← zpow_add, ← two_mul, zpow_mul, hneg1sq, one_zpow]

end Witnesses

end PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual
