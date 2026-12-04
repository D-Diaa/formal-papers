/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.PseudoHSpace.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Restriction of Pseudo-$H$-Spaces, Rings, and Algebras

Closed-subspace and closed-subalgebra restriction infrastructure for `PaperLib.PseudoInnerFamily`,
`PaperLib.IsPseudoHSpace`, `PaperLib.IsPseudoHRing`, and `PaperLib.IsPseudoHAlgebra`:

1. **Restricted pseudo-inner-product families** (`PaperLib.PseudoInnerFamily.restrict`): pullback
   of a `PseudoInnerFamily 𝕜 E ι` along the inclusion of any `AddSubgroupClass`/`SMulMemClass`
   subobject `S` of `E` (including `Submodule 𝕜 E` and `NonUnitalSubalgebra 𝕜 E`), with
   `@[simp]` inner-product formula (`restrict_inner`), seminorm formula
   (`restrict_seminorm_apply`), and `PseudoInnerFamily.withSeminorms_restrict`.
2. **Inheritance by closed subspaces and subalgebras**:
   - `IsPseudoHSpace.restrict`: every closed submodule-like subobject `S` of a pseudo-$H$-space is
     again a pseudo-$H$-space under `F.restrict S`.
   - `IsPseudoHRing.restrict` / `IsPseudoHRing.restrict_submodule`: every closed
     `NonUnitalSubalgebra` (or closed submodule closed under multiplication via Mathlib's
     `Submodule.toNonUnitalSubalgebra`) of a pseudo-$H$-ring is again a pseudo-$H$-ring.
   - `IsPseudoHAlgebra.restrict` / `IsPseudoHAlgebra.restrict_submodule`: every closed
     `NonUnitalSubalgebra` (or closed multiplication-closed submodule) of a pseudo-$H$-algebra is
     again a pseudo-$H$-algebra.
3. **Concrete restriction witnesses**: restricting the Hilbert space `EuclideanSpace ℝ (Fin 2)` to
   a proper nontrivial closed 1-dimensional subspace, and restricting a two-inner-product
   pseudo-$H$-algebra on `Fin 2 → ℝ` to a proper nontrivial closed non-unital subalgebra.

## Main definitions

- `PaperLib.PseudoInnerFamily.restrict`: pullback of a `PseudoInnerFamily` to a submodule-like
  subobject `S`.

## Main results

- `PaperLib.PseudoInnerFamily.restrict_inner`,
  `PaperLib.PseudoInnerFamily.restrict_seminorm_apply`,
  `PaperLib.PseudoInnerFamily.restrict_isOrtho_iff`,
  `PaperLib.PseudoInnerFamily.restrict_submoduleIsOrtho_iff`,
  `PaperLib.PseudoInnerFamily.restrict_orthogonal_eq_comap`,
  `PaperLib.PseudoInnerFamily.withSeminorms_restrict`: orthogonality and subspace-topology
  compatibility under restriction.
- `PaperLib.IsPseudoHSpace.restrict`, `PaperLib.IsPseudoHRing.restrict`,
  `PaperLib.IsPseudoHRing.restrict_submodule`, `PaperLib.IsPseudoHAlgebra.restrict`,
  `PaperLib.IsPseudoHAlgebra.restrict_submodule`: closed subspace and subalgebra inheritance.
- `PaperLib.PseudoInnerFamily.exists_closed_submodule_restrict_isPseudoHSpace`,
  `PaperLib.PseudoInnerFamily.exists_closed_subalgebra_restrict_isPseudoHAlgebra`: concrete
  finite-dimensional restriction witnesses.

## References

- P. P. Saworotnow, *A generalized Hilbert space*, Duke Math. J. **35** (1968), 191--197,
  DOI `10.1215/s0012-7094-68-03520-5`.
- P. P. Saworotnow, *On continuity of multiplication in a complemented algebra*, Pacific J. Math.
  **14** (1964), 1399--1403, DOI `10.2140/pjm.1964.14.1399`.
- R. M. Loynes, *Linear operators in VH-spaces*, Trans. Amer. Math. Soc. **116** (1965), 167--180,
  DOI `10.1090/s0002-9947-1965-0192359-1`.
- H. H. Schaefer and M. P. H. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999,
  DOI `10.1007/978-1-4612-1468-7`.
- P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Springer, 1993, DOI `10.1007/bfb0084355`.
-/

public section

open Filter Set Topology

namespace PaperLib

namespace PseudoInnerFamily

section Restrict

variable {𝕜 E ι T : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [SetLike T E] [AddSubgroupClass T E] [SMulMemClass T 𝕜 E]

/-- Restriction of a `PseudoInnerFamily` on `E` to an additive `𝕜`-submodule-like subobject `S`
(such as a `Submodule 𝕜 E` or `NonUnitalSubalgebra 𝕜 E`). -/
def restrict (F : PseudoInnerFamily 𝕜 E ι) (S : T) : PseudoInnerFamily 𝕜 S ι where
  form α :=
    { inner x y := F.inner α x.1 y.1
      conj_inner_symm x y := F.inner_conj_symm α x.1 y.1
      re_inner_nonneg x := F.re_inner_self_nonneg α x.1
      add_left x y z := F.inner_add_left α x.1 y.1 z.1
      smul_left x y c := F.inner_smul_left α c x.1 y.1 }

/-- Definitional unfolding of `PseudoInnerFamily.restrict`. -/
theorem restrict_def (F : PseudoInnerFamily 𝕜 E ι) (S : T) :
    F.restrict S =
      { form := fun α ↦
          { inner x y := F.inner α x.1 y.1
            conj_inner_symm x y := F.inner_conj_symm α x.1 y.1
            re_inner_nonneg x := F.re_inner_self_nonneg α x.1
            add_left x y z := F.inner_add_left α x.1 y.1 z.1
            smul_left x y c := F.inner_smul_left α c x.1 y.1 } } := by rfl

@[simp, grind =]
theorem restrict_inner (F : PseudoInnerFamily 𝕜 E ι) (S : T) (α : ι) (x y : S) :
    (F.restrict S).inner α x y = F.inner α x.1 y.1 := by
  rw [inner_def]
  rfl

@[grind =]
theorem restrict_seminorm_apply (F : PseudoInnerFamily 𝕜 E ι) (S : T) (α : ι) (x : S) :
    (F.restrict S).seminorm α x = F.seminorm α x.1 := by
  rw [seminorm_apply, seminorm_apply, restrict_inner]

@[grind =]
theorem restrict_isOrtho_iff (F : PseudoInnerFamily 𝕜 E ι) (S : T) (x y : S) :
    (F.restrict S).IsOrtho x y ↔ F.IsOrtho x.1 y.1 := by
  simp only [isOrtho_iff, restrict_inner]

/-- Submodule orthogonality in `F.restrict S` is equivalent to submodule orthogonality of the
embedded images in `E`. -/
theorem restrict_submoduleIsOrtho_iff (F : PseudoInnerFamily 𝕜 E ι) (S : T)
    (A B : Submodule 𝕜 S) :
    (F.restrict S).SubmoduleIsOrtho A B ↔
      F.SubmoduleIsOrtho (A.map (SMulMemClass.subtype S))
        (B.map (SMulMemClass.subtype S)) := by
  simp only [submoduleIsOrtho_iff, Submodule.mem_map, SMulMemClass.subtype_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, restrict_isOrtho_iff]

/-- The orthogonal complement in `F.restrict S` is the pullback of the orthogonal complement in
`E` along the subtype inclusion `S →ₗ[𝕜] E`. -/
theorem restrict_orthogonal_eq_comap (F : PseudoInnerFamily 𝕜 E ι) (S : T) (U : Set S) :
    (F.restrict S).orthogonal U =
      (F.orthogonal (Subtype.val '' U)).comap (SMulMemClass.subtype S) := by
  ext x
  simp [mem_orthogonal_iff, restrict_isOrtho_iff]

/-- The subspace topology on `S` is generated by the restricted seminorm family
`(F.restrict S).seminorm` whenever the topology on `E` is generated by `F.seminorm`. -/
theorem withSeminorms_restrict [TopologicalSpace E] (F : PseudoInnerFamily 𝕜 E ι)
    (hF : WithSeminorms F.seminorm) (S : T) :
    WithSeminorms (F.restrict S).seminorm := by
  let f : S →ₗ[𝕜] E := SMulMemClass.subtype S
  have hcomp : SeminormFamily.comp F.seminorm f = (F.restrict S).seminorm := by
    ext α x
    exact (F.restrict_seminorm_apply S α x).symm
  rw [← hcomp]
  exact Topology.IsInducing.withSeminorms hF .subtypeVal

end Restrict

end PseudoInnerFamily

section Classes

/-- A closed submodule (or closed additive `𝕜`-subobject) of a pseudo-$H$-space is a
pseudo-$H$-space under the restricted pseudo-inner-product family `F.restrict S`. -/
theorem IsPseudoHSpace.restrict {𝕜 E ι T : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [SetLike T E] [AddSubgroupClass T E] [SMulMemClass T 𝕜 E]
    {F : PseudoInnerFamily 𝕜 E ι} [hF : IsPseudoHSpace F] {S : T}
    (hS : IsClosed (S : Set E)) :
    IsPseudoHSpace (F.restrict S) where
  withSeminorms := F.withSeminorms_restrict hF.withSeminorms S
  t2Space := by have := hF.t2Space; exact inferInstance
  completeSpace := by have := hF.completeSpace; exact hS.completeSpace_coe

/-- A closed non-unital subalgebra of a pseudo-$H$-ring is a pseudo-$H$-ring under the
restricted pseudo-inner-product family `F.restrict S`. -/
theorem IsPseudoHRing.restrict {𝕜 E ι : Type*} [RCLike 𝕜] [NonUnitalRing E] [Module 𝕜 E]
    [UniformSpace E] {F : PseudoInnerFamily 𝕜 E ι} [hF : IsPseudoHRing F]
    {S : NonUnitalSubalgebra 𝕜 E} (hS : IsClosed (S : Set E)) :
    IsPseudoHRing (F.restrict S) where
  toIsPseudoHSpace := IsPseudoHSpace.restrict hS
  separatelyContinuousMul := by
    have := hF.separatelyContinuousMul
    exact
      { continuous_const_mul := fun {a} ↦
          continuous_induced_rng.2 ((continuous_const_mul a.1).comp continuous_subtype_val)
        continuous_mul_const := fun {a} ↦
          continuous_induced_rng.2 ((continuous_mul_const a.1).comp continuous_subtype_val) }

/-- A closed `𝕜`-submodule of a pseudo-$H$-ring that is closed under multiplication is a
pseudo-$H$-ring via Mathlib's `Submodule.toNonUnitalSubalgebra`. -/
theorem IsPseudoHRing.restrict_submodule {𝕜 E ι : Type*} [RCLike 𝕜] [NonUnitalRing E]
    [Module 𝕜 E] [UniformSpace E] {F : PseudoInnerFamily 𝕜 E ι} [IsPseudoHRing F]
    {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E))
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    IsPseudoHRing (F.restrict (S.toNonUnitalSubalgebra fun x y hx hy ↦ hmul x hx y hy)) :=
  IsPseudoHRing.restrict (S := S.toNonUnitalSubalgebra fun x y hx hy ↦ hmul x hx y hy) hS

/-- A closed non-unital subalgebra of a pseudo-$H$-algebra is a pseudo-$H$-algebra under the
restricted pseudo-inner-product family `F.restrict S`. -/
theorem IsPseudoHAlgebra.restrict {𝕜 E ι : Type*} [RCLike 𝕜] [NonUnitalRing E] [Module 𝕜 E]
    [UniformSpace E] {F : PseudoInnerFamily 𝕜 E ι} [hF : IsPseudoHAlgebra F]
    {S : NonUnitalSubalgebra 𝕜 E} (hS : IsClosed (S : Set E)) :
    IsPseudoHAlgebra (F.restrict S) where
  toIsPseudoHRing := IsPseudoHRing.restrict hS
  isScalarTower := by have := hF.isScalarTower; infer_instance
  smulCommClass := by have := hF.smulCommClass; infer_instance

/-- A closed `𝕜`-submodule of a pseudo-$H$-algebra that is closed under multiplication is a
pseudo-$H$-algebra via Mathlib's `Submodule.toNonUnitalSubalgebra`. -/
theorem IsPseudoHAlgebra.restrict_submodule {𝕜 E ι : Type*} [RCLike 𝕜] [NonUnitalRing E]
    [Module 𝕜 E] [UniformSpace E] {F : PseudoInnerFamily 𝕜 E ι} [IsPseudoHAlgebra F]
    {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E))
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    IsPseudoHAlgebra (F.restrict (S.toNonUnitalSubalgebra fun x y hx hy ↦ hmul x hx y hy)) :=
  IsPseudoHAlgebra.restrict (S := S.toNonUnitalSubalgebra fun x y hx hy ↦ hmul x hx y hy) hS

end Classes

namespace PseudoInnerFamily

section Witnesses

/-- Concrete closed-subspace restriction witness: restricting the Hilbert pseudo-$H$-space
`EuclideanSpace ℝ (Fin 2)` to the proper nontrivial closed subspace `ℝ e₀` yields a nontrivial
pseudo-$H$-space. -/
theorem exists_closed_submodule_restrict_isPseudoHSpace :
    ∃ (F : PseudoInnerFamily ℝ (EuclideanSpace ℝ (Fin 2)) Unit)
      (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      IsPseudoHSpace F ∧ IsClosed (W : Set (EuclideanSpace ℝ (Fin 2))) ∧
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ Nontrivial W ∧ IsPseudoHSpace (F.restrict W) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    rw [he₀_0] at h0
    norm_num at h0
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have he₀_mem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton e₀)
    exact he₀_ne ((Submodule.mem_bot ℝ).mp he₀_mem)
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have he₁_mem : e₁ ∈ W := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at he₁_mem
    obtain ⟨c, hc⟩ := he₁_mem
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
    change c * e₀ 0 = e₁ 0 at h0
    change c * e₀ 1 = e₁ 1 at h1
    rw [he₀_0, he₁_0] at h0
    rw [he₀_1, he₁_1] at h1
    linarith
  have hW_nontriv : Nontrivial W :=
    ⟨⟨⟨e₀, Submodule.subset_span (Set.mem_singleton e₀)⟩, 0,
      fun h ↦ he₀_ne (congrArg Subtype.val h)⟩⟩
  have hF : IsPseudoHSpace (ofHilbert ℝ (EuclideanSpace ℝ (Fin 2))) :=
    isPseudoHSpace_ofHilbert ℝ (EuclideanSpace ℝ (Fin 2))
  have hW_closed : IsClosed (W : Set (EuclideanSpace ℝ (Fin 2))) := W.isClosed_of_finiteDimensional
  exact ⟨ofHilbert ℝ (EuclideanSpace ℝ (Fin 2)), W, hF, hW_closed, hW_ne_bot, hW_ne_top,
    hW_nontriv, IsPseudoHSpace.restrict hW_closed⟩

@[instance_reducible]
private noncomputable def finTwoAlgCore0 :
    PreInnerProductSpace.Core ℝ (Fin 2 → ℝ) where
  inner x y := x 0 * y 0 + x 1 * y 1
  conj_inner_symm x y := by simp [mul_comm]
  re_inner_nonneg x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  add_left x y z := by simp only [Pi.add_apply]; ring
  smul_left x y r := by
    simp only [Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]; ring

@[instance_reducible]
private noncomputable def finTwoAlgCore1 :
    PreInnerProductSpace.Core ℝ (Fin 2 → ℝ) where
  inner x y := 2 * (x 0 + x 1) * (y 0 + y 1) + x 1 * y 1
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    ring
  re_inner_nonneg x := by
    refine add_nonneg ?_ (mul_self_nonneg _)
    nlinarith [mul_self_nonneg (x 0 + x 1)]
  add_left x y z := by simp only [Pi.add_apply]; ring
  smul_left x y r := by
    simp only [Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]; ring

private noncomputable def finTwoAlgFamily :
    PseudoInnerFamily ℝ (Fin 2 → ℝ) (Fin 2) where
  form
    | 0 => finTwoAlgCore0
    | 1 => finTwoAlgCore1

private lemma finTwoAlgFamily_seminorm0_apply (x : Fin 2 → ℝ) :
    finTwoAlgFamily.seminorm 0 x = √(x 0 * x 0 + x 1 * x 1) := by
  rw [seminorm_apply, inner_def]
  rfl

private lemma finTwoAlgFamily_seminorm1_apply (x : Fin 2 → ℝ) :
    finTwoAlgFamily.seminorm 1 x = √(2 * (x 0 + x 1) * (x 0 + x 1) + x 1 * x 1) := by
  rw [seminorm_apply, inner_def]
  rfl

private lemma finTwoAlgFamily_withSeminorms :
    WithSeminorms finTwoAlgFamily.seminorm := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun i ↦ ?_) ?_
  · rw [← Filter.tendsto_iff_comap]
    have hcont : Continuous (finTwoAlgFamily.seminorm i) := by
      fin_cases i
      · change Continuous (finTwoAlgFamily.seminorm 0)
        simp_rw [show (fun x ↦ finTwoAlgFamily.seminorm 0 x) =
            fun x : Fin 2 → ℝ ↦ √(x 0 * x 0 + x 1 * x 1) from
          funext finTwoAlgFamily_seminorm0_apply]
        fun_prop
      · change Continuous (finTwoAlgFamily.seminorm 1)
        simp_rw [show (fun x ↦ finTwoAlgFamily.seminorm 1 x) =
            fun x : Fin 2 → ℝ ↦ √(2 * (x 0 + x 1) * (x 0 + x 1) + x 1 * x 1) from
          funext finTwoAlgFamily_seminorm1_apply]
        fun_prop
    exact hcont.tendsto' 0 0 (map_zero _)
  · refine le_trans (iInf_le _ 0) ?_
    intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    rw [Filter.mem_comap]
    refine ⟨Set.Iio ε, IsOpen.mem_nhds isOpen_Iio hε, fun x hx ↦ hball ?_⟩
    rw [Set.mem_preimage, Set.mem_Iio, finTwoAlgFamily_seminorm0_apply] at hx
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro j
    rw [Real.norm_eq_abs]
    have hsq : x j ^ 2 ≤ x 0 * x 0 + x 1 * x 1 := by
      fin_cases j <;> dsimp <;> simp only [sq] <;>
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    calc |x j| = √(x j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(x 0 * x 0 + x 1 * x 1) := Real.sqrt_le_sqrt hsq
      _ < ε := hx

/-- Concrete closed-subalgebra restriction witness: restricting the two-inner-product
pseudo-$H$-algebra `Fin 2 → ℝ` to the proper nontrivial closed non-unital subalgebra
`{x | x 1 = 0}` yields a nontrivial pseudo-$H$-algebra. -/
theorem exists_closed_subalgebra_restrict_isPseudoHAlgebra :
    ∃ (F : PseudoInnerFamily ℝ (Fin 2 → ℝ) (Fin 2))
      (S : NonUnitalSubalgebra ℝ (Fin 2 → ℝ)),
      IsPseudoHAlgebra F ∧ IsClosed (S : Set (Fin 2 → ℝ)) ∧
      S.toSubmodule ≠ ⊥ ∧ S.toSubmodule ≠ ⊤ ∧ Nontrivial S ∧
      IsPseudoHAlgebra (F.restrict S) := by
  let M : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1)
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy
    change (x * y) 1 = 0
    change x 1 = 0 at hx
    change y 1 = 0 at hy
    simp [hx, hy]
  let S : NonUnitalSubalgebra ℝ (Fin 2 → ℝ) :=
    M.toNonUnitalSubalgebra fun x y hx hy ↦ hmul x hx y hy
  have hF : IsPseudoHAlgebra finTwoAlgFamily :=
    { withSeminorms := finTwoAlgFamily_withSeminorms
      t2Space := inferInstance
      completeSpace := inferInstance
      separatelyContinuousMul := inferInstance
      isScalarTower := inferInstance
      smulCommClass := inferInstance }
  have hS_closed : IsClosed (S : Set (Fin 2 → ℝ)) := by
    change IsClosed {x : Fin 2 → ℝ | x 1 = 0}
    exact isClosed_eq (continuous_apply 1) continuous_const
  have he0_mem : ![1, (0 : ℝ)] ∈ S := rfl
  have he0_ne : (![1, (0 : ℝ)] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  refine ⟨finTwoAlgFamily, S, hF, hS_closed, ?_, ?_, ?_,
    IsPseudoHAlgebra.restrict hS_closed⟩
  · intro hbot
    have he0_bot : ![1, (0 : ℝ)] ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) := hbot ▸ he0_mem
    exact he0_ne ((Submodule.mem_bot ℝ).mp he0_bot)
  · intro htop
    have he1_mem : ![(0 : ℝ), 1] ∈ S.toSubmodule := htop ▸ Submodule.mem_top
    change (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 at he1_mem
    norm_num at he1_mem
  · exact ⟨⟨⟨![1, 0], he0_mem⟩, 0, fun h ↦ he0_ne (congrArg Subtype.val h)⟩⟩

end Witnesses

end PseudoInnerFamily

end PaperLib
