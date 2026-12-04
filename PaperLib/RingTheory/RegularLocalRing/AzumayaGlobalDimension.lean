module

public import PaperLib.Algebra.BrauerGroup.Azumaya
public import PaperLib.RingTheory.RegularLocalRing.SingularLocus
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Global Dimension of Azumaya Algebras

This module establishes scalar restriction and scalar extension inequalities for projective
dimension over projective algebras, trace-one linear functionals, central base change and
separability-element splittings for Azumaya algebras (`IsAzumaya`), the Auslander–Goldman global
dimension theorem identifying `TauCeti.globalDimension` of any Azumaya algebra with that of its
central base ring, singular-locus and regular-ring corollaries, and concrete `2 × 2` matrix Azumaya
witnesses over `Polynomial ℚ` and `ZMod 4`.

## Main declarations

- `Module.Projective.restrictScalars_of_projective`,
  `ModuleCat.projectiveDimension_restrictScalars_le_of_projective`,
  `ModuleCat.projectiveDimension_lTensor_le_of_projective`, `Module.exists_sum_dual_apply_eq_one`
- `IsAzumaya.mulLeftRightEquiv`, `IsAzumaya.linearForm`, `IsAzumaya.baseChange`,
  `IsAzumaya.separabilityElement`, `TensorProduct.AlgebraTensorModule.lsmul`,
  `IsAzumaya.envelopingTensorAction`, `IsAzumaya.lsmulSection`,
  `IsAzumaya.exists_split_lTensor_action`
- `IsAzumaya.globalDimension_eq`, `IsAzumaya.globalDimension_localization_atPrime_eq`,
  `IsAzumaya.mem_singularLocus_iff_globalDimension_eq_top`,
  `IsAzumaya.singularLocus_eq_empty_of_globalDimension_lt_top`,
  `IsAzumaya.globalDimension_lt_top_iff_singularLocus_eq_empty`,
  `IsAzumaya.globalDimension_eq_ringKrullDim`
- `Matrix.globalDimension_fin_two_polynomial_rat`,
  `exists_nontrivial_azumaya_globalDimension_eq_one`,
  `Matrix.globalDimension_fin_two_zmod_four`,
  `exists_nontrivial_azumaya_globalDimension_eq_top`
-/

public section

open scoped TensorProduct

section AzumayaGlobalDim

open CategoryTheory

universe u

private lemma hasProjectiveDimensionLE_of_retract {R M P : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] (i : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hri : r.comp i = LinearMap.id) (n : ℕ) [HasProjectiveDimensionLE (ModuleCat.of R P) n] :
    HasProjectiveDimensionLE (ModuleCat.of R M) n :=
  ({ i := ModuleCat.ofHom i, r := ModuleCat.ofHom r,
     retract := ModuleCat.hom_ext (LinearMap.ext (LinearMap.congr_fun hri)) } :
    Retract (ModuleCat.of R M) (ModuleCat.of R P)).hasProjectiveDimensionLT (n + 1)

/-- If `B` is an `A`-algebra that is projective as an `A`-module (`Module.Projective A B`), then
scalar restriction along `A → B` sends projective left `B`-modules to projective `A`-modules. -/
theorem Module.Projective.restrictScalars_of_projective (A B P : Type*) [CommSemiring A]
    [Semiring B] [Algebra A B] [Module.Projective A B] [AddCommMonoid P] [Module A P]
    [Module B P] [IsScalarTower A B P] [Module.Projective B P] : Module.Projective A P := by
  have : Module.Projective A (B ⊗[A] (P →₀ A)) := inferInstance
  let ιPB : (P →₀ B) →ₗ[A] B ⊗[A] (P →₀ A) :=
    Finsupp.lsum A fun p ↦ (TensorProduct.mk A B (P →₀ A)).flip (Finsupp.single p 1)
  let πPB : B ⊗[A] (P →₀ A) →ₗ[A] (P →₀ B) := TensorProduct.lift
    { toFun := fun b ↦ Finsupp.lsum A fun p ↦
        ((Finsupp.lsingle p : B →ₗ[B] P →₀ B).restrictScalars A).comp
          (LinearMap.smulRight (LinearMap.id : A →ₗ[A] A) b)
      map_add' := fun _ _ ↦ by ext; simp [smul_add]
      map_smul' := fun _ _ ↦ by ext; simp }
  have : Module.Projective A (P →₀ B) :=
    Module.Projective.of_split ιPB πPB (by ext p b; simp [ιPB, πPB])
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective B P›
  exact Module.Projective.of_split (s.restrictScalars A)
    ((Finsupp.linearCombination B id).restrictScalars A)
    (LinearMap.ext fun x ↦ LinearMap.congr_fun hs x)

private lemma hasProjectiveDimensionLE_restrictScalars_succ_of_ker {A B P M : Type u}
    [CommRing A] [Ring B] [Algebra A B] [Module.Projective A B]
    [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P] [Module.Projective B P]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {p : P →ₗ[B] M} (hp : Function.Surjective p) (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker p)) n] :
    HasProjectiveDimensionLE (ModuleCat.of A M) (n + 1) := by
  let K := LinearMap.ker p
  have hexA : Function.Exact (K.subtype.restrictScalars A) (p.restrictScalars A) :=
    fun y ↦ LinearMap.exact_subtype_ker_map p y
  have hSA := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (K.subtype.restrictScalars A) (p.restrictScalars A)
      (LinearMap.ext hexA.apply_apply_eq_zero)) hexA K.subtype_injective hp
  have : Module.Projective A P := Module.Projective.restrictScalars_of_projective A B P
  exact (hSA.hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective (P := P)).mp this)).mpr inferInstance

/-- If `B` is an `A`-algebra that is projective as an `A`-module, then scalar restriction from `B`
to `A` preserves `CategoryTheory.HasProjectiveDimensionLE`. -/
theorem ModuleCat.hasProjectiveDimensionLE_restrictScalars_of_projective (A B : Type u)
    [CommRing A] [Ring B] [Algebra A B] [Module.Projective A B] (M : Type u) [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of B M) n] :
    HasProjectiveDimensionLE (ModuleCat.of A M) n := by
  induction n generalizing M with
  | zero =>
    have : Module.Projective B M :=
      (IsProjective.iff_projective (P := M)).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of B M)).mpr inferInstance)
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    exact Module.Projective.restrictScalars_of_projective A B M
  | succ n ih =>
    have : HasProjectiveDimensionLE
        (ModuleCat.of B (LinearMap.ker (Finsupp.linearCombination B (id : M → M)))) n :=
      ((Finsupp.linearCombination B (id : M → M)).hasProjectiveDimensionLE_succ_iff_ker
        (Finsupp.linearCombination_id_surjective B M) n).mp inferInstance
    have : HasProjectiveDimensionLE
        (ModuleCat.of A (LinearMap.ker (Finsupp.linearCombination B (id : M → M)))) n :=
      ih (LinearMap.ker (Finsupp.linearCombination B (id : M → M)))
    exact hasProjectiveDimensionLE_restrictScalars_succ_of_ker (A := A)
      (Finsupp.linearCombination_id_surjective B M) n

/-- If `B` is an `A`-algebra that is projective as an `A`-module, then scalar restriction from `B`
to `A` does not increase `CategoryTheory.projectiveDimension`. -/
theorem ModuleCat.projectiveDimension_restrictScalars_le_of_projective (A B M : Type u) [CommRing A]
    [Ring B] [Algebra A B] [Module.Projective A B] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] :
    projectiveDimension (ModuleCat.of A M) ≤ projectiveDimension (ModuleCat.of B M) :=
  projectiveDimension_le_of_hasProjectiveDimensionLT fun
    | 0, hn => by
      rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton] at hn ⊢
      exact hn
    | k + 1, hn => have : HasProjectiveDimensionLE (ModuleCat.of B M) k := hn
      ModuleCat.hasProjectiveDimensionLE_restrictScalars_of_projective A B M k

private lemma hasProjectiveDimensionLE_lTensor_succ_of_ker {A B P N : Type u}
    [CommRing A] [Ring B] [Algebra A B] [Module.Projective A B]
    [AddCommGroup P] [Module A P] [Module.Projective A P] [AddCommGroup N] [Module A N]
    {p : P →ₗ[A] N} (hp : Function.Surjective p) (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of B (B ⊗[A] LinearMap.ker p)) n] :
    HasProjectiveDimensionLE (ModuleCat.of B (B ⊗[A] N)) (n + 1) := by
  let K := LinearMap.ker p
  let fB : B ⊗[A] K →ₗ[B] B ⊗[A] P := TensorProduct.AlgebraTensorModule.lTensor B B K.subtype
  let gB : B ⊗[A] P →ₗ[B] B ⊗[A] N := TensorProduct.AlgebraTensorModule.lTensor B B p
  have hfB : Function.Injective fB :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.subtype_injective
  have hgB : Function.Surjective gB := LinearMap.lTensor_surjective B hp
  have hexB : Function.Exact fB gB :=
    lTensor_exact B (fun y ↦ LinearMap.exact_subtype_ker_map p y) hp
  have hSB := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero fB gB (LinearMap.ext hexB.apply_apply_eq_zero))
    hexB hfB hgB
  exact (hSB.hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective (P := B ⊗[A] P)).mp inferInstance)).mpr inferInstance

/-- If `B` is an `A`-algebra that is projective as an `A`-module, then scalar extension
`N ↦ B ⊗[A] N` preserves `CategoryTheory.HasProjectiveDimensionLE`. -/
theorem ModuleCat.hasProjectiveDimensionLE_lTensor_of_projective (A B : Type u) [CommRing A]
    [Ring B] [Algebra A B] [Module.Projective A B] (N : Type u) [AddCommGroup N] [Module A N]
    (n : ℕ) [HasProjectiveDimensionLE (ModuleCat.of A N) n] :
    HasProjectiveDimensionLE (ModuleCat.of B (B ⊗[A] N)) n := by
  induction n generalizing N with
  | zero =>
    have : Module.Projective A N :=
      (IsProjective.iff_projective (P := N)).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of A N)).mpr inferInstance)
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    infer_instance
  | succ n ih =>
    have : HasProjectiveDimensionLE
        (ModuleCat.of A (LinearMap.ker (Finsupp.linearCombination A (id : N → N)))) n :=
      ((Finsupp.linearCombination A (id : N → N)).hasProjectiveDimensionLE_succ_iff_ker
        (Finsupp.linearCombination_id_surjective A N) n).mp inferInstance
    have : HasProjectiveDimensionLE
        (ModuleCat.of B (B ⊗[A] LinearMap.ker (Finsupp.linearCombination A (id : N → N)))) n :=
      ih (LinearMap.ker (Finsupp.linearCombination A (id : N → N)))
    exact hasProjectiveDimensionLE_lTensor_succ_of_ker (B := B)
      (Finsupp.linearCombination_id_surjective A N) n

/-- If `B` is an `A`-algebra that is projective as an `A`-module, then scalar extension
`N ↦ B ⊗[A] N` does not increase `CategoryTheory.projectiveDimension`. -/
theorem ModuleCat.projectiveDimension_lTensor_le_of_projective (A B N : Type u) [CommRing A]
    [Ring B] [Algebra A B] [Module.Projective A B] [AddCommGroup N] [Module A N] :
    projectiveDimension (ModuleCat.of B (B ⊗[A] N)) ≤ projectiveDimension (ModuleCat.of A N) :=
  projectiveDimension_le_of_hasProjectiveDimensionLT fun
    | 0, hn => by
      rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton] at hn ⊢
      infer_instance
    | k + 1, hn => have : HasProjectiveDimensionLE (ModuleCat.of A N) k := hn
      ModuleCat.hasProjectiveDimensionLE_lTensor_of_projective A B N k

/-- For any finitely generated, projective, faithful module `M` over a commutative ring `A`, there
exist `n : ℕ`, dual forms `ψ : Fin n → Module.Dual A M`, and elements `y : Fin n → M` such that
`∑ j, ψ j (y j) = 1`. -/
theorem Module.exists_sum_dual_apply_eq_one (A M : Type*) [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] [FaithfulSMul A M] :
    ∃ (n : ℕ) (ψ : Fin n → Module.Dual A M) (y : Fin n → M), ∑ j : Fin n, ψ j (y j) = 1 := by
  let I : Ideal A := LinearMap.range (contractLeft A M)
  obtain ⟨k, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  have hle : (⊤ : Submodule A M) ≤ I • ⊤ := fun y _ ↦ by
    have hy : y = ∑ i : Fin k, (g y i) • f (Pi.single i 1) := by
      calc y = f (g y) := (LinearMap.congr_fun hfg y).symm
        _ = f (∑ i : Fin k, g y i • Pi.single i 1) := by rw [← pi_eq_sum_univ' (g y)]
        _ = ∑ i : Fin k, (g y i) • f (Pi.single i 1) := by rw [map_sum]; simp [map_smul]
    rw [hy]
    exact sum_mem fun i _ ↦ Submodule.smul_mem_smul ⟨(LinearMap.proj i ∘ₗ g) ⊗ₜ[A] y, rfl⟩ trivial
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (⊤ : Submodule A M) Module.Finite.fg_top hle
  have hr : r = 0 := eq_of_smul_eq_smul fun y : M ↦ by simpa using hr0 y trivial
  obtain ⟨z, hz⟩ : (1 : A) ∈ I := by simpa [hr] using neg_mem hrI
  obtain ⟨S, rfl⟩ := z.exists_finset
  let e := S.equivFin
  refine ⟨S.card, fun j ↦ (e.symm j).1.1, fun j ↦ (e.symm j).1.2, ?_⟩
  have hmap : ∑ x ∈ S, x.1 x.2 = 1 := by simpa [map_sum] using hz
  rw [← hmap, ← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Canonical `A`-algebra equivalence `B ⊗[A] Bᵐᵒᵖ ≃ₐ[A] Module.End A B` of an Azumaya `A`-algebra
`B` (`IsAzumaya A B`) induced by `AlgHom.mulLeftRight A B`. -/
noncomputable def IsAzumaya.mulLeftRightEquiv (A B : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [IsAzumaya A B] : B ⊗[A] Bᵐᵒᵖ ≃ₐ[A] Module.End A B :=
  AlgEquiv.ofBijective (AlgHom.mulLeftRight A B) IsAzumaya.bij

/-- Definitional characterization of `IsAzumaya.mulLeftRightEquiv` via `AlgEquiv.ofBijective`. -/
theorem IsAzumaya.mulLeftRightEquiv_def (A B : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [IsAzumaya A B] :
    IsAzumaya.mulLeftRightEquiv A B =
      AlgEquiv.ofBijective (AlgHom.mulLeftRight A B) IsAzumaya.bij := by
  rw [IsAzumaya.mulLeftRightEquiv]

@[simp, grind =]
theorem IsAzumaya.mulLeftRightEquiv_apply (A B : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [IsAzumaya A B] (z : B ⊗[A] Bᵐᵒᵖ) :
    IsAzumaya.mulLeftRightEquiv A B z = AlgHom.mulLeftRight A B z := by
  rw [IsAzumaya.mulLeftRightEquiv_def]; rfl

/-- Every Azumaya `A`-algebra `B` (`IsAzumaya A B`) admits an `A`-linear functional `τ : B →ₗ[A] A`
satisfying `τ 1 = 1`. -/
theorem IsAzumaya.exists_linearForm_one_eq_one (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] : ∃ τ : B →ₗ[A] A, τ 1 = 1 := by
  obtain ⟨n, ψ, y, hψy⟩ := Module.exists_sum_dual_apply_eq_one A B
  exact ⟨∑ j : Fin n, (ψ j).comp (LinearMap.mulRight A (y j)),
    by simpa [LinearMap.sum_apply] using hψy⟩

/-- Chosen `A`-linear functional `τ : B →ₗ[A] A` on an Azumaya `A`-algebra `B` (`IsAzumaya A B`)
satisfying `τ 1 = 1`. -/
noncomputable def IsAzumaya.linearForm (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] : B →ₗ[A] A :=
  (IsAzumaya.exists_linearForm_one_eq_one A B).choose

/-- Definitional characterization of `IsAzumaya.linearForm` as the chosen functional from
`IsAzumaya.exists_linearForm_one_eq_one`. -/
theorem IsAzumaya.linearForm_def (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] :
    IsAzumaya.linearForm A B = (IsAzumaya.exists_linearForm_one_eq_one A B).choose := by
  rw [IsAzumaya.linearForm]

@[simp, grind =]
theorem IsAzumaya.linearForm_one (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] : IsAzumaya.linearForm A B 1 = 1 :=
  (IsAzumaya.linearForm_def A B).symm ▸
    (IsAzumaya.exists_linearForm_one_eq_one A B).choose_spec

/-- Chosen separability element in `B ⊗[A] Bᵐᵒᵖ` of an Azumaya `A`-algebra `B`. -/
noncomputable def IsAzumaya.separabilityElement (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] : B ⊗[A] Bᵐᵒᵖ :=
  (IsAzumaya.mulLeftRightEquiv A B).symm ((Algebra.linearMap A B).comp (IsAzumaya.linearForm A B))

/-- Definitional characterization of `IsAzumaya.separabilityElement` as the preimage under
`IsAzumaya.mulLeftRightEquiv` of `(Algebra.linearMap A B).comp (IsAzumaya.linearForm A B)`. -/
theorem IsAzumaya.separabilityElement_def (A B : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] :
    IsAzumaya.separabilityElement A B =
      (IsAzumaya.mulLeftRightEquiv A B).symm
        ((Algebra.linearMap A B).comp (IsAzumaya.linearForm A B)) := by
  rw [IsAzumaya.separabilityElement]

private lemma mulLeftRight_separabilityElement (A B : Type*) [CommRing A] [Ring B]
    [Algebra A B] [IsAzumaya A B] :
    AlgHom.mulLeftRight A B (IsAzumaya.separabilityElement A B) =
      (Algebra.linearMap A B).comp (IsAzumaya.linearForm A B) := by
  rw [← IsAzumaya.mulLeftRightEquiv_apply, IsAzumaya.separabilityElement_def,
    AlgEquiv.apply_symm_apply]

/-- `AlgHom.mulLeftRight A B (IsAzumaya.separabilityElement A B) 1 = 1`. -/
theorem IsAzumaya.mulLeftRight_separabilityElement_one (A B : Type*) [CommRing A] [Ring B]
    [Algebra A B] [IsAzumaya A B] :
    AlgHom.mulLeftRight A B (IsAzumaya.separabilityElement A B) 1 = 1 := by
  simp [mulLeftRight_separabilityElement]

/-- Left multiplication by `b ⊗ₜ 1` and by `1 ⊗ₜ MulOpposite.op b` coincide on
`IsAzumaya.separabilityElement A B` for every `b : B`. -/
theorem IsAzumaya.tmul_one_mul_separabilityElement (A B : Type*) [CommRing A] [Ring B]
    [Algebra A B] [IsAzumaya A B] (b : B) :
    (b ⊗ₜ[A] (1 : Bᵐᵒᵖ)) * IsAzumaya.separabilityElement A B =
      (1 ⊗ₜ[A] MulOpposite.op b) * IsAzumaya.separabilityElement A B := by
  refine (IsAzumaya.mulLeftRightEquiv A B).injective ?_
  ext x
  simp only [map_mul, mul_apply_eq_comp, IsAzumaya.mulLeftRightEquiv_apply,
    mulLeftRight_separabilityElement, AlgHom.mulLeftRight_apply, MulOpposite.unop_one,
    mul_one, one_mul, MulOpposite.unop_op, LinearMap.comp_apply, Algebra.linearMap_apply]
  exact (Algebra.commutes (IsAzumaya.linearForm A B x) b).symm

/-- Canonical left `B`-linear scalar-multiplication map `B ⊗[A] M →ₗ[B] M` sending `b ⊗ₜ m` to
`b • m`. -/
def TensorProduct.AlgebraTensorModule.lsmul (A B M : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M] :
    B ⊗[A] M →ₗ[B] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b ↦ Algebra.lsmul A A M b
      map_add' := map_add (Algebra.lsmul A A M)
      map_smul' := fun b₁ b₂ ↦ LinearMap.ext (mul_smul b₁ b₂) }

/-- Definitional characterization of `TensorProduct.AlgebraTensorModule.lsmul` via
`TensorProduct.AlgebraTensorModule.lift` and `Algebra.lsmul`. -/
theorem TensorProduct.AlgebraTensorModule.lsmul_def (A B M : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M] :
    TensorProduct.AlgebraTensorModule.lsmul A B M =
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun b ↦ Algebra.lsmul A A M b
          map_add' := map_add (Algebra.lsmul A A M)
          map_smul' := fun b₁ b₂ ↦ LinearMap.ext (mul_smul b₁ b₂) } := by
  rw [TensorProduct.AlgebraTensorModule.lsmul]

@[simp, grind =]
theorem TensorProduct.AlgebraTensorModule.lsmul_tmul (A B M : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M] (b : B)
    (m : M) : TensorProduct.AlgebraTensorModule.lsmul A B M (b ⊗ₜ[A] m) = b • m := by
  rw [TensorProduct.AlgebraTensorModule.lsmul_def]; rfl

/-- `A`-bilinear action `(B ⊗[A] Bᵐᵒᵖ) →ₗ[A] M →ₗ[A] B ⊗[A] M` sending `u ⊗ₜ vop` and `m` to
`u ⊗ₜ (vop.unop • m)` for any `A`-algebra `B` and left `B`-module `M` forming a scalar tower over
`A`. -/
def IsAzumaya.envelopingTensorAction (A B M : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M] :
    (B ⊗[A] Bᵐᵒᵖ) →ₗ[A] M →ₗ[A] B ⊗[A] M :=
  _root_.TensorProduct.lift
    (((LinearMap.llcomp A M M (B ⊗[A] M)).comp (_root_.TensorProduct.mk A B M)).compl₂
      ((Algebra.lsmul A A M).toLinearMap.comp (MulOpposite.opLinearEquiv A).symm.toLinearMap))

/-- Definitional characterization of `IsAzumaya.envelopingTensorAction` via
`TensorProduct.lift`. -/
theorem IsAzumaya.envelopingTensorAction_def (A B M : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M] :
    IsAzumaya.envelopingTensorAction A B M =
      _root_.TensorProduct.lift
        (((LinearMap.llcomp A M M (B ⊗[A] M)).comp (_root_.TensorProduct.mk A B M)).compl₂
          ((Algebra.lsmul A A M).toLinearMap.comp
            (MulOpposite.opLinearEquiv A).symm.toLinearMap)) := by
  rw [IsAzumaya.envelopingTensorAction]

@[simp, grind =]
theorem IsAzumaya.envelopingTensorAction_tmul_apply (A B M : Type*) [CommSemiring A]
    [Semiring B] [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M]
    (u : B) (vop : Bᵐᵒᵖ) (m : M) :
    IsAzumaya.envelopingTensorAction A B M (u ⊗ₜ[A] vop) m = u ⊗ₜ[A] (vop.unop • m) := by
  rw [IsAzumaya.envelopingTensorAction_def]; rfl

private lemma envelopingTensorAction_tmul_one_mul (A B M : Type*) [CommSemiring A]
    [Semiring B] [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M]
    (z : B ⊗[A] Bᵐᵒᵖ) (b : B) (m : M) :
    IsAzumaya.envelopingTensorAction A B M ((b ⊗ₜ[A] (1 : Bᵐᵒᵖ)) * z) m =
      b • IsAzumaya.envelopingTensorAction A B M z m :=
  TensorProduct.inductionOn z
    (fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul'])
    (fun _ _ hz₁ hz₂ ↦ by simp [mul_add, map_add, smul_add, hz₁, hz₂])

private lemma envelopingTensorAction_one_tmul_op_mul (A B M : Type*) [CommSemiring A]
    [Semiring B] [Algebra A B] [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M]
    (z : B ⊗[A] Bᵐᵒᵖ) (b : B) (m : M) :
    IsAzumaya.envelopingTensorAction A B M ((1 ⊗ₜ[A] MulOpposite.op b) * z) m =
      IsAzumaya.envelopingTensorAction A B M z (b • m) :=
  TensorProduct.inductionOn z (fun _ _ ↦ by
    simp [Algebra.TensorProduct.tmul_mul_tmul, -MulOpposite.op_mul, mul_smul])
    fun _ _ hz₁ hz₂ ↦ by simp [mul_add, map_add, hz₁, hz₂]

private lemma lsmul_envelopingTensorAction (A B M : Type*) [CommRing A] [Ring B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (z : B ⊗[A] Bᵐᵒᵖ) (m : M) :
    TensorProduct.AlgebraTensorModule.lsmul A B M (IsAzumaya.envelopingTensorAction A B M z m) =
      (AlgHom.mulLeftRight A B z 1) • m :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [AlgHom.mulLeftRight_apply, mul_smul])
    (fun _ _ hz₁ hz₂ ↦ by simp [map_add, add_smul, hz₁, hz₂])

/-- Explicit left `B`-linear right inverse `M →ₗ[B] B ⊗[A] M` to
`TensorProduct.AlgebraTensorModule.lsmul` for an Azumaya `A`-algebra `B`, induced by
`IsAzumaya.separabilityElement`. -/
noncomputable def IsAzumaya.lsmulSection (A B M : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    M →ₗ[B] B ⊗[A] M where
  toFun := IsAzumaya.envelopingTensorAction A B M (IsAzumaya.separabilityElement A B)
  map_add' := map_add (IsAzumaya.envelopingTensorAction A B M (IsAzumaya.separabilityElement A B))
  map_smul' b m := by
    dsimp only [RingHom.id_apply]
    rw [← envelopingTensorAction_one_tmul_op_mul,
      ← IsAzumaya.tmul_one_mul_separabilityElement A B b, envelopingTensorAction_tmul_one_mul]

/-- Underlying `A`-linear map of `IsAzumaya.lsmulSection` evaluated via
`IsAzumaya.envelopingTensorAction` at `IsAzumaya.separabilityElement`. -/
theorem IsAzumaya.lsmulSection_def (A B M : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    (IsAzumaya.lsmulSection A B M).restrictScalars A =
      IsAzumaya.envelopingTensorAction A B M (IsAzumaya.separabilityElement A B) := by
  rw [IsAzumaya.lsmulSection]; rfl

/-- Composing `TensorProduct.AlgebraTensorModule.lsmul` with `IsAzumaya.lsmulSection` yields
`LinearMap.id`. -/
@[simp]
theorem IsAzumaya.lsmul_comp_lsmulSection (A B M : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    (TensorProduct.AlgebraTensorModule.lsmul A B M).comp (IsAzumaya.lsmulSection A B M) =
      LinearMap.id := by
  ext m
  rw [LinearMap.comp_apply, ← LinearMap.restrictScalars_apply A (IsAzumaya.lsmulSection A B M),
    IsAzumaya.lsmulSection_def, lsmul_envelopingTensorAction,
    IsAzumaya.mulLeftRight_separabilityElement_one, one_smul]
  rfl

@[simp, grind =]
theorem IsAzumaya.lsmul_lsmulSection_apply (A B M : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] (m : M) :
    TensorProduct.AlgebraTensorModule.lsmul A B M (IsAzumaya.lsmulSection A B M m) = m :=
  LinearMap.congr_fun (IsAzumaya.lsmul_comp_lsmulSection A B M) m

/-- For any Azumaya `A`-algebra `B` and compatible left `B`-module `M`, the canonical left
`B`-linear scalar-multiplication map `TensorProduct.AlgebraTensorModule.lsmul A B M` admits a left
`B`-linear right inverse `σ : M →ₗ[B] B ⊗[A] M`. -/
theorem IsAzumaya.exists_split_lTensor_action (A B M : Type*) [CommRing A] [Ring B] [Algebra A B]
    [IsAzumaya A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    ∃ σ : M →ₗ[B] B ⊗[A] M,
      (TensorProduct.AlgebraTensorModule.lsmul A B M).comp σ = LinearMap.id :=
  ⟨IsAzumaya.lsmulSection A B M, IsAzumaya.lsmul_comp_lsmulSection A B M⟩

/-- **Auslander–Goldman Global Dimension Theorem**: for any commutative ring `C` and Azumaya
`C`-algebra `R` (`IsAzumaya C R`), `TauCeti.globalDimension.{u} R` equals
`TauCeti.globalDimension.{u} C` (including `⊥` when `C` is the zero ring). -/
theorem IsAzumaya.globalDimension_eq (C R : Type u) [CommRing C] [Ring R] [Algebra C R]
    [IsAzumaya C R] : TauCeti.globalDimension.{u} R = TauCeti.globalDimension.{u} C := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  induction d using WithBot.recBotCoe with
  | bot =>
    simp only [le_bot_iff, TauCeti.globalDimension_eq_bot_iff]
    exact ⟨fun _ ↦ (FaithfulSMul.algebraMap_injective C R).subsingleton,
      fun _ ↦ Module.subsingleton C R⟩
  | coe d =>
    induction d with
    | top => simp
    | coe n =>
      refine ⟨fun hR ↦ ((TauCeti.globalDimension_le_tfae.{u} C n).out 3 1).mp fun I ↦ ?_,
        fun hC ↦ ((TauCeti.globalDimension_le_tfae.{u} R n).out 3 1).mp fun J ↦ ?_⟩
      · have : HasProjectiveDimensionLE (ModuleCat.of R (R ⊗[C] (C ⧸ I))) n :=
          (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE R n).mp hR
            (ModuleCat.of R (R ⊗[C] (C ⧸ I)))
        have := ModuleCat.hasProjectiveDimensionLE_restrictScalars_of_projective C R
          (R ⊗[C] (C ⧸ I)) n
        have : HasProjectiveDimensionLE (ModuleCat.of C (C ⧸ I)) n :=
          hasProjectiveDimensionLE_of_retract (TensorProduct.mk C R (C ⧸ I) 1)
            ((TensorProduct.lid C (C ⧸ I)).toLinearMap.comp
              ((IsAzumaya.linearForm C R).rTensor (C ⧸ I)))
            (LinearMap.ext fun x ↦ by simp) n
        exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
          (M := ModuleCat.of C (C ⧸ I)) (N := ModuleCat.of C (Shrink.{u} (C ⧸ I)))
          (Shrink.linearEquiv.{u} C (C ⧸ I)).symm n
      · have : HasProjectiveDimensionLE (ModuleCat.of C (R ⧸ J)) n :=
          (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE C n).mp hC
            (ModuleCat.of C (R ⧸ J))
        have := ModuleCat.hasProjectiveDimensionLE_lTensor_of_projective C R (R ⧸ J) n
        have : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) n :=
          hasProjectiveDimensionLE_of_retract (IsAzumaya.lsmulSection C R (R ⧸ J))
            (TensorProduct.AlgebraTensorModule.lsmul C R (R ⧸ J))
            (IsAzumaya.lsmul_comp_lsmulSection C R (R ⧸ J)) n
        exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
          (M := ModuleCat.of R (R ⧸ J)) (N := ModuleCat.of R (Shrink.{u} (R ⧸ J)))
          (Shrink.linearEquiv.{u} R (R ⧸ J)).symm n

end AzumayaGlobalDim

section AzumayaCorollaries

universe u

variable {C R : Type u} [CommRing C] [Ring R] [Algebra C R] [IsAzumaya C R]

variable (C R) in
/-- For any Azumaya `C`-algebra `R` and maximal ideal `m : MaximalSpectrum C`, the left global
dimension of `Localization.AtPrime m.asIdeal ⊗[C] R` equals that of
`Localization.AtPrime m.asIdeal`. -/
theorem IsAzumaya.globalDimension_localization_atPrime_eq (m : MaximalSpectrum C) :
    TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal ⊗[C] R) =
      TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal) :=
  IsAzumaya.globalDimension_eq (Localization.AtPrime m.asIdeal)
    (Localization.AtPrime m.asIdeal ⊗[C] R)

variable (R) in
/-- Over a commutative Noetherian ring `C` and an Azumaya `C`-algebra `R`, a maximal ideal
`m : MaximalSpectrum C` belongs to `MaximalSpectrum.singularLocus C` if and only if
`TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal ⊗[C] R) = ⊤`. -/
theorem IsAzumaya.mem_singularLocus_iff_globalDimension_eq_top [IsNoetherianRing C]
    {m : MaximalSpectrum C} :
    m ∈ MaximalSpectrum.singularLocus C ↔
      TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal ⊗[C] R) = ⊤ :=
  (IsAzumaya.globalDimension_localization_atPrime_eq C R m) ▸
    MaximalSpectrum.mem_singularLocus_iff_globalDimension_eq_top.{u}

/-- If an Azumaya algebra `R` over a commutative Noetherian ring `C` has finite left global
dimension (`TauCeti.globalDimension.{u} R < ⊤`), then `MaximalSpectrum.singularLocus C = ∅`. -/
theorem IsAzumaya.singularLocus_eq_empty_of_globalDimension_lt_top [IsNoetherianRing C]
    (h : TauCeti.globalDimension.{u} R < ⊤) : MaximalSpectrum.singularLocus C = ∅ :=
  MaximalSpectrum.singularLocus_eq_empty_of_globalDimension_lt_top
    (by rw [IsAzumaya.globalDimension_eq C R] at h; exact h)

variable (R) in
/-- For an Azumaya algebra `R` over a commutative Noetherian ring `C` of finite Krull dimension
(`ringKrullDim C < ⊤`), `TauCeti.globalDimension.{u} R < ⊤` holds if and only if
`MaximalSpectrum.singularLocus C = ∅`. -/
theorem IsAzumaya.globalDimension_lt_top_iff_singularLocus_eq_empty [IsNoetherianRing C]
    (hkrull : ringKrullDim C < ⊤) :
    TauCeti.globalDimension.{u} R < ⊤ ↔ MaximalSpectrum.singularLocus C = ∅ :=
  (IsAzumaya.globalDimension_eq C R) ▸
    TauCeti.globalDimension_lt_top_iff_singularLocus_eq_empty hkrull

variable (C R) in
/-- For every Azumaya algebra `R` over a commutative regular ring `C` (`[IsRegularRing C]`,
including the zero ring), `TauCeti.globalDimension.{u} R` equals `ringKrullDim C`. -/
theorem IsAzumaya.globalDimension_eq_ringKrullDim [IsRegularRing C] :
    TauCeti.globalDimension.{u} R = ringKrullDim C :=
  (IsAzumaya.globalDimension_eq C R).trans
    (TauCeti.IsRegularRing.globalDimension_eq_ringKrullDim C)

end AzumayaCorollaries

section AzumayaGlobalDimensionWitnesses

/-- The `2 × 2` matrix algebra `Matrix (Fin 2) (Fin 2) (Polynomial ℚ)` over `Polynomial ℚ` has left
global dimension `1`. -/
theorem Matrix.globalDimension_fin_two_polynomial_rat :
    TauCeti.globalDimension.{0} (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) = 1 := by
  have : IsAzumaya (Polynomial ℚ) (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) :=
    IsAzumaya.matrix (Polynomial ℚ) (Fin 2)
  exact (IsAzumaya.globalDimension_eq (Polynomial ℚ)
    (Matrix (Fin 2) (Fin 2) (Polynomial ℚ))).trans Polynomial.globalDimension_rat

/-- Positive non-vacuity witness: there exists a nontrivial Azumaya algebra over a commutative ring
whose left global dimension `TauCeti.globalDimension` equals `1`. -/
theorem exists_nontrivial_azumaya_globalDimension_eq_one :
    ∃ (C R : Type) (_ : CommRing C) (_ : Ring R) (_ : Algebra C R) (_ : IsAzumaya C R)
      (_ : Nontrivial R), TauCeti.globalDimension.{0} R = 1 :=
  ⟨Polynomial ℚ, Matrix (Fin 2) (Fin 2) (Polynomial ℚ), inferInstance, inferInstance,
    inferInstance, IsAzumaya.matrix (Polynomial ℚ) (Fin 2), inferInstance,
    Matrix.globalDimension_fin_two_polynomial_rat⟩

/-- The `2 × 2` matrix algebra `Matrix (Fin 2) (Fin 2) (ZMod 4)` over `ZMod 4` has infinite left
global dimension (`⊤`). -/
theorem Matrix.globalDimension_fin_two_zmod_four :
    TauCeti.globalDimension.{0} (Matrix (Fin 2) (Fin 2) (ZMod 4)) = ⊤ := by
  have : IsAzumaya (ZMod 4) (Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
    IsAzumaya.matrix (ZMod 4) (Fin 2)
  exact (IsAzumaya.globalDimension_eq (ZMod 4) (Matrix (Fin 2) (Fin 2) (ZMod 4))).trans
    ZMod.globalDimension_four_eq_top

/-- Negative non-tautology witness: there exists a nontrivial Azumaya algebra over a commutative
ring whose left global dimension `TauCeti.globalDimension` is infinite (`⊤`). -/
theorem exists_nontrivial_azumaya_globalDimension_eq_top :
    ∃ (C R : Type) (_ : CommRing C) (_ : Ring R) (_ : Algebra C R) (_ : IsAzumaya C R)
      (_ : Nontrivial R), TauCeti.globalDimension.{0} R = ⊤ := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  exact ⟨ZMod 4, Matrix (Fin 2) (Fin 2) (ZMod 4), inferInstance, inferInstance, inferInstance,
    IsAzumaya.matrix (ZMod 4) (Fin 2), inferInstance, Matrix.globalDimension_fin_two_zmod_four⟩

end AzumayaGlobalDimensionWitnesses
