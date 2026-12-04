module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.RoosBernsteinGrade
public import PaperLib.AlgebraicGeometry.HolonomicDModule.HolonomicSixFunctors
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity

import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Holonomicity of the Dual and Bernstein Biduality under Standard Lean Axioms

This module proves the remaining two components of Bernstein's holonomic duality and purity theorem
over `WeylAlgebra K σ` (`[Field K] [CharZero K] [Fintype σ]`) purely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Holonomicity of `𝔻(M)`** (`PaperLib.WeylAlgebra.isHolonomic_holonomicDual_proved`): combining
  the good Bernstein filtration on `DualCohom` (`RoosDualComplex`), the graded support dimension
  bound `supportDim (gr (DualCohom)) ≤ 2 * |σ| - |σ| = |σ|` (`RegularGradeBounds`), and the
  criterion `isHolonomic_of_supportDim_le` (`RoosBernsteinGrade`).
- **Reflexive biduality** (`PaperLib.WeylAlgebra.bidual_linearEquiv_of_isHolonomic`): every
  holonomic left `WeylAlgebra K σ`-module `M` satisfies
  `Nonempty (M ≃ₗ[WeylAlgebra K σ] 𝔻(𝔻(M)))`, proved for `σ` empty via `bidualEmptyLinearEquiv`
  and for `1 ≤ |σ|` by dualizing a bounded finite projective resolution of length `|σ|` twice
  using holonomic purity for both `M` and `𝔻(M)` together with natural evaluation
  `P ≃ₗ[WeylAlgebra K σ] P^{**}` on finitely generated projectives.
- **Combined theorem** (`PaperLib.WeylAlgebra.bernstein_holonomicDual_proved`): matches the full
  statement of `WeylAlgebra.bernstein_holonomicDual_holonomic_and_bidual` under standard Lean
  axioms.
-/

public section

open WeylAlgebra CategoryTheory Algebra.Filtration
open scoped DirectSum Polynomial

namespace PaperLib.WeylAlgebra

/-! ### 1. Dual Module Functoriality, Double-Dual Evaluation, and Projectives -/

section DualHomFunctoriality

universe u
variable {K σ : Type u} [Field K]

/-- Contravariant pullback map `DualHom K σ G →ₗ[W_σ(K)] DualHom K σ F` induced by
`f : F →ₗ[W_σ(K)] G`. -/
@[expose] noncomputable def dualHomPrecomp {F G : Type u} [AddCommGroup F]
    [Module (WeylAlgebra K σ) F] [AddCommGroup G] [Module (WeylAlgebra K σ) G]
    (f : F →ₗ[WeylAlgebra K σ] G) :
    DualHom K σ G →ₗ[WeylAlgebra K σ] DualHom K σ F where
  toFun φ := ⟨φ.val.comp f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dualHomPrecomp_apply {F G : Type u} [AddCommGroup F] [Module (WeylAlgebra K σ) F]
    [AddCommGroup G] [Module (WeylAlgebra K σ) G] (f : F →ₗ[WeylAlgebra K σ] G)
    (φ : DualHom K σ G) (x : F) : (dualHomPrecomp f φ).val x = φ.val (f x) := rfl

@[simp] theorem dualHomPrecomp_id (F : Type u) [AddCommGroup F] [Module (WeylAlgebra K σ) F] :
    dualHomPrecomp (LinearMap.id : F →ₗ[WeylAlgebra K σ] F) = LinearMap.id := rfl

theorem dualHomPrecomp_comp {F G H : Type u} [AddCommGroup F] [Module (WeylAlgebra K σ) F]
    [AddCommGroup G] [Module (WeylAlgebra K σ) G] [AddCommGroup H] [Module (WeylAlgebra K σ) H]
    (g : G →ₗ[WeylAlgebra K σ] H) (f : F →ₗ[WeylAlgebra K σ] G) :
    dualHomPrecomp (g.comp f) = (dualHomPrecomp f).comp (dualHomPrecomp g) := rfl

variable (K σ) in
/-- Left `WeylAlgebra K σ`-linear isomorphism `DualHom K σ (Fin r → D) ≃ₗ[D] (Fin r → D)`
using the transpose anti-involution `transposeOp`. -/
@[expose] noncomputable def dualHomFreeEquiv (r : ℕ) :
    DualHom K σ (Fin r → WeylAlgebra K σ) ≃ₗ[WeylAlgebra K σ] (Fin r → WeylAlgebra K σ) where
  toFun φ i := transposeOp K (φ.val (Pi.single i 1))
  invFun v :=
    ⟨∑ i : Fin r, (LinearMap.mulRight (WeylAlgebra K σ) (transposeOp K (v i))).comp
      (LinearMap.proj i)⟩
  left_inv φ := DualHom.ext <| LinearMap.ext fun x ↦ by
    have hsum_single : x = ∑ i : Fin r, x i • Pi.single i (1 : WeylAlgebra K σ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hsum_single]
    rw [map_sum]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.mulRight_apply, transposeOp_invol, map_smul, smul_eq_mul]
  right_inv v := by
    ext j
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.mulRight_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transposeOp_invol]
  map_add' _ _ := by ext i; exact transposeOp_add K _ _
  map_smul' w φ := by
    ext i
    change transposeOp K (φ.val (Pi.single i 1) * transposeOp K w) =
      w * transposeOp K (φ.val (Pi.single i 1))
    rw [transposeOp_mul, transposeOp_invol]

@[simp] theorem dualHomFreeEquiv_apply (r : ℕ)
    (φ : DualHom K σ (Fin r → WeylAlgebra K σ)) (i : Fin r) :
    dualHomFreeEquiv K σ r φ i = transposeOp K (φ.val (Pi.single i 1)) := rfl

@[simp] theorem dualHomFreeEquiv_symm_apply (r : ℕ)
    (v : Fin r → WeylAlgebra K σ) (x : Fin r → WeylAlgebra K σ) :
    ((dualHomFreeEquiv K σ r).symm v).val x = ∑ i : Fin r, x i * transposeOp K (v i) := by
  simp [dualHomFreeEquiv, LinearMap.sum_apply]

variable (K σ) in
/-- Natural evaluation map `F →ₗ[W_σ(K)] DualHom K σ (DualHom K σ F)` sending `x ↦ (φ ↦ τ(φ x))`. -/
@[expose] noncomputable def evalDualHom (F : Type u) [AddCommGroup F]
    [Module (WeylAlgebra K σ) F] :
    F →ₗ[WeylAlgebra K σ] DualHom K σ (DualHom K σ F) where
  toFun x :=
    ⟨{ toFun := fun φ ↦ transposeOp K (φ.val x)
       map_add' := fun _ _ ↦ transposeOp_add K _ _
       map_smul' := fun w φ ↦ by
         change transposeOp K (φ.val x * transposeOp K w) = w * transposeOp K (φ.val x)
         rw [transposeOp_mul, transposeOp_invol] }⟩
  map_add' _ _ := DualHom.ext <| LinearMap.ext fun φ ↦ by
    change transposeOp K (φ.val (_ + _)) = _
    rw [map_add, transposeOp_add]; rfl
  map_smul' a x := DualHom.ext <| LinearMap.ext fun φ ↦ by
    change transposeOp K (φ.val (a • x)) = transposeOp K (φ.val x) * transposeOp K a
    rw [φ.val.map_smul, smul_eq_mul, transposeOp_mul]

@[simp] theorem evalDualHom_apply (F : Type u) [AddCommGroup F] [Module (WeylAlgebra K σ) F]
    (x : F) (φ : DualHom K σ F) :
    (evalDualHom K σ F x).val φ = transposeOp K (φ.val x) := rfl

theorem evalDualHom_naturality {F G : Type u} [AddCommGroup F] [Module (WeylAlgebra K σ) F]
    [AddCommGroup G] [Module (WeylAlgebra K σ) G] (f : F →ₗ[WeylAlgebra K σ] G) (x : F) :
    dualHomPrecomp (dualHomPrecomp f) (evalDualHom K σ F x) = evalDualHom K σ G (f x) := by
  ext φ; rfl

private theorem transposeOp_sum {ι : Type*} (s : Finset ι) (f : ι → WeylAlgebra K σ) :
    transposeOp K (∑ i ∈ s, f i) = ∑ i ∈ s, transposeOp K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem evalDualHom_free_bijective (r : ℕ) :
    Function.Bijective (evalDualHom K σ (Fin r → WeylAlgebra K σ)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun Φ ↦ ?_⟩
  · ext i
    have h0 := congrArg (fun Ψ : DualHom K σ (DualHom K σ (Fin r → WeylAlgebra K σ)) ↦
      transposeOp K (Ψ.val ((dualHomFreeEquiv K σ r).symm (Pi.single i 1)))) hx
    simp only [evalDualHom_apply, transposeOp_invol, DualHom.val_zero, LinearMap.zero_apply,
      transposeOp_zero] at h0
    have hval : ((dualHomFreeEquiv K σ r).symm (Pi.single i 1)).val x = x i := by
      simp only [dualHomFreeEquiv, LinearEquiv.coe_symm_mk, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulRight_apply,
        Pi.single_apply, apply_ite (transposeOp K), transposeOp_one, transposeOp_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hval.symm.trans h0
  · let x : Fin r → WeylAlgebra K σ := fun i ↦
      transposeOp K (Φ.val ((dualHomFreeEquiv K σ r).symm (Pi.single i 1)))
    refine ⟨x, DualHom.ext <| LinearMap.ext fun φ ↦ ?_⟩
    let v := dualHomFreeEquiv K σ r φ
    have hv : φ = (dualHomFreeEquiv K σ r).symm v :=
      ((dualHomFreeEquiv K σ r).symm_apply_apply φ).symm
    have hv_sum : v = ∑ i : Fin r, v i • Pi.single i (1 : WeylAlgebra K σ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, hv_sum, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    change transposeOp K (φ.val x) = _
    have hφ_x : φ.val x = ∑ i : Fin r, x i * transposeOp K (v i) := by
      rw [hv]; simp [dualHomFreeEquiv, LinearMap.sum_apply]
    rw [hφ_x, transposeOp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [x]
    rw [transposeOp_mul, transposeOp_invol, transposeOp_invol]

private theorem dualHom_retract_of_projective (P : Type u) [AddCommGroup P]
    [Module (WeylAlgebra K σ) P] [Module.Finite (WeylAlgebra K σ) P]
    [Module.Projective (WeylAlgebra K σ) P] :
    ∃ (r : ℕ) (π : (Fin r → WeylAlgebra K σ) →ₗ[WeylAlgebra K σ] P)
      (s : P →ₗ[WeylAlgebra K σ] (Fin r → WeylAlgebra K σ)),
      π.comp s = LinearMap.id := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' (WeylAlgebra K σ) P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  exact ⟨r, π, s, hs⟩

/-- The transpose-twisted dual `DualHom K σ P` of a finitely generated projective
`WeylAlgebra K σ`-module `P` is finitely generated. -/
theorem finite_dualHom_of_projective (P : Type u) [AddCommGroup P]
    [Module (WeylAlgebra K σ) P] [Module.Finite (WeylAlgebra K σ) P]
    [Module.Projective (WeylAlgebra K σ) P] :
    Module.Finite (WeylAlgebra K σ) (DualHom K σ P) := by
  obtain ⟨r, π, s, hs⟩ := dualHom_retract_of_projective (K := K) (σ := σ) P
  have _ : Module.Finite (WeylAlgebra K σ) (DualHom K σ (Fin r → WeylAlgebra K σ)) :=
    Module.Finite.equiv (dualHomFreeEquiv K σ r).symm
  refine Module.Finite.of_surjective (dualHomPrecomp s) fun φ ↦
    ⟨dualHomPrecomp π φ, ?_⟩
  change ((dualHomPrecomp s).comp (dualHomPrecomp π)) φ = φ
  rw [← dualHomPrecomp_comp, hs, dualHomPrecomp_id, LinearMap.id_apply]

/-- The transpose-twisted dual `DualHom K σ P` of a finitely generated projective
`WeylAlgebra K σ`-module `P` is projective. -/
theorem projective_dualHom_of_projective (P : Type u) [AddCommGroup P]
    [Module (WeylAlgebra K σ) P] [Module.Finite (WeylAlgebra K σ) P]
    [Module.Projective (WeylAlgebra K σ) P] :
    Module.Projective (WeylAlgebra K σ) (DualHom K σ P) := by
  obtain ⟨r, π, s, hs⟩ := dualHom_retract_of_projective (K := K) (σ := σ) P
  have hcomp : ((dualHomPrecomp s).comp (dualHomFreeEquiv K σ r).symm.toLinearMap).comp
      ((dualHomFreeEquiv K σ r).toLinearMap.comp (dualHomPrecomp π)) = LinearMap.id := by
    ext φ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.id_apply]
    change ((dualHomPrecomp s).comp (dualHomPrecomp π) φ).val x = φ.val x
    rw [← dualHomPrecomp_comp, hs, dualHomPrecomp_id, LinearMap.id_apply]
  exact Module.Projective.of_split _ _ hcomp

/-- Double-dual evaluation `evalDualHom K σ P` is bijective for every finitely generated
projective left `WeylAlgebra K σ`-module `P`. -/
theorem evalDualHom_bijective_of_projective (P : Type u) [AddCommGroup P]
    [Module (WeylAlgebra K σ) P] [Module.Finite (WeylAlgebra K σ) P]
    [Module.Projective (WeylAlgebra K σ) P] :
    Function.Bijective (evalDualHom K σ P) := by
  obtain ⟨r, π, s, hs⟩ := dualHom_retract_of_projective (K := K) (σ := σ) P
  have hbij := evalDualHom_free_bijective (K := K) (σ := σ) r
  refine ⟨fun x y hxy ↦ ?_, fun Φ ↦ ?_⟩
  · have heq : evalDualHom K σ (Fin r → WeylAlgebra K σ) (s x) =
        evalDualHom K σ (Fin r → WeylAlgebra K σ) (s y) := by
      rw [← evalDualHom_naturality s x, ← evalDualHom_naturality s y, hxy]
    have hsxy := hbij.1 heq
    have hx : π (s x) = x := LinearMap.congr_fun hs x
    have hy : π (s y) = y := LinearMap.congr_fun hs y
    exact hx.symm.trans ((congrArg π hsxy).trans hy)
  · obtain ⟨x', hx'⟩ := hbij.2 (dualHomPrecomp (dualHomPrecomp s) Φ)
    refine ⟨π x', ?_⟩
    rw [← evalDualHom_naturality π x', hx']
    change (dualHomPrecomp (dualHomPrecomp π)).comp (dualHomPrecomp (dualHomPrecomp s)) Φ = Φ
    rw [← dualHomPrecomp_comp, ← dualHomPrecomp_comp, hs, dualHomPrecomp_id, dualHomPrecomp_id,
      LinearMap.id_apply]

variable (K σ) in
/-- Left `WeylAlgebra K σ`-linear isomorphism `P ≃ₗ DualHom K σ (DualHom K σ P)` for every
finitely generated projective module `P`. -/
@[expose] noncomputable def evalDualHomEquiv (P : Type u) [AddCommGroup P]
    [Module (WeylAlgebra K σ) P] [Module.Finite (WeylAlgebra K σ) P]
    [Module.Projective (WeylAlgebra K σ) P] :
    P ≃ₗ[WeylAlgebra K σ] DualHom K σ (DualHom K σ P) :=
  LinearEquiv.ofBijective (evalDualHom K σ P) (evalDualHom_bijective_of_projective P)

@[simp] theorem evalDualHomEquiv_apply (P : Type u) [AddCommGroup P]
    [Module (WeylAlgebra K σ) P] [Module.Finite (WeylAlgebra K σ) P]
    [Module.Projective (WeylAlgebra K σ) P] (x : P) :
    evalDualHomEquiv K σ P x = evalDualHom K σ P x := rfl

private theorem dualHomPrecomp_injective_of_surjective {F G : Type u} [AddCommGroup F]
    [Module (WeylAlgebra K σ) F] [AddCommGroup G] [Module (WeylAlgebra K σ) G]
    {f : F →ₗ[WeylAlgebra K σ] G} (hf : Function.Surjective f) :
    Function.Injective (dualHomPrecomp f : DualHom K σ G →ₗ[WeylAlgebra K σ] DualHom K σ F) :=
  (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ DualHom.ext <| LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun ψ : DualHom K σ F ↦ ψ.val x) hφ

private theorem dualHomPrecomp_exact {A B C : Type u} [AddCommGroup A]
    [Module (WeylAlgebra K σ) A] [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C] {ι : A →ₗ[WeylAlgebra K σ] B}
    {π : B →ₗ[WeylAlgebra K σ] C} (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    Function.Exact (dualHomPrecomp π : DualHom K σ C →ₗ[WeylAlgebra K σ] DualHom K σ B)
      (dualHomPrecomp ι) := by
  intro φ
  constructor
  · intro hφ
    have hker : LinearMap.ker π ≤ LinearMap.ker φ.val := fun b hb ↦ by
      obtain ⟨a, rfl⟩ := (hex b).mp hb
      exact congrArg (fun ψ : DualHom K σ A ↦ ψ.val a) hφ
    let q : C →ₗ[WeylAlgebra K σ] WeylAlgebra K σ :=
      ((LinearMap.ker π).liftQ φ.val hker).comp
        (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap
    refine ⟨⟨q⟩, DualHom.ext <| LinearMap.ext fun b ↦ ?_⟩
    change q (π b) = φ.val b
    dsimp only [q, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [show (LinearMap.quotKerEquivOfSurjective π hπ).symm (π b) = (LinearMap.ker π).mkQ b from
      (LinearEquiv.symm_apply_eq _).mpr rfl]
    exact Submodule.liftQ_apply _ _ _
  · rintro ⟨ψ, rfl⟩
    exact DualHom.ext <| LinearMap.ext fun a ↦ by
      change ψ.val (π (ι a)) = 0
      rw [(hex (ι a)).mpr ⟨a, rfl⟩, map_zero]

end DualHomFunctoriality

/-! ### 2. Holonomicity of `holonomicDual` -/

section HolonomicityOfDual

universe u

/-- **Holonomicity of the dual** (proved purely under standard Lean axioms): for any holonomic
left `WeylAlgebra K σ`-module `M`, `holonomicDual K σ M` is holonomic. -/
theorem isHolonomic_holonomicDual_proved {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    IsHolonomic K σ (holonomicDual K σ M) := by
  have _ : Module.Finite (WeylAlgebra K σ) M := hM.moduleFinite
  obtain ⟨Γ, _, hΓ⟩ :=
    (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration K σ) (M := M)).mpr
      inferInstance
  let init : FilteredFreeResolution K σ := ⟨M, Γ, hΓ⟩
  let P := AssociatedGraded (bernsteinFiltration K σ)
  have _ : IsDomain P := isDomain_associatedGradedBernstein K σ
  have _ : Algebra.FiniteType K P := finiteType_associatedGradedBernstein K σ
  have _ : IsRegularRing P := isRegularRing_associatedGradedBernstein K σ
  have _ : Module.Finite P (AssociatedGradedModule init.Γ) :=
    ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) Γ).mp hΓ).2
  let n := Fintype.card σ
  have hle_ext := supportDim_gr_dualCohom_le_ext init (j := n) (by omega)
  have hle_reg := supportDim_ext_le_reg K P (ringKrullDim_associatedGradedBernstein K σ)
    (AssociatedGradedModule init.Γ) n
  have hif : (if n ≤ 2 * Fintype.card σ then ((2 * Fintype.card σ - n : ℕ) : WithBot ℕ∞)
      else ⊥) = ((n : ℕ) : WithBot ℕ∞) := by
    split_ifs with hn
    · rw [show 2 * Fintype.card σ - n = n by omega]
    · omega
  have hdim : Module.supportDim P (AssociatedGradedModule (dualCohomFilt init n)) ≤
      ((n : ℕ) : WithBot ℕ∞) := (hle_ext.trans hle_reg).trans_eq hif
  have hcohom : IsHolonomic K σ (DualCohom init n) :=
    isHolonomic_of_supportDim_le (dualCohomFilt init n)
      (isGoodModuleFiltration_dualCohomFilt init n) hdim
  exact hcohom.of_surjective (dualCohomEquivWeylExt init n).surjective

end HolonomicityOfDual

/-! ### 3. Reflexive Biduality of Holonomic Modules -/

section Biduality

universe u

@[reducible] private noncomputable def shortComplexOfExact {K σ A B C : Type u} [Field K]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hex : Function.Exact ι π) : ShortComplex (ModuleCat.{u} (WeylAlgebra K σ)) where
  X₁ := ModuleCat.of (WeylAlgebra K σ) A
  X₂ := ModuleCat.of (WeylAlgebra K σ) B
  X₃ := ModuleCat.of (WeylAlgebra K σ) C
  f := ModuleCat.ofHom ι
  g := ModuleCat.ofHom π
  zero := ModuleCat.hom_ext <| LinearMap.ext fun a ↦ (hex (ι a)).mpr ⟨a, rfl⟩

private theorem shortExact_of_exact {K σ A B C : Type u} [Field K]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    (shortComplexOfExact (K := K) (σ := σ) hex).ShortExact :=
  ModuleCat.shortComplex_shortExact _ hex hι hπ

private noncomputable def dualBoundary {K σ A B C : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    DualHom K σ A →ₗ[WeylAlgebra K σ] WeylExt K σ C 1 :=
  let hS := shortExact_of_exact (K := K) (σ := σ) hι hπ hex
  { toFun := fun φ ↦
      ⟨hS.extClass.comp
        (Abelian.Ext.mk₀ (ModuleCat.ofHom φ.val :
          (shortComplexOfExact (K := K) (σ := σ) hex).X₁ ⟶
            ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)))
        (add_zero 1)⟩
    map_add' := fun φ ψ ↦ WeylExt.ext <| by
      let f₁ : (shortComplexOfExact (K := K) (σ := σ) hex).X₁ ⟶
          ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ) := ModuleCat.ofHom φ.val
      let f₂ : (shortComplexOfExact (K := K) (σ := σ) hex).X₁ ⟶
          ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ) := ModuleCat.ofHom ψ.val
      change hS.extClass.comp (Abelian.Ext.mk₀ (f₁ + f₂)) (add_zero 1) =
        hS.extClass.comp (Abelian.Ext.mk₀ f₁) (add_zero 1) +
        hS.extClass.comp (Abelian.Ext.mk₀ f₂) (add_zero 1)
      rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
    map_smul' := fun w φ ↦ WeylExt.ext <| by
      rw [RingHom.id_apply, WeylExt.val_weylSMul]
      let f : (shortComplexOfExact (K := K) (σ := σ) hex).X₁ ⟶
          ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ) := ModuleCat.ofHom φ.val
      let f' : (shortComplexOfExact (K := K) (σ := σ) hex).X₁ ⟶
          ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ) := ModuleCat.ofHom (w • φ).val
      change hS.extClass.comp (Abelian.Ext.mk₀ f') (add_zero 1) =
        (hS.extClass.comp (Abelian.Ext.mk₀ f) (add_zero 1)).comp
          (Abelian.Ext.mk₀ (rightTransposeEnd K σ w)) (add_zero 1)
      have hm : f' = f ≫ rightTransposeEnd K σ w :=
        ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
          change φ.val x * transposeOp K w = φ.val x * (transposeAlgEquiv K σ w).unop
          rfl
      rw [hm, ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero] }

private theorem dualBoundary_surjective {K σ A B C : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B] [Module.Projective (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    Function.Surjective (dualBoundary (K := K) (σ := σ) hι hπ hex) := by
  let hS := shortExact_of_exact (K := K) (σ := σ) hι hπ hex
  have _ : Projective (shortComplexOfExact (K := K) (σ := σ) hex).X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of (WeylAlgebra K σ) B)
  intro y
  obtain ⟨z, hz⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS _ y.val
    (Abelian.Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 z
  exact ⟨⟨g.hom⟩, WeylExt.ext hz⟩

private theorem ker_dualBoundary {K σ A B C : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    LinearMap.ker (dualBoundary (K := K) (σ := σ) hι hπ hex) =
      LinearMap.range (dualHomPrecomp ι) := by
  let hS := shortExact_of_exact (K := K) (σ := σ) hι hπ hex
  ext φ
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hφ
    have h0 : hS.extClass.comp
        (Abelian.Ext.mk₀ (ModuleCat.ofHom φ.val :
          (shortComplexOfExact (K := K) (σ := σ) hex).X₁ ⟶
            ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)))
        (add_zero 1) = 0 := congrArg WeylExt.val hφ
    obtain ⟨z, hz⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS _ _ (add_zero 1) h0
    obtain ⟨ψ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 z
    rw [Abelian.Ext.mk₀_comp_mk₀] at hz
    have hc := congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hz)
    refine ⟨⟨ψ.hom⟩, DualHom.ext <| LinearMap.ext fun a ↦ ?_⟩
    exact congrArg (· a) hc
  · rintro ⟨ψ, rfl⟩
    apply WeylExt.ext
    let fψ : (shortComplexOfExact (K := K) (σ := σ) hex).X₂ ⟶
        ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ) := ModuleCat.ofHom ψ.val
    change hS.extClass.comp
      (Abelian.Ext.mk₀ ((shortComplexOfExact (K := K) (σ := σ) hex).f ≫ fψ)) (add_zero 1) = 0
    rw [← Abelian.Ext.mk₀_comp_mk₀]
    exact (TauCeti.exact_precomp₁ hS _ 0 1 (add_zero 1) _).mpr ⟨Abelian.Ext.mk₀ fψ, rfl⟩

private noncomputable def precompExtEquiv {K σ A B C : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B] [Module.Projective (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (j : ℕ) :
    WeylExt K σ A (j + 1) ≃ₗ[WeylAlgebra K σ] WeylExt K σ C (j + 2) := by
  let hS := shortExact_of_exact (K := K) (σ := σ) hι hπ hex
  have _ : Projective (shortComplexOfExact (K := K) (σ := σ) hex).X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of (WeylAlgebra K σ) B)
  let extC : Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) C)
      (ModuleCat.of (WeylAlgebra K σ) A) 1 := hS.extClass
  let preAddHom :
      Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) A)
          (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) (j + 1) →+
        Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) C)
          (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) (j + 2) :=
    ⟨⟨fun e ↦ extC.comp e (show 1 + (j + 1) = j + 2 by omega),
      by rw [Abelian.Ext.comp_zero]⟩,
      fun _ _ ↦ Abelian.Ext.comp_add _ _ _ (show 1 + (j + 1) = j + 2 by omega)⟩
  let hbij : Function.Bijective preAddHom := TauCeti.precomp_extClass_bijective hS _ j
  let preAdd := AddEquiv.ofBijective preAddHom hbij
  let addEqv : WeylExt K σ A (j + 1) ≃+ WeylExt K σ C (j + 2) :=
    (WeylExt.toExtAddEquiv K σ A (j + 1)).trans
      (preAdd.trans (WeylExt.toExtAddEquiv K σ C (j + 2)).symm)
  exact
    { toFun := addEqv
      invFun := addEqv.symm
      left_inv := addEqv.left_inv
      right_inv := addEqv.right_inv
      map_add' := fun x y ↦ addEqv.map_add x y
      map_smul' := fun w α ↦ WeylExt.ext <| by
        rw [RingHom.id_apply, WeylExt.val_weylSMul]
        change extC.comp (w • α).val (show 1 + (j + 1) = j + 2 by omega) =
          (extC.comp α.val (show 1 + (j + 1) = j + 2 by omega)).comp
            (Abelian.Ext.mk₀ (rightTransposeEnd K σ w)) (add_zero (j + 2))
        rw [WeylExt.val_weylSMul]
        exact (Abelian.Ext.comp_assoc_of_third_deg_zero extC α.val
          (Abelian.Ext.mk₀ (rightTransposeEnd K σ w))
          (show 1 + (j + 1) = j + 2 by omega)).symm }

private noncomputable def weylExtEquivOfEquiv {K σ A B : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    (e : A ≃ₗ[WeylAlgebra K σ] B) (j : ℕ) :
    WeylExt K σ B j ≃ₗ[WeylAlgebra K σ] WeylExt K σ A j where
  toFun := WeylExt.precompLinearMap e.toLinearMap j
  invFun := WeylExt.precompLinearMap e.symm.toLinearMap j
  left_inv α := WeylExt.ext <| by
    change (Abelian.Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp
      ((Abelian.Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp α.val (zero_add j)) (zero_add j) =
      α.val
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add j)]
    simp only [Abelian.Ext.mk₀_comp_mk₀]
    have hid : (ModuleCat.ofHom e.symm.toLinearMap ≫ ModuleCat.ofHom e.toLinearMap) = 𝟙 _ :=
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ e.apply_symm_apply x
    rw [hid, Abelian.Ext.mk₀_id_comp]
  right_inv α := WeylExt.ext <| by
    change (Abelian.Ext.mk₀ (ModuleCat.ofHom e.toLinearMap)).comp
      ((Abelian.Ext.mk₀ (ModuleCat.ofHom e.symm.toLinearMap)).comp α.val (zero_add j))
      (zero_add j) = α.val
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add j)]
    simp only [Abelian.Ext.mk₀_comp_mk₀]
    have hid : (ModuleCat.ofHom e.toLinearMap ≫ ModuleCat.ofHom e.symm.toLinearMap) = 𝟙 _ :=
      ModuleCat.hom_ext <| LinearMap.ext fun x ↦ e.symm_apply_apply x
    rw [hid, Abelian.Ext.mk₀_id_comp]
  map_add' x y := map_add _ x y
  map_smul' w x := map_smul _ w x

private noncomputable def dualHomEquivOfEquiv {K σ A B : Type u} [Field K]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    (e : A ≃ₗ[WeylAlgebra K σ] B) :
    DualHom K σ B ≃ₗ[WeylAlgebra K σ] DualHom K σ A where
  toFun := dualHomPrecomp e.toLinearMap
  invFun := dualHomPrecomp e.symm.toLinearMap
  left_inv φ := DualHom.ext <| LinearMap.ext fun b ↦ by
    change φ.val (e (e.symm b)) = φ.val b; simp
  right_inv φ := DualHom.ext <| LinearMap.ext fun a ↦ by
    change φ.val (e.symm (e a)) = φ.val a; simp
  map_add' x y := map_add _ x y
  map_smul' w x := map_smul _ w x

private theorem subsingleton_dualHom_of_subsingleton_weylExt_zero {K σ M : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    (h0 : Subsingleton (WeylExt K σ M 0)) : Subsingleton (DualHom K σ M) :=
  subsingleton_iff_forall_eq 0 |>.mpr fun φ ↦ by
    have heq : (⟨Abelian.Ext.mk₀ (ModuleCat.ofHom φ.val)⟩ : WeylExt K σ M 0) = 0 :=
      Subsingleton.elim _ _
    have hex0 : Abelian.Ext.mk₀ (ModuleCat.ofHom φ.val) = Abelian.Ext.mk₀ 0 := by
      have := congrArg WeylExt.val heq
      simpa [WeylExt.val_zero, Abelian.Ext.mk₀_zero] using this
    have hc := congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hex0)
    exact DualHom.ext hc

private theorem surjective_dualHomPrecomp_of_subsingleton_ext_one {K σ A B C : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup A] [Module (WeylAlgebra K σ) A]
    [AddCommGroup B] [Module (WeylAlgebra K σ) B]
    [AddCommGroup C] [Module (WeylAlgebra K σ) C]
    {ι : A →ₗ[WeylAlgebra K σ] B} {π : B →ₗ[WeylAlgebra K σ] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (h1 : Subsingleton (WeylExt K σ C 1)) :
    Function.Surjective (dualHomPrecomp ι : DualHom K σ B →ₗ[WeylAlgebra K σ] DualHom K σ A) :=
  fun φ ↦ (LinearMap.mem_range).mp <| by
    rw [← ker_dualBoundary (K := K) (σ := σ) hι hπ hex, LinearMap.mem_ker]
    exact Subsingleton.elim _ _

private theorem rightExact_dual_of_inductiveResolution {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) :
    ∃ δ : DualHom K σ (res.N (m + 1)) →ₗ[WeylAlgebra K σ] WeylExt K σ (res.N 0) (m + 1),
      Function.Surjective δ ∧
        LinearMap.ker δ = LinearMap.range (dualHomPrecomp (res.ι m)) := by
  have hchain : ∀ k : ℕ, k ≤ m →
      Nonempty (WeylExt K σ (res.N k) (m + 1 - k) ≃ₗ[WeylAlgebra K σ]
        WeylExt K σ (res.N 0) (m + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨WeylExt.castDeg (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨e⟩ := ih (by omega)
      let eStep := (WeylExt.castDeg (show m + 1 - (k + 1) = (m - (k + 1)) + 1 by omega)).trans
        ((precompExtEquiv (res.inj k) (res.surj k) (res.exact k) (m - (k + 1))).trans
          (WeylExt.castDeg (show (m - (k + 1)) + 2 = m + 1 - k by omega)))
      exact ⟨eStep.trans e⟩
  obtain ⟨e⟩ := hchain m le_rfl
  let e1 := (WeylExt.castDeg (show 1 = m + 1 - m by omega)).trans e
  let δ := e1.toLinearMap.comp (dualBoundary (res.inj m) (res.surj m) (res.exact m))
  refine ⟨δ, e1.surjective.comp (dualBoundary_surjective (res.inj m) (res.surj m) (res.exact m)),
    ?_⟩
  rw [LinearMap.ker_comp, e1.ker, Submodule.comap_bot,
    ker_dualBoundary (res.inj m) (res.surj m) (res.exact m)]

private structure FinStepData (D : Type u) [Ring D] where
  Z : Type u
  [addZ : AddCommGroup Z]
  [modZ : Module D Z]
  [finZ : Module.Finite D Z]
  r : ℕ
  π : (Fin r → D) →ₗ[D] Z
  surj : Function.Surjective π

attribute [instance] FinStepData.addZ FinStepData.modZ FinStepData.finZ

private noncomputable def mkFinStepData (D : Type u) [Ring D] (Z : Type u)
    [AddCommGroup Z] [Module D Z] [Module.Finite D Z] : FinStepData D :=
  let h := Module.Finite.exists_fin' D Z
  ⟨Z, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

private noncomputable def nextFinStepData (D : Type u) [Ring D] [IsNoetherianRing D]
    (s : FinStepData D) : FinStepData D :=
  have _ : IsNoetherian D (Fin s.r → D) := inferInstance
  have hfg : (LinearMap.ker s.π).FG := IsNoetherian.noetherian _
  have _ : Module.Finite D (LinearMap.ker s.π) := Module.Finite.iff_fg.mpr hfg
  mkFinStepData D (LinearMap.ker s.π)

private noncomputable def iterFinStepData (D : Type u) [Ring D] [IsNoetherianRing D]
    (s₀ : FinStepData D) : ℕ → FinStepData D
  | 0 => s₀
  | k + 1 => nextFinStepData D (iterFinStepData D s₀ k)

private noncomputable def iterFinStepData_ι (D : Type u) [Ring D] [IsNoetherianRing D]
    (s₀ : FinStepData D) (k : ℕ) :
    (iterFinStepData D s₀ (k + 1)).Z →ₗ[D] (Fin (iterFinStepData D s₀ k).r → D) := by
  change (nextFinStepData D (iterFinStepData D s₀ k)).Z →ₗ[D] _
  dsimp only [nextFinStepData, mkFinStepData]
  exact (LinearMap.ker (iterFinStepData D s₀ k).π).subtype

private noncomputable def finInductiveResolution {K σ : Type u} [Field K] [CharZero K]
    [Finite σ] (M : Type u) [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] :
    InductiveResolution (WeylAlgebra K σ) :=
  let _ := Fintype.ofFinite σ
  have _ : IsNoetherianRing (WeylAlgebra K σ) := inferInstance
  let seq := iterFinStepData (WeylAlgebra K σ) (mkFinStepData (WeylAlgebra K σ) M)
  { N := fun k ↦ (seq k).Z
    F := fun k ↦ Fin (seq k).r → WeylAlgebra K σ
    ι := fun k ↦ iterFinStepData_ι (WeylAlgebra K σ) (mkFinStepData (WeylAlgebra K σ) M) k
    π := fun k ↦ (seq k).π
    surj := fun k ↦ (seq k).surj
    inj := fun k ↦ Submodule.subtype_injective _
    exact := fun k x ↦ by
      change (seq k).π x = 0 ↔ ∃ y : LinearMap.ker (seq k).π, y.1 = x
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩ }

private theorem finInductiveResolution_finite_F {K σ : Type u} [Field K] [CharZero K]
    [Finite σ] (M : Type u) [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] (k : ℕ) :
    Module.Finite (WeylAlgebra K σ) ((finInductiveResolution (K := K) (σ := σ) M).F k) := by
  dsimp only [finInductiveResolution]
  exact inferInstanceAs (Module.Finite (WeylAlgebra K σ) (Fin _ → WeylAlgebra K σ))

private theorem finInductiveResolution_finite_N {K σ : Type u} [Field K] [CharZero K]
    [Finite σ] (M : Type u) [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] (k : ℕ) :
    Module.Finite (WeylAlgebra K σ) ((finInductiveResolution (K := K) (σ := σ) M).N k) := by
  let _ := Fintype.ofFinite σ
  have _ : IsNoetherianRing (WeylAlgebra K σ) := inferInstance
  exact (iterFinStepData (WeylAlgebra K σ) (mkFinStepData (WeylAlgebra K σ) M) k).finZ

private theorem finInductiveResolution_projective_N {K σ : Type u} [Field K] [CharZero K]
    [Finite σ] (M : Type u) [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] (n : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of (WeylAlgebra K σ) M) n) :
    Module.Projective (WeylAlgebra K σ) ((finInductiveResolution (K := K) (σ := σ) M).N n) := by
  let res := finInductiveResolution (K := K) (σ := σ) M
  let D := WeylAlgebra K σ
  have hpd_k : ∀ k : ℕ, k ≤ n →
      HasProjectiveDimensionLE (ModuleCat.of D (res.N k)) (n - k) := by
    intro k
    induction k with
    | zero => intro _; exact hpd
    | succ k ih =>
      intro hk
      have hkp : HasProjectiveDimensionLE (ModuleCat.of D (res.N k)) ((n - (k + 1)) + 1) := by
        simpa [show n - k = (n - (k + 1)) + 1 by omega] using ih (by omega)
      have _ : HasProjectiveDimensionLE (ModuleCat.of D ↥(LinearMap.ker (res.π k)))
          (n - (k + 1)) :=
        (LinearMap.hasProjectiveDimensionLE_succ_iff_ker (res.surj k) (n - (k + 1))).mp hkp
      let eKer : ↥(LinearMap.ker (res.π k)) ≃ₗ[D] res.N (k + 1) :=
        { toFun := fun x ↦ x
          invFun := fun x ↦ x
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact hasProjectiveDimensionLT_of_iso eKer.toModuleIso _
  have _ : HasProjectiveDimensionLT (ModuleCat.of D (res.N n)) 1 := by
    simpa [Nat.sub_self] using hpd_k n le_rfl
  exact ModuleCat.projective_of_module_projective (ModuleCat.of D (res.N n))

private theorem subsingleton_weylExt_res_N_of_lt {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (n : ℕ)
    (hzero : ∀ j : ℕ, j < n → Subsingleton (WeylExt K σ (res.N 0) j)) :
    ∀ k j : ℕ, 1 ≤ j → j < n - k → Subsingleton (WeylExt K σ (res.N k) j) := by
  intro k
  induction k with
  | zero => intro j _ hj; exact hzero j (by simpa using hj)
  | succ k ih =>
    intro j hj1 hjn
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hprev := ih (j' + 2) (by omega) (by omega)
    exact (precompExtEquiv (res.inj k) (res.surj k) (res.exact k) j').toEquiv.subsingleton_congr.mpr
      hprev

private theorem projective_fin_ite (D : Type u) [Ring D] (P : Prop) [Decidable P]
    (A : Type u) [AddCommGroup A] [Module D A] [Module.Projective D A] :
    Module.Projective D (Fin (if P then 1 else 0) → A) := by
  by_cases hP : P
  · let e : (Fin (if P then 1 else 0) → A) ≃ₗ[D] A :=
      { toFun := fun v ↦ v ⟨0, by simp [hP]⟩
        invFun := fun a _ ↦ a
        left_inv := fun v ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj0 : j = 0 := by simp only [hP, ↓reduceIte] at hj; omega
          subst hj0; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Projective.of_equiv' e.symm
  · have hzero : ∀ v : Fin (if P then 1 else 0) → A, v = 0 := fun v ↦
      funext fun ⟨_, hj⟩ ↦ False.elim (by simp only [hP, ↓reduceIte] at hj; omega)
    exact Module.Projective.of_split (0 : (Fin (if P then 1 else 0) → A) →ₗ[D] (Fin 0 → D)) 0
      (LinearMap.ext fun v ↦ (hzero v).symm)

private noncomputable def finOneEquiv {D : Type u} [Ring D] (A : Type u)
    [AddCommGroup A] [Module D A] {P : Prop} [Decidable P] (hP : P) :
    (Fin (if P then 1 else 0) → A) ≃ₗ[D] A where
  toFun v := v ⟨0, by simp [hP]⟩
  invFun a _ := a
  left_inv v := funext fun ⟨j, hj⟩ ↦ by
    have hj0 : j = 0 := by simp only [hP, ↓reduceIte] at hj; omega
    subst hj0; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem subsingleton_fin_zero (A : Type*) {P : Prop} [Decidable P] (hP : ¬ P) :
    Subsingleton (Fin (if P then 1 else 0) → A) :=
  ⟨fun _ _ ↦ funext fun ⟨_, hj⟩ ↦ False.elim (by simp only [hP, ↓reduceIte] at hj; omega)⟩

private noncomputable def dualCastN {K σ : Type u} [Field K]
    (res : InductiveResolution (WeylAlgebra K σ)) {a b : ℕ} (h : a = b) :
    DualHom K σ (res.N a) ≃ₗ[WeylAlgebra K σ] DualHom K σ (res.N b) := by
  subst h; exact LinearEquiv.refl _ _

private noncomputable def dualCastF {K σ : Type u} [Field K]
    (res : InductiveResolution (WeylAlgebra K σ)) {a b : ℕ} (h : a = b) :
    DualHom K σ (res.F a) ≃ₗ[WeylAlgebra K σ] DualHom K σ (res.F b) := by
  subst h; exact LinearEquiv.refl _ _

@[reducible] private noncomputable def dualNodeN {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) : ℕ → Type u
  | 0 => WeylExt K σ (res.N 0) (m + 1)
  | 1 => ↥(LinearMap.range (dualHomPrecomp (res.ι m)))
  | k + 2 => Fin (if k + 1 ≤ m then 1 else 0) → DualHom K σ (res.N (m - k))

@[reducible] private noncomputable def dualNodeF {K σ : Type u} [Field K]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) : ℕ → Type u
  | 0 => DualHom K σ (res.N (m + 1))
  | 1 => DualHom K σ (res.F m)
  | k + 2 =>
    (Fin (if k + 2 ≤ m then 1 else 0) → DualHom K σ (res.F (m - (k + 1)))) ×
      (Fin (if k + 1 = m then 1 else 0) → DualHom K σ (res.N 1))

private noncomputable instance instAddDualNodeN {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) :
    ∀ k : ℕ, AddCommGroup (dualNodeN res m k)
  | 0 => inferInstance
  | 1 => inferInstance
  | _ + 2 => inferInstance

private noncomputable instance instModDualNodeN {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) :
    ∀ k : ℕ, Module (WeylAlgebra K σ) (dualNodeN res m k)
  | 0 => inferInstance
  | 1 => inferInstance
  | _ + 2 => inferInstance

private noncomputable instance instAddDualNodeF {K σ : Type u} [Field K]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) :
    ∀ k : ℕ, AddCommGroup (dualNodeF res m k)
  | 0 => inferInstance
  | 1 => inferInstance
  | _ + 2 => inferInstance

private noncomputable instance instModDualNodeF {K σ : Type u} [Field K]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) :
    ∀ k : ℕ, Module (WeylAlgebra K σ) (dualNodeF res m k)
  | 0 => inferInstance
  | 1 => inferInstance
  | _ + 2 => inferInstance

private noncomputable def dualNodeStepFEquiv {K σ : Type u} [Field K]
    (res : InductiveResolution (WeylAlgebra K σ)) (m k : ℕ) (hk : k + 2 ≤ m) :
    dualNodeF res m (k + 2) ≃ₗ[WeylAlgebra K σ] DualHom K σ (res.F (m - (k + 1))) where
  toFun p := p.1 ⟨0, by simp [hk]⟩
  invFun a := (fun _ ↦ a, 0)
  left_inv p := by
    apply Prod.ext
    · funext ⟨j, hj⟩
      have hj0 : j = 0 := by simp only [hk, ↓reduceIte] at hj; omega
      subst hj0; rfl
    · exact @Subsingleton.elim _
        (subsingleton_fin_zero (DualHom K σ (res.N 1)) (by omega : ¬ k + 1 = m)) _ _
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def dualNodeStepPi {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ)
    (δ : DualHom K σ (res.N (m + 1)) →ₗ[WeylAlgebra K σ] WeylExt K σ (res.N 0) (m + 1)) :
    ∀ k : ℕ, dualNodeF res m k →ₗ[WeylAlgebra K σ] dualNodeN res m k
  | 0 => δ
  | 1 => (dualHomPrecomp (res.ι m)).rangeRestrict
  | k + 2 =>
    { toFun := fun p _ ↦
        if h2 : k + 2 ≤ m then
          dualCastN res (by omega : m - (k + 1) + 1 = m - k)
            (dualHomPrecomp (res.ι (m - (k + 1))) (p.1 ⟨0, by simp [h2]⟩))
        else if h1 : k + 1 = m then
          dualCastN res (by omega : 1 = m - k) (p.2 ⟨0, by simp [h1]⟩)
        else 0
      map_add' := fun p q ↦ by ext j; split_ifs <;> simp
      map_smul' := fun w p ↦ by ext j; split_ifs <;> simp }

private theorem dualNodeStepPi_surj {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ)
    (δ : DualHom K σ (res.N (m + 1)) →ₗ[WeylAlgebra K σ] WeylExt K σ (res.N 0) (m + 1))
    (hδ_surj : Function.Surjective δ)
    (hsurj_step : ∀ k : ℕ, k < m →
      Function.Surjective (dualHomPrecomp (res.ι k) :
        DualHom K σ (res.F k) →ₗ[WeylAlgebra K σ] DualHom K σ (res.N (k + 1)))) :
    ∀ k : ℕ, Function.Surjective (dualNodeStepPi res m δ k)
  | 0 => hδ_surj
  | 1 => (dualHomPrecomp (res.ι m)).surjective_rangeRestrict
  | k + 2 => fun y ↦ by
    by_cases h1 : k + 1 ≤ m
    · by_cases h2 : k + 2 ≤ m
      · obtain ⟨x, hx⟩ := hsurj_step (m - (k + 1)) (by omega)
          ((dualCastN res (by omega : m - (k + 1) + 1 = m - k)).symm (y ⟨0, by simp [h1]⟩))
        refine ⟨(fun _ ↦ x, 0), ?_⟩
        ext ⟨j, hj⟩
        simp only [h1, ↓reduceIte] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [dualNodeStepPi, LinearMap.coe_mk, AddHom.coe_mk, h2, ↓reduceDIte, hx,
          LinearEquiv.apply_symm_apply]
      · have h1m : k + 1 = m := by omega
        let z := (dualCastN res (by omega : 1 = m - k)).symm (y ⟨0, by simp [h1]⟩)
        refine ⟨(0, fun _ ↦ z), ?_⟩
        ext ⟨j, hj⟩
        simp only [h1, ↓reduceIte] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [dualNodeStepPi, LinearMap.coe_mk, AddHom.coe_mk, h2, h1m, ↓reduceDIte, z,
          LinearEquiv.apply_symm_apply]
    · refine ⟨0, ?_⟩
      ext ⟨j, hj⟩
      simp only [h1, ↓reduceIte] at hj
      omega

private theorem dualNodeStepPi_eq_zero_iff {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ)
    (δ : DualHom K σ (res.N (m + 1)) →ₗ[WeylAlgebra K σ] WeylExt K σ (res.N 0) (m + 1))
    (k : ℕ) (hk : k + 2 ≤ m) (x : dualNodeF res m (k + 2)) :
    dualNodeStepPi res m δ (k + 2) x = 0 ↔
      dualHomPrecomp (res.ι (m - (k + 1))) (dualNodeStepFEquiv res m k hk x) = 0 := by
  have h1 : k + 1 ≤ m := by omega
  constructor
  · intro hx
    have hx0 := congrArg (fun v : dualNodeN res m (k + 2) ↦ v ⟨0, by simp [h1]⟩) hx
    change (if h2 : k + 2 ≤ m then
        dualCastN res (by omega : m - (k + 1) + 1 = m - k)
          (dualHomPrecomp (res.ι (m - (k + 1))) (x.1 ⟨0, by simp [h2]⟩))
      else if h1' : k + 1 = m then
        dualCastN res (by omega : 1 = m - k) (x.2 ⟨0, by simp [h1']⟩)
      else 0) = 0 at hx0
    simp only [hk, ↓reduceDIte] at hx0
    exact (map_eq_zero_iff _ (dualCastN res _).injective).mp hx0
  · intro hx
    funext ⟨j, hj⟩
    change (if h2 : k + 2 ≤ m then
        dualCastN res (by omega : m - (k + 1) + 1 = m - k)
          (dualHomPrecomp (res.ι (m - (k + 1))) (x.1 ⟨0, by simp [h2]⟩))
      else if h1' : k + 1 = m then
        dualCastN res (by omega : 1 = m - k) (x.2 ⟨0, by simp [h1']⟩)
      else 0) = 0
    simp only [hk, ↓reduceDIte]
    change dualCastN res _ (dualHomPrecomp (res.ι (m - (k + 1)))
      (dualNodeStepFEquiv res m k hk x)) = 0
    rw [hx, map_zero]

private theorem dualNodeStepPi_injective_last {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ)
    (δ : DualHom K σ (res.N (m + 1)) →ₗ[WeylAlgebra K σ] WeylExt K σ (res.N 0) (m + 1))
    {k : ℕ} (h1 : k + 1 ≤ m) (h2 : ¬ k + 2 ≤ m) :
    Function.Injective (dualNodeStepPi res m δ (k + 2)) := by
  have h1m : k + 1 = m := by omega
  intro p q hpq
  have hpq0 := congrArg (fun v : dualNodeN res m (k + 2) ↦ v ⟨0, by simp [h1]⟩) hpq
  simp only [dualNodeStepPi, h2, h1m, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk,
    EmbeddingLike.apply_eq_iff_eq] at hpq0
  apply Prod.ext
  · exact @Subsingleton.elim _ (subsingleton_fin_zero (DualHom K σ (res.F (m - (k + 1)))) h2) _ _
  · funext ⟨j, hj⟩
    have hj0 : j = 0 := by simp only [h1m, ↓reduceIte] at hj; omega
    subst hj0
    exact hpq0

private theorem dualize_inductiveResolution_ge_two {K σ : Type u} [Field K]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    (res : InductiveResolution (WeylAlgebra K σ)) (m : ℕ) (hm : 1 ≤ m)
    (hfinF : ∀ k : ℕ, Module.Finite (WeylAlgebra K σ) (res.F k))
    (hfinLast : Module.Finite (WeylAlgebra K σ) (res.N (m + 1)))
    (hprojLast : Module.Projective (WeylAlgebra K σ) (res.N (m + 1)))
    (hvan : ∀ j : ℕ, j < m + 1 → Subsingleton (WeylExt K σ (res.N 0) j)) :
    ∃ (dualRes : InductiveResolution (WeylAlgebra K σ))
      (_ : dualRes.N 0 ≃ₗ[WeylAlgebra K σ] WeylExt K σ (res.N 0) (m + 1))
      (eN : dualRes.N (m + 1) ≃ₗ[WeylAlgebra K σ] DualHom K σ (res.N 1))
      (eF : dualRes.F m ≃ₗ[WeylAlgebra K σ] DualHom K σ (res.F 1))
      (eF0 : DualHom K σ (res.F 0) ≃ₗ[WeylAlgebra K σ] DualHom K σ (res.N 1)),
      eF0.toLinearMap = dualHomPrecomp (res.ι 0) ∧
      eF.toLinearMap.comp (dualRes.ι m) = (dualHomPrecomp (res.π 1)).comp eN.toLinearMap := by
  let D := WeylAlgebra K σ
  obtain ⟨δ, hδ_surj, hδ_ker⟩ := rightExact_dual_of_inductiveResolution res m
  have _ : Module.Finite D (res.N (m + 1)) := hfinLast
  have _ : Module.Projective D (res.N (m + 1)) := hprojLast
  have hvan_step : ∀ k : ℕ, k < m → Subsingleton (WeylExt K σ (res.N k) 1) := fun k hk ↦
    subsingleton_weylExt_res_N_of_lt res (m + 1) hvan k 1 le_rfl (by omega)
  have hsurj_step : ∀ k : ℕ, k < m →
      Function.Surjective (dualHomPrecomp (res.ι k) :
        DualHom K σ (res.F k) →ₗ[D] DualHom K σ (res.N (k + 1))) := fun k hk ↦
    surjective_dualHomPrecomp_of_subsingleton_ext_one (res.inj k) (res.surj k) (res.exact k)
      (hvan_step k hk)
  have h0_sub : Subsingleton (DualHom K σ (res.N 0)) :=
    subsingleton_dualHom_of_subsingleton_weylExt_zero (hvan 0 (by omega))
  have hi0_bij : Function.Bijective
      (dualHomPrecomp (res.ι 0) : DualHom K σ (res.F 0) →ₗ[D] DualHom K σ (res.N 1)) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_, hsurj_step 0 hm⟩
    obtain ⟨ψ, rfl⟩ := (dualHomPrecomp_exact (res.surj 0) (res.exact 0) φ).mp hφ
    rw [@Subsingleton.elim _ h0_sub ψ 0, map_zero]
  let eF0 : DualHom K σ (res.F 0) ≃ₗ[D] DualHom K σ (res.N 1) :=
    LinearEquiv.ofBijective (dualHomPrecomp (res.ι 0)) hi0_bij
  have hprojN1 : Module.Projective D (DualHom K σ (res.N 1)) :=
    have _ : Module.Projective D (DualHom K σ (res.F 0)) :=
      projective_dualHom_of_projective (res.F 0)
    Module.Projective.of_equiv' eF0
  have hprojF : ∀ k : ℕ, Module.Projective D (dualNodeF res m k) := fun k ↦ match k with
    | 0 => projective_dualHom_of_projective (res.N (m + 1))
    | 1 => have _ := hfinF m; projective_dualHom_of_projective (res.F m)
    | k + 2 =>
      have _ := hfinF (m - (k + 1))
      have _ := projective_dualHom_of_projective (K := K) (σ := σ) (res.F (m - (k + 1)))
      have _ := projective_fin_ite D (k + 2 ≤ m) (DualHom K σ (res.F (m - (k + 1))))
      have _ := projective_fin_ite D (k + 1 = m) (DualHom K σ (res.N 1))
      inferInstance
  let node2Equiv : dualNodeN res m 2 ≃ₗ[D] DualHom K σ (res.N m) :=
    (finOneEquiv _ hm).trans (dualCastN res (by omega : m - 0 = m))
  let nodeKPlus2N : ∀ k : ℕ, k + 1 ≤ m →
      dualNodeN res m (k + 2) ≃ₗ[D] DualHom K σ (res.N (m - k)) := fun k hk ↦
    finOneEquiv _ hk
  let nodeKPlus2F := dualNodeStepFEquiv res m
  let ιMap : ∀ k : ℕ, dualNodeN res m (k + 1) →ₗ[D] dualNodeF res m k := fun k ↦ match k with
    | 0 => Submodule.subtype _
    | 1 => (dualHomPrecomp (res.π m)).comp node2Equiv.toLinearMap
    | k + 2 =>
      if h : k + 2 ≤ m then
        (nodeKPlus2F k h).symm.toLinearMap.comp
          ((dualHomPrecomp (res.π (m - (k + 1)))).comp (nodeKPlus2N (k + 1) h).toLinearMap)
      else 0
  have hι_inj : ∀ k : ℕ, Function.Injective (ιMap k) := fun k ↦ match k with
    | 0 => Submodule.subtype_injective _
    | 1 => (dualHomPrecomp_injective_of_surjective (res.surj m)).comp node2Equiv.injective
    | k + 2 => by
      dsimp only [ιMap]
      split_ifs with h
      · exact (nodeKPlus2F k h).symm.injective.comp
          ((dualHomPrecomp_injective_of_surjective (res.surj (m - (k + 1)))).comp
            (nodeKPlus2N (k + 1) h).injective)
      · have hsub : Subsingleton (dualNodeN res m (k + 3)) :=
          subsingleton_fin_zero _ (by omega : ¬ (k + 1 + 1 ≤ m))
        exact fun x y _ ↦ @Subsingleton.elim _ hsub x y
  have hι_exact : ∀ k : ℕ, Function.Exact (ιMap k) (dualNodeStepPi res m δ k) := fun k ↦
    match k with
    | 0 => by
      intro x
      change δ x = 0 ↔ ∃ y : ↥(LinearMap.range (dualHomPrecomp (res.ι m))), y.1 = x
      rw [← LinearMap.mem_ker, hδ_ker, LinearMap.mem_range]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨⟨x, a, ha⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    | 1 => by
      intro x
      change (dualHomPrecomp (res.ι m)).rangeRestrict x = 0 ↔ ∃ y : dualNodeN res m 2, ιMap 1 y = x
      rw [← Submodule.coe_eq_zero]
      change (dualHomPrecomp (res.ι m)) x = 0 ↔ _
      rw [dualHomPrecomp_exact (res.surj m) (res.exact m) x]
      constructor
      · rintro ⟨ψ, rfl⟩
        exact ⟨node2Equiv.symm ψ, by simp [ιMap]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨node2Equiv y, rfl⟩
    | k + 2 => by
      intro x
      by_cases h1 : k + 1 ≤ m
      · by_cases h2 : k + 2 ≤ m
        · rw [dualNodeStepPi_eq_zero_iff res m δ k h2 x,
            dualHomPrecomp_exact (res.surj (m - (k + 1))) (res.exact _)]
          simp only [ιMap, h2, ↓reduceDIte]
          constructor
          · rintro ⟨ψ, hψ⟩
            refine ⟨(nodeKPlus2N (k + 1) h2).symm ψ, ?_⟩
            change (nodeKPlus2F k h2).symm
                (dualHomPrecomp (res.π (m - (k + 1))) (nodeKPlus2N (k + 1) h2
                  ((nodeKPlus2N (k + 1) h2).symm ψ))) = x
            rw [LinearEquiv.apply_symm_apply, hψ]
            exact (dualNodeStepFEquiv res m k h2).symm_apply_apply x
          · rintro ⟨y, rfl⟩
            refine ⟨nodeKPlus2N (k + 1) h2 y, ?_⟩
            simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
            exact ((nodeKPlus2F k h2).apply_symm_apply _).symm
        · have hπ_inj := dualNodeStepPi_injective_last res m δ h1 h2
          simp only [ιMap, h2, ↓reduceDIte]
          exact ⟨fun hx ↦ ⟨0, (hπ_inj (hx.trans (map_zero _).symm)).symm⟩,
            fun ⟨_, hy⟩ ↦ by
              rw [← hy]
              change dualNodeStepPi res m δ (k + 2) 0 = 0
              exact map_zero _⟩
      · have hsubF : Subsingleton (dualNodeF res m (k + 2)) :=
          have _ := subsingleton_fin_zero (DualHom K σ (res.F (m - (k + 1))))
            (by omega : ¬ (k + 2 ≤ m))
          have _ := subsingleton_fin_zero (DualHom K σ (res.N 1)) (by omega : ¬ (k + 1 = m))
          inferInstance
        have hsubN : Subsingleton (dualNodeN res m (k + 2)) :=
          subsingleton_fin_zero (DualHom K σ (res.N (m - k))) h1
        exact ⟨fun _ ↦ ⟨0, @Subsingleton.elim _ hsubF _ _⟩,
          fun _ ↦ @Subsingleton.elim _ hsubN _ _⟩
  let dualRes : InductiveResolution D :=
    { N := dualNodeN res m
      F := dualNodeF res m
      projF := hprojF
      ι := ιMap
      π := dualNodeStepPi res m δ
      surj := dualNodeStepPi_surj res m δ hδ_surj hsurj_step
      inj := hι_inj
      exact := hι_exact }
  by_cases hm1 : m = 1
  · subst hm1
    let eN : dualRes.N 2 ≃ₗ[D] DualHom K σ (res.N 1) := node2Equiv
    let eF : dualRes.F 1 ≃ₗ[D] DualHom K σ (res.F 1) := LinearEquiv.refl D _
    refine ⟨dualRes, LinearEquiv.refl D _, eN, eF, eF0, rfl, ?_⟩
    ext y a; rfl
  · obtain ⟨m'', rfl⟩ : ∃ m'', m = m'' + 2 := ⟨m - 2, by omega⟩
    let eN : dualRes.N (m'' + 2 + 1) ≃ₗ[D] DualHom K σ (res.N 1) :=
      (nodeKPlus2N (m'' + 1) (by omega)).trans
        (dualCastN res (by omega : m'' + 2 - (m'' + 1) = 1))
    let eF : dualRes.F (m'' + 2) ≃ₗ[D] DualHom K σ (res.F 1) :=
      (nodeKPlus2F m'' (by omega)).trans
        (dualCastF res (by omega : m'' + 2 - (m'' + 1) = 1))
    refine ⟨dualRes, LinearEquiv.refl D _, eN, eF, eF0, rfl, ?_⟩
    apply LinearMap.ext
    intro y
    apply DualHom.ext
    apply LinearMap.ext
    intro a
    have h1 : m'' + 2 ≤ m'' + 2 := le_rfl
    have hpi : ιMap (m'' + 2) y = (nodeKPlus2F m'' h1).symm
        (dualHomPrecomp (res.π (m'' + 2 - (m'' + 1))) (nodeKPlus2N (m'' + 1) h1 y)) := by
      dsimp only [ιMap]; simp only [h1, ↓reduceDIte]; rfl
    change (eF (ιMap (m'' + 2) y)).val a = ((dualHomPrecomp (res.π 1)) (eN y)).val a
    dsimp only [eF, eN]
    simp only [LinearEquiv.trans_apply, hpi, LinearEquiv.apply_symm_apply]
    have hm1' : m'' + 2 - (m'' + 1) = 1 := by omega
    have hsq : ∀ {j : ℕ} (hj : j = 1) (z : DualHom K σ (res.N j)),
        (dualCastF res hj (dualHomPrecomp (res.π j) z)).val a =
          (dualHomPrecomp (res.π 1) (dualCastN res hj z)).val a := by
      rintro j rfl z; rfl
    exact hsq hm1' (nodeKPlus2N (m'' + 1) h1 y)

private noncomputable def quotEquivOfSurjKerEq {D F M₁ M₂ : Type u} [Ring D]
    [AddCommGroup F] [Module D F] [AddCommGroup M₁] [Module D M₁]
    [AddCommGroup M₂] [Module D M₂]
    {π₁ : F →ₗ[D] M₁} {π₂ : F →ₗ[D] M₂}
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (hker : LinearMap.ker π₁ = LinearMap.ker π₂) :
    M₁ ≃ₗ[D] M₂ :=
  ((LinearMap.quotKerEquivOfSurjective π₁ hπ₁).symm.trans
    (Submodule.quotEquivOfEq (LinearMap.ker π₁) (LinearMap.ker π₂) hker)).trans
      (LinearMap.quotKerEquivOfSurjective π₂ hπ₂)

private theorem bidual_isEmpty {K σ M : Type u} [Field K] [Fintype σ] [IsEmpty σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] :
    Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M)) := by
  have _ : Module.Finite K M := by
    obtain ⟨s, hs⟩ := ‹Module.Finite (WeylAlgebra K σ) M›.fg_top
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr ?_⟩
    rintro m -
    have hm : m ∈ Submodule.span (WeylAlgebra K σ) (s : Set M) := by
      rw [hs]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul w x _ hx =>
      have hw : algebraMap K (WeylAlgebra K σ) (emptyAlgEquiv K σ w) = w :=
        (emptyAlgEquiv K σ).symm_apply_apply w
      rw [← hw, algebraMap_smul]
      exact Submodule.smul_mem _ _ hx
  exact ⟨bidualEmptyLinearEquiv K σ M⟩

private theorem bidual_card_one {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    (hcard : Fintype.card σ = 1)
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M)) := by
  let D := WeylAlgebra K σ
  have _ : Module.Finite D M := hM.moduleFinite
  have hpd := hasProjectiveDimensionLE_card_of_finite (ModuleCat.of D M)
  rw [hcard] at hpd
  let res := finInductiveResolution (K := K) (σ := σ) M
  have _ : Module.Finite D (res.F 0) := finInductiveResolution_finite_F M 0
  have _ : Module.Finite D (res.N 1) := finInductiveResolution_finite_N M 1
  have _ : Module.Projective D (res.N 1) := finInductiveResolution_projective_N M 1 hpd
  have h0_sub : Subsingleton (DualHom K σ (res.N 0)) :=
    subsingleton_dualHom_of_subsingleton_weylExt_zero
      (subsingleton_weylExt_of_isHolonomic_of_ne_proved hM (by omega))
  let δ₀ : DualHom K σ (res.N 1) →ₗ[D] holonomicDual K σ (res.N 0) :=
    (WeylExt.castDeg hcard.symm).toLinearMap.comp
      (dualBoundary (res.inj 0) (res.surj 0) (res.exact 0))
  have hδ₀_surj : Function.Surjective δ₀ :=
    (WeylExt.castDeg hcard.symm).surjective.comp
      (dualBoundary_surjective (res.inj 0) (res.surj 0) (res.exact 0))
  have hδ₀_ker : LinearMap.ker δ₀ = LinearMap.range (dualHomPrecomp (res.ι 0)) := by
    dsimp only [δ₀]
    rw [LinearMap.ker_comp, (WeylExt.castDeg hcard.symm).ker, Submodule.comap_bot,
      ker_dualBoundary (res.inj 0) (res.surj 0) (res.exact 0)]
  have hi₀_inj : Function.Injective (dualHomPrecomp (res.ι 0)) :=
    (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ by
      obtain ⟨ψ, rfl⟩ := (dualHomPrecomp_exact (res.surj 0) (res.exact 0) φ).mp hφ
      rw [@Subsingleton.elim _ h0_sub ψ 0, map_zero]
  have hi₀_exact : Function.Exact (dualHomPrecomp (res.ι 0)) δ₀ := fun φ ↦ by
    rw [← LinearMap.mem_ker (f := δ₀), hδ₀_ker, LinearMap.mem_range]
    exact Set.mem_range.symm
  have _ : Module.Projective D (DualHom K σ (res.N 1)) :=
    projective_dualHom_of_projective (res.N 1)
  let δ₁ : DualHom K σ (DualHom K σ (res.F 0)) →ₗ[D]
      holonomicDual K σ (holonomicDual K σ (res.N 0)) :=
    (WeylExt.castDeg hcard.symm).toLinearMap.comp (dualBoundary hi₀_inj hδ₀_surj hi₀_exact)
  have hδ₁_surj : Function.Surjective δ₁ :=
    (WeylExt.castDeg hcard.symm).surjective.comp
      (dualBoundary_surjective hi₀_inj hδ₀_surj hi₀_exact)
  have hδ₁_ker : LinearMap.ker δ₁ =
      LinearMap.range (dualHomPrecomp (dualHomPrecomp (res.ι 0))) := by
    dsimp only [δ₁]
    rw [LinearMap.ker_comp, (WeylExt.castDeg hcard.symm).ker, Submodule.comap_bot,
      ker_dualBoundary hi₀_inj hδ₀_surj hi₀_exact]
  let δ₂ : res.F 0 →ₗ[D] holonomicDual K σ (holonomicDual K σ (res.N 0)) :=
    δ₁.comp (evalDualHomEquiv K σ (res.F 0)).toLinearMap
  have hδ₂_surj : Function.Surjective δ₂ :=
    hδ₁_surj.comp (evalDualHomEquiv K σ (res.F 0)).surjective
  have hker_eq : LinearMap.ker (res.π 0) = LinearMap.ker δ₂ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change res.π 0 x = 0 ↔ δ₁ (evalDualHom K σ (res.F 0) x) = 0
    rw [← LinearMap.mem_ker (f := δ₁), hδ₁_ker, LinearMap.mem_range, res.exact 0 x]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨evalDualHom K σ (res.N 1) y, evalDualHom_naturality (res.ι 0) y⟩
    · rintro ⟨Φ, hΦ⟩
      obtain ⟨y, rfl⟩ := (evalDualHomEquiv K σ (res.N 1)).surjective Φ
      change dualHomPrecomp (dualHomPrecomp (res.ι 0)) (evalDualHom K σ (res.N 1) y) =
        evalDualHom K σ (res.F 0) x at hΦ
      rw [evalDualHom_naturality (res.ι 0) y] at hΦ
      exact ⟨y, (evalDualHomEquiv K σ (res.F 0)).injective hΦ⟩
  exact ⟨quotEquivOfSurjKerEq (res.surj 0) hδ₂_surj hker_eq⟩

private theorem bidual_card_ge_two {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card σ = m + 1)
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M)) := by
  let D := WeylAlgebra K σ
  have _ : Module.Finite D M := hM.moduleFinite
  have hpd := hasProjectiveDimensionLE_card_of_finite (ModuleCat.of D M)
  rw [hcard] at hpd
  let res := finInductiveResolution (K := K) (σ := σ) M
  have hfinF : ∀ k : ℕ, Module.Finite D (res.F k) := finInductiveResolution_finite_F M
  have hfinLast : Module.Finite D (res.N (m + 1)) := finInductiveResolution_finite_N M (m + 1)
  have hprojLast : Module.Projective D (res.N (m + 1)) :=
    finInductiveResolution_projective_N M (m + 1) hpd
  have hvan : ∀ j : ℕ, j < m + 1 → Subsingleton (WeylExt K σ (res.N 0) j) := fun j hj ↦
    subsingleton_weylExt_of_isHolonomic_of_ne_proved hM (by omega)
  obtain ⟨dualRes, eN0, eN, eF, eF0, heF0, hcomm⟩ :=
    dualize_inductiveResolution_ge_two res m hm hfinF hfinLast hprojLast hvan
  obtain ⟨δ₀, hδ₀_surj, hδ₀_ker⟩ := rightExact_dual_of_inductiveResolution dualRes m
  let eDual : dualRes.N 0 ≃ₗ[D] holonomicDual K σ (res.N 0) :=
    eN0.trans (WeylExt.castDeg hcard.symm)
  let eExtDual : WeylExt K σ (dualRes.N 0) (m + 1) ≃ₗ[D]
      holonomicDual K σ (holonomicDual K σ (res.N 0)) :=
    (weylExtEquivOfEquiv eDual.symm (m + 1)).trans (WeylExt.castDeg hcard.symm)
  let δ₁ : DualHom K σ (DualHom K σ (res.N 1)) →ₗ[D]
      holonomicDual K σ (holonomicDual K σ (res.N 0)) :=
    eExtDual.toLinearMap.comp (δ₀.comp (dualHomEquivOfEquiv eN).toLinearMap)
  have hδ₁_surj : Function.Surjective δ₁ :=
    eExtDual.surjective.comp (hδ₀_surj.comp (dualHomEquivOfEquiv eN).surjective)
  have hδ₁_ker : LinearMap.ker δ₁ =
      LinearMap.range (dualHomPrecomp (dualHomPrecomp (res.π 1))) := by
    ext Φ
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change eExtDual (δ₀ ((dualHomEquivOfEquiv eN) Φ)) = 0 ↔ _
    rw [eExtDual.map_eq_zero_iff, ← LinearMap.mem_ker (f := δ₀), hδ₀_ker, LinearMap.mem_range]
    have hcomm' : dualHomPrecomp (dualRes.ι m) ∘ₗ (dualHomPrecomp eF.toLinearMap) =
        (dualHomPrecomp eN.toLinearMap) ∘ₗ dualHomPrecomp (dualHomPrecomp (res.π 1)) := by
      rw [← dualHomPrecomp_comp, ← dualHomPrecomp_comp, hcomm]
    constructor
    · rintro ⟨Ψ, hΨ⟩
      refine ⟨(dualHomEquivOfEquiv eF).symm Ψ, ?_⟩
      apply (dualHomEquivOfEquiv eN).injective
      change ((dualHomPrecomp eN.toLinearMap) ∘ₗ dualHomPrecomp (dualHomPrecomp (res.π 1)))
          ((dualHomEquivOfEquiv eF).symm Ψ) = (dualHomEquivOfEquiv eN) Φ
      rw [← hcomm']
      change dualHomPrecomp (dualRes.ι m)
          ((dualHomEquivOfEquiv eF) ((dualHomEquivOfEquiv eF).symm Ψ)) = _
      rw [LinearEquiv.apply_symm_apply, hΨ]
    · rintro ⟨Ψ, rfl⟩
      refine ⟨(dualHomEquivOfEquiv eF) Ψ, ?_⟩
      change (dualHomPrecomp (dualRes.ι m) ∘ₗ dualHomPrecomp eF.toLinearMap) Ψ =
        (dualHomEquivOfEquiv eN) (dualHomPrecomp (dualHomPrecomp (res.π 1)) Ψ)
      rw [hcomm']; rfl
  let δ₂ : res.F 0 →ₗ[D] holonomicDual K σ (holonomicDual K σ (res.N 0)) :=
    δ₁.comp ((dualHomEquivOfEquiv eF0).symm.toLinearMap.comp
      (evalDualHomEquiv K σ (res.F 0)).toLinearMap)
  have _ : Module.Finite D (res.F 0) := hfinF 0
  have _ : Module.Finite D (res.F 1) := hfinF 1
  have hδ₂_surj : Function.Surjective δ₂ :=
    hδ₁_surj.comp ((dualHomEquivOfEquiv eF0).symm.surjective.comp
      (evalDualHomEquiv K σ (res.F 0)).surjective)
  have hker_eq : LinearMap.ker (res.π 0) = LinearMap.ker δ₂ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change res.π 0 x = 0 ↔
      δ₁ ((dualHomEquivOfEquiv eF0).symm (evalDualHom K σ (res.F 0) x)) = 0
    rw [← LinearMap.mem_ker (f := δ₁), hδ₁_ker, LinearMap.mem_range, res.exact 0 x]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := res.surj 1 z
      refine ⟨evalDualHom K σ (res.F 1) y, ?_⟩
      apply (dualHomEquivOfEquiv eF0).injective
      rw [LinearEquiv.apply_symm_apply]
      change dualHomPrecomp eF0.toLinearMap
          (dualHomPrecomp (dualHomPrecomp (res.π 1)) (evalDualHom K σ (res.F 1) y)) =
        evalDualHom K σ (res.F 0) ((res.ι 0) ((res.π 1) y))
      rw [heF0, evalDualHom_naturality (res.π 1) y, evalDualHom_naturality (res.ι 0) (res.π 1 y)]
    · rintro ⟨Φ, hΦ⟩
      obtain ⟨y, rfl⟩ := (evalDualHomEquiv K σ (res.F 1)).surjective Φ
      have hΦ' := congrArg (dualHomEquivOfEquiv eF0) hΦ
      rw [LinearEquiv.apply_symm_apply] at hΦ'
      change (dualHomEquivOfEquiv eF0)
          (dualHomPrecomp (dualHomPrecomp (res.π 1)) (evalDualHom K σ (res.F 1) y)) =
        evalDualHom K σ (res.F 0) x at hΦ'
      have hnat : (dualHomEquivOfEquiv eF0)
          (dualHomPrecomp (dualHomPrecomp (res.π 1)) (evalDualHom K σ (res.F 1) y)) =
          evalDualHom K σ (res.F 0) ((res.ι 0) ((res.π 1) y)) := by
        change dualHomPrecomp eF0.toLinearMap
            (dualHomPrecomp (dualHomPrecomp (res.π 1)) (evalDualHom K σ (res.F 1) y)) =
          evalDualHom K σ (res.F 0) ((res.ι 0) ((res.π 1) y))
        rw [heF0, evalDualHom_naturality (res.π 1) y, evalDualHom_naturality (res.ι 0) (res.π 1 y)]
      rw [hnat] at hΦ'
      exact ⟨res.π 1 y, (evalDualHomEquiv K σ (res.F 0)).injective hΦ'⟩
  exact ⟨quotEquivOfSurjKerEq (res.surj 0) hδ₂_surj hker_eq⟩

/-- **Bernstein reflexive biduality** (proved purely under standard Lean axioms): every holonomic
left `WeylAlgebra K σ`-module `M` is `WeylAlgebra K σ`-linearly isomorphic to its double dual
`holonomicDual K σ (holonomicDual K σ M)`. -/
theorem bidual_linearEquiv_of_isHolonomic {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M)) := by
  have _ : Module.Finite (WeylAlgebra K σ) M := hM.moduleFinite
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
  · have _ : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
    exact bidual_isEmpty
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
    · exact bidual_card_one h1.symm hM
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ Fintype.card σ)
      exact bidual_card_ge_two (by omega : 1 ≤ m + 1) (by omega) hM

/-- **Bernstein's holonomic duality and purity theorem** (proved purely under standard Lean
axioms): for every holonomic left `WeylAlgebra K σ`-module `M`,
1. `WeylExt K σ M j` vanishes (`Subsingleton`) for all `j ≠ Fintype.card σ`,
2. `holonomicDual K σ M` is holonomic, and
3. `M` is `WeylAlgebra K σ`-linearly isomorphic to `holonomicDual K σ (holonomicDual K σ M)`. -/
theorem bernstein_holonomicDual_proved {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    (∀ j : ℕ, j ≠ Fintype.card σ → Subsingleton (WeylExt K σ M j)) ∧
      (IsHolonomic K σ (holonomicDual K σ M) ∧
        Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M))) :=
  ⟨fun _ hj ↦ subsingleton_weylExt_of_isHolonomic_of_ne_proved hM hj,
    isHolonomic_holonomicDual_proved hM, bidual_linearEquiv_of_isHolonomic hM⟩

end Biduality

/-! ### 4. Non-Degenerate Witnesses over `ℚ` and `Fin 2` -/

section Witnesses

/-- Non-degenerate holonomicity and nontriviality witness for the dual of `MvPolynomial (Fin 2) ℚ`
over `WeylAlgebra ℚ (Fin 2)`. -/
theorem holonomicDual_mvPolynomial_rat_fin_two :
    have _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_moduleCat_weyl ℚ (Fin 2)
    IsHolonomic ℚ (Fin 2) (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ)) ∧
      Nontrivial (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ)) := by
  have _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_moduleCat_weyl ℚ (Fin 2)
  have hhol := isHolonomic_holonomicDual_proved (isHolonomic_mvPolynomial (K := ℚ) (σ := Fin 2))
  refine ⟨hhol, not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_⟩
  obtain ⟨e⟩ := bidual_linearEquiv_of_isHolonomic
    (isHolonomic_mvPolynomial (K := ℚ) (σ := Fin 2))
  have hzero : Limits.IsZero (ModuleCat.of (WeylAlgebra ℚ (Fin 2))
      (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ))) :=
    ModuleCat.isZero_of_subsingleton _
  have hsub2 : Subsingleton (holonomicDual ℚ (Fin 2)
      (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ))) :=
    WeylExt.valEquiv.subsingleton_congr.mpr
      (TauCeti.subsingleton_ext_of_isZero_left hzero _ _)
  exact not_subsingleton (MvPolynomial (Fin 2) ℚ) (e.toEquiv.subsingleton_congr.mpr hsub2)

/-- Non-degenerate biduality witness `MvPolynomial (Fin 2) ℚ ≃ₗ 𝔻(𝔻(MvPolynomial (Fin 2) ℚ))`. -/
theorem bidual_mvPolynomial_rat_fin_two :
    have _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_moduleCat_weyl ℚ (Fin 2)
    Nonempty (MvPolynomial (Fin 2) ℚ ≃ₗ[WeylAlgebra ℚ (Fin 2)]
      holonomicDual ℚ (Fin 2) (holonomicDual ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ))) := by
  have _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_moduleCat_weyl ℚ (Fin 2)
  exact bidual_linearEquiv_of_isHolonomic (isHolonomic_mvPolynomial (K := ℚ) (σ := Fin 2))

end Witnesses

end PaperLib.WeylAlgebra
