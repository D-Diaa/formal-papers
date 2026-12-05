module

public import PaperLib.Algebra.BrauerGroup.AzumayaBrauer
public import PaperLib.RingTheory.Azumaya.Separable
public import TauCeti.Algebra.Subalgebra.Centralizer

import TauCeti.RingTheory.LocalProperties.Fiber
import TauCeti.RingTheory.Morita.ModuleEnd

/-!
# Commutant Duality, Double Centralizers, and Self-Centralizing Splitting for Azumaya Algebras

Over an arbitrary commutative ring `R`, following Auslander--Goldman (1960), Rosenberg--Zelinsky
(1961), Bass, and Grothendieck, this module establishes:

1. **Injectivity and commutant tensor duality**: every `f : B →ₐ[R] A` from an Azumaya `R`-algebra
   `B` into a faithful `R`-algebra `A` is injective; multiplication `b ⊗ₜ c ↦ f b * c` is an
   `R`-algebra isomorphism `B ⊗[R] C_A(f(B)) ≃ₐ[R] A`; when `A` is also Azumaya over `R`,
   `C_A(f(B))` is Azumaya over `R` and `C_A(C_A(f(B))) = f(B)` (and `C_A(C_A(B)) = B` for Azumaya
   subalgebras `B ≤ A`).
2. **Commutative subalgebra centralizers and splitting**: for a commutative subalgebra `S ≤ A` over
   which `A` is left projective (automatic when `S` is associative separable over `R`), `C_A(S)` is
   Azumaya over `S` with `(S ⊗[R] Aᵐᵒᵖ) ⊗[S] C_A(S) ≃ₐ[S] Module.End S A` and `C_A(C_A(S)) = S`,
   and `C_A(S) = S` iff `S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] Module.End S A`, splitting `A` in `AzumayaBrauerGroup S`.
3. **Diagonal subalgebra witnesses**: `Matrix.diagonalSubalgebra R n` is commutative, associative
   separable over `R`, makes `Matrix (Fin n) (Fin n) R` projective, and equals its own centralizer,
   whereas for `2 ≤ n` and `[Nontrivial R]` the scalar subalgebra `⊥` has centralizer `⊤ ≠ ⊥`.

## Main declarations

* `IsAzumaya.algHom_injective`, `IsAzumaya.mulCentralizerAlgHom`,
  `IsAzumaya.mulCentralizerAlgHom_bijective`, `IsAzumaya.tensorCentralizerAlgEquiv`,
  `IsAzumaya.centralizer_range`, `IsAzumaya.centralizer_range_includeRight`,
  `IsAzumaya.centralizer_centralizer_range`, `IsAzumaya.centralizer_range_includeLeft`,
  `IsAzumaya.subalgebra_centralizer`, `IsAzumaya.subalgebraTensorCentralizerAlgEquiv`,
  `IsAzumaya.centralizer_centralizer`
* `IsAzumaya.subalgebra_projective_of_isAssociativeSeparable`, `IsAzumaya.subalgebra_moduleFinite`,
  `IsAzumaya.subalgebra_faithfulSMul`, `IsAzumaya.subalgebra_isAzumaya_moduleEnd`,
  `IsAzumaya.subalgebraLeftEndAlgHom`, `IsAzumaya.subalgebraLeftEndAlgHom_injective`,
  `IsAzumaya.centralizerAlgEquivSubalgebraLeftEndCommutant`,
  `IsAzumaya.subalgebra_isAzumaya_centralizer`,
  `IsAzumaya.subalgebraLeftEndTensorCentralizerAlgEquiv`,
  `IsAzumaya.subalgebra_centralizer_centralizer`, `IsAzumaya.subalgebra_selfCentralizing_tfae`,
  `IsAzumaya.subalgebra_nonempty_algEquiv_end_op_iff`,
  `IsAzumaya.mk_baseChange_eq_one_of_centralizer_eq_self`
* `Matrix.diagonalSubalgebra`, `Matrix.diagonalSubalgebraAlgEquivPi`,
  `Matrix.instIsMulCommutativeDiagonalSubalgebra`,
  `Matrix.instIsAssociativeSeparableDiagonalSubalgebra`,
  `Matrix.instProjectiveDiagonalSubalgebraMatrix`, `Matrix.centralizer_diagonalSubalgebra_eq_self`,
  `Matrix.centralizer_bot_matrix_eq_top`, `Matrix.centralizer_bot_matrix_ne_bot`,
  `Matrix.centralizer_bot_matrix_fin_two_eq_top`, `Matrix.centralizer_bot_matrix_fin_two_ne_bot`
-/

public section

open scoped TensorProduct
open MulOpposite

namespace IsAzumaya

/-! ### 1. Homomorphism injectivity, Morita commutant decomposition, and double centralizer -/

section MulCentralizerDef
variable {R B A : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Semiring A] [Algebra R A]

/-- Multiplication `B ⊗[R] Subalgebra.centralizer R (Set.range f) →ₐ[R] A` (`b ⊗ₜ c ↦ f b * c`). -/
def mulCentralizerAlgHom (f : B →ₐ[R] A) :
    B ⊗[R] Subalgebra.centralizer R (Set.range f) →ₐ[R] A :=
  Algebra.TensorProduct.lift f (Subalgebra.centralizer R (Set.range f)).val fun b c ↦
    (Subalgebra.mem_centralizer_iff R).mp c.2 (f b) ⟨b, rfl⟩

/-- Unfolding characterization of `IsAzumaya.mulCentralizerAlgHom`. -/
theorem mulCentralizerAlgHom_def (f : B →ₐ[R] A) : mulCentralizerAlgHom f =
    Algebra.TensorProduct.lift f (Subalgebra.centralizer R (Set.range f)).val
      (fun b c ↦ (Subalgebra.mem_centralizer_iff R).mp c.2 (f b) ⟨b, rfl⟩) := (rfl)

/-- Evaluation of `IsAzumaya.mulCentralizerAlgHom` on pure tensors `b ⊗ₜ c`. -/
@[simp, grind =] theorem mulCentralizerAlgHom_tmul (f : B →ₐ[R] A) (b : B)
    (c : Subalgebra.centralizer R (Set.range f)) :
    mulCentralizerAlgHom f (b ⊗ₜ[R] c) = f b * (c : A) := (rfl)
end MulCentralizerDef

section HomAndCommutant
variable {R B A : Type*} [CommRing R] [Ring B] [Algebra R B] [IsAzumaya R B]
  [Ring A] [Algebra R A]

/-- Every `R`-algebra homomorphism `f : B →ₐ[R] A` out of an Azumaya `R`-algebra `B` into an
associative unital `R`-algebra `A` that is faithful as an `R`-module is injective. -/
theorem algHom_injective [FaithfulSMul R A] (f : B →ₐ[R] A) : Function.Injective f := by
  change Function.Injective f.toRingHom
  rw [← TwoSidedIdeal.ker_eq_bot]
  apply (idealOrderIso R B).symm.injective
  rw [map_bot]; ext r
  rw [mem_idealOrderIso_symm_apply_iff, TwoSidedIdeal.mem_ker, Ideal.mem_bot]
  change f (algebraMap R B r) = 0 ↔ r = 0
  rw [f.commutes]
  exact ⟨fun hr ↦ FaithfulSMul.algebraMap_injective R A (by rwa [map_zero]),
    fun hr ↦ by rw [hr, map_zero]⟩

private structure BimoduleMod (f : B →ₐ[R] A) where val : A

private def bimoduleModEquiv (f : B →ₐ[R] A) : BimoduleMod f ≃ A :=
  ⟨BimoduleMod.val, BimoduleMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instAddCommGroupBimoduleMod (f : B →ₐ[R] A) : AddCommGroup (BimoduleMod f) :=
  (bimoduleModEquiv f).addCommGroup

private instance instSMulBaseBimoduleMod (f : B →ₐ[R] A) : SMul R (BimoduleMod f) :=
  ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance instModuleBaseBimoduleMod (f : B →ₐ[R] A) : Module R (BimoduleMod f) :=
  Function.Injective.module R ⟨⟨BimoduleMod.val, rfl⟩, fun _ _ ↦ rfl⟩
    (bimoduleModEquiv f).injective fun _ _ ↦ rfl

private def bimoduleModLinearEquiv (f : B →ₐ[R] A) : BimoduleMod f ≃ₗ[R] A :=
  { bimoduleModEquiv f with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def bimoduleModActionAlgHom (f : B →ₐ[R] A) :
    Module.End R B →ₐ[R] Module.End R A :=
  ((AlgHom.mulLeftRight R A).comp (Algebra.TensorProduct.map f f.op)).comp
    (AlgEquiv.ofBijective (AlgHom.mulLeftRight R B) IsAzumaya.bij).symm.toAlgHom

private noncomputable instance instModuleEndBimoduleMod (f : B →ₐ[R] A) :
    Module (Module.End R B) (BimoduleMod f) where
  smul g x := ⟨bimoduleModActionAlgHom f g x.val⟩
  one_smul _ := congrArg BimoduleMod.mk <| by rw [map_one]; rfl
  mul_smul _ _ _ := congrArg BimoduleMod.mk <| by rw [map_mul]; rfl
  smul_zero _ := congrArg BimoduleMod.mk (map_zero _)
  smul_add _ _ _ := congrArg BimoduleMod.mk (map_add _ _ _)
  add_smul _ _ _ := congrArg BimoduleMod.mk <| by rw [map_add]; rfl
  zero_smul _ := congrArg BimoduleMod.mk <| by rw [map_zero]; rfl

private instance instIsScalarTowerBimoduleMod (f : B →ₐ[R] A) :
    IsScalarTower R (Module.End R B) (BimoduleMod f) where
  smul_assoc _ _ _ := congrArg BimoduleMod.mk <| by rw [map_smul]; rfl

private lemma bimoduleMod_mulLeftRight_smul (f : B →ₐ[R] A) (b₁ b₂ : B) (x : A) :
    (AlgHom.mulLeftRight R B (b₁ ⊗ₜ[R] op b₂) • (⟨x⟩ : BimoduleMod f)).val =
      f b₁ * x * f b₂ := by
  change bimoduleModActionAlgHom f (AlgHom.mulLeftRight R B (b₁ ⊗ₜ[R] op b₂)) x = f b₁ * x * f b₂
  have hsymm : (AlgEquiv.ofBijective (AlgHom.mulLeftRight R B) IsAzumaya.bij).symm
      (AlgHom.mulLeftRight R B (b₁ ⊗ₜ[R] op b₂)) = b₁ ⊗ₜ[R] op b₂ :=
    (AlgEquiv.ofBijective (AlgHom.mulLeftRight R B) IsAzumaya.bij).symm_apply_apply _
  simp [bimoduleModActionAlgHom, hsymm]

private lemma homEnd_apply_eq_mul_one (f : B →ₐ[R] A) (Λ : B →ₗ[Module.End R B] BimoduleMod f)
    (b : B) : (Λ b).val = f b * (Λ 1).val := by
  have h1 : AlgHom.mulLeftRight R B (b ⊗ₜ[R] op (1 : B)) • (1 : B) = b := by
    rw [Module.End.smul_def, AlgHom.mulLeftRight_apply, unop_op, mul_one, mul_one]
  have h2 := congrArg BimoduleMod.val (Λ.map_smul (AlgHom.mulLeftRight R B (b ⊗ₜ[R] op (1 : B))) 1)
  rwa [h1, show Λ 1 = ⟨(Λ 1).val⟩ from rfl, bimoduleMod_mulLeftRight_smul, map_one f, mul_one] at h2

private lemma homEnd_apply_eq_one_mul (f : B →ₐ[R] A) (Λ : B →ₗ[Module.End R B] BimoduleMod f)
    (b : B) : (Λ b).val = (Λ 1).val * f b := by
  have h1 : AlgHom.mulLeftRight R B ((1 : B) ⊗ₜ[R] op b) • (1 : B) = b := by
    rw [Module.End.smul_def, AlgHom.mulLeftRight_apply, unop_op, one_mul, one_mul]
  have h2 := congrArg BimoduleMod.val (Λ.map_smul (AlgHom.mulLeftRight R B ((1 : B) ⊗ₜ[R] op b)) 1)
  rwa [h1, show Λ 1 = ⟨(Λ 1).val⟩ from rfl, bimoduleMod_mulLeftRight_smul, map_one f, one_mul] at h2

private noncomputable def homEndToCentralizerEquiv (f : B →ₐ[R] A) :
    (B →ₗ[Module.End R B] BimoduleMod f) ≃ₗ[R] Subalgebra.centralizer R (Set.range f) where
  toFun Λ := ⟨(Λ 1).val, (Subalgebra.mem_centralizer_iff R).mpr fun _ ⟨b, hb⟩ ↦ by
    subst hb
    exact (homEnd_apply_eq_mul_one f Λ b).symm.trans (homEnd_apply_eq_one_mul f Λ b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    { toFun := fun b ↦ ⟨f b * (c : A)⟩
      map_add' := fun _ _ ↦ congrArg BimoduleMod.mk <| by rw [map_add, add_mul]; rfl
      map_smul' := fun g x ↦ congrArg BimoduleMod.mk <| by
        obtain ⟨w, rfl⟩ := (IsAzumaya.bij (R := R) (A := B)).surjective g
        change f (AlgHom.mulLeftRight R B w x) * (c : A) =
          (AlgHom.mulLeftRight R B w • (⟨f x * (c : A)⟩ : BimoduleMod f)).val
        induction w using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          obtain ⟨b₂, rfl⟩ := op_surjective b₂
          rw [bimoduleMod_mulLeftRight_smul, AlgHom.mulLeftRight_apply, unop_op, map_mul, map_mul]
          have hc : f b₂ * (c : A) = (c : A) * f b₂ :=
            (Subalgebra.mem_centralizer_iff R).mp c.2 (f b₂) ⟨b₂, rfl⟩
          simp [mul_assoc, hc]
        | add u v hu hv =>
          rw [map_add, LinearMap.add_apply, map_add, add_mul, hu, hv, add_smul]; rfl }
  left_inv Λ := by ext b; exact congrArg BimoduleMod.mk (homEnd_apply_eq_mul_one f Λ b).symm
  right_inv c := Subtype.ext (by change f 1 * (c : A) = (c : A); simp)

/-- For any Azumaya `R`-algebra `B` and `f : B →ₐ[R] A`, `IsAzumaya.mulCentralizerAlgHom f` is
bijective. -/
theorem mulCentralizerAlgHom_bijective (f : B →ₐ[R] A) :
    Function.Bijective (mulCentralizerAlgHom f) := by
  have hlsmul : Function.Bijective (Algebra.lsmul R R B : Module.End R B →ₐ[R] Module.End R B) :=
    ⟨fun g₁ g₂ h ↦ LinearMap.ext fun b ↦ LinearMap.congr_fun h b,
      fun g ↦ ⟨g, LinearMap.ext fun _ ↦ rfl⟩⟩
  let eMorita : B ⊗[R] (B →ₗ[Module.End R B] BimoduleMod f) ≃ₗ[R] A :=
    ((TauCeti.isotypicTensorEquivOfBijective (M := BimoduleMod f) hlsmul).restrictScalars R).trans
      (bimoduleModLinearEquiv f)
  let eTotal : B ⊗[R] Subalgebra.centralizer R (Set.range f) ≃ₗ[R] A :=
    (TensorProduct.congr (LinearEquiv.refl R B) (homEndToCentralizerEquiv f).symm).trans eMorita
  have heq : (mulCentralizerAlgHom f).toLinearMap = eTotal.toLinearMap :=
    TensorProduct.ext' fun b c ↦ by
      simp [eTotal, eMorita, bimoduleModLinearEquiv, homEndToCentralizerEquiv]; rfl
  change Function.Bijective (mulCentralizerAlgHom f).toLinearMap
  rw [heq]; exact eTotal.bijective

/-- Commutant tensor decomposition `B ⊗[R] Subalgebra.centralizer R (Set.range f) ≃ₐ[R] A`
(`b ⊗ₜ c ↦ f b * c`) for any Azumaya `R`-algebra `B` and `f : B →ₐ[R] A`. -/
noncomputable def tensorCentralizerAlgEquiv (f : B →ₐ[R] A) :
    B ⊗[R] Subalgebra.centralizer R (Set.range f) ≃ₐ[R] A :=
  AlgEquiv.ofBijective (mulCentralizerAlgHom f) (mulCentralizerAlgHom_bijective f)

/-- Unfolding characterization of `IsAzumaya.tensorCentralizerAlgEquiv`. -/
theorem tensorCentralizerAlgEquiv_def (f : B →ₐ[R] A)
    (z : B ⊗[R] Subalgebra.centralizer R (Set.range f)) :
    tensorCentralizerAlgEquiv f z = mulCentralizerAlgHom f z := (rfl)

/-- Evaluation of `IsAzumaya.tensorCentralizerAlgEquiv` on pure tensors `b ⊗ₜ c`. -/
@[simp, grind =] theorem tensorCentralizerAlgEquiv_tmul (f : B →ₐ[R] A) (b : B)
    (c : Subalgebra.centralizer R (Set.range f)) :
    tensorCentralizerAlgEquiv f (b ⊗ₜ[R] c) = f b * (c : A) := (rfl)
end HomAndCommutant
private lemma exists_envelopingSeparabilityIdempotent (R B : Type*) [CommRing R] [Ring B]
    [Algebra R B] [IsAzumaya R B] :
    ∃ e : B ⊗[R] Bᵐᵒᵖ, Algebra.IsEnvelopingSeparabilityIdempotent R e := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_linearMap_one_eq_one R B
  let T : Module.End R B := (Algebra.linearMap R B).comp φ
  obtain ⟨e, he⟩ := (IsAzumaya.bij (R := R) (A := B)).surjective T
  refine ⟨e, (Algebra.isEnvelopingSeparabilityIdempotent_iff R e).mpr ⟨?_, fun b ↦ ?_⟩⟩
  · rw [Algebra.mulOpLinear_eq_mulLeftRight_one, he]; simp [T, hφ]
  · apply (IsAzumaya.bij (R := R) (A := B)).injective; ext x
    have hL : AlgHom.mulLeftRight R B ((b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * e) x = b * T x := by
      rw [map_mul, mul_apply_eq_comp, he, AlgHom.mulLeftRight_apply, unop_one, mul_one]
    have hR : AlgHom.mulLeftRight R B (((1 : B) ⊗ₜ[R] op b) * e) x = T x * b := by
      rw [map_mul, mul_apply_eq_comp, he, AlgHom.mulLeftRight_apply, unop_op, one_mul]
    rw [hL, hR]; simp [T, Algebra.commutes]

private lemma moduleFaithfullyFlat_of_finite_projective_faithful (R P : Type*) [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [FaithfulSMul R P] : Module.FaithfullyFlat R P := by
  refine { submodule_ne_top := fun m hm htop ↦ hm.ne_top ?_ }
  obtain ⟨n, φ, p, h1⟩ := Module.Projective.exists_finset_sum_dual_apply_eq_one R P
  rw [Ideal.eq_top_iff_one, ← h1]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hpi : p i ∈ m • (⊤ : Submodule R P) := htop.symm ▸ Submodule.mem_top
  refine Submodule.smul_induction_on hpi
    (fun r hr y _ ↦ by simpa [smul_eq_mul] using m.mul_mem_right (φ i y) hr)
    (fun x y hx hy ↦ by rw [map_add]; exact m.add_mem hx hy)

private lemma exists_retraction_centralizer_range {R B C₀ : Type*} [CommRing R] [Ring B]
    [Algebra R B] [IsAzumaya R B] [Ring C₀] [Algebra R C₀] (f : B →ₐ[R] C₀) :
    ∃ retr : C₀ →ₗ[R] Subalgebra.centralizer R (Set.range f),
      retr.comp (Subalgebra.centralizer R (Set.range f)).toSubmodule.subtype = LinearMap.id := by
  set C := Subalgebra.centralizer R (Set.range f)
  obtain ⟨eB, heB⟩ := exists_envelopingSeparabilityIdempotent R B
  rw [Algebra.isEnvelopingSeparabilityIdempotent_iff] at heB
  let F : B ⊗[R] Bᵐᵒᵖ →ₐ[R] C₀ ⊗[R] C₀ᵐᵒᵖ := Algebra.TensorProduct.map f f.op
  let πA : C₀ →ₗ[R] C₀ := AlgHom.mulLeftRight R C₀ (F eB)
  have hπ_mem : ∀ a : C₀, πA a ∈ C := fun a ↦
    (Subalgebra.mem_centralizer_iff R).mpr fun _ ⟨b, hb⟩ ↦ by
      subst hb
      have hb := congrArg (fun z ↦ AlgHom.mulLeftRight R C₀ (F z) a) (heB.2 b)
      have hL : AlgHom.mulLeftRight R C₀ (F ((b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * eB)) a = f b * πA a := by
        rw [map_mul, map_mul, mul_apply_eq_comp, Algebra.TensorProduct.map_tmul, map_one,
          AlgHom.mulLeftRight_apply, unop_one, mul_one]
      have hR : AlgHom.mulLeftRight R C₀ (F (((1 : B) ⊗ₜ[R] op b) * eB)) a = πA a * f b := by
        rw [map_mul, map_mul, mul_apply_eq_comp, Algebra.TensorProduct.map_tmul, map_one]
        change AlgHom.mulLeftRight R C₀ (1 ⊗ₜ[R] op (f b)) (πA a) = πA a * f b
        rw [AlgHom.mulLeftRight_apply, unop_op, one_mul]
      exact hL.symm.trans (hb.trans hR)
  refine ⟨πA.codRestrict C.toSubmodule hπ_mem, LinearMap.ext fun c ↦ Subtype.ext ?_⟩
  change AlgHom.mulLeftRight R C₀ (F eB) (c : C₀) = (c : C₀)
  have hlin : ∀ z : B ⊗[R] Bᵐᵒᵖ,
      AlgHom.mulLeftRight R C₀ (F z) (c : C₀) = f (Algebra.mulOpLinear R B z) * (c : C₀) :=
    fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        obtain ⟨v, rfl⟩ := op_surjective v
        have hF : F (u ⊗ₜ[R] op v) = f u ⊗ₜ[R] op (f v) := rfl
        rw [hF, AlgHom.mulLeftRight_apply, unop_op, Algebra.mulOpLinear_tmul, unop_op]
        have hc : (c : C₀) * f v = f v * (c : C₀) :=
          ((Subalgebra.mem_centralizer_iff R).mp c.2 (f v) ⟨v, rfl⟩).symm
        rw [mul_assoc, hc, ← mul_assoc, ← map_mul]
      | add x y hx hy =>
        rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, map_add, add_mul]
  rw [hlin eB, heB.1, map_one, one_mul]

section CommutantAzumayaAndDoubleCentralizer
variable {R B A : Type*} [CommRing R] [Ring B] [Algebra R B] [IsAzumaya R B]
  [Ring A] [Algebra R A] [IsAzumaya R A]

/-- For any `R`-algebra homomorphism `f : B →ₐ[R] A` between Azumaya `R`-algebras, the commutant
`Subalgebra.centralizer R (Set.range f)` is an Azumaya `R`-algebra. -/
theorem centralizer_range (f : B →ₐ[R] A) :
    IsAzumaya R (Subalgebra.centralizer R (Set.range f)) := by
  set C := Subalgebra.centralizer R (Set.range f)
  obtain ⟨retr, hretr_id⟩ := exists_retraction_centralizer_range f
  let _ : Module.Finite R C := Module.Finite.of_surjective retr fun c ↦
    ⟨c, LinearMap.congr_fun hretr_id c⟩
  let _ : Module.Projective R C := Module.Projective.of_split C.toSubmodule.subtype retr hretr_id
  let _ : FaithfulSMul R C :=
    ⟨fun {r₁ r₂} hr ↦ eq_of_smul_eq_smul (α := A) fun a ↦ by
      obtain ⟨z, rfl⟩ := (tensorCentralizerAlgEquiv f).surjective a
      rw [← map_smul, ← map_smul]
      refine congrArg (tensorCentralizerAlgEquiv f) ?_
      induction z using TensorProduct.inductionOn with
      | tmul b c => rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, hr c]
      | add x y hx hy => rw [smul_add, smul_add, hx, hy]⟩
  have hAzBC : IsAzumaya R (B ⊗[R] C) :=
    IsAzumaya.of_AlgEquiv _ _ _ (tensorCentralizerAlgEquiv f).symm
  let opBC : Bᵐᵒᵖ ⊗[R] Cᵐᵒᵖ ≃ₗ[R] (B ⊗[R] C)ᵐᵒᵖ :=
    (TensorProduct.congr (MulOpposite.opLinearEquiv R).symm
      (MulOpposite.opLinearEquiv R).symm).trans (MulOpposite.opLinearEquiv R)
  let srcEquiv : (B ⊗[R] Bᵐᵒᵖ) ⊗[R] (C ⊗[R] Cᵐᵒᵖ) ≃ₗ[R] (B ⊗[R] C) ⊗[R] (B ⊗[R] C)ᵐᵒᵖ :=
    (TensorProduct.tensorTensorTensorComm R B Bᵐᵒᵖ C Cᵐᵒᵖ).trans
      (TensorProduct.congr (.refl R (B ⊗[R] C)) opBC)
  let etaBC : (B ⊗[R] Bᵐᵒᵖ) ⊗[R] (C ⊗[R] Cᵐᵒᵖ) →ₗ[R] Module.End R (B ⊗[R] C) :=
    (LinearMap.tensorProductEndAlgEquiv R B C).toLinearMap.comp
      (TensorProduct.map (AlgHom.mulLeftRight R B).toLinearMap
        (AlgHom.mulLeftRight R C).toLinearMap)
  have heq : (AlgHom.mulLeftRight R (B ⊗[R] C)).toLinearMap.comp srcEquiv.toLinearMap = etaBC := by
    refine TensorProduct.ext_fourfold' fun b₁ b₂ c₁ c₂ ↦ TensorProduct.ext' fun b c ↦ ?_
    obtain ⟨b₂, rfl⟩ := op_surjective b₂; obtain ⟨c₂, rfl⟩ := op_surjective c₂
    simp [srcEquiv, opBC, etaBC]
  have hbij_eta : Function.Bijective etaBC := by rw [← heq]; exact hAzBC.bij.comp srcEquiv.bijective
  have hbij_map : Function.Bijective
      (TensorProduct.map (AlgHom.mulLeftRight R B).toLinearMap
        (AlgHom.mulLeftRight R C).toLinearMap) :=
    (Function.Bijective.of_comp_iff' (LinearMap.tensorProductEndAlgEquiv R B C).bijective _).mp
      hbij_eta
  let eBEnd : B ⊗[R] Bᵐᵒᵖ ≃ₗ[R] Module.End R B :=
    (AlgEquiv.ofBijective (AlgHom.mulLeftRight R B) IsAzumaya.bij).toLinearEquiv
  have hmap_eq : (AlgHom.mulLeftRight R C).toLinearMap.lTensor (Module.End R B) =
      (TensorProduct.map (AlgHom.mulLeftRight R B).toLinearMap
        (AlgHom.mulLeftRight R C).toLinearMap).comp
        (TensorProduct.congr eBEnd.symm (.refl R (C ⊗[R] Cᵐᵒᵖ))).toLinearMap :=
    TensorProduct.ext' fun g z ↦ by
      change g ⊗ₜ[R] AlgHom.mulLeftRight R C z =
        AlgHom.mulLeftRight R B (eBEnd.symm g) ⊗ₜ[R] AlgHom.mulLeftRight R C z
      rw [show AlgHom.mulLeftRight R B (eBEnd.symm g) = g from eBEnd.apply_symm_apply g]
  have hAzEndB : IsAzumaya R (Module.End R B) := IsAzumaya.moduleEnd R B
  let _ : Module.Finite R (Module.End R B) := hAzEndB.toFinite
  let _ : Module.Projective R (Module.End R B) := hAzEndB.toProjective
  let _ : FaithfulSMul R (Module.End R B) := hAzEndB.toFaithfulSMul
  let _ : Module.FaithfullyFlat R (Module.End R B) :=
    moduleFaithfullyFlat_of_finite_projective_faithful R (Module.End R B)
  have hbij_lTensor : Function.Bijective
      ((AlgHom.mulLeftRight R C).toLinearMap.lTensor (Module.End R B)) := by
    rw [hmap_eq]
    exact hbij_map.comp (TensorProduct.congr eBEnd.symm (.refl R (C ⊗[R] Cᵐᵒᵖ))).bijective
  exact { bij := (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R (Module.End R B)
    (AlgHom.mulLeftRight R C).toLinearMap).mp hbij_lTensor }

/-- In `B ⊗[R] C` (`B, C` Azumaya), the centralizer of `includeRight` is `includeLeft.range`. -/
theorem centralizer_range_includeRight {C : Type*} [Ring C] [Algebra R C] [IsAzumaya R C] :
    Subalgebra.centralizer R
        (Set.range (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C)) =
      (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C).range := by
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · obtain ⟨t, ht⟩ := (dualTensorHom_bijective (R := R) (M := B) (N := B)).surjective LinearMap.id
    obtain ⟨s, hts⟩ := TensorProduct.exists_finset t
    have hsum_id : ∀ b : B, ∑ p ∈ s, p.1 b • p.2 = b := fun b ↦ by
      have h1 := LinearMap.congr_fun ht b
      rw [hts, map_sum, LinearMap.coe_sum, Finset.sum_apply] at h1
      simpa [dualTensorHom_apply] using h1
    let L (β : Module.Dual R B) : B ⊗[R] C →ₗ[R] C :=
      (TensorProduct.lid R C).toLinearMap.comp (β.rTensor C)
    have hslice_center : ∀ β : Module.Dual R B, L β w ∈ Subalgebra.center R C := fun β ↦ by
      rw [Subalgebra.mem_center_iff]; intro c₀
      have hwc : ((1 : B) ⊗ₜ[R] c₀) * w = w * ((1 : B) ⊗ₜ[R] c₀) :=
        (Subalgebra.mem_centralizer_iff R).mp hw ((1 : B) ⊗ₜ[R] c₀) ⟨c₀, rfl⟩
      have hL_left : ∀ z : B ⊗[R] C, L β (((1 : B) ⊗ₜ[R] c₀) * z) = c₀ * L β z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul b c => simp [L, Algebra.TensorProduct.tmul_mul_tmul]
        | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      have hL_right : ∀ z : B ⊗[R] C, L β (z * ((1 : B) ⊗ₜ[R] c₀)) = L β z * c₀ := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul b c => simp [L, Algebra.TensorProduct.tmul_mul_tmul]
        | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
      exact (hL_left w).symm.trans ((congrArg (L β) hwc).trans (hL_right w))
    have hw_decomp : w = ∑ p ∈ s, p.2 ⊗ₜ[R] L p.1 w := by
      have hgen : ∀ z : B ⊗[R] C, z = ∑ p ∈ s, p.2 ⊗ₜ[R] L p.1 z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul b c =>
          have hterm : ∀ p : Module.Dual R B × B,
              p.2 ⊗ₜ[R] L p.1 (b ⊗ₜ[R] c) = (p.1 b • p.2) ⊗ₜ[R] c := fun p ↦ by
            simp only [L, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
              TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          simp_rw [hterm, ← TensorProduct.sum_tmul, hsum_id b]
        | add x y hx hy =>
          simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← hx, ← hy]
      exact hgen w
    rw [hw_decomp]
    refine Subalgebra.sum_mem _ fun p _ ↦ ?_
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp ((IsAzumaya.isCentral R C).out (hslice_center p.1))
    refine ⟨r • p.2, ?_⟩
    change (r • p.2) ⊗ₜ[R] (1 : C) = p.2 ⊗ₜ[R] L p.1 w
    rw [← hr, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · rintro _ ⟨b, rfl⟩
    rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨c, rfl⟩
    change ((1 : B) ⊗ₜ[R] c) * (b ⊗ₜ[R] (1 : C)) = (b ⊗ₜ[R] (1 : C)) * ((1 : B) ⊗ₜ[R] c)
    simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Double centralizer identity `C_A(C_A(f(B))) = f(B)` for any homomorphism `f : B →ₐ[R] A`
between Azumaya `R`-algebras. -/
theorem centralizer_centralizer_range (f : B →ₐ[R] A) :
    Subalgebra.centralizer R (Subalgebra.centralizer R (Set.range f) : Set A) = f.range := by
  let _ : IsAzumaya R (Subalgebra.centralizer R (Set.range f)) := centralizer_range f
  have hmap : (Subalgebra.centralizer R
      (Set.range (Algebra.TensorProduct.includeRight :
        Subalgebra.centralizer R (Set.range f) →ₐ[R]
          B ⊗[R] Subalgebra.centralizer R (Set.range f)))).map
      (tensorCentralizerAlgEquiv f).toAlgHom =
      Subalgebra.centralizer R (Subalgebra.centralizer R (Set.range f) : Set A) := by
    ext a
    simp only [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff, AlgEquiv.coe_toAlgHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩ x hx
      simpa [map_mul] using congrArg (tensorCentralizerAlgEquiv f)
        (hw (1 ⊗ₜ[R] ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩)
    · intro ha
      refine ⟨(tensorCentralizerAlgEquiv f).symm a, fun _ ⟨c, hc⟩ ↦ ?_,
        (tensorCentralizerAlgEquiv f).apply_symm_apply a⟩
      subst hc; apply (tensorCentralizerAlgEquiv f).injective
      change tensorCentralizerAlgEquiv f ((1 ⊗ₜ[R] c) * (tensorCentralizerAlgEquiv f).symm a) =
        tensorCentralizerAlgEquiv f ((tensorCentralizerAlgEquiv f).symm a * (1 ⊗ₜ[R] c))
      rw [map_mul, map_mul, (tensorCentralizerAlgEquiv f).apply_symm_apply,
        tensorCentralizerAlgEquiv_tmul, map_one, one_mul]
      exact ha (c : A) c.2
  rw [← hmap, centralizer_range_includeRight]
  ext a; simp only [Subalgebra.mem_map, AlgHom.mem_range]
  exact ⟨fun ⟨_, ⟨b, rfl⟩, ha⟩ ↦ ⟨b, by simpa using ha⟩,
    fun ⟨b, hb⟩ ↦ ⟨b ⊗ₜ[R] 1, ⟨b, rfl⟩, by simpa using hb⟩⟩

/-- In `B ⊗[R] C` (`B, C` Azumaya over `R`), the centralizer of `includeLeft` is
`includeRight.range`. -/
theorem centralizer_range_includeLeft {C : Type*} [Ring C] [Algebra R C] [IsAzumaya R C] :
    Subalgebra.centralizer R
        (Set.range (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C)) =
      (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C).range := by
  have h := centralizer_centralizer_range
    (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C)
  rwa [centralizer_range_includeRight, AlgHom.coe_range] at h
end CommutantAzumayaAndDoubleCentralizer

section SubalgebraCommutant
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- For an Azumaya `R`-subalgebra `B` of an Azumaya `R`-algebra `A`, the centralizer
`Subalgebra.centralizer R (B : Set A)` is an Azumaya `R`-algebra. -/
theorem subalgebra_centralizer [IsAzumaya R A] (B : Subalgebra R A) [IsAzumaya R B] :
    IsAzumaya R (Subalgebra.centralizer R (B : Set A)) := by
  have hr : Set.range B.val = (B : Set A) := Subtype.range_val
  let _ : IsAzumaya R (Subalgebra.centralizer R (Set.range B.val)) := centralizer_range B.val
  exact IsAzumaya.of_AlgEquiv R _ _
    (Subalgebra.equivOfEq (Subalgebra.centralizer R (Set.range B.val))
      (Subalgebra.centralizer R (B : Set A)) (congrArg (Subalgebra.centralizer R) hr))

/-- For an Azumaya `R`-subalgebra `B` of an `R`-algebra `A`, multiplication `b ⊗ₜ c ↦ b * c`
defines an `R`-algebra isomorphism `B ⊗[R] Subalgebra.centralizer R (B : Set A) ≃ₐ[R] A`. -/
noncomputable def subalgebraTensorCentralizerAlgEquiv (B : Subalgebra R A) [IsAzumaya R B] :
    B ⊗[R] Subalgebra.centralizer R (B : Set A) ≃ₐ[R] A :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B)
    (Subalgebra.equivOfEq (Subalgebra.centralizer R (B : Set A))
      (Subalgebra.centralizer R (Set.range B.val))
      (congrArg (Subalgebra.centralizer R) Subtype.range_val.symm))).trans
    (tensorCentralizerAlgEquiv B.val)

/-- Unfolding characterization of `IsAzumaya.subalgebraTensorCentralizerAlgEquiv`. -/
theorem subalgebraTensorCentralizerAlgEquiv_def (B : Subalgebra R A) [IsAzumaya R B]
    (z : B ⊗[R] Subalgebra.centralizer R (B : Set A)) :
    subalgebraTensorCentralizerAlgEquiv B z =
      tensorCentralizerAlgEquiv B.val
        (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B)
          (Subalgebra.equivOfEq (Subalgebra.centralizer R (B : Set A))
            (Subalgebra.centralizer R (Set.range B.val))
            (congrArg (Subalgebra.centralizer R) Subtype.range_val.symm)) z) := (rfl)

/-- Evaluation of `IsAzumaya.subalgebraTensorCentralizerAlgEquiv` on pure tensors `b ⊗ₜ c`. -/
@[simp, grind =] theorem subalgebraTensorCentralizerAlgEquiv_tmul (B : Subalgebra R A)
    [IsAzumaya R B] (b : B) (c : Subalgebra.centralizer R (B : Set A)) :
    subalgebraTensorCentralizerAlgEquiv B (b ⊗ₜ[R] c) = (b : A) * (c : A) := (rfl)

/-- Double centralizer identity for an Azumaya `R`-subalgebra `B` of an Azumaya `R`-algebra `A`:
`Subalgebra.centralizer R (Subalgebra.centralizer R (B : Set A) : Set A) = B`. -/
theorem centralizer_centralizer [IsAzumaya R A] (B : Subalgebra R A) [IsAzumaya R B] :
    Subalgebra.centralizer R (Subalgebra.centralizer R (B : Set A) : Set A) = B := by
  have hr : Set.range B.val = (B : Set A) := Subtype.range_val
  have h := centralizer_centralizer_range B.val
  rw [hr] at h
  exact h.trans B.range_val
end SubalgebraCommutant

/-! ### 2. Commutative subalgebra centralizers and self-centralizing splitting -/

section CommutativeSubalgebraBasic
open scoped IsMulCommutative

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Any `R`-subalgebra `S` of an `R`-algebra `A` acts faithfully on `A` by left multiplication. -/
theorem subalgebra_faithfulSMul (S : Subalgebra R A) : FaithfulSMul S A :=
  ⟨fun {s₁ s₂} hs ↦ Subtype.ext <| by
    have h1 := hs (1 : A)
    change (s₁ : A) * 1 = (s₂ : A) * 1 at h1
    simpa using h1⟩

private noncomputable def subalgebraLeftEndLinearMap (S : Subalgebra R A) [IsMulCommutative S] :
    S ⊗[R] Aᵐᵒᵖ →ₗ[S] Module.End S A :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦
        { toFun := fun aOp ↦
            { toFun := fun x ↦ (s : A) * x * aOp.unop
              map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
              map_smul' := fun t x ↦ by
                change (s : A) * ((t : A) * x) * aOp.unop = (t : A) * ((s : A) * x * aOp.unop)
                rw [← mul_assoc (s : A) (t : A) x,
                  show (s : A) * (t : A) = (t : A) * (s : A) from
                    congrArg Subtype.val (mul_comm s t)]
                simp [mul_assoc] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add]
          map_smul' := fun r aOp ↦ LinearMap.ext fun x ↦ by
            change (s : A) * x * (r • aOp.unop) = r • ((s : A) * x * aOp.unop)
            rw [Algebra.mul_smul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun t s ↦ LinearMap.ext fun aOp ↦ LinearMap.ext fun x ↦ by
        change ((t : A) * (s : A)) * x * aOp.unop = (t : A) * ((s : A) * x * aOp.unop)
        simp [mul_assoc] }

/-- Canonical `S`-algebra map `S ⊗[R] Aᵐᵒᵖ →ₐ[S] Module.End S A` (`s ⊗ₜ op a ↦ (x ↦ s * x * a)`). -/
noncomputable def subalgebraLeftEndAlgHom (S : Subalgebra R A) [IsMulCommutative S] :
    S ⊗[R] Aᵐᵒᵖ →ₐ[S] Module.End S A :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct (subalgebraLeftEndLinearMap S)
    (fun s₁ s₂ a₁ a₂ ↦ LinearMap.ext fun x ↦ by
      change ((s₁ * s₂ : S) : A) * x * (a₁ * a₂).unop =
        (s₁ : A) * ((s₂ : A) * x * a₂.unop) * a₁.unop
      simp [mul_assoc])
    (LinearMap.ext fun x ↦ by change (1 : A) * x * 1 = x; simp)

/-- Unfolding equation for `IsAzumaya.subalgebraLeftEndAlgHom` on pure tensors. -/
theorem subalgebraLeftEndAlgHom_def (S : Subalgebra R A) [IsMulCommutative S] (s : S) (a : Aᵐᵒᵖ) :
    (subalgebraLeftEndAlgHom S (s ⊗ₜ[R] a) : A → A) = fun x ↦ (s : A) * x * a.unop := (rfl)

/-- Evaluation of `IsAzumaya.subalgebraLeftEndAlgHom` on pure tensors `s ⊗ₜ a`. -/
@[simp, grind =] theorem subalgebraLeftEndAlgHom_tmul_apply (S : Subalgebra R A)
    [IsMulCommutative S] (s : S) (a : Aᵐᵒᵖ) (x : A) :
    subalgebraLeftEndAlgHom S (s ⊗ₜ[R] a) x = (s : A) * x * a.unop := (rfl)

/-- Left multiplication `c ↦ (x ↦ c * x)` identifies `C_A(S)` as an `S`-algebra with the commutant
of `IsAzumaya.subalgebraLeftEndAlgHom S` in `Module.End S A`. -/
noncomputable def centralizerAlgEquivSubalgebraLeftEndCommutant (S : Subalgebra R A)
    [IsMulCommutative S] :
    Subalgebra.centralizer R (S : Set A) ≃ₐ[S]
      Subalgebra.centralizer S (Set.range (subalgebraLeftEndAlgHom S)) :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun c ↦
        ⟨{ toFun := fun x ↦ (c : A) * x
           map_add' := fun x y ↦ mul_add (c : A) x y
           map_smul' := fun s x ↦ by
             change (c : A) * ((s : A) * x) = (s : A) * ((c : A) * x)
             rw [← mul_assoc, ← (Subalgebra.mem_centralizer_iff R).mp c.2 (s : A) s.2, mul_assoc] },
         (Subalgebra.mem_centralizer_iff S).mpr fun _ ⟨z, hz⟩ ↦ by
           subst hz; ext x
           have hgen : ∀ w : S ⊗[R] Aᵐᵒᵖ,
               subalgebraLeftEndAlgHom S w ((c : A) * x) =
                 (c : A) * subalgebraLeftEndAlgHom S w x := fun w ↦ by
             induction w using TensorProduct.inductionOn with
             | tmul s aOp =>
               change (s : A) * ((c : A) * x) * aOp.unop = (c : A) * ((s : A) * x * aOp.unop)
               rw [← mul_assoc (s : A), (Subalgebra.mem_centralizer_iff R).mp c.2 (s : A) s.2]
               simp [mul_assoc]
             | add u v hu hv =>
               rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv, mul_add]
           exact hgen z⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| LinearMap.ext fun x ↦ add_mul (c₁ : A) (c₂ : A) x
      map_smul' := fun s c ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        change ((s • c : Subalgebra.centralizer R (S : Set A)) : A) * x = (s : A) * ((c : A) * x)
        rw [Subalgebra.coe_smul_centralizer, mul_assoc]
      invFun := fun φ ↦
        ⟨φ.1 1, (Subalgebra.mem_centralizer_iff R).mpr fun s hs ↦ by
          have hlin := φ.1.map_smul (⟨s, hs⟩ : S) (1 : A)
          change φ.1 (s * 1) = s * φ.1 1 at hlin
          have hcomm := (Subalgebra.mem_centralizer_iff S).mp φ.2
            (subalgebraLeftEndAlgHom S ((1 : S) ⊗ₜ[R] op s)) ⟨1 ⊗ₜ[R] op s, rfl⟩
          have heval := LinearMap.congr_fun hcomm 1
          change 1 * φ.1 1 * s = φ.1 (1 * 1 * s) at heval
          rw [mul_one] at hlin; rw [one_mul, one_mul, one_mul] at heval
          exact hlin.symm.trans heval.symm⟩
      left_inv := fun c ↦ Subtype.ext (mul_one (c : A))
      right_inv := fun φ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        change φ.1 1 * x = φ.1 x
        have hcomm := (Subalgebra.mem_centralizer_iff S).mp φ.2
          (subalgebraLeftEndAlgHom S ((1 : S) ⊗ₜ[R] op x)) ⟨1 ⊗ₜ[R] op x, rfl⟩
        have heval := LinearMap.congr_fun hcomm 1
        change 1 * φ.1 1 * x = φ.1 (1 * 1 * x) at heval
        simpa using heval }
    (Subtype.ext <| LinearMap.ext fun x ↦ one_mul x)
    (fun c₁ c₂ ↦ Subtype.ext <| LinearMap.ext fun x ↦ mul_assoc (c₁ : A) (c₂ : A) x)

/-- Unfolding equation for `IsAzumaya.centralizerAlgEquivSubalgebraLeftEndCommutant`. -/
theorem centralizerAlgEquivSubalgebraLeftEndCommutant_def (S : Subalgebra R A)
    [IsMulCommutative S] (c : Subalgebra.centralizer R (S : Set A)) :
    ((centralizerAlgEquivSubalgebraLeftEndCommutant S c : Module.End S A) : A → A) =
      fun x ↦ (c : A) * x := (rfl)

/-- Forward evaluation of `IsAzumaya.centralizerAlgEquivSubalgebraLeftEndCommutant`. -/
@[simp, grind =] theorem coe_centralizerAlgEquivSubalgebraLeftEndCommutant_apply
    (S : Subalgebra R A) [IsMulCommutative S] (c : Subalgebra.centralizer R (S : Set A)) (x : A) :
    ((centralizerAlgEquivSubalgebraLeftEndCommutant S c : Module.End S A) x) = (c : A) * x := (rfl)

/-- Inverse evaluation of `IsAzumaya.centralizerAlgEquivSubalgebraLeftEndCommutant` at `1 : A`. -/
@[simp, grind =] theorem coe_centralizerAlgEquivSubalgebraLeftEndCommutant_symm_apply
    (S : Subalgebra R A) [IsMulCommutative S]
    (φ : Subalgebra.centralizer S (Set.range (subalgebraLeftEndAlgHom S))) :
    ((centralizerAlgEquivSubalgebraLeftEndCommutant S).symm φ : A) = (φ : Module.End S A) 1 := (rfl)
end CommutativeSubalgebraBasic

section CommutativeSubalgebraAzumaya
open scoped IsMulCommutative

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A]

/-- If `S` is an associative separable `R`-subalgebra of an Azumaya `R`-algebra `A`, then `A` is
projective as a left `S`-module by relative Maschke projectivity. -/
theorem subalgebra_projective_of_isAssociativeSeparable (S : Subalgebra R A)
    [Algebra.IsAssociativeSeparable R S] : Module.Projective S A :=
  Algebra.IsAssociativeSeparable.projective_of_projective_base (R := R) (A := S)

/-- An Azumaya `R`-algebra `A` is finite as a left module over any `R`-subalgebra `S ≤ A`. -/
theorem subalgebra_moduleFinite (S : Subalgebra R A) : Module.Finite S A :=
  Module.Finite.of_restrictScalars_finite R S A

/-- For a commutative `R`-subalgebra `S` of an Azumaya `R`-algebra `A` over which `A` is left
projective, `Module.End S A` is an Azumaya `S`-algebra. -/
theorem subalgebra_isAzumaya_moduleEnd (S : Subalgebra R A) [IsMulCommutative S]
    [Module.Projective S A] : IsAzumaya S (Module.End S A) :=
  let _ : Module.Finite S A := subalgebra_moduleFinite S
  let _ : FaithfulSMul S A := subalgebra_faithfulSMul S
  IsAzumaya.moduleEnd S A

/-- For any commutative `R`-subalgebra `S` of an Azumaya `R`-algebra `A`, the action homomorphism
`IsAzumaya.subalgebraLeftEndAlgHom S : S ⊗[R] Aᵐᵒᵖ →ₐ[S] Module.End S A` is injective. -/
theorem subalgebraLeftEndAlgHom_injective (S : Subalgebra R A) [IsMulCommutative S] :
    Function.Injective (subalgebraLeftEndAlgHom S) := by
  let _ : FaithfulSMul S A := subalgebra_faithfulSMul S
  let _ : FaithfulSMul S (Module.End S A) :=
    ⟨fun {s₁ s₂} hs ↦ eq_of_smul_eq_smul (α := A) fun a ↦ by
      simpa using LinearMap.congr_fun (hs LinearMap.id) a⟩
  exact algHom_injective (subalgebraLeftEndAlgHom S)

/-- For a commutative `R`-subalgebra `S` of an Azumaya `R`-algebra `A` over which `A` is left
projective, the centralizer `Subalgebra.centralizer R (S : Set A)` is an Azumaya `S`-algebra. -/
theorem subalgebra_isAzumaya_centralizer (S : Subalgebra R A) [IsMulCommutative S]
    [Module.Projective S A] : IsAzumaya S (Subalgebra.centralizer R (S : Set A)) := by
  let _ : IsAzumaya S (Module.End S A) := subalgebra_isAzumaya_moduleEnd S
  let C₀ := Subalgebra.centralizer S (Set.range (subalgebraLeftEndAlgHom S))
  let C₁ := Subalgebra.centralizer R (S : Set A)
  let _ : IsAzumaya S C₀ := centralizer_range (subalgebraLeftEndAlgHom S)
  let e : C₀ ≃ₐ[S] C₁ := (centralizerAlgEquivSubalgebraLeftEndCommutant S).symm
  let _ : Module.Projective S C₁ := .of_equiv e.toLinearEquiv
  let _ : Module.Finite S C₁ := .equiv e.toLinearEquiv
  let _ : FaithfulSMul S C₁ := .of_injective e e.injective
  refine { bij := ?_ }
  have hcomp : (AlgHom.mulLeftRight S C₁).toLinearMap.comp
      (Algebra.TensorProduct.congr e e.op).toLinearMap =
      (e.toLinearEquiv.conjAlgEquiv S).toLinearMap.comp
        (AlgHom.mulLeftRight S C₀).toLinearMap := by
    refine TensorProduct.ext' fun φ ψ ↦ LinearMap.ext fun c ↦ ?_
    obtain ⟨ψ, rfl⟩ := op_surjective ψ
    have hL : ((AlgHom.mulLeftRight S C₁).toLinearMap.comp
        (Algebra.TensorProduct.congr e e.op).toLinearMap) (φ ⊗ₜ[S] op ψ) c =
        e φ * c * e ψ := by
      change AlgHom.mulLeftRight S C₁ (e φ ⊗ₜ[S] op (e ψ)) c = e φ * c * e ψ
      rw [AlgHom.mulLeftRight_apply, unop_op]
    have hR : ((e.toLinearEquiv.conjAlgEquiv S).toLinearMap.comp
        (AlgHom.mulLeftRight S C₀).toLinearMap) (φ ⊗ₜ[S] op ψ) c =
        e (φ * e.symm c * ψ) := by
      change e (AlgHom.mulLeftRight S C₀ (φ ⊗ₜ[S] op ψ) (e.symm c)) = e (φ * e.symm c * ψ)
      rw [AlgHom.mulLeftRight_apply, unop_op]
    rw [hL, hR]
    have hm1 : e (φ * e.symm c * ψ) = e (φ * e.symm c) * e ψ := e.map_mul' _ _
    have hm2 : e (φ * e.symm c) = e φ * e (e.symm c) := e.map_mul' _ _
    rw [hm1, hm2, e.apply_symm_apply]
  have hbij_comp : Function.Bijective
      ((AlgHom.mulLeftRight S C₁).toLinearMap.comp
        (Algebra.TensorProduct.congr e e.op).toLinearMap) := by
    rw [hcomp]
    exact (e.toLinearEquiv.conjAlgEquiv S).bijective.comp (IsAzumaya.bij (R := S) (A := C₀))
  exact (Function.Bijective.of_comp_iff (AlgHom.mulLeftRight S C₁).toLinearMap
    (Algebra.TensorProduct.congr e e.op).bijective).mp hbij_comp

/-- `S`-algebra isomorphism `(S ⊗[R] Aᵐᵒᵖ) ⊗[S] C_A(S) ≃ₐ[S] Module.End S A` for a commutative
subalgebra `S ≤ A` of an Azumaya `R`-algebra `A` with `[Module.Projective S A]`. -/
noncomputable def subalgebraLeftEndTensorCentralizerAlgEquiv (S : Subalgebra R A)
    [IsMulCommutative S] [Module.Projective S A] :
    (S ⊗[R] Aᵐᵒᵖ) ⊗[S] Subalgebra.centralizer R (S : Set A) ≃ₐ[S] Module.End S A :=
  let _ : IsAzumaya S (Module.End S A) := subalgebra_isAzumaya_moduleEnd S
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] S ⊗[R] Aᵐᵒᵖ)
    (centralizerAlgEquivSubalgebraLeftEndCommutant S)).trans
    (tensorCentralizerAlgEquiv (subalgebraLeftEndAlgHom S))

/-- Unfolding characterization of `IsAzumaya.subalgebraLeftEndTensorCentralizerAlgEquiv`. -/
theorem subalgebraLeftEndTensorCentralizerAlgEquiv_def (S : Subalgebra R A)
    [IsMulCommutative S] [Module.Projective S A]
    (z : (S ⊗[R] Aᵐᵒᵖ) ⊗[S] Subalgebra.centralizer R (S : Set A)) :
    subalgebraLeftEndTensorCentralizerAlgEquiv S z =
      tensorCentralizerAlgEquiv (subalgebraLeftEndAlgHom S)
        (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] S ⊗[R] Aᵐᵒᵖ)
          (centralizerAlgEquivSubalgebraLeftEndCommutant S) z) := (rfl)

/-- Evaluation of `IsAzumaya.subalgebraLeftEndTensorCentralizerAlgEquiv` on pure tensors. -/
@[simp, grind =] theorem subalgebraLeftEndTensorCentralizerAlgEquiv_tmul_apply (S : Subalgebra R A)
    [IsMulCommutative S] [Module.Projective S A]
    (s : S) (a : Aᵐᵒᵖ) (c : Subalgebra.centralizer R (S : Set A)) (x : A) :
    subalgebraLeftEndTensorCentralizerAlgEquiv S ((s ⊗ₜ[R] a) ⊗ₜ[S] c) x =
      (s : A) * ((c : A) * x) * a.unop := (rfl)

/-- Double centralizer identity for a commutative `R`-subalgebra `S` of an Azumaya `R`-algebra `A`
over which `A` is left projective: `C_A(C_A(S)) = S`. -/
theorem subalgebra_centralizer_centralizer (S : Subalgebra R A) [IsMulCommutative S]
    [Module.Projective S A] :
    Subalgebra.centralizer R (Subalgebra.centralizer R (S : Set A) : Set A) = S := by
  let C := Subalgebra.centralizer R (S : Set A)
  let _ : IsAzumaya S C := subalgebra_isAzumaya_centralizer S
  refine le_antisymm (fun x hx ↦ ?_) (Subalgebra.le_centralizer_centralizer R)
  have hSC : S ≤ C := fun u hu ↦ (Subalgebra.mem_centralizer_iff R).mpr fun v hv ↦
    congrArg Subtype.val (mul_comm (⟨v, hv⟩ : S) ⟨u, hu⟩)
  have hxC : x ∈ C := (Subalgebra.mem_centralizer_iff R).mpr fun s hs ↦
    (Subalgebra.mem_centralizer_iff R).mp hx s (hSC hs)
  have hxZ : (⟨x, hxC⟩ : C) ∈ Subalgebra.center S C :=
    Subalgebra.mem_center_iff.mpr fun c ↦
      Subtype.ext ((Subalgebra.mem_centralizer_iff R).mp hx _ c.2)
  obtain ⟨s, hs⟩ := Algebra.mem_bot.mp ((IsAzumaya.isCentral S C).out hxZ)
  have hsx : (s : A) = x := congrArg Subtype.val hs
  exact hsx ▸ s.2
end CommutativeSubalgebraAzumaya

section SelfCentralizingSplitting
open scoped IsMulCommutative
private lemma centralizer_eq_self_of_nonempty_algEquiv_end {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S] [Module.Projective S A]
    (hiso : Nonempty (S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] Module.End S A)) :
    Subalgebra.centralizer R (S : Set A) = S := by
  obtain ⟨e₀⟩ := hiso
  let C := Subalgebra.centralizer R (S : Set A)
  let _ : IsAzumaya S C := subalgebra_isAzumaya_centralizer S
  let eTensor : (S ⊗[R] Aᵐᵒᵖ) ⊗[S] C ≃ₐ[S] S ⊗[R] Aᵐᵒᵖ :=
    (subalgebraLeftEndTensorCentralizerAlgEquiv S).trans e₀.symm
  let _ : Module.Finite S A := subalgebra_moduleFinite S
  let _ : FaithfulSMul S A := subalgebra_faithfulSMul S
  have hbij_alg : Function.Bijective (Algebra.linearMap S C) := by
    rw [LinearMap.bijective_iff_forall_bijective_lTensor_residueField]
    intro p
    set κ := p.asIdeal.ResidueField
    let eκ : (κ ⊗[S] (S ⊗[R] Aᵐᵒᵖ)) ⊗[κ] (κ ⊗[S] C) ≃ₗ[κ] κ ⊗[S] (S ⊗[R] Aᵐᵒᵖ) :=
      ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv S κ (S ⊗[R] Aᵐᵒᵖ)
        C).symm.toLinearEquiv).trans (eTensor.toLinearEquiv.baseChange S κ _ _)
    have hrank_eq := eκ.finrank_eq
    rw [Module.finrank_tensorProduct] at hrank_eq
    let _ : IsAzumaya S (S ⊗[R] Aᵐᵒᵖ) := inferInstance
    let _ : IsAzumaya κ (κ ⊗[S] (S ⊗[R] Aᵐᵒᵖ)) := inferInstance
    let _ : Nontrivial (κ ⊗[S] (S ⊗[R] Aᵐᵒᵖ)) :=
      (IsAzumaya.nontrivial_iff (R := κ) (A := κ ⊗[S] (S ⊗[R] Aᵐᵒᵖ))).mpr inferInstance
    have hdimC : Module.finrank κ (κ ⊗[S] C) = 1 :=
      Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := κ) (M := κ ⊗[S] (S ⊗[R] Aᵐᵒᵖ)))
        (hrank_eq.trans (mul_one _).symm)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_comp_algebraLinearMap_eq_id S C
    have hinj : Function.Injective ((Algebra.linearMap S C).lTensor κ) :=
      Function.LeftInverse.injective (g := φ.lTensor κ) fun z ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hφ, LinearMap.lTensor_id,
          LinearMap.id_apply]
    have hdimS : Module.finrank κ (κ ⊗[S] S) = 1 := by
      rw [(TensorProduct.AlgebraTensorModule.rid S κ κ).finrank_eq, Module.finrank_self]
    let fκ : κ ⊗[S] S →ₗ[κ] κ ⊗[S] C :=
      TensorProduct.AlgebraTensorModule.lTensor κ κ (Algebra.linearMap S C)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := fκ)
      (hdimS.trans hdimC.symm)).mp hinj⟩
  refine le_antisymm (fun c hc ↦ ?_) fun u hu ↦
    (Subalgebra.mem_centralizer_iff R).mpr fun v hv ↦
      congrArg Subtype.val (mul_comm (⟨v, hv⟩ : S) ⟨u, hu⟩)
  obtain ⟨s, hs⟩ := hbij_alg.surjective ⟨c, hc⟩
  have hsc : (s : A) = c := congrArg Subtype.val hs
  exact hsc ▸ s.2

/-- Three-way characterization of maximal commutative self-centralizing splitting: for a
commutative `R`-subalgebra `S` of an Azumaya `R`-algebra `A` over which `A` is left projective,
the following are equivalent:
1. `Subalgebra.centralizer R (S : Set A) = S` (`S` is maximal commutative in `A`);
2. `IsAzumaya.subalgebraLeftEndAlgHom S : S ⊗[R] Aᵐᵒᵖ →ₐ[S] Module.End S A` is bijective;
3. `S ⊗[R] Aᵐᵒᵖ` and `Module.End S A` are isomorphic as `S`-algebras. -/
theorem subalgebra_selfCentralizing_tfae {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S] [Module.Projective S A] :
    List.TFAE
      [Subalgebra.centralizer R (S : Set A) = S,
       Function.Bijective (subalgebraLeftEndAlgHom S),
       Nonempty (S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] Module.End S A)] := by
  tfae_have 1 → 2 := fun hCS ↦ by
    let C := Subalgebra.centralizer R (S : Set A)
    let eSC : S ≃ₐ[S] C := AlgEquiv.ofBijective (Algebra.ofId S C)
      ⟨fun _ _ hs ↦ Subtype.ext (congrArg (fun c : C ↦ (c : A)) hs),
       fun c ↦ ⟨⟨c.1, hCS ▸ c.2⟩, Subtype.ext rfl⟩⟩
    let eTotal : S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] Module.End S A :=
      ((Algebra.TensorProduct.rid S S (S ⊗[R] Aᵐᵒᵖ)).symm.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] S ⊗[R] Aᵐᵒᵖ) eSC)).trans
        (subalgebraLeftEndTensorCentralizerAlgEquiv S)
    have heq : (subalgebraLeftEndAlgHom S : S ⊗[R] Aᵐᵒᵖ → Module.End S A) = eTotal := by
      funext z
      induction z using TensorProduct.inductionOn with
      | tmul s aOp =>
        ext x
        change (s : A) * x * aOp.unop =
          subalgebraLeftEndTensorCentralizerAlgEquiv S ((s ⊗ₜ[R] aOp) ⊗ₜ[S] (1 : C)) x
        rw [subalgebraLeftEndTensorCentralizerAlgEquiv_tmul_apply, Subalgebra.coe_one, one_mul]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    rw [heq]; exact eTotal.bijective
  tfae_have 2 → 3 := fun hbij ↦ ⟨AlgEquiv.ofBijective (subalgebraLeftEndAlgHom S) hbij⟩
  tfae_have 3 → 1 := centralizer_eq_self_of_nonempty_algEquiv_end S
  tfae_finish

/-- Opposite-algebra form of self-centralizing splitting: for a commutative `R`-subalgebra `S` of
an Azumaya `R`-algebra `A` over which `A` is left projective, `S ⊗[R] A` is `S`-algebra isomorphic
to `(Module.End S A)ᵐᵒᵖ` if and only if `Subalgebra.centralizer R (S : Set A) = S`. -/
theorem subalgebra_nonempty_algEquiv_end_op_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S] [Module.Projective S A] :
    Nonempty (S ⊗[R] A ≃ₐ[S] (Module.End S A)ᵐᵒᵖ) ↔
      Subalgebra.centralizer R (S : Set A) = S := by
  have htfae : Subalgebra.centralizer R (S : Set A) = S ↔
      Nonempty (S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] Module.End S A) :=
    (subalgebra_selfCentralizing_tfae S).out 1 3 rfl rfl
  rw [htfae]
  let eOp : (S ⊗[R] Aᵐᵒᵖ)ᵐᵒᵖ ≃ₐ[S] S ⊗[R] A :=
    (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S Aᵐᵒᵖ).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (AlgEquiv.opOp R A).symm)
  exact ⟨fun ⟨e⟩ ↦ ⟨(AlgEquiv.opOp S (S ⊗[R] Aᵐᵒᵖ)).trans
      ((AlgEquiv.op (eOp.trans e)).trans (AlgEquiv.opOp S (Module.End S A)).symm)⟩,
    fun ⟨e⟩ ↦ ⟨eOp.symm.trans (AlgEquiv.op e)⟩⟩

universe u in
/-- Any maximal commutative `R`-subalgebra `S` (`Subalgebra.centralizer R (S : Set A) = S`) of an
Azumaya `R`-algebra `A` (`R, A : Type u`) over which `A` is left projective splits `A` in
`AzumayaBrauerGroup S`: `[S ⊗[R] A]_Az = 1`. -/
theorem mk_baseChange_eq_one_of_centralizer_eq_self {R A : Type u} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (S : Subalgebra R A) [IsMulCommutative S]
    [Module.Projective S A] (hCS : Subalgebra.centralizer R (S : Set A) = S) :
    AzumayaBrauerGroup.mk (AzumayaAlg.of S (S ⊗[R] A)) = 1 := by
  have htfae : Subalgebra.centralizer R (S : Set A) = S ↔
      Nonempty (S ⊗[R] Aᵐᵒᵖ ≃ₐ[S] Module.End S A) :=
    (subalgebra_selfCentralizing_tfae S).out 1 3 rfl rfl
  obtain ⟨eEnd⟩ := htfae.mp hCS
  let _ : Module.Finite S A := subalgebra_moduleFinite S
  let _ : FaithfulSMul S A := subalgebra_faithfulSMul S
  have hmk : AzumayaBrauerGroup.mk ((AzumayaAlg.of S (S ⊗[R] A)).op) =
      AzumayaBrauerGroup.mk (AzumayaAlg.moduleEnd S A) :=
    AzumayaBrauerGroup.mk_eq_mk_of_algEquiv
      ((TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A).symm.trans eEnd)
  rwa [AzumayaBrauerGroup.mk_op, AzumayaBrauerGroup.mk_moduleEnd, inv_eq_one] at hmk
end SelfCentralizingSplitting
end IsAzumaya

/-! ### 3. Diagonal subalgebra witness and scalar subalgebra non-splitting witness -/

namespace Matrix

section DiagonalSubalgebra
variable (R : Type*) [CommRing R] (n : ℕ)

/-- The `R`-subalgebra `D_n(R)` of diagonal matrices in `Matrix (Fin n) (Fin n) R`, defined as the
range of `Matrix.diagonalAlgHom`. -/
def diagonalSubalgebra : Subalgebra R (Matrix (Fin n) (Fin n) R) :=
  (Matrix.diagonalAlgHom R (n := Fin n) (α := R)).range

/-- Unfolding equation for `Matrix.diagonalSubalgebra`. -/
theorem diagonalSubalgebra_def :
    diagonalSubalgebra R n = (Matrix.diagonalAlgHom R (n := Fin n) (α := R)).range := (rfl)

variable {R n} in
/-- A matrix `M : Matrix (Fin n) (Fin n) R` belongs to `Matrix.diagonalSubalgebra R n` if and only
if `M = Matrix.diagonal d` for some `d : Fin n → R`. -/
@[grind =] theorem mem_diagonalSubalgebra_iff {M : Matrix (Fin n) (Fin n) R} :
    M ∈ diagonalSubalgebra R n ↔ ∃ d : Fin n → R, Matrix.diagonal d = M := by
  change M ∈ (Matrix.diagonalAlgHom R (n := Fin n) (α := R)).range ↔
    ∃ d : Fin n → R, Matrix.diagonal d = M
  rw [AlgHom.mem_range]; rfl

/-- Canonical `R`-algebra isomorphism `Matrix.diagonalSubalgebra R n ≃ₐ[R] (Fin n → R)` extracting
diagonal entries. -/
def diagonalSubalgebraAlgEquivPi : diagonalSubalgebra R n ≃ₐ[R] (Fin n → R) :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun M i ↦ (M : Matrix (Fin n) (Fin n) R) i i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun d ↦ ⟨Matrix.diagonal d, ⟨d, rfl⟩⟩
      left_inv := fun M ↦ by
        obtain ⟨d, hd⟩ := M.2; apply Subtype.ext
        change Matrix.diagonal (fun i ↦ (M : Matrix (Fin n) (Fin n) R) i i) =
          (M : Matrix (Fin n) (Fin n) R)
        rw [← (hd : Matrix.diagonal d = (M : Matrix (Fin n) (Fin n) R))]
        ext i j; by_cases hij : i = j <;> simp [hij]
      right_inv := fun d ↦ funext fun i ↦ Matrix.diagonal_apply_eq d i }
    (funext fun i ↦ Matrix.one_apply_eq i)
    (fun M₁ M₂ ↦ funext fun i ↦ by
      obtain ⟨d₁, hd₁⟩ := M₁.2; obtain ⟨d₂, hd₂⟩ := M₂.2
      change ((M₁ : Matrix (Fin n) (Fin n) R) * (M₂ : Matrix (Fin n) (Fin n) R)) i i =
        (M₁ : Matrix (Fin n) (Fin n) R) i i * (M₂ : Matrix (Fin n) (Fin n) R) i i
      have h1 : Matrix.diagonal d₁ = (M₁ : Matrix (Fin n) (Fin n) R) := hd₁
      have h2 : Matrix.diagonal d₂ = (M₂ : Matrix (Fin n) (Fin n) R) := hd₂
      rw [← h1, ← h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq])

/-- Forward defining formula of `Matrix.diagonalSubalgebraAlgEquivPi`. -/
theorem diagonalSubalgebraAlgEquivPi_def (M : diagonalSubalgebra R n) :
    diagonalSubalgebraAlgEquivPi R n M = fun i ↦ (M : Matrix (Fin n) (Fin n) R) i i := (rfl)

/-- Forward evaluation of `Matrix.diagonalSubalgebraAlgEquivPi` at coordinate `i`. -/
@[simp, grind =] theorem diagonalSubalgebraAlgEquivPi_apply (M : diagonalSubalgebra R n)
    (i : Fin n) :
    diagonalSubalgebraAlgEquivPi R n M i = (M : Matrix (Fin n) (Fin n) R) i i := (rfl)

/-- Inverse evaluation of `Matrix.diagonalSubalgebraAlgEquivPi` on `d : Fin n → R`. -/
@[simp, grind =] theorem coe_diagonalSubalgebraAlgEquivPi_symm_apply (d : Fin n → R) :
    ((diagonalSubalgebraAlgEquivPi R n).symm d : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal d := (rfl)

/-- The diagonal subalgebra `Matrix.diagonalSubalgebra R n` is commutative. -/
instance instIsMulCommutativeDiagonalSubalgebra : IsMulCommutative (diagonalSubalgebra R n) :=
  ⟨⟨fun a b ↦ (diagonalSubalgebraAlgEquivPi R n).injective <| by rw [map_mul, map_mul, mul_comm]⟩⟩

/-- The diagonal subalgebra `Matrix.diagonalSubalgebra R n` is associative separable over `R`. -/
instance instIsAssociativeSeparableDiagonalSubalgebra :
    Algebra.IsAssociativeSeparable R (diagonalSubalgebra R n) :=
  let _ : Algebra.IsAssociativeSeparable R (Fin n → R) :=
    (Algebra.isAssociativeSeparable_iff_isSeparableAlgebra R (Fin n → R)).mpr inferInstance
  Algebra.IsAssociativeSeparable.of_algEquiv (diagonalSubalgebraAlgEquivPi R n).symm

/-- `Matrix (Fin n) (Fin n) R` is projective as a left module over `Matrix.diagonalSubalgebra R n`
by relative Maschke projectivity. -/
instance instProjectiveDiagonalSubalgebraMatrix :
    Module.Projective (diagonalSubalgebra R n) (Matrix (Fin n) (Fin n) R) :=
  Algebra.IsAssociativeSeparable.projective_of_projective_base
    (R := R) (A := diagonalSubalgebra R n)

/-- Positive self-centralizing witness: `Matrix.diagonalSubalgebra R n` equals its own centralizer
in `Matrix (Fin n) (Fin n) R` for every commutative ring `R` and `n : ℕ`. -/
theorem centralizer_diagonalSubalgebra_eq_self :
    Subalgebra.centralizer R (diagonalSubalgebra R n : Set (Matrix (Fin n) (Fin n) R)) =
      diagonalSubalgebra R n := by
  open scoped IsMulCommutative in
  refine le_antisymm (fun M hM ↦ ?_) fun u hu ↦
    (Subalgebra.mem_centralizer_iff R).mpr fun v hv ↦
      congrArg Subtype.val (mul_comm (⟨v, hv⟩ : diagonalSubalgebra R n) ⟨u, hu⟩)
  rw [mem_diagonalSubalgebra_iff]
  refine ⟨fun i ↦ M i i, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hcomm := (Subalgebra.mem_centralizer_iff R).mp hM
      (Matrix.diagonal (Pi.single i (1 : R))) ⟨Pi.single i 1, rfl⟩
    have hentry := congr_fun₂ hcomm i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.single_eq_same, Pi.single_eq_of_ne' hij,
      one_mul, mul_zero] at hentry
    exact hentry.symm

/-- For every `n : ℕ`, the centralizer of the scalar subalgebra `⊥` in `Matrix (Fin n) (Fin n) R`
is the full matrix algebra `⊤`. -/
theorem centralizer_bot_matrix_eq_top :
    Subalgebra.centralizer R
        ((⊥ : Subalgebra R (Matrix (Fin n) (Fin n) R)) : Set (Matrix (Fin n) (Fin n) R)) = ⊤ :=
  (Subalgebra.centralizer_eq_top_iff_subset R).mpr (by simp)

/-- Negative witness (`2 ≤ n`, `[Nontrivial R]`): the scalar subalgebra `⊥` of
`Matrix (Fin n) (Fin n) R` has centralizer `⊤ ≠ ⊥`. -/
theorem centralizer_bot_matrix_ne_bot [Nontrivial R] (hn : 2 ≤ n) :
    Subalgebra.centralizer R
        ((⊥ : Subalgebra R (Matrix (Fin n) (Fin n) R)) : Set (Matrix (Fin n) (Fin n) R)) ≠ ⊥ := by
  rw [centralizer_bot_matrix_eq_top]; intro htop
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp
    (htop ▸ Algebra.mem_top : Matrix.single i₀ i₁ (1 : R) ∈ _)
  have h01 := congr_fun₂ hr i₀ i₁
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne _ hne,
    Matrix.single_apply_same] at h01
  exact zero_ne_one h01

variable {n} in
/-- Specialization of `Matrix.centralizer_bot_matrix_eq_top` to `2 × 2` matrices. -/
theorem centralizer_bot_matrix_fin_two_eq_top :
    Subalgebra.centralizer R
        ((⊥ : Subalgebra R (Matrix (Fin 2) (Fin 2) R)) : Set (Matrix (Fin 2) (Fin 2) R)) = ⊤ :=
  centralizer_bot_matrix_eq_top R 2

variable {n} in
/-- Specialization of `Matrix.centralizer_bot_matrix_ne_bot` to `2 × 2` matrices (`[Nontrivial R]`):
the scalar subalgebra `(⊥ : Subalgebra R (Matrix (Fin 2) (Fin 2) R))` has centralizer `⊤ ≠ ⊥`. -/
theorem centralizer_bot_matrix_fin_two_ne_bot [Nontrivial R] :
    Subalgebra.centralizer R
        ((⊥ : Subalgebra R (Matrix (Fin 2) (Fin 2) R)) : Set (Matrix (Fin 2) (Fin 2) R)) ≠ ⊥ :=
  centralizer_bot_matrix_ne_bot R 2 le_rfl
end DiagonalSubalgebra
end Matrix
