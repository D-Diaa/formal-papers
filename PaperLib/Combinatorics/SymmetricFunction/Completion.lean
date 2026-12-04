module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Graded Symmetric-Function Completion, Cauchy Series, Alphabet Shifts, and Plethysm

Over a commutative semiring or ring $R$, the graded ring of symmetric functions
$\Lambda_R = \bigoplus_{n \ge 0} \Lambda_R^n$ (`TauCeti.SymmetricFunction R`) embeds into its
formal degree completion $\widehat{\Lambda}_R = \prod_{n \ge 0} \Lambda_R^n$
(`SymmetricFunction.Completion R`) under Cauchy convolution. Extending the Hall inner product to
$\Lambda_R \times \widehat{\Lambda}_R \to R$ connects formal series in $\widehat{\Lambda}_R$ to
alphabet shifts and completed power-sum plethysm under standard Lean axioms.

## Main declarations

* `SymmetricFunction.Completion`, `SymmetricFunction.ofSym`, `SymmetricFunction.truncLE`,
  `SymmetricFunction.hallPairing` (`ofSym_injective`, `hallPairing_ofSym`, nondegeneracy).
* `SymmetricFunction.cauchyOmega`, `SymmetricFunction.cauchyOmegaSubOne`,
  `SymmetricFunction.evalOne`, `SymmetricFunction.shiftAddOne`, `SymmetricFunction.shiftSubOne`,
  `SymmetricFunction.shiftAddOneAlgEquiv` (dual Pieri rules and Cauchy--Pieri adjointness).
* `SymmetricFunction.adamsStable`, `SymmetricFunction.adamsOp`,
  `SymmetricFunction.adamsCompletion`, `SymmetricFunction.psumAlgEquiv`,
  `SymmetricFunction.plethysmCompletion` (valuation, leading term, and shift compatibility).
-/

public section

namespace SymmetricFunction
open DirectSum Finset MvPolynomial TauCeti
open YoungDiagram (ofPartition card_ofPartition)
open TauCeti.SymmetricFunction (specialization specialization_of
  homogeneousComponent_specialization of_stableSymmetricOne of_stablePsumPart_bases
  of_stableSkewSchur_eq_zero_of_not_le of_stableHsymm_mul_of_stableSchur
  hsymmAlgEquiv hsymmAlgEquiv_symm_of_stableHsymm algHom_ext_hsymm
  esymmAlgEquiv_symm_of_stableEsymm
  sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm
  hallInner hallInner_of_left hallInner_of_same hallInner_of_of
  hallInner_of_stableSkewSchur_left nondegenerate_hallInner schurBasis schurBasis_apply
  plethysmAdd plethysmSub plethysmSub_def plethysmAdd_of_stableEsymm
  plethysmAdd_of_stablePsum plethysmSub_of_stablePsum plethysmAdd_of_stableSchur
  plethysmAdd_plethysmSub_cancel plethysmSub_plethysmAdd_cancel
  antipode_eq_antipodeAlgEquiv antipode_of_stableSkewSchur)

/-! ### 1. The graded completion $\widehat{\Lambda}_R$, truncation, and extended Hall pairing -/
/-- The graded completion $\widehat{\Lambda}_R = \prod_{n \ge 0} \Lambda_R^n$ over $R$. -/
structure Completion (R : Type*) [CommSemiring R] where
  /-- The homogeneous component of degree $n$ of a completed symmetric function. -/
  homog : ∀ n : ℕ, stableSymmetricSubmodule R n
private theorem coe_proj_cast {R : Type*} [CommSemiring R] {a b : ℕ} (hab : a = b) (d : ℕ)
    (f : stableSymmetricSubmodule R a) :
    (stableSymmetricProj R b d (hab ▸ f) : MvPolynomial (Fin d) R) =
      stableSymmetricProj R a d f := by subst hab; rfl
private theorem submodule_ext_proj {R : Type*} [CommSemiring R] {n : ℕ}
    {f g : stableSymmetricSubmodule R n}
    (h : ∀ d, (stableSymmetricProj R n d f : MvPolynomial (Fin d) R) =
      stableSymmetricProj R n d g) : f = g :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext (h d)

namespace Completion
section Semiring
variable {R : Type*} [CommSemiring R]
/-- Two completed symmetric functions are equal iff all their homogeneous components agree. -/
@[ext] theorem ext {F G : Completion R} (h : ∀ n, F.homog n = G.homog n) : F = G := by
  cases F; cases G; congr; exact funext h
/-- Two completed symmetric functions are equal iff all finite-variable projections agree. -/
theorem ext_proj {F G : Completion R}
    (h : ∀ n d, (stableSymmetricProj R n d (F.homog n) : MvPolynomial (Fin d) R) =
      stableSymmetricProj R n d (G.homog n)) : F = G :=
  ext fun n ↦ submodule_ext_proj (h n)
/-- Zero series in `Completion R`. -/
noncomputable instance instZero : Zero (Completion R) := ⟨⟨fun _ ↦ 0⟩⟩
/-- Multiplicative identity in `Completion R`. -/
noncomputable instance instOne : One (Completion R) :=
  ⟨⟨fun | 0 => stableSymmetricOne R | _ + 1 => 0⟩⟩
/-- Componentwise addition in `Completion R`. -/
noncomputable instance instAdd : Add (Completion R) := ⟨fun F G ↦ ⟨fun n ↦ F.homog n + G.homog n⟩⟩
/-- Scalar multiplication by natural numbers on `Completion R`. -/
noncomputable instance instSMulNat : SMul ℕ (Completion R) := ⟨fun k F ↦ ⟨fun n ↦ k • F.homog n⟩⟩
/-- Scalar multiplication by $R$ on `Completion R`. -/
noncomputable instance instSMul : SMul R (Completion R) := ⟨fun r F ↦ ⟨fun n ↦ r • F.homog n⟩⟩
/-- Cauchy convolution product on `Completion R`. -/
noncomputable instance instMul : Mul (Completion R) :=
  ⟨fun F G ↦ ⟨fun n ↦ ∑ p ∈ (Finset.antidiagonal n).attach,
    Finset.mem_antidiagonal.mp p.2 ▸
      stableSymmetricMul R p.1.1 p.1.2 (F.homog p.1.1) (G.homog p.1.2)⟩⟩
/-- Default inhabited instance on `Completion R`. -/
noncomputable instance instInhabited : Inhabited (Completion R) := ⟨0⟩
@[simp, grind =] theorem homog_zero (n : ℕ) : (0 : Completion R).homog n = 0 := by rfl
@[simp, grind =] theorem homog_one_zero : (1 : Completion R).homog 0 = stableSymmetricOne R := by
  rfl
@[simp, grind =] theorem homog_one_succ (n : ℕ) : (1 : Completion R).homog (n + 1) = 0 := by rfl
theorem homog_one_of_ne_zero {n : ℕ} (hn : n ≠ 0) : (1 : Completion R).homog n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; rfl
@[simp, grind =] theorem homog_add (F G : Completion R) (n : ℕ) :
    (F + G).homog n = F.homog n + G.homog n := by rfl
/-- Natural-number scalar multiplication on `Completion R` acts componentwise. -/
@[grind =] theorem homog_nsmul (k : ℕ) (F : Completion R) (n : ℕ) :
    (k • F).homog n = k • F.homog n := by rfl
@[simp, grind =] theorem homog_smul (r : R) (F : Completion R) (n : ℕ) :
    (r • F).homog n = r • F.homog n := by rfl
@[simp, grind =] theorem homog_mul (F G : Completion R) (n : ℕ) :
    (F * G).homog n = ∑ p ∈ (Finset.antidiagonal n).attach,
      Finset.mem_antidiagonal.mp p.2 ▸
        stableSymmetricMul R p.1.1 p.1.2 (F.homog p.1.1) (G.homog p.1.2) := by rfl
/-- Finite-variable projection of the Cauchy product `(F * G).homog n`. -/
theorem coe_stableSymmetricProj_homog_mul (F G : Completion R) (n d : ℕ) :
    (stableSymmetricProj R n d ((F * G).homog n) : MvPolynomial (Fin d) R) =
      ∑ p ∈ Finset.antidiagonal n,
        (stableSymmetricProj R p.1 d (F.homog p.1) : MvPolynomial (Fin d) R) *
          stableSymmetricProj R p.2 d (G.homog p.2) := by
  rw [homog_mul, map_sum, Submodule.coe_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [coe_proj_cast, coe_stableSymmetricProj_stableSymmetricMul]
/-- Commutative additive monoid structure on `Completion R`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (Completion R) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul k F := k • F
  nsmul_zero _ := ext fun _ ↦ zero_smul _ _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
/-- Commutative semiring structure on `Completion R` under Cauchy convolution. -/
noncomputable instance instCommSemiring : CommSemiring (Completion R) where
  __ := instAddCommMonoid
  zero_mul _ := ext_proj fun _ _ ↦ by rw [coe_stableSymmetricProj_homog_mul]; simp
  mul_zero _ := ext_proj fun _ _ ↦ by rw [coe_stableSymmetricProj_homog_mul]; simp
  left_distrib _ _ _ := ext_proj fun _ _ ↦ by
    simp only [coe_stableSymmetricProj_homog_mul, homog_add, map_add, Submodule.coe_add, mul_add,
      Finset.sum_add_distrib]
  right_distrib _ _ _ := ext_proj fun _ _ ↦ by
    simp only [coe_stableSymmetricProj_homog_mul, homog_add, map_add, Submodule.coe_add, add_mul,
      Finset.sum_add_distrib]
  mul_assoc F G H := ext_proj fun n d ↦ by
    simp only [coe_stableSymmetricProj_homog_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n fun a b c ↦
      (stableSymmetricProj R a d (F.homog a) : MvPolynomial (Fin d) R) *
        (stableSymmetricProj R b d (G.homog b) * stableSymmetricProj R c d (H.homog c))
  one_mul F := ext_proj fun n d ↦ by
    rw [coe_stableSymmetricProj_homog_mul, Finset.sum_eq_single (0, n)
      (fun p hp hne ↦ by
        have hp0 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by
          have := Finset.mem_antidiagonal.mp hp; omega))
        rw [homog_one_of_ne_zero hp0, map_zero, Submodule.coe_zero, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot)]
    simp [coe_stableSymmetricProj_stableSymmetricOne]
  mul_one F := ext_proj fun n d ↦ by
    rw [coe_stableSymmetricProj_homog_mul, Finset.sum_eq_single (n, 0)
      (fun p hp hne ↦ by
        have hp0 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by
          have := Finset.mem_antidiagonal.mp hp; omega) h0)
        rw [homog_one_of_ne_zero hp0, map_zero, Submodule.coe_zero, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot)]
    simp [coe_stableSymmetricProj_stableSymmetricOne]
  mul_comm _ _ := ext_proj fun _ _ ↦ by
    rw [coe_stableSymmetricProj_homog_mul, coe_stableSymmetricProj_homog_mul,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- $R$-module structure on `Completion R`. -/
noncomputable instance instModule : Module R (Completion R) where
  one_smul _ := ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul _ _
/-- $R$-algebra structure on `Completion R` embedding scalars in degree $0$. -/
noncomputable instance instAlgebra : Algebra R (Completion R) :=
  Algebra.ofModule
    (fun _ _ _ ↦ ext_proj fun _ _ ↦ by
      simp only [homog_smul, map_smul, Submodule.coe_smul_of_tower,
        coe_stableSymmetricProj_homog_mul, Finset.smul_sum, smul_mul_assoc])
    (fun _ _ _ ↦ ext_proj fun _ _ ↦ by
      simp only [homog_smul, map_smul, Submodule.coe_smul_of_tower,
        coe_stableSymmetricProj_homog_mul, Finset.smul_sum, mul_smul_comm])
@[simp, grind =] theorem homog_algebraMap_zero (r : R) :
    (algebraMap R (Completion R) r).homog 0 = r • stableSymmetricOne R := by
  rw [Algebra.algebraMap_eq_smul_one, homog_smul, homog_one_zero]
@[simp, grind =] theorem homog_algebraMap_succ (r : R) (n : ℕ) :
    (algebraMap R (Completion R) r).homog (n + 1) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, homog_smul, homog_one_succ, smul_zero]
theorem homog_algebraMap_of_ne_zero (r : R) {n : ℕ} (hn : n ≠ 0) :
    (algebraMap R (Completion R) r).homog n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact homog_algebraMap_succ r m
@[simp, grind =] theorem homog_sum {ι : Type*} (s : Finset ι) (f : ι → Completion R) (n : ℕ) :
    (∑ i ∈ s, f i).homog n = ∑ i ∈ s, (f i).homog n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, homog_add, ih, Finset.sum_insert ha]
end Semiring
section Ring
variable {R : Type*} [CommRing R]
/-- Componentwise negation on `Completion R`. -/
noncomputable instance instNeg : Neg (Completion R) := ⟨fun F ↦ ⟨fun n ↦ -F.homog n⟩⟩
/-- Componentwise subtraction on `Completion R`. -/
noncomputable instance instSub : Sub (Completion R) := ⟨fun F G ↦ ⟨fun n ↦ F.homog n - G.homog n⟩⟩
/-- Scalar multiplication by integers on `Completion R`. -/
noncomputable instance instSMulInt : SMul ℤ (Completion R) := ⟨fun z F ↦ ⟨fun n ↦ z • F.homog n⟩⟩
@[simp, grind =] theorem homog_neg (F : Completion R) (n : ℕ) :
    (-F).homog n = -F.homog n := by rfl
@[simp, grind =] theorem homog_sub (F G : Completion R) (n : ℕ) :
    (F - G).homog n = F.homog n - G.homog n := by rfl
/-- Integer scalar multiplication on `Completion R` acts componentwise. -/
@[grind =] theorem homog_zsmul (z : ℤ) (F : Completion R) (n : ℕ) :
    (z • F).homog n = z • F.homog n := by rfl
/-- Commutative ring structure on `Completion R`. -/
noncomputable instance instCommRing : CommRing (Completion R) where
  __ := instCommSemiring
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  zsmul z F := z • F
  zsmul_zero' _ := ext fun _ ↦ zero_smul _ _
  zsmul_succ' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
end Ring
end Completion
section EmbeddingAndTruncation
variable (R : Type*) [CommSemiring R]
/-- Degree-$n$ homogeneous component extraction as an $R$-linear map on `Completion R`. -/
noncomputable def homogLinearMap (n : ℕ) : Completion R →ₗ[R] stableSymmetricSubmodule R n :=
  { toFun := fun F ↦ F.homog n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem homogLinearMap_apply (n : ℕ) (F : Completion R) :
    homogLinearMap R n F = F.homog n := by rfl
private noncomputable def ofSymLinear : TauCeti.SymmetricFunction R →ₗ[R] Completion R :=
  { toFun := fun f ↦ ⟨fun n ↦ f n⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private theorem homog_ofSymLinear (f : TauCeti.SymmetricFunction R) (n : ℕ) :
    (ofSymLinear R f).homog n = f n := rfl
private theorem mul_apply_eq_homog_mul (f g : TauCeti.SymmetricFunction R) (n : ℕ) :
    (f * g) n = (ofSymLinear R f * ofSymLinear R g).homog n := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ hf₁ hf₂ => rw [add_mul, DirectSum.add_apply, hf₁, hf₂, map_add, add_mul]; rfl
  | of a fa =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add _ _ hg₁ hg₂ => rw [mul_add, DirectSum.add_apply, hg₁, hg₂, map_add, mul_add]; rfl
    | of b gb =>
      refine submodule_ext_proj fun d ↦ ?_
      have hvan (p : ℕ × ℕ) (hpne : p ≠ (a, b)) :
          (stableSymmetricProj R p.1 d ((ofSymLinear R (DirectSum.of _ a fa)).homog p.1) :
              MvPolynomial (Fin d) R) *
            stableSymmetricProj R p.2 d ((ofSymLinear R (DirectSum.of _ b gb)).homog p.2) = 0 := by
        rw [homog_ofSymLinear, homog_ofSymLinear]
        by_cases ha : p.1 = a
        · rw [DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hpne (Prod.ext ha h)), map_zero,
            Submodule.coe_zero, mul_zero]
        · rw [DirectSum.of_eq_of_ne _ _ _ ha, map_zero, Submodule.coe_zero, zero_mul]
      rw [Completion.coe_stableSymmetricProj_homog_mul, ← homogeneousComponent_specialization,
        map_mul, specialization_of, specialization_of, ← coe_stableSymmetricProj_stableSymmetricMul,
        MvPolynomial.homogeneousComponent_of_mem
          (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R (a + b) d _).2).2]
      obtain rfl | hne := eq_or_ne n (a + b)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single (a, b)
          (fun p _ ↦ hvan p)
          (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot)]
        simp [coe_stableSymmetricProj_stableSymmetricMul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact (Finset.sum_eq_zero fun p hp ↦ hvan p fun hEq ↦ hne <| by
          have := Finset.mem_antidiagonal.mp hp; rw [← this, hEq]).symm
private theorem ofSymLinear_algebraMap (r : R) :
    ofSymLinear R (algebraMap R (TauCeti.SymmetricFunction R) r) =
      algebraMap R (Completion R) r :=
  Completion.ext fun n ↦ by
    change ((algebraMap R (TauCeti.SymmetricFunction R) r)) n =
      (algebraMap R (Completion R) r).homog n
    rw [Algebra.algebraMap_eq_smul_one, ← of_stableSymmetricOne, ← DirectSum.of_smul]
    cases n with
    | zero => rw [DirectSum.of_eq_same, Completion.homog_algebraMap_zero]
    | succ m =>
      rw [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m), Completion.homog_algebraMap_succ]
/-- Canonical $R$-algebra embedding $\Lambda_R \hookrightarrow \widehat{\Lambda}_R$. -/
noncomputable def ofSym : TauCeti.SymmetricFunction R →ₐ[R] Completion R where
  toFun := ofSymLinear R
  map_one' := by simpa only [map_one] using ofSymLinear_algebraMap R (1 : R)
  map_mul' f g := Completion.ext (mul_apply_eq_homog_mul R f g)
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by exact ofSymLinear_algebraMap R r
/-- Definitional expansion of `SymmetricFunction.ofSym`. -/
theorem ofSym_def (f : TauCeti.SymmetricFunction R) : ofSym R f = ⟨fun n ↦ f n⟩ := by rfl
variable {R} in
@[simp, grind =] theorem homog_ofSym (f : TauCeti.SymmetricFunction R) (n : ℕ) :
    (ofSym R f).homog n = f n := by rfl
/-- The canonical embedding `ofSym R : SymmetricFunction R →ₐ[R] Completion R` is injective. -/
theorem ofSym_injective : Function.Injective (ofSym R) := fun _ _ h ↦
  DirectSum.ext fun n ↦ congrArg (fun F : Completion R ↦ F.homog n) h
/-- Truncation linear map $\tau_{\le N} : \widehat{\Lambda}_R \to \Lambda_R$. -/
noncomputable def truncLE (N : ℕ) : Completion R →ₗ[R] TauCeti.SymmetricFunction R where
  toFun F := ∑ n ∈ Finset.range (N + 1), DirectSum.of _ n (F.homog n)
  map_add' F G := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦
      map_add (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n) (F.homog n) (G.homog n)
  map_smul' r F := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦
      map_smul (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n) r (F.homog n)
/-- Definitional expansion of `SymmetricFunction.truncLE`. -/
theorem truncLE_def (N : ℕ) (F : Completion R) :
    truncLE R N F = ∑ n ∈ Finset.range (N + 1), DirectSum.of _ n (F.homog n) := by rfl
variable {R}
@[simp, grind =] theorem truncLE_apply (N : ℕ) (F : Completion R) (m : ℕ) :
    truncLE R N F m = if m ≤ N then F.homog m else 0 := by
  rw [truncLE_def, DirectSum.sum_apply]
  by_cases hm : m ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      Finset.sum_eq_single m (fun k _ hkm ↦ DirectSum.of_eq_of_ne _ _ _ hkm.symm)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot),
      DirectSum.of_eq_same]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    exact Finset.sum_eq_zero fun k hk ↦
      DirectSum.of_eq_of_ne _ _ _ fun hmk ↦ hm (hmk ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
/-- Truncating `ofSym R f` above all nonzero degrees of `f` recovers `f`. -/
theorem truncLE_ofSym_eq_self {N : ℕ} {f : TauCeti.SymmetricFunction R} (hf : ∀ m > N, f m = 0) :
    truncLE R N (ofSym R f) = f :=
  DirectSum.ext fun m ↦ by
    rw [truncLE_apply]; split_ifs with hm
    · rfl
    · exact (hf m (not_le.mp hm)).symm
end EmbeddingAndTruncation
section HallPairing
variable (R : Type*) [CommRing R]
/-- Extended Hall pairing $\Lambda_R \times \widehat{\Lambda}_R \to R$. -/
noncomputable def hallPairing : TauCeti.SymmetricFunction R →ₗ[R] Completion R →ₗ[R] R :=
  DirectSum.toModule R ℕ _ fun n ↦ LinearMap.compl₂ (stableHallInner R n) (homogLinearMap R n)
/-- Definitional expansion of `SymmetricFunction.hallPairing`. -/
theorem hallPairing_def : hallPairing R = DirectSum.toModule R ℕ _ fun n ↦
    LinearMap.compl₂ (stableHallInner R n) (homogLinearMap R n) := by rfl
variable {R}
@[simp, grind =] theorem hallPairing_of_left (n : ℕ) (f : stableSymmetricSubmodule R n)
    (F : Completion R) :
    hallPairing R (DirectSum.of _ n f) F = stableHallInner R n f (F.homog n) := by
  change (hallPairing R (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n f)) F = _
  rw [hallPairing_def, DirectSum.toModule_lof, LinearMap.compl₂_apply, homogLinearMap_apply]
/-- On embedded symmetric functions `ofSym R g`, `hallPairing` agrees with `hallInner`. -/
@[simp, grind =] theorem hallPairing_ofSym (f g : TauCeti.SymmetricFunction R) :
    hallPairing R f (ofSym R g) = hallInner R f g := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of n fn => rw [hallPairing_of_left, homog_ofSym, hallInner_of_left]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
/-- Right nondegeneracy of `hallPairing`: if $\langle f, F \rangle = 0$ for all $f$, $F = 0$. -/
theorem eq_zero_of_forall_hallPairing_right {F : Completion R}
    (h : ∀ f : TauCeti.SymmetricFunction R, hallPairing R f F = 0) : F = 0 :=
  Completion.ext fun n ↦
    (nondegenerate_stableHallInner (R := R) (n := n)).2 (F.homog n) fun fn ↦ by
      simpa only [hallPairing_of_left] using h (DirectSum.of _ n fn)
/-- Left nondegeneracy of `hallPairing`: if $\langle f, F \rangle = 0$ for all $F$, $f = 0$. -/
theorem eq_zero_of_forall_hallPairing_left {f : TauCeti.SymmetricFunction R}
    (h : ∀ F : Completion R, hallPairing R f F = 0) : f = 0 :=
  (nondegenerate_hallInner (R := R)).1 f fun g ↦ by rw [← hallPairing_ofSym]; exact h (ofSym R g)
/-- `hallPairing R` is left-separating. -/
theorem separatingLeft_hallPairing : LinearMap.SeparatingLeft (hallPairing R) :=
  fun _ h ↦ eq_zero_of_forall_hallPairing_left h
/-- `hallPairing R` is right-separating. -/
theorem separatingRight_hallPairing : LinearMap.SeparatingRight (hallPairing R) :=
  fun _ h ↦ eq_zero_of_forall_hallPairing_right h
/-- Bounded-degree truncation identity for `hallPairing`. -/
theorem hallPairing_eq_hallInner_truncLE {N : ℕ} {f : TauCeti.SymmetricFunction R}
    (hf : ∀ m > N, f m = 0) (F : Completion R) :
    hallPairing R f F = hallInner R f (truncLE R N F) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of f]
  conv_rhs => rw [← DirectSum.sum_support_of f]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ N := le_of_not_gt fun hgt ↦ (DFinsupp.mem_support_toFun f m).mp hm (hf m hgt)
  rw [hallPairing_of_left, hallInner_of_left, truncLE_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hmle h]
end HallPairing

/-! ### 2. Cauchy series $\Omega$, $\Omega - 1$, single-element specialization, and shifts -/
/-- The complete Cauchy series $\Omega = \sum_{n \ge 0} h_n \in \widehat{\Lambda}_R$. -/
noncomputable def cauchyOmega (R : Type*) [CommSemiring R] : Completion R :=
  ⟨fun n ↦ stableHsymm R n⟩
/-- Definitional expansion of `SymmetricFunction.cauchyOmega`. -/
theorem cauchyOmega_def (R : Type*) [CommSemiring R] :
    cauchyOmega R = ⟨fun n ↦ stableHsymm R n⟩ := by rfl
@[simp, grind =] theorem homog_cauchyOmega {R : Type*} [CommSemiring R] (n : ℕ) :
    (cauchyOmega R).homog n = stableHsymm R n := by rfl
/-- The augmentation-ideal Cauchy series $\Omega - 1 = \sum_{n \ge 1} h_n$. -/
noncomputable def cauchyOmegaSubOne (R : Type*) [CommRing R] : Completion R := cauchyOmega R - 1
/-- Definitional expansion of `SymmetricFunction.cauchyOmegaSubOne`. -/
theorem cauchyOmegaSubOne_def (R : Type*) [CommRing R] :
    cauchyOmegaSubOne R = cauchyOmega R - 1 := by rfl
@[simp, grind =] theorem homog_cauchyOmegaSubOne_zero {R : Type*} [CommRing R] :
    (cauchyOmegaSubOne R).homog 0 = 0 := by
  rw [cauchyOmegaSubOne_def, Completion.homog_sub, homog_cauchyOmega, Completion.homog_one_zero,
    stableHsymm_zero, sub_self]
@[simp, grind =] theorem homog_cauchyOmegaSubOne_succ {R : Type*} [CommRing R] (n : ℕ) :
    (cauchyOmegaSubOne R).homog (n + 1) = stableHsymm R (n + 1) := by
  rw [cauchyOmegaSubOne_def, Completion.homog_sub, homog_cauchyOmega, Completion.homog_one_succ,
    sub_zero]
theorem homog_cauchyOmegaSubOne_of_ne_zero {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (cauchyOmegaSubOne R).homog n = stableHsymm R n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact homog_cauchyOmegaSubOne_succ m
theorem cauchyOmegaSubOne_add_one (R : Type*) [CommRing R] :
    cauchyOmegaSubOne R + 1 = cauchyOmega R := sub_add_cancel _ _
section EvalOneAndShifts
variable (R : Type*) [CommRing R]
/-- Single-element specialization $\Lambda_R \to \Lambda_R$ sending $h_n \mapsto 1$. -/
noncomputable def evalOne : TauCeti.SymmetricFunction R →ₐ[R] TauCeti.SymmetricFunction R :=
  (MvPolynomial.aeval fun _ : ℕ ↦ (1 : TauCeti.SymmetricFunction R)).comp
    (hsymmAlgEquiv R).symm.toAlgHom
/-- Definitional expansion of `SymmetricFunction.evalOne`. -/
theorem evalOne_def : evalOne R =
    (MvPolynomial.aeval fun _ : ℕ ↦ (1 : TauCeti.SymmetricFunction R)).comp
      (hsymmAlgEquiv R).symm.toAlgHom := by rfl
variable {R} in
@[simp, grind =] theorem evalOne_of_stableHsymm (n : ℕ) :
    evalOne R (DirectSum.of _ n (stableHsymm R n)) = 1 := by
  cases n with
  | zero => rw [stableHsymm_zero, of_stableSymmetricOne, map_one]
  | succ r =>
    rw [evalOne_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymmAlgEquiv_symm_of_stableHsymm,
      aeval_X]
private noncomputable def evalOneScalar : TauCeti.SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval fun _ : Fin 1 ↦ (1 : R)).comp (specialization R 1)
private theorem evalOne_eq_algebraMap_comp_evalOneScalar :
    evalOne R = (Algebra.ofId R (TauCeti.SymmetricFunction R)).comp (evalOneScalar R) :=
  algHom_ext_hsymm fun r ↦ by
    rw [evalOne_of_stableHsymm, AlgHom.comp_apply, evalOneScalar, AlgHom.comp_apply,
      specialization_of, coe_stableSymmetricProj_stableHsymm]; symm
    change algebraMap R (TauCeti.SymmetricFunction R)
      (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : R)) (MvPolynomial.hsymm (Fin 1) R (r + 1))) = 1
    rw [TauCeti.eval_hsymm]; simp
variable {R}
@[simp, grind =] theorem evalOne_of_stableEsymm_one :
    evalOne R (DirectSum.of _ 1 (stableEsymm R 1)) = 1 := by
  rw [evalOne_eq_algebraMap_comp_evalOneScalar, AlgHom.comp_apply, evalOneScalar,
    AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stableEsymm]
  simp [MvPolynomial.esymm]
@[simp, grind =] theorem evalOne_of_stableEsymm_add_two (r : ℕ) :
    evalOne R (DirectSum.of _ (r + 2) (stableEsymm R (r + 2))) = 0 := by
  rw [evalOne_eq_algebraMap_comp_evalOneScalar, AlgHom.comp_apply, evalOneScalar,
    AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stableEsymm]
  simp [MvPolynomial.esymm, Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
variable (R) in
/-- Equivalent elementary-generator characterization of `evalOne`: under `esymmAlgEquiv`,
`evalOne R` sends $e_1 \mapsto 1$ and $e_{r+2} \mapsto 0$ for all $r \ge 0$. -/
theorem evalOne_eq_esymmAlgEquiv : evalOne R =
      (MvPolynomial.aeval fun r : ℕ ↦
          if r = 0 then (1 : TauCeti.SymmetricFunction R) else 0).comp
        (TauCeti.SymmetricFunction.esymmAlgEquiv R).symm.toAlgHom :=
  TauCeti.SymmetricFunction.algHom_ext fun r ↦ by
    have he := esymmAlgEquiv_symm_of_stableEsymm (R := R) r
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he, aeval_X]
    cases r <;> simp
/-- Action of `evalOne` on $e_n$ for all $n \ge 0$: $1$ if $n \le 1$, and $0$ if $n \ge 2$. -/
theorem evalOne_of_stableEsymm (n : ℕ) :
    evalOne R (DirectSum.of _ n (stableEsymm R n)) = if n ≤ 1 then 1 else 0 := by
  rcases n with _ | _ | r <;> simp [stableEsymm_zero, of_stableSymmetricOne]
/-- Action of `evalOne` on power-sum generators $p_n$ ($n \ne 0$): $p_n \mapsto 1$. -/
@[simp, grind =] theorem evalOne_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    evalOne R (DirectSum.of _ n (stablePsum R hn)) = 1 := by
  rw [evalOne_eq_algebraMap_comp_evalOneScalar, AlgHom.comp_apply, evalOneScalar,
    AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stablePsum]
  simp [MvPolynomial.psum]
private theorem partition_eq_indiscrete_iff_card_parts_le_one {n : ℕ} (μ : n.Partition) :
    μ = _root_.Nat.Partition.indiscrete n ↔ μ.parts.card ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rcases eq_or_ne n 0 with rfl | hne
    · simp
    · simp [hne]
  · rcases eq_or_ne n 0 with rfl | hne
    · exact Subsingleton.elim _ _
    · have hpos : 0 < μ.parts.card := Multiset.card_pos.mpr fun hemp ↦
        hne (by have hs := μ.parts_sum; rw [hemp, Multiset.sum_zero] at hs; exact hs.symm)
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (le_antisymm h hpos)
      have han : a = n := by
        have hs := μ.parts_sum; rw [ha, Multiset.sum_singleton] at hs; exact hs
      exact Nat.Partition.ext (by simp [ha, han, hne])
private theorem stableSchur_indiscrete (n : ℕ) :
    stableSchur R (_root_.Nat.Partition.indiscrete n) = stableHsymm R n :=
  submodule_ext_proj fun _ ↦ by simp
private theorem evalOneScalar_eq_hallPairing_cauchyOmega (f : TauCeti.SymmetricFunction R) :
    evalOneScalar R f = hallPairing R f (cauchyOmega R) := by
  suffices hL : (evalOneScalar R).toLinearMap = (hallPairing R).flip (cauchyOmega R) from
    DFunLike.congr_fun hL f
  refine (schurBasis R).ext fun ⟨n, μ⟩ ↦ ?_
  rw [schurBasis_apply]
  change evalOneScalar R (DirectSum.of _ n (stableSchur R μ)) =
    hallPairing R (DirectSum.of _ n (stableSchur R μ)) (cauchyOmega R)
  rw [hallPairing_of_left, homog_cauchyOmega, ← stableSchur_indiscrete, stableHallInner_stableSchur]
  by_cases hμ : μ = _root_.Nat.Partition.indiscrete n
  · subst hμ
    rw [stableSchur_indiscrete, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, evalOneScalar,
      AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stableHsymm]
    change MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : R)) (MvPolynomial.hsymm (Fin 1) R n) = 1
    rw [TauCeti.eval_hsymm]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμ, evalOneScalar, AlgHom.comp_apply,
      specialization_of, coe_stableSymmetricProj_stableSchur]
    have hlt : Fintype.card (Fin 1) < μ.parts.card := by
      simpa using not_le.mp (mt (partition_eq_indiscrete_iff_card_parts_le_one μ).mpr hμ)
    rw [TauCeti.schurPoly_eq_zero_of_card_lt (σ := Fin 1) (R := R) (μ := μ) hlt, map_zero]
/-- `evalOne R f` equals the scalar `hallPairing R f (cauchyOmega R)` embedded in degree $0$. -/
theorem evalOne_eq_algebraMap_hallPairing_cauchyOmega (f : TauCeti.SymmetricFunction R) :
    evalOne R f = algebraMap R _ (hallPairing R f (cauchyOmega R)) := by
  rw [evalOne_eq_algebraMap_comp_evalOneScalar, AlgHom.comp_apply, Algebra.ofId_apply,
    evalOneScalar_eq_hallPairing_cauchyOmega]
private theorem algHom_comp_evalOne
    (φ : TauCeti.SymmetricFunction R →ₐ[R] TauCeti.SymmetricFunction R) :
    φ.comp (evalOne R) = evalOne R :=
  AlgHom.ext fun f ↦ by
    rw [AlgHom.comp_apply, evalOne_eq_algebraMap_hallPairing_cauchyOmega, AlgHom.commutes]
private theorem hallInner_stableSchur_sum_interlaced {a b : ℕ} (hab : b = a)
    (lam : a.Partition) (inner : YoungDiagram) :
    hallInner R (DirectSum.of _ a (stableSchur R lam))
        (∑ μ ∈ {μ : b.Partition | (ofPartition μ).InterlacedBy inner},
          DirectSum.of _ b (stableSchur R μ)) =
      if (ofPartition lam).InterlacedBy inner then 1 else 0 := by
  subst hab; rw [map_sum]; simp only [hallInner_of_same, stableHallInner_stableSchur]
  by_cases hint : (ofPartition lam).InterlacedBy inner
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hint h, Finset.sum_eq_single lam
        (fun μ _ hμ ↦ ite_eq_right_iff.mpr fun hEq : lam = μ ↦ absurd hEq.symm hμ)
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ lam, hint⟩) hnot),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hint]
    exact Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right_iff.mpr fun hEq : lam = μ ↦
      absurd (hEq.symm ▸ (Finset.mem_filter.mp hμ).2) hint
/-- Action of `evalOne` on skew Schur functions: $1$ on horizontal strips, $0$ otherwise. -/
theorem evalOne_of_stableSkewSchur (inner outer : YoungDiagram) :
    evalOne R (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) =
      if outer.InterlacedBy inner then 1 else 0 := by
  by_cases hle : inner ≤ outer
  · rw [evalOne_eq_algebraMap_hallPairing_cauchyOmega, hallPairing_of_left, homog_cauchyOmega,
      ← hallInner_of_same, hallInner_of_stableSkewSchur_left hle, mul_comm,
      of_stableHsymm_mul_of_stableSchur, ofPartition_shapePartition,
      hallInner_stableSchur_sum_interlaced
        (Nat.add_sub_of_le (Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)))
        (shapePartition outer) inner, ofPartition_shapePartition]
    split_ifs <;> simp
  · have hnot : ¬ outer.InterlacedBy inner := fun hint ↦ hle hint.le
    rw [of_stableSkewSchur_eq_zero_of_not_le hle, map_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
variable (R)
/-- Plethystic alphabet shift $f \mapsto f[X + 1]$ on `TauCeti.SymmetricFunction R`. -/
noncomputable def shiftAddOne : TauCeti.SymmetricFunction R →ₐ[R] TauCeti.SymmetricFunction R :=
  plethysmAdd (AlgHom.id R _) (evalOne R)
/-- Definitional expansion of `SymmetricFunction.shiftAddOne`. -/
theorem shiftAddOne_def : shiftAddOne R = plethysmAdd (AlgHom.id R _) (evalOne R) := by rfl
/-- Inverse plethystic alphabet shift $f \mapsto f[X - 1]$ on `TauCeti.SymmetricFunction R`. -/
noncomputable def shiftSubOne : TauCeti.SymmetricFunction R →ₐ[R] TauCeti.SymmetricFunction R :=
  plethysmSub (AlgHom.id R _) (evalOne R)
/-- Definitional expansion of `SymmetricFunction.shiftSubOne`. -/
theorem shiftSubOne_def : shiftSubOne R = plethysmSub (AlgHom.id R _) (evalOne R) := by rfl
variable {R}
private theorem algHom_comp_plethysmAdd {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (χ : A →ₐ[R] B) (φ ψ : TauCeti.SymmetricFunction R →ₐ[R] A) :
    χ.comp (plethysmAdd φ ψ) = plethysmAdd (χ.comp φ) (χ.comp ψ) :=
  TauCeti.SymmetricFunction.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, plethysmAdd_of_stableEsymm, plethysmAdd_of_stableEsymm, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_mul χ _ _
private theorem algHom_comp_plethysmSub {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (χ : A →ₐ[R] B) (φ ψ : TauCeti.SymmetricFunction R →ₐ[R] A) :
    χ.comp (plethysmSub φ ψ) = plethysmSub (χ.comp φ) (χ.comp ψ) := by
  rw [plethysmSub_def, plethysmSub_def, algHom_comp_plethysmAdd, AlgHom.comp_assoc]
@[simp, grind =] theorem shiftAddOne_comp_shiftSubOne :
    (shiftAddOne R).comp (shiftSubOne R) = AlgHom.id R (TauCeti.SymmetricFunction R) := by
  rw [shiftSubOne_def, algHom_comp_plethysmSub, AlgHom.comp_id, algHom_comp_evalOne,
    shiftAddOne_def, plethysmSub_plethysmAdd_cancel]
@[simp, grind =] theorem shiftSubOne_comp_shiftAddOne :
    (shiftSubOne R).comp (shiftAddOne R) = AlgHom.id R (TauCeti.SymmetricFunction R) := by
  rw [shiftAddOne_def, algHom_comp_plethysmAdd, AlgHom.comp_id, algHom_comp_evalOne,
    shiftSubOne_def, plethysmAdd_plethysmSub_cancel]
@[simp, grind =] theorem shiftAddOne_shiftSubOne (f : TauCeti.SymmetricFunction R) :
    shiftAddOne R (shiftSubOne R f) = f := DFunLike.congr_fun shiftAddOne_comp_shiftSubOne f
@[simp, grind =] theorem shiftSubOne_shiftAddOne (f : TauCeti.SymmetricFunction R) :
    shiftSubOne R (shiftAddOne R f) = f := DFunLike.congr_fun shiftSubOne_comp_shiftAddOne f
variable (R) in
/-- Algebra automorphism $f \mapsto f[X + 1]$ with inverse `shiftSubOne R`. -/
noncomputable def shiftAddOneAlgEquiv :
    TauCeti.SymmetricFunction R ≃ₐ[R] TauCeti.SymmetricFunction R :=
  AlgEquiv.ofAlgHom (shiftAddOne R) (shiftSubOne R)
    shiftAddOne_comp_shiftSubOne shiftSubOne_comp_shiftAddOne
@[simp, grind =] theorem shiftAddOneAlgEquiv_apply (f : TauCeti.SymmetricFunction R) :
    shiftAddOneAlgEquiv R f = shiftAddOne R f := by rfl
@[simp, grind =] theorem shiftAddOneAlgEquiv_symm_apply (f : TauCeti.SymmetricFunction R) :
    (shiftAddOneAlgEquiv R).symm f = shiftSubOne R f := by rfl
/-- Action of `shiftAddOne` on power-sum generators: $p_n[X + 1] = p_n + 1$ for $n \ne 0$. -/
@[simp, grind =] theorem shiftAddOne_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    shiftAddOne R (DirectSum.of _ n (stablePsum R hn)) =
      DirectSum.of _ n (stablePsum R hn) + 1 := by
  rw [shiftAddOne_def, plethysmAdd_of_stablePsum, AlgHom.id_apply, evalOne_of_stablePsum]
/-- Action of `shiftSubOne` on power-sum generators: $p_n[X - 1] = p_n - 1$ for $n \ne 0$. -/
@[simp, grind =] theorem shiftSubOne_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    shiftSubOne R (DirectSum.of _ n (stablePsum R hn)) =
      DirectSum.of _ n (stablePsum R hn) - 1 := by
  rw [shiftSubOne_def, plethysmSub_of_stablePsum, AlgHom.id_apply, evalOne_of_stablePsum]
/-- **Dual horizontal-strip Pieri rule** for $s_\lambda[X + 1]$. -/
theorem shiftAddOne_of_stableSchur {n : ℕ} (lam : n.Partition) :
    shiftAddOne R (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (ofPartition lam).subdiagrams with (ofPartition lam).InterlacedBy mu,
        DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) := by
  rw [shiftAddOne_def, plethysmAdd_of_stableSchur, Finset.sum_filter]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [AlgHom.id_apply, evalOne_of_stableSkewSchur]; split_ifs <;> simp
/-- **Dual vertical-strip Pieri rule** for $s_\lambda[X - 1]$. -/
theorem shiftSubOne_of_stableSchur {n : ℕ} (lam : n.Partition) :
    shiftSubOne R (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (ofPartition lam).subdiagrams with (ofPartition lam).IsVerticalStrip mu,
        (-1 : R) ^ (n - mu.card) •
          (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) :
            TauCeti.SymmetricFunction R) := by
  rw [shiftSubOne_def, plethysmSub_def, plethysmAdd_of_stableSchur, Finset.sum_filter]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [AlgHom.id_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← antipode_eq_antipodeAlgEquiv,
    antipode_of_stableSkewSchur, map_smul, evalOne_of_stableSkewSchur, card_ofPartition]
  by_cases hv : (ofPartition lam).IsVerticalStrip mu
  · have ht := YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      mul_smul_comm, mul_one]
  · have ht := mt YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr hv
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, ite_eq_right_iff.mpr fun h ↦ absurd h hv,
      smul_zero, mul_zero]
private theorem of_stableSchur_shapePartition_ofPartition {m : ℕ} (nu : m.Partition) :
    (DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (ofPartition nu).card
      (stableSchur R (shapePartition (ofPartition nu))) : TauCeti.SymmetricFunction R) =
      DirectSum.of _ m (stableSchur R nu) := by
  generalize hD : ofPartition nu = D
  have hm : m = D.card := by rw [← hD, card_ofPartition]
  subst hm; congr 2
  exact YoungDiagram.ofPartition_injective ((ofPartition_shapePartition D).trans hD.symm)
private theorem hallInner_shiftAddOne_stableSchur {n m : ℕ} (lam : n.Partition)
    (nu : m.Partition) :
    hallInner R (shiftAddOne R (DirectSum.of _ n (stableSchur R lam)))
        (DirectSum.of _ m (stableSchur R nu)) =
      if (ofPartition lam).InterlacedBy (ofPartition nu) then 1 else 0 := by
  rw [shiftAddOne_of_stableSchur, map_sum, LinearMap.sum_apply]
  by_cases hint : (ofPartition lam).InterlacedBy (ofPartition nu)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hint h, Finset.sum_eq_single (ofPartition nu)]
    · rw [of_stableSchur_shapePartition_ofPartition, hallInner_of_same, stableHallInner_stableSchur,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro mu _ hmu
      rw [hallInner_of_of]; split_ifs with hcm
      · subst hcm; rw [stableHallInner_stableSchur, ite_eq_right_iff.mpr fun hEq ↦
          (hmu (by rw [← hEq, ofPartition_shapePartition])).elim]
      · rfl
    · exact fun hnot ↦ absurd
        (Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr hint.le, hint⟩) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hint]
    refine Finset.sum_eq_zero fun mu hmu ↦ ?_
    rw [hallInner_of_of]; split_ifs with hcm
    · subst hcm; rw [stableHallInner_stableSchur, ite_eq_right_iff.mpr fun hEq ↦ (hint (by
        have hmu_eq : mu = ofPartition nu := by rw [← hEq, ofPartition_shapePartition]
        exact hmu_eq ▸ (Finset.mem_filter.mp hmu).2)).elim]
    · rfl
private theorem hallPairing_stableSchur_mul_cauchyOmega {n m : ℕ} (lam : n.Partition)
    (nu : m.Partition) :
    hallPairing R (DirectSum.of _ n (stableSchur R lam))
        (ofSym R (DirectSum.of _ m (stableSchur R nu)) * cauchyOmega R) =
      if (ofPartition lam).InterlacedBy (ofPartition nu) then 1 else 0 := by
  rw [hallPairing_of_left, stableHallInner_stableSchur_left]
  by_cases hmn : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hprod : (ofSym R (DirectSum.of _ m (stableSchur R nu)) * cauchyOmega R).homog (m + k) =
        stableSymmetricMul R m k (stableSchur R nu) (stableHsymm R k) :=
      submodule_ext_proj fun d ↦ by
        rw [Completion.coe_stableSymmetricProj_homog_mul, Finset.sum_eq_single (m, k)]
        · simp [coe_stableSymmetricProj_stableSymmetricMul]
        · intro p hp hpne
          have hpm : p.1 ≠ m := fun h ↦ hpne (Prod.ext h (by
            have := Finset.mem_antidiagonal.mp hp; omega))
          rw [homog_ofSym, DirectSum.of_eq_of_ne _ _ _ hpm, map_zero, Submodule.coe_zero, zero_mul]
        · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (rfl : m + k = m + k)) hnot
    rw [hprod, stableSchurBasis_repr_stableSchur_mul_stableHsymm]
  · have hnot : ¬ (ofPartition lam).InterlacedBy (ofPartition nu) := fun hint ↦ hmn (by
      simpa using Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint.le))
    have hzero : (ofSym R (DirectSum.of _ m (stableSchur R nu)) * cauchyOmega R).homog n = 0 :=
      submodule_ext_proj fun d ↦ by
        rw [Completion.coe_stableSymmetricProj_homog_mul, map_zero, Submodule.coe_zero]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpm : p.1 ≠ m := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [homog_ofSym, DirectSum.of_eq_of_ne _ _ _ hpm, map_zero, Submodule.coe_zero, zero_mul]
    rw [hzero, map_zero, Finsupp.zero_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
/-- **Cauchy--Pieri Hall adjointness**:
$\langle f[X + 1], g \rangle = \langle f, g \cdot \Omega \rangle$. -/
theorem hallInner_shiftAddOne_left (f g : TauCeti.SymmetricFunction R) :
    hallInner R (shiftAddOne R f) g = hallPairing R f (ofSym R g * cauchyOmega R) := by
  let B₁ := LinearMap.comp (hallInner R) (shiftAddOne R).toLinearMap
  let B₂ := LinearMap.compl₂ (hallPairing R)
    ((LinearMap.mulRight R (cauchyOmega R)).comp (ofSym R).toLinearMap)
  suffices hB : B₁ = B₂ from DFunLike.congr_fun (DFunLike.congr_fun hB f) g
  refine (schurBasis R).ext fun ⟨n, lam⟩ ↦ (schurBasis R).ext fun ⟨m, nu⟩ ↦ ?_
  rw [schurBasis_apply, schurBasis_apply]
  dsimp only [B₁, B₂, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.compl₂_apply,
    LinearMap.mulRight_apply]
  exact (hallInner_shiftAddOne_stableSchur lam nu).trans
    (hallPairing_stableSchur_mul_cauchyOmega lam nu).symm
end EvalOneAndShifts

/-! ### 3. Adams operations, power-sum isomorphism, and completed plethysm -/
section AdamsOperations
variable (R : Type*) [CommSemiring R]
private noncomputable def adamsPolyAlgHom (d k : ℕ) :
    MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
  MvPolynomial.aeval fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ k
private theorem isSymmetric_adamsPolyAlgHom {d k : ℕ} {p : MvPolynomial (Fin d) R}
    (hp : p.IsSymmetric) : (adamsPolyAlgHom R d k p).IsSymmetric := fun σ ↦ by
  have hcomm : (MvPolynomial.rename σ).comp (adamsPolyAlgHom R d k) =
      (adamsPolyAlgHom R d k).comp (MvPolynomial.rename σ) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [adamsPolyAlgHom]
  simpa [AlgHom.comp_apply, hp σ] using DFunLike.congr_fun hcomm p
private theorem isHomogeneous_adamsPolyAlgHom {d k n : ℕ} {p : MvPolynomial (Fin d) R}
    (hp : p.IsHomogeneous n) : (adamsPolyAlgHom R d k p).IsHomogeneous (k * n) := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, adamsPolyAlgHom, aeval_C, Finsupp.prod, map_prod]
  have hdeg : ∑ i ∈ s.support, k * s i = k * n := by
    rw [← Finset.mul_sum]; refine congrArg (k * ·) ?_
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hs)
  rw [← hdeg]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod (t : Finset (Fin d)) :
      (∏ i ∈ t, ((X i : MvPolynomial (Fin d) R) ^ k) ^ s i).IsHomogeneous (∑ i ∈ t, k * s i) := by
    induction t using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin d) R
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ← pow_mul]
      exact ((by simpa using (MvPolynomial.isHomogeneous_X R a).pow (k * s a)) :
        ((X a : MvPolynomial (Fin d) R) ^ (k * s a)).IsHomogeneous (k * s a)).mul ih
  simpa [adamsPolyAlgHom] using hprod s.support
private theorem aeval_snoc_zero_adamsPolyAlgHom (d : ℕ) {k : ℕ} (hk : k ≠ 0)
    (p : MvPolynomial (Fin (d + 1)) R) :
    MvPolynomial.aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (adamsPolyAlgHom R (d + 1) k p) =
      adamsPolyAlgHom R d k
        (MvPolynomial.aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p) := by
  have hcomm :
      (MvPolynomial.aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).comp
          (adamsPolyAlgHom R (d + 1) k) =
        (adamsPolyAlgHom R d k).comp
          (MvPolynomial.aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)) :=
    MvPolynomial.algHom_ext fun j ↦ Fin.lastCases (by simp [adamsPolyAlgHom, zero_pow hk])
      (fun _ ↦ by simp [adamsPolyAlgHom]) j
  exact DFunLike.congr_fun hcomm p
/-- Degreewise $k$-th Adams linear map $\psi_k : \Lambda_R^n \to \Lambda_R^{k n}$ ($k \ne 0$). -/
noncomputable def adamsStable (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R (k * n) where
  toFun f :=
    ⟨fun d ↦ ⟨adamsPolyAlgHom R d k (stableSymmetricProj R n d f : MvPolynomial (Fin d) R),
        mem_symmetricHomogeneousSubmodule.mpr
          ⟨isSymmetric_adamsPolyAlgHom R
            (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).2).1,
           isHomogeneous_adamsPolyAlgHom R
            (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).2).2⟩⟩,
     mem_stableSymmetricSubmodule.mpr fun d ↦ by
      dsimp only
      rw [aeval_snoc_zero_adamsPolyAlgHom R d hk, aeval_snoc_zero_stableSymmetricProj]⟩
  map_add' _ _ := submodule_ext_proj fun _ ↦ by simp [stableSymmetricProj_mk]
  map_smul' _ _ := submodule_ext_proj fun _ ↦ by simp [stableSymmetricProj_mk]
variable {R} in
@[simp, grind =] theorem coe_stableSymmetricProj_adamsStable {k : ℕ} (hk : k ≠ 0) (n d : ℕ)
    (f : stableSymmetricSubmodule R n) :
    (stableSymmetricProj R (k * n) d (adamsStable R k hk n f) : MvPolynomial (Fin d) R) =
      MvPolynomial.aeval (fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ k)
        (stableSymmetricProj R n d f : MvPolynomial (Fin d) R) := by
  simp [adamsStable, adamsPolyAlgHom, stableSymmetricProj_mk]
variable {R} in
/-- `adamsStable` preserves the degree-$0$ multiplicative unit `stableSymmetricOne R`. -/
theorem adamsStable_stableSymmetricOne {k : ℕ} (hk : k ≠ 0) :
    adamsStable R k hk 0 (stableSymmetricOne R) =
      (Nat.mul_zero k).symm ▸ stableSymmetricOne R :=
  submodule_ext_proj fun d ↦ by
    rw [coe_stableSymmetricProj_adamsStable,
      coe_proj_cast (Nat.mul_zero k).symm d (stableSymmetricOne R),
      coe_stableSymmetricProj_stableSymmetricOne, map_one]
variable {R} in
/-- Action of `adamsStable` on power sums: $\psi_k(p_r) = p_{k r}$ for $r \ne 0$. -/
@[simp, grind =] theorem adamsStable_stablePsum {k r : ℕ} (hk : k ≠ 0) (hr : r ≠ 0) :
    adamsStable R k hk r (stablePsum R hr) = stablePsum R (mul_ne_zero hk hr) :=
  submodule_ext_proj fun _ ↦ by
    rw [coe_stableSymmetricProj_adamsStable, coe_stableSymmetricProj_stablePsum,
      coe_stableSymmetricProj_stablePsum]
    simp [MvPolynomial.psum, pow_mul]
private noncomputable def adamsOpLinear (k : ℕ) (hk : k ≠ 0) :
    TauCeti.SymmetricFunction R →ₗ[R] TauCeti.SymmetricFunction R :=
  DirectSum.toModule R ℕ _ fun n ↦
    (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) (k * n)).comp (adamsStable R k hk n)
private theorem specialization_adamsOpLinear {k : ℕ} (hk : k ≠ 0) (d : ℕ)
    (f : TauCeti.SymmetricFunction R) :
    specialization R d (adamsOpLinear R k hk f) = adamsPolyAlgHom R d k (specialization R d f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | of n fn =>
    change specialization R d (adamsOpLinear R k hk (DirectSum.lof R ℕ _ n fn)) = _
    rw [adamsOpLinear, DirectSum.toModule_lof, LinearMap.comp_apply]
    change specialization R d (DirectSum.of _ (k * n) (adamsStable R k hk n fn)) = _
    rw [specialization_of, specialization_of, coe_stableSymmetricProj_adamsStable]; rfl
/-- The $k$-th Adams $R$-algebra endomorphism $\psi_k : \Lambda_R \to \Lambda_R$ ($k \ne 0$). -/
noncomputable def adamsOp (k : ℕ) (hk : k ≠ 0) :
    TauCeti.SymmetricFunction R →ₐ[R] TauCeti.SymmetricFunction R where
  toFun := adamsOpLinear R k hk
  map_one' := TauCeti.SymmetricFunction.ext_specialization fun _ ↦ by
    rw [specialization_adamsOpLinear, map_one, map_one]
  map_mul' _ _ := TauCeti.SymmetricFunction.ext_specialization fun _ ↦ by
    rw [specialization_adamsOpLinear, map_mul, map_mul, map_mul, specialization_adamsOpLinear,
      specialization_adamsOpLinear]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' _ := TauCeti.SymmetricFunction.ext_specialization fun _ ↦ by
    rw [specialization_adamsOpLinear, AlgHom.commutes, AlgHom.commutes]
variable {R}
/-- Specialization of `adamsOp R k hk f` substitutes $X_i \mapsto X_i^k$. -/
theorem specialization_adamsOp {k : ℕ} (hk : k ≠ 0) (d : ℕ) (f : TauCeti.SymmetricFunction R) :
    specialization R d (adamsOp R k hk f) =
      MvPolynomial.aeval (fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ k)
        (specialization R d f) :=
  specialization_adamsOpLinear R hk d f
@[simp, grind =] theorem adamsOp_of {k : ℕ} (hk : k ≠ 0) (n : ℕ)
    (f : stableSymmetricSubmodule R n) :
    adamsOp R k hk (DirectSum.of _ n f) = DirectSum.of _ (k * n) (adamsStable R k hk n f) := by
  change adamsOpLinear R k hk (DirectSum.lof R ℕ _ n f) = _
  rw [adamsOpLinear, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl
/-- Action of `adamsOp` on power-sum generators: $\psi_k(p_r) = p_{k r}$ for $r \ne 0$. -/
@[grind =] theorem adamsOp_of_stablePsum {k r : ℕ} (hk : k ≠ 0) (hr : r ≠ 0) :
    adamsOp R k hk (DirectSum.of _ r (stablePsum R hr)) =
      DirectSum.of _ (k * r) (stablePsum R (mul_ne_zero hk hr)) := by
  rw [adamsOp_of, adamsStable_stablePsum]
/-- Composition law for Adams operations: $\psi_j \circ \psi_k = \psi_{j k}$. -/
@[simp, grind =] theorem adamsOp_comp_adamsOp {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    (adamsOp R j hj).comp (adamsOp R k hk) = adamsOp R (j * k) (mul_ne_zero hj hk) :=
  AlgHom.ext fun _ ↦ TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [AlgHom.comp_apply, specialization_adamsOp, specialization_adamsOp, specialization_adamsOp]
    have hcomp :
        (MvPolynomial.aeval fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ j).comp
            (MvPolynomial.aeval fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ k) =
          MvPolynomial.aeval fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ (j * k) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [← pow_mul]
    exact DFunLike.congr_fun hcomp _
@[simp, grind =] theorem adamsOp_one :
    adamsOp R 1 one_ne_zero = AlgHom.id R (TauCeti.SymmetricFunction R) :=
  AlgHom.ext fun _ ↦ TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_adamsOp, AlgHom.id_apply]
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext
        (f := MvPolynomial.aeval fun i : Fin d ↦ (X i : MvPolynomial (Fin d) R) ^ 1)
        (g := AlgHom.id R (MvPolynomial (Fin d) R)) fun i ↦ by simp) _
variable (R) in
private noncomputable def adamsCompletionFun (k : ℕ) (hk : k ≠ 0) (F : Completion R) :
    Completion R :=
  ⟨fun m ↦ if h : k ∣ m then
    Nat.mul_div_cancel' h ▸ adamsStable R k hk (m / k) (F.homog (m / k)) else 0⟩
private theorem coe_proj_adamsCompletionFun {k : ℕ} (hk : k ≠ 0) (F : Completion R) (m d : ℕ) :
    (stableSymmetricProj R m d ((adamsCompletionFun R k hk F).homog m) : MvPolynomial (Fin d) R) =
      if k ∣ m then
        adamsPolyAlgHom R d k (stableSymmetricProj R (m / k) d (F.homog (m / k)))
      else 0 := by
  dsimp only [adamsCompletionFun]; split_ifs with h
  · rw [coe_proj_cast (Nat.mul_div_cancel' h) d, coe_stableSymmetricProj_adamsStable]; rfl
  · simp
private theorem adamsCompletionFun_algebraMap {k : ℕ} (hk : k ≠ 0) (r : R) :
    adamsCompletionFun R k hk (algebraMap R (Completion R) r) = algebraMap R (Completion R) r :=
  Completion.ext_proj fun m _ ↦ by
    rw [coe_proj_adamsCompletionFun]
    cases m with
    | zero =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero k) h, Nat.zero_div,
        Completion.homog_algebraMap_zero, map_smul, Submodule.coe_smul_of_tower,
        coe_stableSymmetricProj_stableSymmetricOne, map_smul, map_one]
    | succ n =>
      rw [Completion.homog_algebraMap_succ, map_zero, Submodule.coe_zero]; split_ifs with h
      · have hq : (n + 1) / k ≠ 0 := fun h0 ↦ by
          have hdiv := Nat.mul_div_cancel' h; rw [h0, mul_zero] at hdiv; omega
        rw [Completion.homog_algebraMap_of_ne_zero r hq, map_zero, Submodule.coe_zero, map_zero]
      · rfl
variable (R)
/-- Completed $k$-th Adams $R$-algebra endomorphism
$\widehat{\psi}_k : \widehat{\Lambda}_R \to \widehat{\Lambda}_R$ ($k \ne 0$). -/
noncomputable def adamsCompletion (k : ℕ) (hk : k ≠ 0) : Completion R →ₐ[R] Completion R where
  toFun := adamsCompletionFun R k hk
  map_one' := by simpa only [map_one] using adamsCompletionFun_algebraMap hk (1 : R)
  map_mul' F G := Completion.ext_proj fun m d ↦ by
    have hkill (p : ℕ × ℕ) (hnd : ¬ (k ∣ p.1 ∧ k ∣ p.2)) :
        (stableSymmetricProj R p.1 d ((adamsCompletionFun R k hk F).homog p.1) :
            MvPolynomial (Fin d) R) *
          stableSymmetricProj R p.2 d ((adamsCompletionFun R k hk G).homog p.2) = 0 := by
      rw [coe_proj_adamsCompletionFun, coe_proj_adamsCompletionFun]
      by_cases h1 : k ∣ p.1
      · rw [ite_eq_right_iff.mpr fun h2 ↦ (hnd ⟨h1, h2⟩).elim, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
    conv_lhs => rw [coe_proj_adamsCompletionFun]
    conv_rhs => rw [Completion.coe_stableSymmetricProj_homog_mul]
    by_cases hm : k ∣ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, Completion.coe_stableSymmetricProj_homog_mul,
        map_sum]
      let scale : ℕ × ℕ → ℕ × ℕ := fun u ↦ (k * u.1, k * u.2)
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hsub : (Finset.antidiagonal (m / k)).image scale ⊆ Finset.antidiagonal m := by
        intro p hp; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_antidiagonal, ← Nat.mul_add, Finset.mem_antidiagonal.mp hu,
          Nat.mul_div_cancel' hm]
      rw [← Finset.sum_subset hsub (fun p hp hnot ↦ hkill p fun ⟨h1, h2⟩ ↦
          hnot (Finset.mem_image.mpr
            ⟨(p.1 / k, p.2 / k), Finset.mem_antidiagonal.mpr (Nat.mul_left_cancel hkpos <| by
              rw [Nat.mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2,
                Finset.mem_antidiagonal.mp hp, Nat.mul_div_cancel' hm]),
             Prod.ext (Nat.mul_div_cancel' h1) (Nat.mul_div_cancel' h2)⟩)),
        Finset.sum_image fun u₁ _ u₂ _ hEq ↦
          Prod.ext (Nat.mul_left_cancel hkpos (Prod.mk.inj hEq).1)
            (Nat.mul_left_cancel hkpos (Prod.mk.inj hEq).2)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [scale]
      rw [coe_proj_adamsCompletionFun, coe_proj_adamsCompletionFun,
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right k u.1) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right k u.2) h,
        Nat.mul_div_right _ hkpos, Nat.mul_div_right _ hkpos, map_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      exact (Finset.sum_eq_zero fun p hp ↦ hkill p fun ⟨h1, h2⟩ ↦ hm <| by
        rw [← Finset.mem_antidiagonal.mp hp]; exact dvd_add h1 h2).symm
  map_zero' := Completion.ext_proj fun _ _ ↦ by rw [coe_proj_adamsCompletionFun]; split_ifs <;> simp
  map_add' _ _ := Completion.ext_proj fun _ _ ↦ by
    simp only [coe_proj_adamsCompletionFun, Completion.homog_add, map_add, Submodule.coe_add]
    split_ifs <;> simp
  commutes' := adamsCompletionFun_algebraMap hk
/-- Definitional expansion of `adamsCompletion` on homogeneous components. -/
theorem homog_adamsCompletion_def (k : ℕ) (hk : k ≠ 0) (F : Completion R) (m : ℕ) :
    (adamsCompletion R k hk F).homog m =
      if h : k ∣ m then Nat.mul_div_cancel' h ▸ adamsStable R k hk (m / k) (F.homog (m / k))
      else 0 := by rfl
variable {R}
@[simp, grind =] theorem homog_adamsCompletion_mul {k : ℕ} (hk : k ≠ 0) (n : ℕ)
    (F : Completion R) :
    (adamsCompletion R k hk F).homog (k * n) = adamsStable R k hk n (F.homog n) :=
  submodule_ext_proj fun d ↦ by
    change (stableSymmetricProj R (k * n) d ((adamsCompletionFun R k hk F).homog (k * n)) :
      MvPolynomial (Fin d) R) = _
    rw [coe_proj_adamsCompletionFun, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right k n) h,
      Nat.mul_div_right _ (Nat.pos_of_ne_zero hk), coe_stableSymmetricProj_adamsStable]; rfl
@[simp, grind =] theorem homog_adamsCompletion_of_not_dvd {k m : ℕ} (hk : k ≠ 0) (hm : ¬ k ∣ m)
    (F : Completion R) : (adamsCompletion R k hk F).homog m = 0 :=
  submodule_ext_proj fun d ↦ by
    change (stableSymmetricProj R m d ((adamsCompletionFun R k hk F).homog m) :
      MvPolynomial (Fin d) R) = _
    rw [coe_proj_adamsCompletionFun, ite_eq_right_iff.mpr fun h ↦ absurd h hm, map_zero,
      Submodule.coe_zero]
/-- `adamsCompletion` extends `adamsOp` along `ofSym`. -/
@[simp, grind =] theorem adamsCompletion_ofSym {k : ℕ} (hk : k ≠ 0)
    (f : TauCeti.SymmetricFunction R) :
    adamsCompletion R k hk (ofSym R f) = ofSym R (adamsOp R k hk f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | of n fn =>
    rw [adamsOp_of]; refine Completion.ext fun m ↦ ?_
    by_cases hm : m = k * n
    · subst hm; rw [homog_adamsCompletion_mul, homog_ofSym, homog_ofSym, DirectSum.of_eq_same,
        DirectSum.of_eq_same]
    · rw [homog_ofSym, DirectSum.of_eq_of_ne _ _ _ hm]
      refine submodule_ext_proj fun d ↦ ?_
      change (stableSymmetricProj R m d ((adamsCompletionFun R k hk _).homog m) :
        MvPolynomial (Fin d) R) = _
      rw [coe_proj_adamsCompletionFun, map_zero, Submodule.coe_zero]; split_ifs with hdvd
      · have hqn : m / k ≠ n := fun hEq ↦ hm (by rw [← hEq, Nat.mul_div_cancel' hdvd])
        rw [homog_ofSym, DirectSum.of_eq_of_ne _ _ _ hqn, map_zero, Submodule.coe_zero, map_zero]
      · rfl
@[simp, grind =] theorem adamsCompletion_one :
    adamsCompletion R 1 one_ne_zero = AlgHom.id R (Completion R) :=
  AlgHom.ext fun F ↦ Completion.ext_proj fun n d ↦ by
    change (stableSymmetricProj R n d ((adamsCompletionFun R 1 one_ne_zero F).homog n) :
      MvPolynomial (Fin d) R) = _
    rw [coe_proj_adamsCompletionFun, ite_eq_left_iff.mpr fun h ↦ absurd (one_dvd n) h,
      Nat.div_one, AlgHom.id_apply]
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext (f := adamsPolyAlgHom R d 1)
        (g := AlgHom.id R (MvPolynomial (Fin d) R)) fun i ↦ by simp [adamsPolyAlgHom]) _
end AdamsOperations
/-- Power-sum evaluation $R[X_0, X_1, \dots] \to \Lambda_R$ sending $X_r \mapsto p_{r+1}$. -/
noncomputable def psumAlgHom (R : Type*) [CommSemiring R] :
    MvPolynomial ℕ R →ₐ[R] TauCeti.SymmetricFunction R :=
  MvPolynomial.aeval fun r : ℕ ↦ DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r))
/-- Definitional expansion of `SymmetricFunction.psumAlgHom`. -/
theorem psumAlgHom_def (R : Type*) [CommSemiring R] : psumAlgHom R =
    MvPolynomial.aeval fun r : ℕ ↦
      DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r)) := by rfl
@[simp, grind =] theorem psumAlgHom_X {R : Type*} [CommSemiring R] (r : ℕ) :
    psumAlgHom R (X r) = DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r)) :=
  aeval_X _ _
private def expToPartParts (s : ℕ →₀ ℕ) : Multiset ℕ :=
  s.sum fun r m ↦ Multiset.replicate m (r + 1)
private def expToPart (s : ℕ →₀ ℕ) : Σ n : ℕ, n.Partition :=
  ⟨(expToPartParts s).sum,
   { parts := expToPartParts s
     parts_pos := fun hk ↦ by
       rw [expToPartParts, Finsupp.sum] at hk
       obtain ⟨r, -, hr⟩ := Multiset.mem_sum.mp hk
       rw [Multiset.eq_of_mem_replicate hr]; exact Nat.succ_pos r
     parts_sum := rfl }⟩
private noncomputable def partToExp (u : Σ n : ℕ, n.Partition) : ℕ →₀ ℕ :=
  Finsupp.onFinset (u.2.parts.toFinset.image Nat.pred) (fun r ↦ Multiset.count (r + 1) u.2.parts)
    fun r hr ↦ Finset.mem_image.mpr
      ⟨r + 1, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hr)), rfl⟩
private theorem count_sum_replicate (s : ℕ →₀ ℕ) (r : ℕ) :
    Multiset.count (r + 1) (expToPartParts s) = s r := by
  rw [expToPartParts, Finsupp.sum, Multiset.count_sum', Finset.sum_eq_single r
      (fun i _ hir ↦ by
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (hir (by omega)).elim])
      (fun hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot]),
    Multiset.count_replicate_self]
private theorem expToPart_partToExp_left (s : ℕ →₀ ℕ) : partToExp (expToPart s) = s := by
  ext r; rw [partToExp, Finsupp.onFinset_apply]; exact count_sum_replicate s r
private theorem expToPart_partToExp_right (u : Σ n : ℕ, n.Partition) :
    expToPart (partToExp u) = u := by
  obtain ⟨n, μ⟩ := u
  have hparts : expToPartParts (partToExp ⟨n, μ⟩) = μ.parts := by
    ext k; rcases eq_or_ne k 0 with rfl | hk0
    · rw [expToPartParts, Finsupp.sum, Multiset.count_sum',
        Multiset.count_eq_zero.mpr fun hm ↦ absurd (μ.parts_pos hm) (lt_irrefl 0)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ by omega]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact (count_sum_replicate (partToExp ⟨n, μ⟩) r).trans rfl
  cases h : expToPart (partToExp ⟨n, μ⟩) with
  | mk m ν =>
    have hm : m = n := (congrArg Sigma.fst h).symm.trans
      (by change (expToPartParts (partToExp ⟨n, μ⟩)).sum = n; rw [hparts, μ.parts_sum])
    subst hm
    exact congrArg (Sigma.mk m) (Nat.Partition.ext
      ((congrArg (fun q : Σ a : ℕ, a.Partition ↦ q.2.parts) h).symm.trans hparts))
private theorem prod_map_sum_replicate {A : Type*} [CommMonoid A] (F : Finset ℕ) (f : ℕ → ℕ)
    (g : ℕ → A) :
    ((∑ r ∈ F, Multiset.replicate (f r) (r + 1)).map g).prod = ∏ r ∈ F, g (r + 1) ^ f r := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, ih, Finset.prod_insert ha]
private theorem stableEsymm_one_eq_stableHsymm_one {R : Type*} [CommRing R] :
    stableEsymm R 1 = stableHsymm R 1 := by
  have h := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R 1
  rw [ite_eq_right_iff.mpr one_ne_zero.elim, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h
  simp only [Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, stableHsymm_zero,
    of_stableSymmetricOne, one_mul, neg_one_mul] at h
  rw [stableEsymm_zero, of_stableSymmetricOne, mul_one] at h
  simpa only [DirectSum.of_eq_same] using
    congrArg (fun x : TauCeti.SymmetricFunction R ↦ x 1) (neg_add_eq_zero.mp h)
private theorem stableHsymm_one_eq_stablePsum {R : Type*} [CommRing R] :
    stableHsymm R 1 = stablePsum R one_ne_zero := by
  rw [← stableEsymm_one_eq_stableHsymm_one]; refine submodule_ext_proj fun d ↦ ?_
  rw [coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stablePsum]
  have hp := MvPolynomial.psum_eq_mul_esymm_sub_sum (σ := Fin d) (R := R) 1 zero_lt_one
  have hemp : ({a ∈ Finset.antidiagonal 1 | a.1 ∈ Set.Ioo 0 1} : Finset (ℕ × ℕ)) = ∅ := by decide
  rw [hemp, Finset.sum_empty, sub_zero] at hp; simp [hp]
private theorem homog_mul_eq_zero_of_lt {R : Type*} [CommSemiring R] {F G : Completion R}
    {a b m : ℕ} (hF : ∀ i < a, F.homog i = 0) (hG : ∀ j < b, G.homog j = 0) (hm : m < a + b) :
    (F * G).homog m = 0 :=
  submodule_ext_proj fun _ ↦ by
    rw [Completion.coe_stableSymmetricProj_homog_mul, map_zero, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    by_cases hpa : p.1 < a
    · rw [hF p.1 hpa, map_zero, Submodule.coe_zero, zero_mul]
    · rw [hG p.2 (by omega), map_zero, Submodule.coe_zero, mul_zero]
private theorem coe_proj_homog_mul_add {R : Type*} [CommSemiring R] {F G : Completion R}
    {a b : ℕ} (d : ℕ) (hF : ∀ i < a, F.homog i = 0) (hG : ∀ j < b, G.homog j = 0) :
    (stableSymmetricProj R (a + b) d ((F * G).homog (a + b)) : MvPolynomial (Fin d) R) =
      (stableSymmetricProj R a d (F.homog a) : MvPolynomial (Fin d) R) *
        stableSymmetricProj R b d (G.homog b) := by
  rw [Completion.coe_stableSymmetricProj_homog_mul]
  refine Finset.sum_eq_single (a, b) (fun p hp hpne ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot)
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases hpa : p.1 < a
  · rw [hF p.1 hpa, map_zero, Submodule.coe_zero, zero_mul]
  · have hpb : p.2 < b := by
      have hne_a : p.1 ≠ a := fun ha ↦ hpne (Prod.ext ha (by omega))
      omega
    rw [hG p.2 hpb, map_zero, Submodule.coe_zero, mul_zero]
private theorem homog_adamsCompletion_eq_zero_of_lt {R : Type*} [CommSemiring R]
    {F : Completion R} (hF0 : F.homog 0 = 0) {r m : ℕ} (hr : r ≠ 0) (hm : m < r) :
    (adamsCompletion R r hr F).homog m = 0 :=
  submodule_ext_proj fun d ↦ by
    change (stableSymmetricProj R m d ((adamsCompletionFun R r hr F).homog m) :
      MvPolynomial (Fin d) R) = _
    rw [coe_proj_adamsCompletionFun, map_zero, Submodule.coe_zero]; split_ifs with hdvd
    · rw [Nat.eq_zero_of_dvd_of_lt hdvd hm, Nat.zero_div, hF0, map_zero, Submodule.coe_zero,
        map_zero]
    · rfl
private theorem multiset_prod_adamsCompletion_vanish_and_lead {R : Type*} [CommRing R]
    {F : Completion R} (hF0 : F.homog 0 = 0) (M : Multiset ℕ) (hpos : ∀ r ∈ M, 0 < r) :
    (∀ m < M.sum,
      ((Multiset.pmap (fun r hr ↦ adamsCompletion R r (Nat.pos_iff_ne_zero.mp hr) F)
        M hpos).prod).homog m = 0) ∧
    (∀ m, m = M.sum → F.homog 1 = stableHsymm R 1 → ∀ d,
      (stableSymmetricProj R m d
        (((Multiset.pmap (fun r hr ↦ adamsCompletion R r (Nat.pos_iff_ne_zero.mp hr) F)
          M hpos).prod).homog m) : MvPolynomial (Fin d) R) =
      (M.map (MvPolynomial.psum (Fin d) R)).prod) := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨fun m hm ↦ by simp at hm, fun m hm _ _ ↦ ?_⟩
    rw [Multiset.sum_zero] at hm; subst hm
    rw [Multiset.pmap_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero,
      Completion.homog_one_zero, coe_stableSymmetricProj_stableSymmetricOne]
  | @cons r rs ih =>
    have hr : r ≠ 0 := Nat.pos_iff_ne_zero.mp (hpos r (Multiset.mem_cons_self r rs))
    obtain ⟨ih_lt, ih_eq⟩ := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    refine ⟨fun m hm ↦ ?_, fun m hm hF1 d ↦ ?_⟩
    · rw [Multiset.pmap_cons, Multiset.prod_cons]; rw [Multiset.sum_cons] at hm
      exact homog_mul_eq_zero_of_lt
        (fun i hi ↦ homog_adamsCompletion_eq_zero_of_lt hF0 hr hi) ih_lt hm
    · rw [Multiset.sum_cons] at hm; subst hm
      rw [Multiset.pmap_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        coe_proj_homog_mul_add d (fun i hi ↦ homog_adamsCompletion_eq_zero_of_lt hF0 hr hi) ih_lt,
        ih_eq rs.sum rfl hF1 d]
      change (stableSymmetricProj R r d ((adamsCompletionFun R r hr F).homog r) :
        MvPolynomial (Fin d) R) * _ = _
      rw [coe_proj_adamsCompletionFun, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_refl r) h,
        Nat.div_self (Nat.pos_of_ne_zero hr), hF1, stableHsymm_one_eq_stablePsum,
        coe_stableSymmetricProj_stablePsum]
      simp [adamsPolyAlgHom, MvPolynomial.psum]
section RationalAlgebra
variable (R : Type*) [CommRing R] [Algebra ℚ R]
private noncomputable def gradedPsumBasis :
    Module.Basis (Σ n : ℕ, n.Partition) R (TauCeti.SymmetricFunction R) :=
  DFinsupp.basis (stablePsumBasis R)
private theorem gradedPsumBasis_apply (u : Σ n : ℕ, n.Partition) :
    gradedPsumBasis R u = DirectSum.of _ u.1 (stablePsumPartBases R u.2) := by
  refine (gradedPsumBasis R).repr.injective ?_
  ext ⟨b, mu⟩; rw [Module.Basis.repr_self, Finsupp.single_apply]; symm
  obtain ⟨a, lam⟩ := u
  change (stablePsumBasis R b).repr
    (((DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) a (stablePsumPartBases R lam)) :
      TauCeti.SymmetricFunction R) b) mu = _
  obtain rfl | hne := eq_or_ne b a
  · rw [DirectSum.of_eq_same, stablePsumBasis_repr_stablePsumPart, Finsupp.single_apply]
    exact if_congr ⟨fun h ↦ congrArg (Sigma.mk b) h, fun h ↦ (Sigma.mk.inj_iff.mp h).2.eq⟩ rfl rfl
  · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero, Finsupp.zero_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h).symm hne]
private theorem psumAlgHom_monomial (s : ℕ →₀ ℕ) (a : R) :
    psumAlgHom R (MvPolynomial.monomial s a) = a • gradedPsumBasis R (expToPart s) := by
  rw [MvPolynomial.monomial_eq, map_mul, psumAlgHom_def, aeval_C, gradedPsumBasis_apply,
    of_stablePsumPart_bases, Algebra.smul_def, Finsupp.prod, map_prod]
  congr 1
  let g : ℕ → TauCeti.SymmetricFunction R := fun k ↦
    if hk : 0 < k then DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) else 1
  have hpmap : Multiset.pmap
      (fun k hk ↦ (DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
        TauCeti.SymmetricFunction R))
      (expToPart s).2.parts (fun _ hk ↦ (expToPart s).2.parts_pos hk) =
      (expToPart s).2.parts.map g := by
    rw [← Multiset.pmap_eq_map (fun k ↦ 0 < k) g _ fun _ hk ↦ (expToPart s).2.parts_pos hk]
    exact Multiset.pmap_congr _ fun _ _ hk _ ↦ by simp [g, hk]
  rw [hpmap]; dsimp only [expToPart, expToPartParts]; rw [Finsupp.sum, prod_map_sum_replicate]
  exact (Finset.prod_congr rfl fun r _ ↦ by rw [map_pow, aeval_X]; simp [g]).symm
private theorem gradedPsumBasis_repr_psumAlgHom (p : MvPolynomial ℕ R)
    (u : Σ n : ℕ, n.Partition) :
    (gradedPsumBasis R).repr (psumAlgHom R p) u = p.coeff (partToExp u) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [psumAlgHom_monomial, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, MvPolynomial.coeff_monomial]
    exact if_congr ⟨fun h ↦ by rw [← h, expToPart_partToExp_left],
      fun h ↦ by rw [h, expToPart_partToExp_right]⟩ rfl rfl
  | add _ _ hp hq => simp [map_add, hp, hq]
/-- Over a commutative $\mathbb{Q}$-algebra $R$, `psumAlgHom R` is bijective. -/
theorem psumAlgHom_bijective : Function.Bijective (psumAlgHom R) := by
  refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · ext s
    have h1 := gradedPsumBasis_repr_psumAlgHom R p (expToPart s)
    have h2 := gradedPsumBasis_repr_psumAlgHom R q (expToPart s)
    rw [expToPart_partToExp_left] at h1 h2; rw [← h1, ← h2, hpq]
  · refine ⟨∑ u ∈ ((gradedPsumBasis R).repr x).support,
        MvPolynomial.monomial (partToExp u) ((gradedPsumBasis R).repr x u), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← (gradedPsumBasis R).linearCombination_repr x,
      Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [psumAlgHom_monomial, expToPart_partToExp_right]
/-- **Power-sum polynomial freedom**: $R[X_0, X_1, \dots] \simeq_R \Lambda_R$ via
$X_r \mapsto p_{r+1}$. -/
noncomputable def psumAlgEquiv : MvPolynomial ℕ R ≃ₐ[R] TauCeti.SymmetricFunction R :=
  AlgEquiv.ofBijective (psumAlgHom R) (psumAlgHom_bijective R)
/-- Definitional expansion of `SymmetricFunction.psumAlgEquiv`. -/
theorem psumAlgEquiv_def :
    psumAlgEquiv R = AlgEquiv.ofBijective (psumAlgHom R) (psumAlgHom_bijective R) := by rfl
variable {R}
@[simp, grind =] theorem psumAlgEquiv_apply (p : MvPolynomial ℕ R) :
    psumAlgEquiv R p = psumAlgHom R p := by rfl
@[simp, grind =] theorem psumAlgEquiv_symm_of_stablePsum (r : ℕ) :
    (psumAlgEquiv R).symm (DirectSum.of _ (r + 1) (stablePsum R (Nat.succ_ne_zero r))) = X r := by
  rw [AlgEquiv.symm_apply_eq, psumAlgEquiv_apply, psumAlgHom_X]
/-- Power-sum extensionality for $R$-algebra homomorphisms out of $\Lambda_R$. -/
theorem algHom_ext_psum {A : Type*} [Semiring A] [Algebra R A]
    {f g : TauCeti.SymmetricFunction R →ₐ[R] A}
    (h : ∀ (k : ℕ) (hk : k ≠ 0),
      f (DirectSum.of _ k (stablePsum R hk)) = g (DirectSum.of _ k (stablePsum R hk))) :
    f = g :=
  AlgHom.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := (psumAlgEquiv R).surjective x
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext (f := f.comp (psumAlgEquiv R).toAlgHom)
        (g := g.comp (psumAlgEquiv R).toAlgHom) fun r ↦ by
          simpa using h (r + 1) (Nat.succ_ne_zero r)) p
/-- **Completed power-sum plethysm** $g \mapsto g[F] \in \widehat{\Lambda}_R$ sending
$p_k \mapsto \widehat{\psi}_k(F)$. -/
noncomputable def plethysmCompletion (F : Completion R) :
    TauCeti.SymmetricFunction R →ₐ[R] Completion R :=
  (MvPolynomial.aeval fun r : ℕ ↦ adamsCompletion R (r + 1) (Nat.succ_ne_zero r) F).comp
    (psumAlgEquiv R).symm.toAlgHom
/-- Definitional expansion of `SymmetricFunction.plethysmCompletion`. -/
theorem plethysmCompletion_def (F : Completion R) : plethysmCompletion F =
    (MvPolynomial.aeval fun r : ℕ ↦ adamsCompletion R (r + 1) (Nat.succ_ne_zero r) F).comp
      (psumAlgEquiv R).symm.toAlgHom := by rfl
/-- Action of `plethysmCompletion` on power-sum generators: $p_k[F] = \widehat{\psi}_k(F)$. -/
@[simp, grind =] theorem plethysmCompletion_of_stablePsum (F : Completion R) {k : ℕ}
    (hk : k ≠ 0) :
    plethysmCompletion F (DirectSum.of _ k (stablePsum R hk)) = adamsCompletion R k hk F := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [plethysmCompletion_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    psumAlgEquiv_symm_of_stablePsum, aeval_X]
/-- Action of `plethysmCompletion` on power-sum products:
$p_\mu[F] = \prod_{r \in \mu} \widehat{\psi}_r(F)$. -/
@[simp, grind =] theorem plethysmCompletion_of_stablePsumPart (F : Completion R) {n : ℕ}
    (μ : n.Partition) :
    plethysmCompletion F (DirectSum.of _ n (stablePsumPartBases R μ)) =
      (Multiset.pmap (fun r hr ↦ adamsCompletion R r (Nat.pos_iff_ne_zero.mp hr) F)
        μ.parts (fun _ hr ↦ μ.parts_pos hr)).prod := by
  rw [of_stablePsumPart_bases, map_multiset_prod, Multiset.map_pmap]
  exact congrArg Multiset.prod (Multiset.pmap_congr μ.parts fun r _ hr _ ↦
    plethysmCompletion_of_stablePsum F (Nat.pos_iff_ne_zero.mp hr))
/-- **Valuation bound for completed plethysm**: if $F_0 = 0$, $(g[F])_m = 0$ for $m < n$. -/
theorem homog_plethysmCompletion_of_eq_zero_of_lt {F : Completion R} (hF0 : F.homog 0 = 0)
    {n m : ℕ} (hm : m < n) (g : stableSymmetricSubmodule R n) :
    (plethysmCompletion F (DirectSum.of _ n g)).homog m = 0 := by
  conv_lhs => rw [← (stablePsumBasis R n).sum_repr g]
  simp only [stablePsumBasis_apply, map_sum, Completion.homog_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [DirectSum.of_smul, map_smul, Completion.homog_smul, plethysmCompletion_of_stablePsumPart,
    (multiset_prod_adamsCompletion_vanish_and_lead hF0 μ.parts
      (fun _ hr ↦ μ.parts_pos hr)).1 m (μ.parts_sum.symm ▸ hm), smul_zero]
/-- **Leading-term theorem**: if $F_0 = 0$ and $F_1 = h_1$, then $(g[F])_n = g$. -/
theorem homog_plethysmCompletion_of_self {F : Completion R} (hF0 : F.homog 0 = 0)
    (hF1 : F.homog 1 = stableHsymm R 1) {n : ℕ} (g : stableSymmetricSubmodule R n) :
    (plethysmCompletion F (DirectSum.of _ n g)).homog n = g := by
  have hpart (μ : n.Partition) :
      (plethysmCompletion F (DirectSum.of _ n (stablePsumPartBases R μ))).homog n =
        stablePsumPartBases R μ :=
    submodule_ext_proj fun d ↦ by
      rw [plethysmCompletion_of_stablePsumPart]
      have hlead := (multiset_prod_adamsCompletion_vanish_and_lead hF0 μ.parts
        (fun _ hr ↦ μ.parts_pos hr)).2 n μ.parts_sum.symm hF1 d
      have hspec := congrArg (specialization R d) (of_stablePsumPart_bases R μ)
      rw [specialization_of, coe_stableSymmetricProj_stablePsumPart_bases, map_multiset_prod,
        Multiset.map_pmap] at hspec
      have hpmap_eq : Multiset.pmap (fun k hk ↦ specialization R d
          (DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk))))
          μ.parts (fun _ hk ↦ μ.parts_pos hk) = μ.parts.map (MvPolynomial.psum (Fin d) R) := by
        rw [← Multiset.pmap_eq_map (fun k : ℕ ↦ 0 < k) (MvPolynomial.psum (Fin d) R) μ.parts
          fun _ hk ↦ μ.parts_pos hk]
        exact Multiset.pmap_congr μ.parts fun k _ _ _ ↦ by
          rw [specialization_of, coe_stableSymmetricProj_stablePsum]
      rw [hpmap_eq] at hspec
      rw [coe_stableSymmetricProj_stablePsumPart_bases]; exact hlead.trans hspec.symm
  conv_lhs => rw [← (stablePsumBasis R n).sum_repr g]
  conv_rhs => rw [← (stablePsumBasis R n).sum_repr g]
  simp only [stablePsumBasis_apply, map_sum, Completion.homog_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [DirectSum.of_smul, map_smul, Completion.homog_smul, hpart μ]
/-- Degree-valuation vanishing for $g[\Omega - 1]$: $(g[\Omega - 1])_m = 0$ for $m < n$. -/
@[simp, grind =] theorem homog_plethysmCompletion_cauchyOmegaSubOne_of_lt {n m : ℕ} (hm : m < n)
    (g : stableSymmetricSubmodule R n) :
    (plethysmCompletion (cauchyOmegaSubOne R) (DirectSum.of _ n g)).homog m = 0 :=
  homog_plethysmCompletion_of_eq_zero_of_lt homog_cauchyOmegaSubOne_zero hm g
/-- Leading-term identity for plethysm into $\Omega - 1$: $(g[\Omega - 1])_n = g$. -/
@[simp, grind =] theorem homog_plethysmCompletion_cauchyOmegaSubOne_self {n : ℕ}
    (g : stableSymmetricSubmodule R n) :
    (plethysmCompletion (cauchyOmegaSubOne R) (DirectSum.of _ n g)).homog n = g :=
  homog_plethysmCompletion_of_self homog_cauchyOmegaSubOne_zero (homog_cauchyOmegaSubOne_succ 0) g
/-- Plethystic $+1$ shift compatibility in $\widehat{\Lambda}_R$: $g[F + 1] = (g[X + 1])[F]$. -/
theorem plethysmCompletion_add_one (F : Completion R) (g : TauCeti.SymmetricFunction R) :
    plethysmCompletion (F + 1) g = plethysmCompletion F (shiftAddOne R g) :=
  DFunLike.congr_fun
    (algHom_ext_psum (f := plethysmCompletion (F + 1))
      (g := (plethysmCompletion F).comp (shiftAddOne R)) fun _ _ ↦ by
      rw [AlgHom.comp_apply, plethysmCompletion_of_stablePsum, map_add, map_one,
        shiftAddOne_of_stablePsum, map_add, map_one, plethysmCompletion_of_stablePsum]) g
/-- Plethystic $-1$ shift compatibility in $\widehat{\Lambda}_R$: $g[F - 1] = (g[X - 1])[F]$. -/
theorem plethysmCompletion_sub_one (F : Completion R) (g : TauCeti.SymmetricFunction R) :
    plethysmCompletion (F - 1) g = plethysmCompletion F (shiftSubOne R g) :=
  DFunLike.congr_fun
    (algHom_ext_psum (f := plethysmCompletion (F - 1))
      (g := (plethysmCompletion F).comp (shiftSubOne R)) fun _ _ ↦ by
      rw [AlgHom.comp_apply, plethysmCompletion_of_stablePsum, map_sub, map_one,
        shiftSubOne_of_stablePsum, map_sub, map_one, plethysmCompletion_of_stablePsum]) g
/-- Shift compatibility between $\Omega$ and $\Omega - 1$: $g[\Omega] = (g[X + 1])[\Omega - 1]$. -/
theorem plethysmCompletion_cauchyOmega (g : TauCeti.SymmetricFunction R) :
    plethysmCompletion (cauchyOmega R) g =
      plethysmCompletion (cauchyOmegaSubOne R) (shiftAddOne R g) := by
  rw [← cauchyOmegaSubOne_add_one R, plethysmCompletion_add_one]
/-- Inverse shift compatibility: $g[\Omega - 1] = (g[X - 1])[\Omega]$. -/
theorem plethysmCompletion_cauchyOmegaSubOne (g : TauCeti.SymmetricFunction R) :
    plethysmCompletion (cauchyOmegaSubOne R) g =
      plethysmCompletion (cauchyOmega R) (shiftSubOne R g) := by
  rw [cauchyOmegaSubOne_def, plethysmCompletion_sub_one]
end RationalAlgebra

/-! ### 4. Concrete non-vacuity and separation witnesses -/
/-- Over any nontrivial commutative semiring $R$, $\Omega \notin \mathrm{range}(\mathrm{ofSym})$. -/
theorem cauchyOmega_notMem_range_ofSym {R : Type*} [CommSemiring R] [Nontrivial R] :
    cauchyOmega R ∉ Set.range (ofSym R) := by
  classical
  rintro ⟨f, hf⟩
  let N : ℕ := f.support.sup (fun k : ℕ ↦ k) + 1
  have hfN : f N = 0 := DFinsupp.notMem_support_iff.mp fun hmem ↦ by
    have hle := Finset.le_sup (f := fun k : ℕ ↦ k) hmem; omega
  have hEq : f N = stableHsymm R N := by
    simpa [homog_ofSym, homog_cauchyOmega] using congrArg (fun F : Completion R ↦ F.homog N) hf
  have heval := congrArg (fun g : stableSymmetricSubmodule R N ↦
    MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : R)) (stableSymmetricProj R N 1 g)) hEq
  rw [hfN, map_zero, Submodule.coe_zero, map_zero, coe_stableSymmetricProj_stableHsymm,
    TauCeti.eval_hsymm] at heval
  simp at heval
private theorem two_smul_of_stableHsymm_two {R : Type*} [CommRing R] :
    (2 : R) • (DirectSum.of _ 2 (stableHsymm R 2) : TauCeti.SymmetricFunction R) =
      DirectSum.of _ 1 (stablePsum R one_ne_zero) * DirectSum.of _ 1 (stablePsum R one_ne_zero) +
        DirectSum.of _ 2 (stablePsum R (by decide)) := by
  have hconv := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R 2
  rw [ite_eq_right_iff.mpr (by decide : (2 : ℕ) ≠ 0).elim, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hconv
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, pow_zero, pow_one, neg_one_sq,
    stableHsymm_zero, of_stableSymmetricOne, one_mul, neg_one_mul] at hconv
  rw [stableEsymm_zero, of_stableSymmetricOne, mul_one] at hconv
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  have hspec := congrArg (specialization R d) hconv
  simp only [map_add, map_neg, map_mul, map_zero, specialization_of,
    coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableHsymm] at hspec
  have hnewton := MvPolynomial.psum_eq_mul_esymm_sub_sum (σ := Fin d) (R := R) 2 (by decide)
  rw [show ({a ∈ Finset.antidiagonal 2 | a.1 ∈ Set.Ioo 0 2} : Finset _) = {(1, 1)} by decide,
    Finset.sum_singleton] at hnewton
  have heh1 : MvPolynomial.esymm (Fin d) R 1 = MvPolynomial.hsymm (Fin d) R 1 := by
    simpa only [coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableHsymm] using
      congrArg (fun g ↦ (stableSymmetricProj R 1 d g : MvPolynomial (Fin d) R))
        (stableEsymm_one_eq_stableHsymm_one (R := R))
  have hp1 : MvPolynomial.psum (Fin d) R 1 = MvPolynomial.hsymm (Fin d) R 1 := by
    simpa only [coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stablePsum] using
      congrArg (fun g ↦ (stableSymmetricProj R 1 d g : MvPolynomial (Fin d) R))
        (stableHsymm_one_eq_stablePsum (R := R)).symm
  rw [show (2 - 1 : ℕ) = 1 from rfl, heh1] at hspec
  rw [Algebra.smul_def, map_add, map_mul, map_mul, AlgHom.commutes, map_ofNat, specialization_of,
    specialization_of, specialization_of, coe_stableSymmetricProj_stableHsymm,
    coe_stableSymmetricProj_stablePsum, coe_stableSymmetricProj_stablePsum, hnewton, hp1, heh1]
  dsimp only at hnewton ⊢
  linear_combination 2 * hspec
/-- Explicit higher-degree term of $s_{(2)}[\Omega - 1]$: $(s_{(2)}[\Omega - 1])_3 = h_1 h_2$. -/
theorem homog_three_plethysmCompletion_cauchyOmegaSubOne_schur_two
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    (plethysmCompletion (cauchyOmegaSubOne R)
        (DirectSum.of _ 2 (stableSchur R (_root_.Nat.Partition.indiscrete 2)))).homog 3 =
      stableSymmetricMul R 1 2 (stableHsymm R 1) (stableHsymm R 2) := by
  let p₁ : TauCeti.SymmetricFunction R := DirectSum.of _ 1 (stablePsum R one_ne_zero)
  rw [stableSchur_indiscrete]
  have h2' : (2 : R) • (plethysmCompletion (cauchyOmegaSubOne R)
        (DirectSum.of _ 2 (stableHsymm R 2))).homog 3 =
      (plethysmCompletion (cauchyOmegaSubOne R)
        (p₁ * p₁ + DirectSum.of _ 2 (stablePsum R (by decide)))).homog 3 := by
    rw [← Completion.homog_smul, ← map_smul, two_smul_of_stableHsymm_two]
  rw [map_add, map_mul, plethysmCompletion_of_stablePsum, plethysmCompletion_of_stablePsum,
    adamsCompletion_one, AlgHom.id_apply, Completion.homog_add,
    homog_adamsCompletion_of_not_dvd (by decide : (2 : ℕ) ≠ 0) (by decide : ¬ 2 ∣ 3),
    add_zero] at h2'
  have hsq : (cauchyOmegaSubOne R * cauchyOmegaSubOne R).homog 3 =
      (2 : R) • stableSymmetricMul R 1 2 (stableHsymm R 1) (stableHsymm R 2) :=
    submodule_ext_proj fun d ↦ by
      rw [Completion.coe_stableSymmetricProj_homog_mul, map_smul, Submodule.coe_smul_of_tower]
      change _ = (2 : R) • (stableSymmetricProj R (1 + 2) d
        (stableSymmetricMul R 1 2 (stableHsymm R 1) (stableHsymm R 2)) : MvPolynomial (Fin d) R)
      rw [coe_stableSymmetricProj_stableSymmetricMul, Algebra.smul_def, map_ofNat,
        show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
      simp [coe_stableSymmetricProj_stableHsymm]; ring
  rw [hsq] at h2'
  have hhalf := congrArg (algebraMap ℚ R (1 / 2) • ·) h2'
  have hcancel (v : stableSymmetricSubmodule R 3) :
      algebraMap ℚ R (1 / 2) • ((2 : R) • v) = v := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← mul_smul, ← map_mul,
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, one_smul]
  rwa [hcancel, hcancel] at hhalf
/-- Over any nontrivial commutative $\mathbb{Q}$-algebra $R$, $(s_{(2)}[\Omega - 1])_3 \ne 0$. -/
theorem homog_three_plethysmCompletion_cauchyOmegaSubOne_schur_two_ne_zero
    (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    (plethysmCompletion (cauchyOmegaSubOne R)
        (DirectSum.of _ 2 (stableSchur R (_root_.Nat.Partition.indiscrete 2)))).homog 3 ≠ 0 := by
  rw [homog_three_plethysmCompletion_cauchyOmegaSubOne_schur_two]
  intro h
  have heval := congrArg (fun g : stableSymmetricSubmodule R (1 + 2) ↦
    MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : R)) (stableSymmetricProj R (1 + 2) 1 g)) h
  rw [map_zero, Submodule.coe_zero, map_zero, coe_stableSymmetricProj_stableSymmetricMul,
    map_mul, coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableHsymm,
    TauCeti.eval_hsymm, TauCeti.eval_hsymm] at heval
  simp at heval

end SymmetricFunction
