module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Verschiebung

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coordinate Hopf Algebra of Witt Vectors and Grading Operators

Develops the graded commutative affine Hopf algebra $\mathcal{O}_{W_R} = R[X_0, X_1, \dots]$
representing the $p$-typical Witt vector additive group scheme $W$ over a commutative ring $R$,
its Witt weight grading ($|X_i| = p^i$), co-Verschiebung, iterated co-Frobenius, and the
Frobenius-image subalgebra $\mathrm{im}((F^*)^m)$ in characteristic $p$.

## Main declarations

- `WittVector.wittComul`, `WittVector.wittCounit`, `WittVector.wittAntipode`,
  `WittVector.wittPointsEquiv`, `WittVector.wittBialgebra`, `WittVector.wittHopfAlgebra`,
  `WittVector.wittIsCocomm`.
- `WittVector.wittWeight`, `WittVector.wittGradedSubmodule`, `WittVector.wittGradedTensorSubmodule`,
  `WittVector.instModuleFiniteWittGradedSubmodule`, `WittVector.coVerschiebung`,
  `WittVector.coFrobenius`, `WittVector.coFrobeniusIter`, `WittVector.frobeniusImageSubalgebra`.
-/

@[expose] public section

open MvPolynomial
open scoped TensorProduct

namespace WittVector

/-! ### 1. Coordinate Hopf Algebra of Witt Vectors and Universal Representability -/

section CoordinateHopf

private lemma map_peval {A B : Type*} [CommRing A] [CommRing B] {k : ℕ}
    (f : A →+* B) (φ : MvPolynomial (Fin k × ℕ) ℤ) (x : Fin k → ℕ → A) :
    f (peval φ x) = peval φ (fun i n ↦ f (x i n)) := by
  rw [peval, peval, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, map_eval₂Hom]
  exact eval₂Hom_congr (RingHom.ext_int _ _) (funext fun _ ↦ rfl) rfl

section BaseCounit
variable (R : Type*) [CommRing R]
/-- Counit `MvPolynomial ℕ R →ₐ[R] R` evaluating every `X n` to `0`. -/
noncomputable def wittCounit : MvPolynomial ℕ R →ₐ[R] R := MvPolynomial.aeval fun _ ↦ (0 : R)

/-- Definitional unfolding of `wittCounit`. -/
theorem wittCounit_def : wittCounit R = MvPolynomial.aeval fun _ ↦ (0 : R) := rfl

@[simp] theorem wittCounit_X (n : ℕ) : wittCounit R (X n) = 0 := aeval_X _ n

/-- The Witt counit agrees with `MvPolynomial.constantCoeff`. -/
theorem wittCounit_eq_constantCoeff (f : MvPolynomial ℕ R) :
    wittCounit R f = MvPolynomial.constantCoeff f := by
  induction f using MvPolynomial.induction_on <;> simp_all [wittCounit]
end BaseCounit

section PrimeHopf
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
/-- Comultiplication on `MvPolynomial ℕ R` representing $p$-typical Witt vector addition. -/
noncomputable def wittComul : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun n ↦ peval (wittAdd p n)
    ![fun i ↦ (X i : MvPolynomial ℕ R) ⊗ₜ[R] (1 : MvPolynomial ℕ R),
      fun i ↦ (1 : MvPolynomial ℕ R) ⊗ₜ[R] (X i : MvPolynomial ℕ R)]

/-- Definitional unfolding of `wittComul`. -/
theorem wittComul_def : wittComul p R = MvPolynomial.aeval fun n ↦ peval (wittAdd p n)
    ![fun i ↦ (X i : MvPolynomial ℕ R) ⊗ₜ[R] (1 : MvPolynomial ℕ R),
      fun i ↦ (1 : MvPolynomial ℕ R) ⊗ₜ[R] (X i : MvPolynomial ℕ R)] := rfl

@[simp] theorem wittComul_X (n : ℕ) : wittComul p R (X n) = peval (wittAdd p n)
    ![fun i ↦ (X i : MvPolynomial ℕ R) ⊗ₜ[R] (1 : MvPolynomial ℕ R),
      fun i ↦ (1 : MvPolynomial ℕ R) ⊗ₜ[R] (X i : MvPolynomial ℕ R)] := aeval_X _ n

theorem wittComul_X_zero :
    wittComul p R (X 0) = (X 0 : MvPolynomial ℕ R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (X 0 : MvPolynomial ℕ R) := by
  simp [wittComul_X, peval, wittAdd_zero]

/-- Antipode on `MvPolynomial ℕ R` representing $p$-typical Witt vector negation. -/
noncomputable def wittAntipode : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun n ↦ peval (wittNeg p n) ![fun i ↦ (X i : MvPolynomial ℕ R)]

/-- Definitional unfolding of `wittAntipode`. -/
theorem wittAntipode_def : wittAntipode p R =
    MvPolynomial.aeval fun n ↦ peval (wittNeg p n) ![fun i ↦ (X i : MvPolynomial ℕ R)] := rfl

@[simp] theorem wittAntipode_X (n : ℕ) :
    wittAntipode p R (X n) = peval (wittNeg p n) ![fun i ↦ (X i : MvPolynomial ℕ R)] := aeval_X _ n

theorem wittAntipode_X_zero : wittAntipode p R (X 0) = -(X 0 : MvPolynomial ℕ R) := by
  simp [wittAntipode_X, peval, wittNeg_zero]
end PrimeHopf

/-- Universal representability bijection `(MvPolynomial ℕ R →ₐ[R] A) ≃ WittVector p A`. -/
noncomputable def wittPointsEquiv (p : ℕ) (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (MvPolynomial ℕ R →ₐ[R] A) ≃ WittVector p A where
  toFun φ := WittVector.mk p fun n ↦ φ (X n)
  invFun x := MvPolynomial.aeval x.coeff
  left_inv φ := MvPolynomial.algHom_ext fun n ↦ by simp
  right_inv x := by ext n; simp

/-- Definitional unfolding of `wittPointsEquiv`. -/
theorem wittPointsEquiv_def (p : ℕ) (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (φ : MvPolynomial ℕ R →ₐ[R] A) :
    wittPointsEquiv p R A φ = WittVector.mk p fun n ↦ φ (X n) := rfl

@[simp] theorem wittPointsEquiv_apply_coeff (p : ℕ) (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (φ : MvPolynomial ℕ R →ₐ[R] A) (n : ℕ) :
    (wittPointsEquiv p R A φ).coeff n = φ (X n) := rfl

@[simp] theorem wittPointsEquiv_symm_apply (p : ℕ) (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (x : WittVector p A) :
    (wittPointsEquiv p R A).symm x = MvPolynomial.aeval x.coeff := rfl

section PointsOps
variable (p : ℕ) [Fact p.Prime] {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
/-- Naturality of `wittPointsEquiv` under post-composition with an `R`-algebra homomorphism. -/
theorem wittPointsEquiv_comp (ψ : A →ₐ[R] B) (φ : MvPolynomial ℕ R →ₐ[R] A) :
    wittPointsEquiv p R B (ψ.comp φ) = WittVector.map ψ.toRingHom (wittPointsEquiv p R A φ) := by
  ext n; simp

/-- Under `wittPointsEquiv`, convolution along `wittComul` corresponds to Witt addition. -/
theorem wittPointsEquiv_convMul (f g : MvPolynomial ℕ R →ₐ[R] A) :
    wittPointsEquiv p R A ((Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).comp
      (wittComul p R)) = wittPointsEquiv p R A f + wittPointsEquiv p R A g := by
  ext n; simp only [wittPointsEquiv_apply_coeff, AlgHom.comp_apply, wittComul_X, add_coeff]
  rw [← AlgHom.coe_toRingHom, map_peval]; congr 1; funext i k; fin_cases i <;> simp

/-- Under `wittPointsEquiv`, `Algebra.ofId R A ∘ wittCounit R` corresponds to `0`. -/
theorem wittPointsEquiv_counit :
    wittPointsEquiv p R A ((Algebra.ofId R A).comp (wittCounit R)) = 0 := by ext n; simp

/-- Under `wittPointsEquiv`, precomposition with `wittAntipode p R` corresponds to negation. -/
theorem wittPointsEquiv_antipode (f : MvPolynomial ℕ R →ₐ[R] A) :
    wittPointsEquiv p R A (f.comp (wittAntipode p R)) = -wittPointsEquiv p R A f := by
  ext n; simp only [wittPointsEquiv_apply_coeff, AlgHom.comp_apply, wittAntipode_X, neg_coeff]
  rw [← AlgHom.coe_toRingHom, map_peval]; congr 1; funext i k; fin_cases i; simp

private lemma wittPointsEquiv_map_comp_wittComul (f : MvPolynomial ℕ R →ₐ[R] A)
    (g : MvPolynomial ℕ R →ₐ[R] B) :
    wittPointsEquiv p R (A ⊗[R] B) ((Algebra.TensorProduct.map f g).comp (wittComul p R)) =
    wittPointsEquiv p R (A ⊗[R] B) (Algebra.TensorProduct.includeLeft.comp f) +
    wittPointsEquiv p R (A ⊗[R] B) ((Algebra.TensorProduct.includeRight (R := R)).comp g) := by
  rw [show Algebra.TensorProduct.map f g = Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft.comp f)
      ((Algebra.TensorProduct.includeRight (R := R)).comp g) fun _ _ ↦ Commute.all _ _ by
    ext x <;> simp, wittPointsEquiv_convMul]
end PointsOps

section HopfAxioms
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

private lemma wittPointsEquiv_wittComul :
    wittPointsEquiv p R (MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R) (wittComul p R) =
    wittPointsEquiv p R _ Algebra.TensorProduct.includeLeft +
    wittPointsEquiv p R _ (Algebra.TensorProduct.includeRight (R := R)) := by
  simpa using wittPointsEquiv_map_comp_wittComul p (.id R (MvPolynomial ℕ R)) (.id R _)

/-- Coassociativity of `wittComul`. -/
theorem wittComul_coassoc :
    (Algebra.TensorProduct.assoc R R R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (wittComul p R) (.id R _)).comp (wittComul p R)) =
    (Algebra.TensorProduct.map (.id R _) (wittComul p R)).comp (wittComul p R) := by
  let H := MvPolynomial ℕ R; apply (wittPointsEquiv p R (H ⊗[R] (H ⊗[R] H))).injective
  rw [wittPointsEquiv_comp, wittPointsEquiv_map_comp_wittComul, wittPointsEquiv_map_comp_wittComul,
    AlgHom.comp_id, AlgHom.comp_id, map_add,
    wittPointsEquiv_comp p (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H ⊗[R] H)
      (B := H)),
    wittPointsEquiv_comp p (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H ⊗[R] H)),
    wittPointsEquiv_wittComul p R, map_add, map_add, map_add, add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
    (ext n; simp [H, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul])

/-- Left counitality of `wittCounit` with respect to `wittComul`. -/
theorem wittCounit_left :
    (Algebra.TensorProduct.map (wittCounit R) (.id R (MvPolynomial ℕ R))).comp (wittComul p R) =
    (Algebra.TensorProduct.lid R (MvPolynomial ℕ R)).symm.toAlgHom := by
  let H := MvPolynomial ℕ R; apply (wittPointsEquiv p R (R ⊗[R] H)).injective
  rw [wittPointsEquiv_map_comp_wittComul,
    show wittPointsEquiv p R (R ⊗[R] H) (Algebra.TensorProduct.includeLeft.comp (wittCounit R)) = 0
      by ext n; simp [H], zero_add]; ext n; simp [H]

/-- Right counitality of `wittCounit` with respect to `wittComul`. -/
theorem wittCounit_right :
    (Algebra.TensorProduct.map (.id R (MvPolynomial ℕ R)) (wittCounit R)).comp (wittComul p R) =
    (Algebra.TensorProduct.rid R R (MvPolynomial ℕ R)).symm.toAlgHom := by
  let H := MvPolynomial ℕ R; apply (wittPointsEquiv p R (H ⊗[R] R)).injective
  rw [wittPointsEquiv_map_comp_wittComul, show wittPointsEquiv p R (H ⊗[R] R)
      ((Algebra.TensorProduct.includeRight (R := R)).comp (wittCounit R)) = 0 by ext n; simp [H],
    add_zero]; ext n; simp [H]

/-- Cocommutativity of `wittComul`. -/
theorem wittComul_cocomm :
    (Algebra.TensorProduct.comm R (MvPolynomial ℕ R) (MvPolynomial ℕ R)).toAlgHom.comp
      (wittComul p R) = wittComul p R := by
  let H := MvPolynomial ℕ R; apply (wittPointsEquiv p R (H ⊗[R] H)).injective
  rw [wittPointsEquiv_comp, wittPointsEquiv_wittComul p R, map_add, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_ <;> (ext n; simp [H])

/-- Left antipode axiom for `wittAntipode`. -/
theorem wittAntipode_left :
    (Algebra.TensorProduct.lift (wittAntipode p R) (.id R (MvPolynomial ℕ R))
      fun _ _ ↦ Commute.all _ _).comp (wittComul p R) =
    (Algebra.ofId R (MvPolynomial ℕ R)).comp (wittCounit R) := by
  apply (wittPointsEquiv p R (MvPolynomial ℕ R)).injective
  rw [wittPointsEquiv_convMul, wittPointsEquiv_counit]
  simpa using congrArg (· + wittPointsEquiv p R _ (.id R _))
    (wittPointsEquiv_antipode p (.id R (MvPolynomial ℕ R)))

/-- Right antipode axiom for `wittAntipode`. -/
theorem wittAntipode_right :
    (Algebra.TensorProduct.lift (.id R (MvPolynomial ℕ R)) (wittAntipode p R)
      fun _ _ ↦ Commute.all _ _).comp (wittComul p R) =
    (Algebra.ofId R (MvPolynomial ℕ R)).comp (wittCounit R) := by
  apply (wittPointsEquiv p R (MvPolynomial ℕ R)).injective
  rw [wittPointsEquiv_convMul, wittPointsEquiv_counit]
  simpa using congrArg (wittPointsEquiv p R _ (.id R _) + ·)
    (wittPointsEquiv_antipode p (.id R (MvPolynomial ℕ R)))

/-- `Bialgebra` structure on `MvPolynomial ℕ R` representing the Witt group scheme. -/
@[instance_reducible] noncomputable def wittBialgebra : Bialgebra R (MvPolynomial ℕ R) :=
  Bialgebra.ofAlgHom (wittComul p R) (wittCounit R)
    (wittComul_coassoc p R) (wittCounit_left p R) (wittCounit_right p R)

/-- `HopfAlgebra` structure on `MvPolynomial ℕ R` representing the Witt group scheme. -/
@[instance_reducible] noncomputable def wittHopfAlgebra : HopfAlgebra R (MvPolynomial ℕ R) :=
  let := wittBialgebra p R
  HopfAlgebra.ofAlgHom (wittAntipode p R) (wittAntipode_left p R) (wittAntipode_right p R)

/-- Cocommutativity witness for the Witt vector coordinate Hopf algebra. -/
theorem wittIsCocomm :
    @Coalgebra.IsCocomm R (MvPolynomial ℕ R) _ _ (wittBialgebra p R).toAlgebra.toModule
      (wittBialgebra p R).toCoalgebra :=
  let := wittBialgebra p R; { comm_comp_comul := congr($(wittComul_cocomm p R).toLinearMap) }

end HopfAxioms
end CoordinateHopf

/-! ### 2. Weighted Grading, Co-Verschiebung, and Co-Frobenius -/

section GradingAndOperators

/-- The Witt weight function assigning weight `p ^ i` to `X i`. -/
def wittWeight (p i : ℕ) : ℕ := p ^ i

/-- Definitional unfolding of `wittWeight`. -/
theorem wittWeight_def (p i : ℕ) : wittWeight p i = p ^ i := rfl

@[simp] theorem wittWeight_apply (p i : ℕ) : wittWeight p i = p ^ i := rfl

/-- Submodule of `MvPolynomial ℕ R` of polynomials weighted homogeneous of Witt weight `d`. -/
noncomputable def wittGradedSubmodule (p : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (MvPolynomial ℕ R) := weightedHomogeneousSubmodule R (wittWeight p) d

/-- Definitional unfolding of `wittGradedSubmodule`. -/
theorem wittGradedSubmodule_def (p : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    wittGradedSubmodule p R d = weightedHomogeneousSubmodule R (wittWeight p) d := rfl

@[simp] theorem mem_wittGradedSubmodule_iff (p : ℕ) (R : Type*) [CommRing R] (d : ℕ)
    (f : MvPolynomial ℕ R) :
    f ∈ wittGradedSubmodule p R d ↔ f.IsWeightedHomogeneous (wittWeight p) d :=
  mem_weightedHomogeneousSubmodule R (wittWeight p) d f

private lemma mul_pow_le_weight (p : ℕ) (m : ℕ →₀ ℕ) (i : ℕ) :
    m i * p ^ i ≤ Finsupp.weight (wittWeight p) m := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hi : i ∈ m.support
  · simpa [wittWeight] using Finset.single_le_sum (fun a _ ↦ Nat.zero_le (m a • wittWeight p a)) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

/-- Every graded piece `wittGradedSubmodule p R d` is finitely generated over `R`. -/
instance instModuleFiniteWittGradedSubmodule (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R]
    (d : ℕ) : Module.Finite R (wittGradedSubmodule p R d) := by
  classical
  let emb : {m : ℕ →₀ ℕ // Finsupp.weight (wittWeight p) m = d} → (Fin (d + 1) → Fin (d + 1)) :=
    fun ⟨m, hm⟩ i ↦ ⟨m i, Nat.lt_succ_of_le <|
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.1.pos _)) (hm ▸ mul_pow_le_weight p m i)⟩
  have hinj : Function.Injective emb := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h ↦ Subtype.ext <| Finsupp.ext
    fun k ↦ if hk : k < d + 1 then congrArg Fin.val (congrFun h ⟨k, hk⟩) else by
      have h0 : ∀ m, Finsupp.weight (wittWeight p) m = d → m k = 0 := fun m hm ↦ by
        by_contra hmk; have := hm ▸ mul_pow_le_weight p m k
        have := Nat.lt_pow_self hp.1.one_lt (n := k)
        have := Nat.le_mul_of_pos_left (p ^ k) (Nat.pos_of_ne_zero hmk); omega
      rw [h0 m₁ hm₁, h0 m₂ hm₂]
  have : Finite {m : ℕ →₀ ℕ | Finsupp.weight (wittWeight p) m = d} :=
    (Set.finite_coe_iff.mp (Finite.of_injective emb hinj)).to_subtype
  rw [wittGradedSubmodule_def, weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.of_basis (basisRestrictSupport R _)

/-- The `n`-th Witt polynomial `wittPolynomial p R n` is weighted homogeneous of weight `p ^ n`. -/
theorem isWeightedHomogeneous_wittPolynomial (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    (wittPolynomial p R n).IsWeightedHomogeneous (wittWeight p) (p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow]
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi ↦ IsWeightedHomogeneous.C_mul ?_ _
  have hpow := (isWeightedHomogeneous_X R (wittWeight p) i).pow (p ^ (n - i))
  rwa [smul_eq_mul, wittWeight_apply, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at hpow

private lemma isWeightedHomogeneous_wittStructureInt_linear {k : ℕ} (p : ℕ) [Fact p.Prime]
    (Φ : MvPolynomial (Fin k) ℤ) (hΦ : ∀ n, (bind₁ (fun b ↦ rename (Prod.mk b)
      (wittPolynomial p ℚ n)) (MvPolynomial.map (Int.castRingHom ℚ) Φ)).IsWeightedHomogeneous
        (wittWeight p ∘ Prod.snd) (p ^ n)) (n : ℕ) :
    (wittStructureInt p Φ n).IsWeightedHomogeneous (wittWeight p ∘ Prod.snd) (p ^ n) := by
  have hrat : ∀ m, (wittStructureRat p (MvPolynomial.map (Int.castRingHom ℚ) Φ) m
      ).IsWeightedHomogeneous (wittWeight p ∘ Prod.snd) (p ^ m) := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
    rw [wittStructureRat_rec]
    refine IsWeightedHomogeneous.C_mul ((hΦ m).sub (IsWeightedHomogeneous.sum _ _ _ fun i hi ↦
      IsWeightedHomogeneous.C_mul ?_ _)) _
    rw [Finset.mem_range] at hi; have hpow := (ih i hi).pow (p ^ (m - i))
    rwa [smul_eq_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hi)] at hpow
  intro d hd; refine hrat n ?_
  rw [← map_wittStructureInt, coeff_map]; exact Int.cast_ne_zero.mpr hd

private lemma isWeightedHomogeneous_rename_wittPoly {k : ℕ} (p : ℕ) (b : Fin k) (n : ℕ) :
    (rename (Prod.mk b) (wittPolynomial p ℚ n)).IsWeightedHomogeneous
      (wittWeight p ∘ Prod.snd) (p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi ↦ ?_
  simp only [map_mul, map_pow, rename_C, rename_X]
  have hpow := (isWeightedHomogeneous_X ℚ (wittWeight p ∘ Prod.snd) (b, i)).pow (p ^ (n - i))
  rw [smul_eq_mul, Function.comp_apply, wittWeight_apply, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at hpow
  simpa using (isWeightedHomogeneous_C (wittWeight p ∘ Prod.snd) ((p : ℚ) ^ i)).mul hpow

/-- Each Witt addition polynomial `wittAdd p n` is weighted homogeneous of weight `p ^ n`. -/
theorem isWeightedHomogeneous_wittAdd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (wittAdd p n).IsWeightedHomogeneous (wittWeight p ∘ Prod.snd) (p ^ n) :=
  isWeightedHomogeneous_wittStructureInt_linear p (X 0 + X 1) (fun m ↦ by
    simp only [map_add, map_X, bind₁_X_right]
    exact (isWeightedHomogeneous_rename_wittPoly p 0 m).add
      (isWeightedHomogeneous_rename_wittPoly p 1 m)) n

/-- Each Witt negation polynomial `wittNeg p n` is weighted homogeneous of weight `p ^ n`. -/
theorem isWeightedHomogeneous_wittNeg (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (wittNeg p n).IsWeightedHomogeneous (wittWeight p ∘ Prod.snd) (p ^ n) :=
  isWeightedHomogeneous_wittStructureInt_linear p (-X 0) (fun m ↦ by
    simp only [map_neg, map_X, bind₁_X_right]
    exact (isWeightedHomogeneous_rename_wittPoly p 0 m).neg) n

/-- Degree-`d` graded piece of `MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R` for the Witt grading. -/
noncomputable def wittGradedTensorSubmodule (p : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    Submodule R (MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R) :=
  ⨆ a ∈ Finset.range (d + 1), LinearMap.range (TensorProduct.map
    (wittGradedSubmodule p R a).subtype (wittGradedSubmodule p R (d - a)).subtype)

/-- Definitional unfolding of `wittGradedTensorSubmodule`. -/
theorem wittGradedTensorSubmodule_def (p : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    wittGradedTensorSubmodule p R d = ⨆ a ∈ Finset.range (d + 1), LinearMap.range
      (TensorProduct.map (wittGradedSubmodule p R a).subtype
        (wittGradedSubmodule p R (d - a)).subtype) := rfl

private lemma tmul_mem_wittGradedTensor {p : ℕ} {R : Type*} [CommRing R] {a b : ℕ}
    {u v : MvPolynomial ℕ R} (hu : u ∈ wittGradedSubmodule p R a)
    (hv : v ∈ wittGradedSubmodule p R b) : u ⊗ₜ[R] v ∈ wittGradedTensorSubmodule p R (a + b) :=
  Submodule.mem_iSup_of_mem a <| Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega))
    ⟨⟨u, hu⟩ ⊗ₜ[R] ⟨v, by simpa [Nat.add_sub_cancel_left] using hv⟩, by simp⟩

private lemma mul_mem_wittGradedTensor {p : ℕ} {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    {x y : MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R}
    (hx : x ∈ wittGradedTensorSubmodule p R d₁) (hy : y ∈ wittGradedTensorSubmodule p R d₂) :
    x * y ∈ wittGradedTensorSubmodule p R (d₁ + d₂) := by
  refine (iSup₂_le (a := (wittGradedTensorSubmodule p R (d₁ + d₂)).comap (LinearMap.mulRight R y))
    fun a ha _ ⟨z₀, hz₀⟩ ↦ ?_) hx; subst hz₀
  let z := TensorProduct.map (wittGradedSubmodule p R a).subtype
    (wittGradedSubmodule p R (d₁ - a)).subtype z₀
  refine (iSup₂_le (a := (wittGradedTensorSubmodule p R (d₁ + d₂)).comap (LinearMap.mulLeft R z))
    fun b hb _ ⟨w₀, hw₀⟩ ↦ ?_) hy; subst hw₀
  change z * TensorProduct.map (wittGradedSubmodule p R b).subtype
    (wittGradedSubmodule p R (d₂ - b)).subtype w₀ ∈ wittGradedTensorSubmodule p R (d₁ + d₂)
  dsimp only [z]
  refine TensorProduct.inductionOn z₀ (fun u₁ v₁ ↦ TensorProduct.inductionOn w₀ (fun u₂ v₂ ↦ ?_)
    fun _ _ ih₁ ih₂ ↦ by simp only [map_add, mul_add]; exact add_mem ih₁ ih₂)
    fun _ _ ih₁ ih₂ ↦ by simp only [map_add, add_mul]; exact add_mem ih₁ ih₂
  simp only [TensorProduct.map_tmul, Submodule.coe_subtype, Algebra.TensorProduct.tmul_mul_tmul]
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  exact (show (a + b) + ((d₁ - a) + (d₂ - b)) = d₁ + d₂ by omega) ▸
    tmul_mem_wittGradedTensor (IsWeightedHomogeneous.mul u₁.2 u₂.2)
      (IsWeightedHomogeneous.mul v₁.2 v₂.2)

private lemma eval₂Hom_graded {R A R₀ α : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing R₀] (S : ℕ → Submodule R A) (h1 : (1 : A) ∈ S 0)
    (hmul : ∀ {a b x y}, x ∈ S a → y ∈ S b → x * y ∈ S (a + b))
    (i : R₀ →+* A) (hi : ∀ r {d x}, x ∈ S d → i r * x ∈ S d)
    (g : α → A) (w : α → ℕ) (hg : ∀ a, g a ∈ S (w a))
    {d : ℕ} {f : MvPolynomial α R₀} (hf : f.IsWeightedHomogeneous w d) :
    eval₂Hom i g f ∈ S d := by
  classical
  have hprod : ∀ (s : Finset α) (e : α → ℕ), (∏ x ∈ s, g x ^ e x) ∈ S (∑ x ∈ s, e x * w x) := by
    intro s e; induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert x s hxs ih =>
      rw [Finset.prod_insert hxs, Finset.sum_insert hxs]; refine hmul ?_ ih
      induction (e x) with
      | zero => simpa using h1
      | succ k ihk => rw [pow_succ, Nat.succ_mul]; exact hmul ihk (hg x)
  rw [f.as_sum, map_sum]; refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hwt : ∑ x ∈ m.support, m x * w x = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hm)
  rw [eval₂Hom_monomial, Finsupp.prod]; exact hi _ (hwt ▸ hprod m.support m)

/-- Comultiplication maps weight-`d` polynomials into `wittGradedTensorSubmodule p R d`. -/
theorem wittComul_mem_gradedTensor (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] {d : ℕ}
    {f : MvPolynomial ℕ R} (hf : f ∈ wittGradedSubmodule p R d) :
    wittComul p R f ∈ wittGradedTensorSubmodule p R d := by
  let H := MvPolynomial ℕ R
  have h1H : (1 : H) ∈ wittGradedSubmodule p R 0 := isWeightedHomogeneous_one R (wittWeight p)
  have h1 : (1 : H ⊗[R] H) ∈ wittGradedTensorSubmodule p R 0 := by
    simpa [Algebra.TensorProduct.one_def] using tmul_mem_wittGradedTensor h1H h1H
  rw [wittComul_def, aeval_eq_eval₂Hom]
  refine eval₂Hom_graded (wittGradedTensorSubmodule p R) h1 mul_mem_wittGradedTensor
    (algebraMap R (H ⊗[R] H)) (fun r _ _ hx ↦ by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hx) _ (wittWeight p) (fun n ↦ ?_) hf
  rw [show peval (wittAdd p n) ![fun i ↦ (X i : H) ⊗ₜ[R] 1, fun i ↦ 1 ⊗ₜ[R] (X i : H)] =
      eval₂Hom (Int.castRingHom (H ⊗[R] H)) (Function.uncurry
        ![fun i ↦ (X i : H) ⊗ₜ[R] (1 : H), fun i ↦ (1 : H) ⊗ₜ[R] (X i : H)]) (wittAdd p n) from
    eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl]
  refine eval₂Hom_graded (wittGradedTensorSubmodule p R) h1 mul_mem_wittGradedTensor
    (Int.castRingHom _) (fun r _ _ hx ↦ by
      rw [Int.coe_castRingHom, ← zsmul_eq_mul]; exact zsmul_mem hx r)
    _ (wittWeight p ∘ Prod.snd) (fun ⟨b, i⟩ ↦ ?_) (isWeightedHomogeneous_wittAdd p n)
  fin_cases b
  · simpa [wittWeight] using tmul_mem_wittGradedTensor (isWeightedHomogeneous_X R _ i) h1H
  · simpa [wittWeight] using tmul_mem_wittGradedTensor h1H (isWeightedHomogeneous_X R _ i)

/-- The antipode preserves each Witt graded piece `wittGradedSubmodule p R d`. -/
theorem wittAntipode_mem_wittGradedSubmodule (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    {d : ℕ} {f : MvPolynomial ℕ R} (hf : f ∈ wittGradedSubmodule p R d) :
    wittAntipode p R f ∈ wittGradedSubmodule p R d := by
  have h1 : (1 : MvPolynomial ℕ R) ∈ wittGradedSubmodule p R 0 := isWeightedHomogeneous_one R _
  have hmul : ∀ {a b} {x y : MvPolynomial ℕ R}, x ∈ wittGradedSubmodule p R a →
      y ∈ wittGradedSubmodule p R b → x * y ∈ wittGradedSubmodule p R (a + b) :=
    fun hx hy ↦ IsWeightedHomogeneous.mul hx hy
  rw [wittAntipode_def, aeval_eq_eval₂Hom]
  refine eval₂Hom_graded (wittGradedSubmodule p R) h1 hmul (algebraMap R (MvPolynomial ℕ R))
    (fun r _ _ hx ↦ by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hx) _ (wittWeight p)
    (fun n ↦ ?_) hf
  rw [show peval (wittNeg p n) ![fun i ↦ (X i : MvPolynomial ℕ R)] =
      eval₂Hom (Int.castRingHom (MvPolynomial ℕ R))
        (Function.uncurry ![fun i ↦ (X i : MvPolynomial ℕ R)]) (wittNeg p n) from
    eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl]
  refine eval₂Hom_graded (wittGradedSubmodule p R) h1 hmul (Int.castRingHom _)
    (fun r _ _ hx ↦ by rw [Int.coe_castRingHom, ← zsmul_eq_mul]; exact zsmul_mem hx r)
    _ (wittWeight p ∘ Prod.snd) (fun ⟨b, i⟩ ↦ ?_) (isWeightedHomogeneous_wittNeg p n)
  fin_cases b; exact isWeightedHomogeneous_X R (wittWeight p) i

section CoVerschiebung
variable (R : Type*) [CommRing R]
/-- Co-Verschiebung `MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R` (`X 0 ↦ 0`, `X (n + 1) ↦ X n`). -/
noncomputable def coVerschiebung : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun | 0 => 0 | k + 1 => X k

/-- Definitional unfolding of `coVerschiebung`. -/
theorem coVerschiebung_def :
    coVerschiebung R = MvPolynomial.aeval fun | 0 => 0 | k + 1 => X k := rfl

@[simp] theorem coVerschiebung_X_zero : coVerschiebung R (X 0) = 0 := aeval_X _ 0

@[simp] theorem coVerschiebung_X_succ (n : ℕ) : coVerschiebung R (X (n + 1)) = X n :=
  aeval_X _ (n + 1)

/-- Co-Verschiebung intertwines `wittCounit`. -/
theorem coVerschiebung_counit : (wittCounit R).comp (coVerschiebung R) = wittCounit R :=
  MvPolynomial.algHom_ext fun n ↦ by cases n <;> simp
end CoVerschiebung

/-- Precomposition with `coVerschiebung` corresponds to `WittVector.verschiebung`. -/
theorem wittPointsEquiv_comp_coVerschiebung (p : ℕ) [Fact p.Prime] {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (φ : MvPolynomial ℕ R →ₐ[R] A) :
    wittPointsEquiv p R A (φ.comp (coVerschiebung R)) =
      WittVector.verschiebung (wittPointsEquiv p R A φ) := by ext n; cases n <;> simp

/-- Co-Verschiebung intertwines `wittComul`. -/
theorem coVerschiebung_comul (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (Algebra.TensorProduct.map (coVerschiebung R) (coVerschiebung R)).comp (wittComul p R) =
    (wittComul p R).comp (coVerschiebung R) := by
  apply (wittPointsEquiv p R (MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R)).injective
  rw [wittPointsEquiv_map_comp_wittComul, wittPointsEquiv_comp_coVerschiebung,
    wittPointsEquiv_comp_coVerschiebung, wittPointsEquiv_comp_coVerschiebung,
    wittPointsEquiv_wittComul p R, map_add]

/-- Co-Verschiebung intertwines `wittAntipode`. -/
theorem coVerschiebung_antipode (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (coVerschiebung R).comp (wittAntipode p R) = (wittAntipode p R).comp (coVerschiebung R) := by
  apply (wittPointsEquiv p R (MvPolynomial ℕ R)).injective
  rw [wittPointsEquiv_antipode, wittPointsEquiv_comp_coVerschiebung]
  have h1 := wittPointsEquiv_comp_coVerschiebung p (.id R (MvPolynomial ℕ R))
  have h2 := wittPointsEquiv_antipode p (.id R (MvPolynomial ℕ R))
  rw [AlgHom.id_comp] at h1 h2; rw [h1, h2, map_neg]

section CoFrobenius
variable (p : ℕ) (R : Type*) [CommRing R]
/-- Co-Frobenius `MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R`, sending `X n ↦ X n ^ p`. -/
noncomputable def coFrobenius : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R := MvPolynomial.expand p

/-- Definitional unfolding of `coFrobenius`. -/
theorem coFrobenius_def : coFrobenius p R = MvPolynomial.expand p := rfl

@[simp] theorem coFrobenius_X (n : ℕ) : coFrobenius p R (X n) = X n ^ p := expand_X p n

/-- Iterated co-Frobenius sending `X n ↦ X n ^ (p ^ m)`. -/
noncomputable def coFrobeniusIter (m : ℕ) : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.expand (p ^ m)

/-- Definitional unfolding of `coFrobeniusIter`. -/
theorem coFrobeniusIter_def (m : ℕ) : coFrobeniusIter p R m = MvPolynomial.expand (p ^ m) := rfl

@[simp] theorem coFrobeniusIter_X (m n : ℕ) : coFrobeniusIter p R m (X n) = X n ^ (p ^ m) :=
  expand_X (p ^ m) n

@[simp] theorem coFrobeniusIter_zero : coFrobeniusIter p R 0 = AlgHom.id R (MvPolynomial ℕ R) := by
  simp [coFrobeniusIter]

@[simp] theorem coFrobeniusIter_one : coFrobeniusIter p R 1 = coFrobenius p R := by
  simp [coFrobeniusIter, coFrobenius]

/-- Addition law for `coFrobeniusIter`. -/
theorem coFrobeniusIter_add (m k : ℕ) :
    coFrobeniusIter p R (m + k) = (coFrobeniusIter p R m).comp (coFrobeniusIter p R k) := by
  rw [coFrobeniusIter_def, pow_add, expand_mul_eq_comp]; rfl

/-- Successor law for `coFrobeniusIter`. -/
theorem coFrobeniusIter_succ (m : ℕ) :
    coFrobeniusIter p R (m + 1) = (coFrobenius p R).comp (coFrobeniusIter p R m) := by
  rw [coFrobeniusIter_def, pow_succ', expand_mul_eq_comp]; rfl

/-- Iterated co-Frobenius scales Witt weights by `p ^ m`. -/
theorem coFrobeniusIter_mem_wittGradedSubmodule (m : ℕ) {d : ℕ} {f : MvPolynomial ℕ R}
    (hf : f ∈ wittGradedSubmodule p R d) :
    coFrobeniusIter p R m f ∈ wittGradedSubmodule p R (p ^ m * d) := by
  refine IsWeightedHomogeneous.induction_on
    (motive := fun q _ ↦ coFrobeniusIter p R m q ∈ wittGradedSubmodule p R (p ^ m * d))
    (by simp) (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact add_mem ih₁ ih₂) (fun k c hk ↦ ?_) hf
  rw [coFrobeniusIter_def, expand_monomial, mem_wittGradedSubmodule_iff]
  exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, smul_eq_mul, hk])

/-- The `m`-th Frobenius-image subalgebra `R[X_0^{p^m}, X_1^{p^m}, ...]`. -/
noncomputable def frobeniusImageSubalgebra (m : ℕ) : Subalgebra R (MvPolynomial ℕ R) :=
  (coFrobeniusIter p R m).range

/-- Definitional unfolding of `frobeniusImageSubalgebra`. -/
theorem frobeniusImageSubalgebra_def (m : ℕ) :
    frobeniusImageSubalgebra p R m = (coFrobeniusIter p R m).range := rfl

/-- Membership in `frobeniusImageSubalgebra p R m` via `p ^ m`-divisibility of exponents. -/
theorem mem_frobeniusImageSubalgebra_iff (m : ℕ) (f : MvPolynomial ℕ R) :
    f ∈ frobeniusImageSubalgebra p R m ↔ ∀ d ∈ f.support, ∀ i, p ^ m ∣ d i := by
  classical
  refine ⟨fun ⟨g, hg⟩ d hd i ↦ ?_, fun h ↦ ?_⟩
  · subst hg; by_contra hndvd; exact (mem_support_iff.mp hd) (coeff_expand_of_not_dvd g hndvd)
  · refine ⟨∑ d ∈ f.support, monomial (d.mapRange (· / p ^ m) (Nat.zero_div _)) (f.coeff d), ?_⟩
    change expand (p ^ m) _ = f; rw [map_sum]; conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [expand_monomial, show p ^ m • d.mapRange (· / p ^ m) (Nat.zero_div _) = d by
      ext i; simp [Nat.mul_div_cancel' (h d hd i)]]

@[simp] theorem frobeniusImageSubalgebra_zero : frobeniusImageSubalgebra p R 0 = ⊤ := by
  ext f; simp [frobeniusImageSubalgebra]

/-- `frobeniusImageSubalgebra p R m` is graded with respect to the Witt weight grading. -/
theorem frobeniusImageSubalgebra_graded (m : ℕ) {f : MvPolynomial ℕ R}
    (hf : f ∈ frobeniusImageSubalgebra p R m) (d : ℕ) :
    weightedHomogeneousComponent (wittWeight p) d f ∈ frobeniusImageSubalgebra p R m := by
  classical
  rw [mem_frobeniusImageSubalgebra_iff] at hf ⊢; intro k hk i; refine hf k ?_ i
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hk
  split_ifs at hk; · exact mem_support_iff.mpr hk
  · exact absurd rfl hk
end CoFrobenius

/-- Iterated co-Frobenius is injective over every commutative ring `R` whenever `p > 0`. -/
theorem coFrobeniusIter_injective {p : ℕ} (hp : 0 < p) (R : Type*) [CommRing R] (m : ℕ) :
    Function.Injective (coFrobeniusIter p R m) := expand_injective (pow_pos hp m)

/-- Co-Frobenius is injective over every commutative ring `R` whenever `p > 0`. -/
theorem coFrobenius_injective {p : ℕ} (hp : 0 < p) (R : Type*) [CommRing R] :
    Function.Injective (coFrobenius p R) := expand_injective hp

/-- Iterated co-Frobenius intertwines `wittCounit` whenever `p > 0`. -/
theorem coFrobeniusIter_counit {p : ℕ} (hp : 0 < p) (R : Type*) [CommRing R] (m : ℕ) :
    (wittCounit R).comp (coFrobeniusIter p R m) = wittCounit R :=
  MvPolynomial.algHom_ext fun _ ↦ by simp [zero_pow (pow_ne_zero m hp.ne')]

private lemma wittPointsEquiv_comp_coFrobeniusIter_map (p : ℕ) [hp : Fact p.Prime] {R A : Type*}
    [CommRing R] [CharP R p] [CommRing A] [Algebra R A] (m : ℕ) :
    ∃ f : A →+* A, ∀ ψ : MvPolynomial ℕ R →ₐ[R] A,
      wittPointsEquiv p R A (ψ.comp (coFrobeniusIter p R m)) =
        WittVector.map f (wittPointsEquiv p R A ψ) := by
  let f : A →+* A :=
    { toFun := (· ^ (p ^ m)), map_one' := one_pow _, map_mul' := fun a b ↦ mul_pow a b _,
      map_zero' := zero_pow (pow_ne_zero m hp.1.ne_zero),
      map_add' := fun a b ↦ by
        rcases (Commute.all a b).exists_add_pow_prime_pow_eq hp.1 m with ⟨r, hr⟩
        have hpA : (p : A) = 0 := by
          rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]
        simp [hr, hpA] }
  exact ⟨f, fun ψ ↦ by ext n; simp [f]⟩

/-- Over `[CharP R p]`, iterated co-Frobenius intertwines `wittComul`. -/
theorem coFrobeniusIter_comul (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] (m : ℕ) :
    (Algebra.TensorProduct.map (coFrobeniusIter p R m) (coFrobeniusIter p R m)).comp
      (wittComul p R) = (wittComul p R).comp (coFrobeniusIter p R m) := by
  rcases wittPointsEquiv_comp_coFrobeniusIter_map p (R := R)
    (A := MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R) m with ⟨f, hf⟩
  apply (wittPointsEquiv p R (MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R)).injective
  rw [wittPointsEquiv_map_comp_wittComul, hf, hf, hf, wittPointsEquiv_wittComul p R, map_add]

/-- Over `[CharP R p]`, iterated co-Frobenius intertwines `wittAntipode`. -/
theorem coFrobeniusIter_antipode (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]
    (m : ℕ) : (coFrobeniusIter p R m).comp (wittAntipode p R) =
    (wittAntipode p R).comp (coFrobeniusIter p R m) := by
  rcases wittPointsEquiv_comp_coFrobeniusIter_map p (R := R) (A := MvPolynomial ℕ R) m with ⟨f, hf⟩
  apply (wittPointsEquiv p R (MvPolynomial ℕ R)).injective
  have h1 := hf (.id R (MvPolynomial ℕ R)); rw [AlgHom.id_comp] at h1
  have h2 := wittPointsEquiv_antipode p (.id R (MvPolynomial ℕ R)); rw [AlgHom.id_comp] at h2
  rw [wittPointsEquiv_antipode, h1, hf, h2, map_neg]

/-- Over `[CharP A p]`, precomposition with `coFrobeniusIter` matches `WittVector.frobenius^[m]`. -/
theorem wittPointsEquiv_comp_coFrobeniusIter (p : ℕ) [Fact p.Prime] {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [CharP A p] (m : ℕ) (φ : MvPolynomial ℕ R →ₐ[R] A) :
    wittPointsEquiv p R A (φ.comp (coFrobeniusIter p R m)) =
      (WittVector.frobenius (p := p) (R := A))^[m] (wittPointsEquiv p R A φ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]; ext n; simp [coeff_frobenius_charP, pow_succ, pow_mul]

end GradingAndOperators


end WittVector
