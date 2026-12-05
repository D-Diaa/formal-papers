module

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.ExpBidiffStar
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp

/-!
# Multivariate Exponential Bidifferential Star Products and Bayen–Flato Equivalence

Given a commutative `R`-algebra `P` over a `ℚ`-algebra `R`, a finite index type `ι`, commuting
derivations `D : ι → Derivation R P P`, and a tensor `W : Matrix ι ι R`, this module constructs the
multivariate constant-tensor exponential bidifferential cochains

`c_W(m)(a, b) = (m!)⁻¹ • ∑ I J, (∏ k, W (I k) (J k)) • (iterDeriv D I a * iterDeriv D J b)`.

Antisymmetric `W` (`Wᵀ = -W`) gives the multivariate Moyal–Weyl star product; shifting `W` by
`A + Aᵀ` preserves the semiclassical Poisson bracket and yields a Bayen–Flato `c`-equivalence
induced by `exp(∑ i j, A i j D_i D_j)`.

## Main declarations

* `LinearMap.iterDeriv`: iterated derivation map with scalar vanishing and order `≤ m`.
* `LinearMap.multivarExpStarCoeffs`: order-`m` multivariate exponential bidifferential cochains.
* `LinearMap.isStarProductCoeffs_multivarExpStarCoeffs`,
  `LinearMap.isBidifferentialStarProduct_multivarExpStarCoeffs`: star-product axioms and
  bidifferential order `(m, m)` bounds for commuting derivations `D`.
* `LinearMap.multivarExpStarCoeffs_transpose`, `LinearMap.multivarExpStarCoeffs_neg`,
  `LinearMap.multivarExpStarCoeffs_skew_even`, `LinearMap.multivarExpStarCoeffs_skew_odd`:
  transpose symmetry, sign scaling, and parity identities for antisymmetric Moyal tensors.
* `LinearMap.multivarExpStarCoeffs_finTwo`: `Fin 2` specialization recovering `expBidiffCoeffs`.
* `FormalStarSeries.starPoissonBracket_multivarExpStarCoeffs`: Poisson bracket and all-order
  constant-series commutator formulas in general and Moyal form.
* `FormalStarSeries.multivarStarTransition`, `FormalStarSeries.multivarStarCEquiv`,
  `FormalStarSeries.multivarStarCEquivSymm`, `FormalStarSeries.moyalPart_transpose`,
  `FormalStarSeries.symmPart_transpose`, `FormalStarSeries.moyalPart_add_symmPart`,
  `FormalStarSeries.multivarMoyalToWickCEquiv`: Bayen–Flato equivalences and Moyal decomposition.
* `FormalStarSeries.multivarExpStarCoeffs_deriv_of_comm`,
  `FormalStarSeries.mapDeriv_multivarStarTransition`: Leibniz compatibility and derivation lifts.
* `FormalStarSeries.instFactIsStarProductCoeffsMultivarPDeriv`,
  `FormalStarSeries.starPoissonBracket_multivarExpStarCoeffs_mvPolynomial`,
  `FormalStarSeries.multivarStarCEquiv_mvPolynomial_nonComm_ne_mul`: polynomial witnesses.
-/

public section

open Finset

open scoped Nat Matrix

section MultivarHelpers

private theorem commute_mul_mul {M : Type*} [Monoid M] {a₁ a₂ b₁ b₂ : M}
    (h11 : Commute a₁ b₁) (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) :
    Commute (a₁ * a₂) (b₁ * b₂) := (h11.mul_right h12).mul_left (h21.mul_right h22)

private theorem commute_add_add {E : Type*} [NonUnitalNonAssocSemiring E] {a₁ a₂ b₁ b₂ : E}
    (h11 : Commute a₁ b₁) (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) :
    Commute (a₁ + a₂) (b₁ + b₂) := (h11.add_left h21).add_right (h12.add_left h22)

private theorem commute_doubleSum {R E ι : Type*} [CommRing R] [Semiring E] [Algebra R E]
    [Fintype ι] (W₁ W₂ : Matrix ι ι R) (F G : ι → ι → E)
    (h : ∀ i j i' j', Commute (F i j) (G i' j')) :
    Commute (∑ i : ι, ∑ j : ι, W₁ i j • F i j) (∑ i' : ι, ∑ j' : ι, W₂ i' j' • G i' j') :=
  Commute.sum_left univ _ _ fun i _ ↦ Commute.sum_left univ _ _ fun j _ ↦
    Commute.sum_right univ _ _ fun i' _ ↦ Commute.sum_right univ _ _ fun j' _ ↦
    Commute.smul_left (Commute.smul_right (h i j i' j') _) _

private def divPow {R E : Type*} [CommRing R] [Algebra ℚ R] [Semiring E] [Algebra R E]
    (n : ℕ) (u : E) : E := algebraMap ℚ R (n ! : ℚ)⁻¹ • u ^ n

private theorem divPow_add {R E : Type*} [CommRing R] [Algebra ℚ R] [Semiring E] [Algebra R E]
    {u v : E} (huv : Commute u v) (n : ℕ) :
    divPow (R := R) n (u + v) =
      ∑ ij ∈ antidiagonal n, divPow (R := R) ij.1 u * divPow (R := R) ij.2 v := by
  rw [divPow, huv.add_pow', smul_sum]; refine sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij; subst n
  rw [divPow, divPow, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul R, smul_smul]; congr 1
  have hfac : ((ij.1 + ij.2).choose ij.1 * ij.1 ! * ij.2 ! : ℚ) = ((ij.1 + ij.2)! : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hpos : ((ij.1 + ij.2).choose ij.1 : ℚ) ≠ 0 :=
    mod_cast (Nat.choose_pos (Nat.le_add_right ij.1 ij.2)).ne'
  have hinv : ((ij.1 + ij.2)! : ℚ)⁻¹ * ((ij.1 + ij.2).choose ij.1 : ℚ) =
      (ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹ := by rw [← hfac]; field_simp
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hinv, map_mul]

private def finConsEquiv (α : Type*) (m : ℕ) : α × (Fin m → α) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun I := (I 0, fun k ↦ I k.succ)
  left_inv _ := by ext <;> simp
  right_inv I := Fin.cons_self_tail I

private theorem fintype_sum_pow {α E : Type*} [Fintype α] [Semiring E] (f : α → E) (m : ℕ) :
    (∑ a : α, f a) ^ m = ∑ I : Fin m → α, (List.ofFn fun k ↦ f (I k)).prod := by
  induction m with
  | zero => rw [pow_zero, Fintype.sum_unique]; simp
  | succ m ih =>
    rw [pow_succ', ih, sum_mul]; simp_rw [mul_sum]; rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finConsEquiv α m) _ _ fun p ↦ ?_
    have hcons : finConsEquiv α m p = Fin.cons (α := fun _ ↦ α) p.1 p.2 := rfl
    rw [hcons, List.ofFn_succ, List.prod_cons, Fin.cons_zero]; simp only [Fin.cons_succ]

private def piProdSplitEquiv (α β : Type*) (m : ℕ) :
    (Fin m → α) × (Fin m → β) ≃ (Fin m → α × β) where
  toFun p k := (p.1 k, p.2 k); invFun P := (fun k ↦ (P k).1, fun k ↦ (P k).2)
  left_inv _ := rfl; right_inv _ := rfl

private theorem listProd_smul_mul_of_commute {R E : Type*} [CommRing R] [Semiring E] [Algebra R E]
    {m : ℕ} (w : Fin m → R) (A B : Fin m → E) (hAB : ∀ i j : Fin m, Commute (A i) (B j)) :
    (List.ofFn fun k ↦ w k • (A k * B k)).prod =
      (∏ k : Fin m, w k) • ((List.ofFn fun k ↦ A k).prod * (List.ofFn fun k ↦ B k).prod) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [ih (fun k ↦ w k.succ) (fun k ↦ A k.succ) (fun k ↦ B k.succ)
      (fun i j ↦ hAB i.succ j.succ), smul_mul_smul_comm]; congr 1
    have hcomm : Commute (B 0) (List.ofFn fun k ↦ A k.succ).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; exact (hAB k.succ 0).symm
    simp only [mul_assoc]; rw [← mul_assoc (B 0), hcomm.eq, mul_assoc]

private theorem divPow_doubleSum_eq {R E ι : Type*} [CommRing R] [Algebra ℚ R] [Semiring E]
    [Algebra R E] [Fintype ι] (W : Matrix ι ι R) (A B : ι → E)
    (hAB : ∀ i j : ι, Commute (A i) (B j)) (m : ℕ) :
    divPow (R := R) m (∑ i : ι, ∑ j : ι, W i j • (A i * B j)) =
      algebraMap ℚ R (m ! : ℚ)⁻¹ • ∑ I : Fin m → ι, ∑ J : Fin m → ι,
        (∏ k : Fin m, W (I k) (J k)) •
          ((List.ofFn fun k ↦ A (I k)).prod * (List.ofFn fun k ↦ B (J k)).prod) := by
  rw [divPow]; congr 1
  rw [← Fintype.sum_prod_type' (fun i j ↦ W i j • (A i * B j)), fintype_sum_pow,
    ← Fintype.sum_prod_type' (fun I J : Fin m → ι ↦ (∏ k : Fin m, W (I k) (J k)) •
      ((List.ofFn fun k ↦ A (I k)).prod * (List.ofFn fun k ↦ B (J k)).prod))]
  refine (Fintype.sum_equiv (piProdSplitEquiv ι ι m) _ _ fun p ↦ ?_).symm
  exact (listProd_smul_mul_of_commute (fun k ↦ W (p.1 k) (p.2 k)) (fun k ↦ A (p.1 k))
    (fun k ↦ B (p.2 k)) fun i j ↦ hAB (p.1 i) (p.2 j)).symm

private theorem listProd_apply_eq_of_comm {R B : Type*} [CommRing R] [AddCommMonoid B]
    [Module R B] : ∀ {k : ℕ} {P A : Fin k → Module.End R B} {x : B},
      (∀ r : Fin k, P r x = A r x) → (∀ r s : Fin k, Commute (P r) (A s)) →
      (∀ r s : Fin k, Commute (A r) (A s)) → (List.ofFn P).prod x = (List.ofFn A).prod x
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, P, A, x, hPA, hcPA, hcAA => by
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    rw [listProd_apply_eq_of_comm (P := fun r ↦ P r.succ) (A := fun r ↦ A r.succ)
      (fun r ↦ hPA r.succ) (fun r s ↦ hcPA r.succ s.succ) (fun r s ↦ hcAA r.succ s.succ)]
    have hc1 : Commute (P 0) (List.ofFn fun r ↦ A r.succ).prod :=
      Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy; exact hcPA 0 r.succ
    have hc2 : Commute (A 0) (List.ofFn fun r ↦ A r.succ).prod :=
      Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy; exact hcAA 0 r.succ
    rw [← mul_apply_eq_comp, hc1.eq, mul_apply_eq_comp, hPA 0, ← mul_apply_eq_comp, hc2.symm.eq,
      mul_apply_eq_comp]

end MultivarHelpers

namespace LinearMap

section IterDeriv

variable {R P ι : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Iterated derivation `D (I 0) ∘ ... ∘ D (I (m - 1))` along a tuple `I : Fin m → ι`. -/
def iterDeriv (D : ι → Derivation R P P) : ∀ {m : ℕ}, (Fin m → ι) → P →ₗ[R] P
  | 0, _ => LinearMap.id
  | _ + 1, I => (D (I 0)).toLinearMap ∘ₗ iterDeriv D (fun k ↦ I k.succ)

/-- Definitional unfolding of `LinearMap.iterDeriv`. -/
theorem iterDeriv_def (D : ι → Derivation R P P) {m : ℕ} (I : Fin m → ι) :
    iterDeriv D I = match m, I with
      | 0, _ => LinearMap.id
      | _ + 1, I => (D (I 0)).toLinearMap ∘ₗ iterDeriv D (fun k ↦ I k.succ) := by cases m <;> rfl

/-- Zero-order evaluation of `iterDeriv` is the identity map. -/
@[simp, grind =] theorem iterDeriv_zero (D : ι → Derivation R P P) (I : Fin 0 → ι) :
    iterDeriv D I = LinearMap.id := (rfl)

/-- Pointwise zero-order evaluation of `iterDeriv`. -/
theorem iterDeriv_zero_apply (D : ι → Derivation R P P) (I : Fin 0 → ι) (a : P) :
    iterDeriv D I a = a := (rfl)

/-- Inductive unfolding of `iterDeriv` at `m + 1`. -/
theorem iterDeriv_succ (D : ι → Derivation R P P) {m : ℕ} (I : Fin (m + 1) → ι) :
    iterDeriv D I = (D (I 0)).toLinearMap ∘ₗ iterDeriv D (fun k ↦ I k.succ) := (rfl)

/-- Pointwise inductive evaluation of `iterDeriv` at `m + 1`. -/
@[simp, grind =] theorem iterDeriv_succ_apply (D : ι → Derivation R P P) {m : ℕ}
    (I : Fin (m + 1) → ι) (a : P) :
    iterDeriv D I a = D (I 0) (iterDeriv D (fun k ↦ I k.succ) a) := (rfl)

/-- First-order evaluation of `iterDeriv` at `I : Fin 1 → ι`. -/
theorem iterDeriv_one_apply (D : ι → Derivation R P P) (I : Fin 1 → ι) (a : P) :
    iterDeriv D I a = D (I 0) a := by simp

/-- Every positive-order `iterDeriv` vanishes at `1 : P`. -/
theorem iterDeriv_succ_one (D : ι → Derivation R P P) :
    ∀ {m : ℕ} (I : Fin (m + 1) → ι), iterDeriv D I 1 = 0
  | 0, I => by simp
  | m + 1, I => by rw [iterDeriv_succ_apply, iterDeriv_succ_one D (m := m) _, Derivation.map_zero]

/-- Every positive-order `iterDeriv` vanishes on scalars `algebraMap R P r`. -/
theorem iterDeriv_succ_algebraMap (D : ι → Derivation R P P) {m : ℕ} (I : Fin (m + 1) → ι)
    (r : R) : iterDeriv D I (algebraMap R P r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, iterDeriv_succ_one, smul_zero]

/-- An `m`-fold `iterDeriv` belongs to Grothendieck differential operators of order at most `m`. -/
theorem iterDeriv_mem_differentialOperators (D : ι → Derivation R P P) :
    ∀ {m : ℕ} (I : Fin m → ι), iterDeriv D I ∈ TauCeti.differentialOperators R P P P m
  | 0, _ => by
    rw [iterDeriv_zero]
    exact (LinearMap.id : P →ₗ[P] P).restrictScalars_mem_differentialOperators_zero
  | m + 1, I => by
    rw [iterDeriv_succ]
    have h := TauCeti.comp_mem_differentialOperators (D (I 0)).mem_differentialOperators_one
      (iterDeriv_mem_differentialOperators D (fun k ↦ I k.succ))
    rwa [Nat.add_comm 1 m] at h

private theorem iterDeriv_comm_deriv {D : ι → Derivation R P P} {E : Derivation R P P}
    (hE : ∀ (i : ι) (a : P), E (D i a) = D i (E a)) :
    ∀ {m : ℕ} (I : Fin m → ι) (a : P), E (iterDeriv D I a) = iterDeriv D I (E a)
  | 0, _, _ => rfl
  | m + 1, I, a => by rw [iterDeriv_succ_apply, hE, iterDeriv_comm_deriv hE (m := m)]; rfl

end IterDeriv

section MultivarOperatorHelpers

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

private def preArg1 : (P →ₗ[R] P) →ₗ[R] Module.End R (P →ₗ[R] P →ₗ[R] P) where
  toFun D := { toFun := fun T ↦ T.comp D, map_add' := fun _ _ ↦ by ext; simp
               map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def preArg2 : (P →ₗ[R] P) →ₗ[R] Module.End R (P →ₗ[R] P →ₗ[R] P) where
  toFun D := { toFun := fun T ↦ compl₂ T D, map_add' := fun _ _ ↦ by ext; simp
               map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def postRes : Module.End R P →ₐ[R] Module.End R (P →ₗ[R] P →ₗ[R] P) where
  toFun D := { toFun := fun T ↦ { toFun := fun a ↦ D.comp (T a), map_add' := fun _ _ ↦ by ext; simp
                                  map_smul' := fun _ _ ↦ by ext; simp }
               map_add' := fun _ _ ↦ by ext; simp
               map_smul' := fun _ _ ↦ by ext; simp }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_apply_eq_comp]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

@[simp] private theorem preArg1_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    preArg1 D T a b = T (D a) b := rfl

@[simp] private theorem preArg2_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    preArg2 D T a b = T a (D b) := rfl

@[simp] private theorem postRes_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    postRes D T a b = D (T a b) := rfl

private theorem preArg1_mul_of_commute {D₁ D₂ : P →ₗ[R] P} (h : Commute D₁ D₂) :
    preArg1 (D₁ * D₂) = preArg1 D₁ * preArg1 D₂ := by
  ext T a b; have h12 := LinearMap.congr_fun h.eq a
  simp only [preArg1_apply, mul_apply_eq_comp] at h12 ⊢; rw [h12]

private theorem preArg2_mul_of_commute {D₁ D₂ : P →ₗ[R] P} (h : Commute D₁ D₂) :
    preArg2 (D₁ * D₂) = preArg2 D₁ * preArg2 D₂ := by
  ext T a b; have h12 := LinearMap.congr_fun h.eq b
  simp only [preArg2_apply, mul_apply_eq_comp] at h12 ⊢; rw [h12]

private theorem commute_preArg1 {D₁ D₂ : P →ₗ[R] P} (h : Commute D₁ D₂) :
    Commute (preArg1 D₁) (preArg1 D₂) := by
  ext T a b; have hba := LinearMap.congr_fun h.symm.eq a
  simp only [mul_apply_eq_comp, preArg1_apply] at hba ⊢; rw [hba]

private theorem commute_preArg2 {D₁ D₂ : P →ₗ[R] P} (h : Commute D₁ D₂) :
    Commute (preArg2 D₁) (preArg2 D₂) := by
  ext T a b; have hba := LinearMap.congr_fun h.symm.eq b
  simp only [mul_apply_eq_comp, preArg2_apply] at hba ⊢; rw [hba]

private theorem commute_preArg1_preArg2 (D₁ D₂ : P →ₗ[R] P) :
    Commute (preArg1 D₁) (preArg2 D₂) := by ext T a b; simp [mul_apply_eq_comp]

private theorem commute_postRes_preArg1 (D₁ D₂ : P →ₗ[R] P) :
    Commute (postRes D₁) (preArg1 D₂) := by ext T a b; simp [mul_apply_eq_comp]

private theorem commute_postRes_preArg2 (D₁ D₂ : P →ₗ[R] P) :
    Commute (postRes D₁) (preArg2 D₂) := by ext T a b; simp [mul_apply_eq_comp]

private theorem op_pow_apply {B : Type*} [AddCommMonoid B] [Module R B]
    (Φ : (P →ₗ[R] P) → Module.End R B) (eval : B → P → P)
    (hΦ : ∀ (F : P →ₗ[R] P) (T : B) (a : P), eval (Φ F T) a = eval T (F a))
    (D : P →ₗ[R] P) : ∀ (k : ℕ) (T : B) (a : P), eval ((Φ D ^ k) T) a = eval T ((D ^ k) a)
  | 0, T, a => by simp
  | k + 1, T, a => by
    rw [pow_succ' (Φ D) k, pow_succ D k, mul_apply_eq_comp, hΦ,
      op_pow_apply Φ eval hΦ D k T (D a), mul_apply_eq_comp]

private theorem preArg1_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    (preArg1 D ^ k) T a b = T ((D ^ k) a) b :=
  op_pow_apply (fun F ↦ preArg1 F) (fun T x ↦ T x b) (fun _ _ _ ↦ rfl) D k T a

private theorem preArg2_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    (preArg2 D ^ k) T a b = T a ((D ^ k) b) :=
  op_pow_apply (fun F ↦ preArg2 F) (fun T x ↦ T a x) (fun _ _ _ ↦ rfl) D k T b

private theorem op_listProd_iterDeriv {ι B : Type*} [AddCommMonoid B] [Module R B]
    (Φ : (P →ₗ[R] P) → Module.End R B) (eval : B → P → P)
    (hΦ : ∀ (F : P →ₗ[R] P) (T : B) (a : P), eval (Φ F T) a = eval T (F a))
    (D : ι → Derivation R P P) (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) :
    ∀ {m : ℕ} (I : Fin m → ι) (T : B) (a : P),
      eval ((List.ofFn fun k ↦ Φ (D (I k)).toLinearMap).prod T) a = eval T (iterDeriv D I a)
  | 0, _, T, a => by simp
  | m + 1, I, T, a => by
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    rw [hΦ, op_listProd_iterDeriv Φ eval hΦ D hD (m := m) (fun k ↦ I k.succ)]
    change eval T (iterDeriv D (fun k ↦ I k.succ) (D (I 0) a)) = eval T (iterDeriv D I a)
    rw [← iterDeriv_comm_deriv (hD (I 0)) (fun k ↦ I k.succ) a, iterDeriv_succ_apply]

private theorem postRes_listProd {ι : Type*} (D : ι → Derivation R P P) :
    ∀ {m : ℕ} (I : Fin m → ι) (T : P →ₗ[R] P →ₗ[R] P) (a b : P),
      (List.ofFn fun k ↦ postRes (D (I k)).toLinearMap).prod T a b = iterDeriv D I (T a b)
  | 0, _, T, a, b => by simp
  | m + 1, I, T, a, b => by
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, postRes_apply,
      Derivation.coeFn_coe]
    rw [postRes_listProd D (m := m) (fun k ↦ I k.succ), iterDeriv_succ_apply]

private def pre3Slot0 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun T := T.comp D
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def pre3Slot1 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun T := { toFun := fun a ↦ (T a).comp D, map_add' := fun _ _ ↦ by ext; simp
               map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def pre3Slot2 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun T := { toFun := fun a ↦ compl₂ (T a) D, map_add' := fun _ _ ↦ by ext; simp
               map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (R P) in
private def mul₃ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun d ↦ a * b * d, map_add' := fun _ _ ↦ by simp [mul_add],
          map_smul' := fun _ _ ↦ by simp },
      map_add' := fun _ _ ↦ by ext; simp [mul_add, add_mul],
      map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp

@[simp] private theorem mul₃_apply (a b d : P) : mul₃ R P a b d = a * b * d := rfl

@[simp] private theorem pre3Slot0_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : pre3Slot0 D T a b d = T (D a) b d := rfl

@[simp] private theorem pre3Slot1_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : pre3Slot1 D T a b d = T a (D b) d := rfl

@[simp] private theorem pre3Slot2_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : pre3Slot2 D T a b d = T a b (D d) := rfl

private def liftLeftMul : (P →ₗ[R] P →ₗ[R] P) →ₗ[R] (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun S :=
    { toFun := fun a ↦
        { toFun := fun b ↦ Algebra.lsmul R R P (S a b),
          map_add' := fun _ _ ↦ by ext; simp,
          map_smul' := fun _ _ ↦ by ext; simp },
      map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def liftRightMul : (P →ₗ[R] P →ₗ[R] P) →ₗ[R] (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun S :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun d ↦ a * S b d, map_add' := fun _ _ ↦ by simp [mul_add],
              map_smul' := fun _ _ ↦ by simp },
          map_add' := fun _ _ ↦ by ext; simp [mul_add],
          map_smul' := fun _ _ ↦ by ext; simp },
      map_add' := fun _ _ ↦ by ext; simp [add_mul],
      map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp

@[simp] private theorem liftLeftMul_apply (S : P →ₗ[R] P →ₗ[R] P) (a b d : P) :
    liftLeftMul S a b d = S a b * d := rfl

@[simp] private theorem liftRightMul_apply (S : P →ₗ[R] P →ₗ[R] P) (a b d : P) :
    liftRightMul S a b d = a * S b d := rfl

private theorem lift_listProd_add
    (lift : (P →ₗ[R] P →ₗ[R] P) →ₗ[R] (P →ₗ[R] P →ₗ[R] P →ₗ[R] P))
    (ψ₁ ψ₂ : (P →ₗ[R] P) → Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P))
    (hstep : ∀ F S, lift ((preArg1 F + preArg2 F) S) = (ψ₁ F + ψ₂ F) (lift S)) :
    ∀ {m : ℕ} (F : Fin m → P →ₗ[R] P) (S : P →ₗ[R] P →ₗ[R] P),
      lift ((List.ofFn fun k ↦ preArg1 (F k) + preArg2 (F k)).prod S) =
        (List.ofFn fun k ↦ ψ₁ (F k) + ψ₂ (F k)).prod (lift S)
  | 0, _, S => by simp
  | _ + 1, F, S => by
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    rw [hstep, lift_listProd_add lift ψ₁ ψ₂ hstep (fun k ↦ F k.succ) S]

private theorem commute_pre3_slots {ι : Type*} {D : ι → Derivation R P P}
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) :
    (∀ i j, Commute (pre3Slot0 (D i).toLinearMap) (pre3Slot0 (D j).toLinearMap)) ∧
    (∀ i j, Commute (pre3Slot1 (D i).toLinearMap) (pre3Slot1 (D j).toLinearMap)) ∧
    (∀ i j, Commute (pre3Slot2 (D i).toLinearMap) (pre3Slot2 (D j).toLinearMap)) ∧
    (∀ D₁ D₂ : P →ₗ[R] P, Commute (pre3Slot0 D₁) (pre3Slot1 D₂)) ∧
    (∀ D₁ D₂ : P →ₗ[R] P, Commute (pre3Slot0 D₁) (pre3Slot2 D₂)) ∧
    (∀ D₁ D₂ : P →ₗ[R] P, Commute (pre3Slot1 D₁) (pre3Slot2 D₂)) :=
  ⟨fun i j ↦ by ext T a b d; simp [mul_apply_eq_comp, hD j i a],
   fun i j ↦ by ext T a b d; simp [mul_apply_eq_comp, hD j i b],
   fun i j ↦ by ext T a b d; simp [mul_apply_eq_comp, hD j i d],
   fun D₁ D₂ ↦ by ext T a b d; simp [mul_apply_eq_comp],
   fun D₁ D₂ ↦ by ext T a b d; simp [mul_apply_eq_comp],
   fun D₁ D₂ ↦ by ext T a b d; simp [mul_apply_eq_comp]⟩

end MultivarOperatorHelpers

section MultivarExpStarCoeffs

variable {R P ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P] [Fintype ι]

/-- Multivariate exponential bidifferential star-product cochain of order `m` associated with
derivations `D : ι → Derivation R P P` and matrix `W : Matrix ι ι R`:
`(a, b) ↦ (m!)⁻¹ • ∑ I J, (∏ k, W (I k) (J k)) • (iterDeriv D I a * iterDeriv D J b)`. -/
def multivarExpStarCoeffs (D : ι → Derivation R P P) (W : Matrix ι ι R) (m : ℕ) :
    P →ₗ[R] P →ₗ[R] P :=
  algebraMap ℚ R (m ! : ℚ)⁻¹ •
    ∑ I : Fin m → ι, ∑ J : Fin m → ι,
      (∏ k : Fin m, W (I k) (J k)) • ((compl₂ (LinearMap.mul R P) (iterDeriv D J)).comp
        (iterDeriv D I))

/-- Definitional unfolding of `LinearMap.multivarExpStarCoeffs`. -/
theorem multivarExpStarCoeffs_def (D : ι → Derivation R P P) (W : Matrix ι ι R) (m : ℕ) :
    multivarExpStarCoeffs D W m = algebraMap ℚ R (m ! : ℚ)⁻¹ • ∑ I : Fin m → ι, ∑ J : Fin m → ι,
      (∏ k : Fin m, W (I k) (J k)) • ((compl₂ (LinearMap.mul R P) (iterDeriv D J)).comp
        (iterDeriv D I)) := (rfl)

/-- Pointwise evaluation of `multivarExpStarCoeffs D W m a b`. -/
@[grind =]
theorem multivarExpStarCoeffs_apply_apply (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (m : ℕ) (a b : P) :
    multivarExpStarCoeffs D W m a b = algebraMap ℚ R (m ! : ℚ)⁻¹ •
      ∑ I : Fin m → ι, ∑ J : Fin m → ι,
        (∏ k : Fin m, W (I k) (J k)) • (iterDeriv D I a * iterDeriv D J b) := by
  simp only [multivarExpStarCoeffs, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mul_apply']

/-- Zeroth-order multivariate exponential cochain equals ordinary multiplication. -/
@[simp, grind =]
theorem multivarExpStarCoeffs_zero (D : ι → Derivation R P P) (W : Matrix ι ι R) :
    multivarExpStarCoeffs D W 0 = LinearMap.mul R P := by
  ext a b; rw [multivarExpStarCoeffs_apply_apply]; simp

/-- First-order multivariate exponential cochain evaluation. -/
@[simp, grind =]
theorem multivarExpStarCoeffs_one_apply_apply (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (a b : P) :
    multivarExpStarCoeffs D W 1 a b = ∑ i : ι, ∑ j : ι, W i j • (D i a * D j b) := by
  rw [multivarExpStarCoeffs_apply_apply]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun _ ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun _ ↦ by simp

/-- Higher-order multivariate exponential cochains vanish on `1` in the left argument. -/
theorem multivarExpStarCoeffs_one_left_succ (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (m : ℕ) (b : P) : multivarExpStarCoeffs D W (m + 1) 1 b = 0 := by
  rw [multivarExpStarCoeffs_apply_apply]
  exact smul_eq_zero_of_right _ (Fintype.sum_eq_zero _ fun _ ↦ Fintype.sum_eq_zero _ fun _ ↦ by
    rw [iterDeriv_succ_one, zero_mul, smul_zero])

/-- Higher-order multivariate exponential cochains vanish on `1` in the right argument. -/
theorem multivarExpStarCoeffs_one_right_succ (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (m : ℕ) (a : P) : multivarExpStarCoeffs D W (m + 1) a 1 = 0 := by
  rw [multivarExpStarCoeffs_apply_apply]
  exact smul_eq_zero_of_right _ (Fintype.sum_eq_zero _ fun _ ↦ Fintype.sum_eq_zero _ fun _ ↦ by
    rw [iterDeriv_succ_one, mul_zero, smul_zero])

private def multivarGen₂ (D : ι → Derivation R P P) (W : Matrix ι ι R) :
    Module.End R (P →ₗ[R] P →ₗ[R] P) :=
  ∑ i : ι, ∑ j : ι, W i j • (preArg1 (D i).toLinearMap * preArg2 (D j).toLinearMap)

private theorem multivarExpStarCoeffs_eq_divPow (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) (m : ℕ) :
    multivarExpStarCoeffs D W m = divPow (R := R) m (multivarGen₂ D W) (LinearMap.mul R P) := by
  rw [multivarGen₂, divPow_doubleSum_eq W (fun i ↦ preArg1 (D i).toLinearMap)
    (fun j ↦ preArg2 (D j).toLinearMap) (fun i j ↦ commute_preArg1_preArg2 _ _) m]
  ext a b; rw [multivarExpStarCoeffs_apply_apply]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
  congr 1; refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  rw [op_listProd_iterDeriv (fun F ↦ preArg1 F) (fun T x ↦ T x _) (fun _ _ _ ↦ rfl) D hD,
    op_listProd_iterDeriv (fun F ↦ preArg2 F) (fun T x ↦ T _ x) (fun _ _ _ ↦ rfl) D hD,
    LinearMap.mul_apply']

private theorem multivarExpStarCoeffs_deriv_of_comm_aux {D : ι → Derivation R P P}
    {E : Derivation R P P} (hE : ∀ (i : ι) (a : P), E (D i a) = D i (E a))
    (W : Matrix ι ι R) (m : ℕ) (a b : P) :
    E (multivarExpStarCoeffs D W m a b) =
      multivarExpStarCoeffs D W m (E a) b + multivarExpStarCoeffs D W m a (E b) := by
  rw [multivarExpStarCoeffs_apply_apply, multivarExpStarCoeffs_apply_apply,
    multivarExpStarCoeffs_apply_apply, Derivation.map_smul, map_sum, ← smul_add]
  congr 1; rw [← sum_add_distrib]
  refine sum_congr rfl fun I _ ↦ ?_; rw [map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [Derivation.map_smul, E.leibniz]; simp_rw [smul_eq_mul]
  rw [smul_add, iterDeriv_comm_deriv hE I a, iterDeriv_comm_deriv hE J b,
    mul_comm (iterDeriv D J b)]; abel

private theorem postRes_listProd_multivarExpStarCoeffs (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) {k : ℕ}
    (I : Fin k → ι) (m : ℕ) :
    (List.ofFn fun r ↦ postRes (D (I r)).toLinearMap).prod (multivarExpStarCoeffs D W m) =
      (List.ofFn fun r ↦
          preArg1 (D (I r)).toLinearMap + preArg2 (D (I r)).toLinearMap).prod
        (multivarExpStarCoeffs D W m) := by
  have hDc : ∀ i j : ι, Commute (D i).toLinearMap (D j).toLinearMap :=
    fun i j ↦ LinearMap.ext fun a ↦ hD i j a
  exact listProd_apply_eq_of_comm
    (fun r ↦ by ext a b; exact multivarExpStarCoeffs_deriv_of_comm_aux (hD (I r)) W m a b)
    (fun r s ↦ (commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _))
    (fun r s ↦ commute_add_add (commute_preArg1 (hDc (I r) (I s))) (commute_preArg1_preArg2 _ _)
      (commute_preArg1_preArg2 _ _).symm (commute_preArg2 (hDc (I r) (I s))))

private theorem liftLeftMul_multivarExpStarCoeffs (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) (m : ℕ) :
    liftLeftMul (multivarExpStarCoeffs D W m) = divPow (R := R) m
        (∑ i : ι, ∑ j : ι, W i j • (pre3Slot0 (D i).toLinearMap * pre3Slot1 (D j).toLinearMap))
        (mul₃ R P) := by
  obtain ⟨_, _, _, c01, _, _⟩ := commute_pre3_slots (R := R) (P := P) hD
  rw [divPow_doubleSum_eq W (fun i ↦ pre3Slot0 (D i).toLinearMap)
    (fun j ↦ pre3Slot1 (D j).toLinearMap) (fun i j ↦ c01 _ _) m]
  ext a b d; rw [liftLeftMul_apply, multivarExpStarCoeffs_apply_apply]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
  rw [smul_mul_assoc, sum_mul]; simp_rw [sum_mul]; congr 1
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  rw [smul_mul_assoc, op_listProd_iterDeriv pre3Slot0 (fun T x ↦ T x _ d) (fun _ _ _ ↦ rfl) D hD,
    op_listProd_iterDeriv pre3Slot1 (fun T x ↦ T _ x d) (fun _ _ _ ↦ rfl) D hD, mul₃_apply]

private theorem liftRightMul_multivarExpStarCoeffs (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) (m : ℕ) :
    liftRightMul (multivarExpStarCoeffs D W m) = divPow (R := R) m
        (∑ i : ι, ∑ j : ι, W i j • (pre3Slot1 (D i).toLinearMap * pre3Slot2 (D j).toLinearMap))
        (mul₃ R P) := by
  obtain ⟨_, _, _, _, _, c12⟩ := commute_pre3_slots (R := R) (P := P) hD
  rw [divPow_doubleSum_eq W (fun i ↦ pre3Slot1 (D i).toLinearMap)
    (fun j ↦ pre3Slot2 (D j).toLinearMap) (fun i j ↦ c12 _ _) m]
  ext a b d; rw [liftRightMul_apply, multivarExpStarCoeffs_apply_apply]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
  rw [mul_smul_comm, mul_sum]; simp_rw [mul_sum]; congr 1
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  rw [mul_smul_comm, op_listProd_iterDeriv pre3Slot1 (fun T x ↦ T a x _) (fun _ _ _ ↦ rfl) D hD,
    op_listProd_iterDeriv pre3Slot2 (fun T x ↦ T a _ x) (fun _ _ _ ↦ rfl) D hD,
    mul₃_apply, mul_assoc]

private theorem leftCompose_multivar_eq_divPow (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) (i₁ i₂ : ℕ) :
    (fun a b d ↦ multivarExpStarCoeffs D W i₁ (multivarExpStarCoeffs D W i₂ a b) d) =
      fun a b d ↦ (divPow (R := R) i₁ (∑ i : ι, ∑ j : ι, W i j •
          ((pre3Slot0 (D i).toLinearMap + pre3Slot1 (D i).toLinearMap) *
            pre3Slot2 (D j).toLinearMap)) *
        divPow (R := R) i₂ (∑ i : ι, ∑ j : ι, W i j •
          (pre3Slot0 (D i).toLinearMap * pre3Slot1 (D j).toLinearMap))) (mul₃ R P) a b d := by
  obtain ⟨_, _, _, _, c02, c12⟩ := commute_pre3_slots (R := R) (P := P) hD
  rw [mul_apply_eq_comp, ← liftLeftMul_multivarExpStarCoeffs D hD W i₂,
    divPow_doubleSum_eq W (fun i ↦ pre3Slot0 (D i).toLinearMap + pre3Slot1 (D i).toLinearMap)
      (fun j ↦ pre3Slot2 (D j).toLinearMap) (fun i j ↦ (c02 _ _).add_left (c12 _ _)) i₁]
  funext a b d; rw [multivarExpStarCoeffs_apply_apply]; simp only [LinearMap.smul_apply,
    LinearMap.sum_apply]; congr 1
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_; congr 1
  rw [← postRes_listProd D I (multivarExpStarCoeffs D W i₂) a b,
    postRes_listProd_multivarExpStarCoeffs D hD W I i₂]
  change liftLeftMul ((List.ofFn fun k ↦ preArg1 (D (I k)).toLinearMap +
      preArg2 (D (I k)).toLinearMap).prod (multivarExpStarCoeffs D W i₂)) a b (iterDeriv D J d) = _
  rw [lift_listProd_add liftLeftMul pre3Slot0 pre3Slot1 (fun _ _ ↦ by ext x y z; simp)]
  have hslot2 : ∀ T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P, T a b (iterDeriv D J d) =
      (List.ofFn fun k ↦ pre3Slot2 (D (J k)).toLinearMap).prod T a b d := fun T ↦
    (op_listProd_iterDeriv pre3Slot2 (fun S x ↦ S a b x) (fun _ _ _ ↦ rfl) D hD J T d).symm
  have hc : Commute
      (List.ofFn fun k ↦ pre3Slot0 (D (I k)).toLinearMap + pre3Slot1 (D (I k)).toLinearMap).prod
      (List.ofFn fun k ↦ pre3Slot2 (D (J k)).toLinearMap).prod :=
    Commute.list_prod_left _ _ fun x hx ↦ Commute.list_prod_right _ _ fun y hy ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hy
      exact (c02 _ _).add_left (c12 _ _)
  rw [hslot2, ← mul_apply_eq_comp, hc.eq]

private theorem rightCompose_multivar_eq_divPow (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) (i₁ i₂ : ℕ) :
    (fun a b d ↦ multivarExpStarCoeffs D W i₁ a (multivarExpStarCoeffs D W i₂ b d)) =
      fun a b d ↦ (divPow (R := R) i₁ (∑ i : ι, ∑ j : ι, W i j • (pre3Slot0 (D i).toLinearMap *
          (pre3Slot1 (D j).toLinearMap + pre3Slot2 (D j).toLinearMap))) *
        divPow (R := R) i₂ (∑ i : ι, ∑ j : ι, W i j •
          (pre3Slot1 (D i).toLinearMap * pre3Slot2 (D j).toLinearMap))) (mul₃ R P) a b d := by
  obtain ⟨_, _, _, c01, c02, _⟩ := commute_pre3_slots (R := R) (P := P) hD
  rw [mul_apply_eq_comp, ← liftRightMul_multivarExpStarCoeffs D hD W i₂,
    divPow_doubleSum_eq W (fun i ↦ pre3Slot0 (D i).toLinearMap)
      (fun j ↦ pre3Slot1 (D j).toLinearMap + pre3Slot2 (D j).toLinearMap)
      (fun i j ↦ (c01 _ _).add_right (c02 _ _)) i₁]
  funext a b d; rw [multivarExpStarCoeffs_apply_apply]; simp only [LinearMap.smul_apply,
    LinearMap.sum_apply]; congr 1
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_; congr 1
  rw [← postRes_listProd D J (multivarExpStarCoeffs D W i₂) b d,
    postRes_listProd_multivarExpStarCoeffs D hD W J i₂]
  change liftRightMul ((List.ofFn fun k ↦ preArg1 (D (J k)).toLinearMap +
      preArg2 (D (J k)).toLinearMap).prod (multivarExpStarCoeffs D W i₂)) (iterDeriv D I a) b d = _
  rw [lift_listProd_add liftRightMul pre3Slot1 pre3Slot2 (fun _ _ ↦ by ext x y z; simp)]
  have hslot0 : ∀ T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P, T (iterDeriv D I a) b d =
      (List.ofFn fun k ↦ pre3Slot0 (D (I k)).toLinearMap).prod T a b d := fun T ↦
    (op_listProd_iterDeriv pre3Slot0 (fun S x ↦ S x b d) (fun _ _ _ ↦ rfl) D hD I T a).symm
  rw [hslot0, ← mul_apply_eq_comp]

/-- Multivariate exponential bidifferential cochains `multivarExpStarCoeffs D W` define a
normalized associative formal star product whenever the derivations `D i` commute pairwise. -/
theorem isStarProductCoeffs_multivarExpStarCoeffs (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) :
    IsStarProductCoeffs (multivarExpStarCoeffs D W) := by
  refine isStarProductCoeffs_iff.mpr ⟨multivarExpStarCoeffs_zero D W,
    multivarExpStarCoeffs_one_left_succ D W, multivarExpStarCoeffs_one_right_succ D W,
    fun n a b d ↦ ?_⟩
  obtain ⟨c0, c1, c2, c01, c02, c12⟩ := commute_pre3_slots (R := R) (P := P) hD
  let L₁ := ∑ i : ι, ∑ j : ι, W i j •
    ((pre3Slot0 (D i).toLinearMap + pre3Slot1 (D i).toLinearMap) * pre3Slot2 (D j).toLinearMap)
  let L₂ := ∑ i : ι, ∑ j : ι, W i j • (pre3Slot0 (D i).toLinearMap * pre3Slot1 (D j).toLinearMap)
  let R₁ := ∑ i : ι, ∑ j : ι, W i j •
    (pre3Slot0 (D i).toLinearMap * (pre3Slot1 (D j).toLinearMap + pre3Slot2 (D j).toLinearMap))
  let R₂ := ∑ i : ι, ∑ j : ι, W i j • (pre3Slot1 (D i).toLinearMap * pre3Slot2 (D j).toLinearMap)
  have hcL : Commute L₁ L₂ := commute_doubleSum W W _ _ fun i j i' j' ↦
    commute_mul_mul ((c0 i i').add_left (c01 _ _).symm) ((c01 _ _).add_left (c1 i j'))
      (c02 _ _).symm (c12 _ _).symm
  have hcR : Commute R₁ R₂ := commute_doubleSum W W _ _ fun i j i' j' ↦
    commute_mul_mul (c01 _ _) (c02 _ _) ((c1 j i').add_left (c12 _ _).symm)
      ((c12 _ _).add_left (c2 j j'))
  have hL12 : L₁ + L₂ = R₁ + R₂ := by
    simp only [L₁, L₂, R₁, R₂, ← sum_add_distrib, ← smul_add, add_mul, mul_add]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by congr 1; abel
  have hLHS : ∑ i ∈ antidiagonal n,
      multivarExpStarCoeffs D W i.1 (multivarExpStarCoeffs D W i.2 a b) d =
      divPow (R := R) n (L₁ + L₂) (mul₃ R P) a b d := by
    simp_rw [divPow_add hcL n, LinearMap.sum_apply]
    exact sum_congr rfl fun i _ ↦
      congrFun (congrFun (congrFun (leftCompose_multivar_eq_divPow D hD W i.1 i.2) a) b) d
  have hRHS : ∑ i ∈ antidiagonal n,
      multivarExpStarCoeffs D W i.1 a (multivarExpStarCoeffs D W i.2 b d) =
      divPow (R := R) n (R₁ + R₂) (mul₃ R P) a b d := by
    simp_rw [divPow_add hcR n, LinearMap.sum_apply]
    exact sum_congr rfl fun i _ ↦
      congrFun (congrFun (congrFun (rightCompose_multivar_eq_divPow D hD W i.1 i.2) a) b) d
  rw [hLHS, hRHS, hL12]

/-- Each multivariate exponential cochain `multivarExpStarCoeffs D W m` has differential order at
most `m` in each argument, so `multivarExpStarCoeffs D W` is a bidifferential star product. -/
theorem isBidifferentialStarProduct_multivarExpStarCoeffs (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R) :
    IsBidifferentialStarProduct (multivarExpStarCoeffs D W) := by
  refine isBidifferentialStarProduct_iff.mpr
    ⟨isStarProductCoeffs_multivarExpStarCoeffs D hD W, fun m ↦ ⟨m, m, fun a b ↦ ?_⟩⟩
  have h1 : multivarExpStarCoeffs D W m a = algebraMap ℚ R (m ! : ℚ)⁻¹ • ∑ I : Fin m → ι,
      ∑ J : Fin m → ι, (∏ k : Fin m, W (I k) (J k)) • (iterDeriv D I a • iterDeriv D J) := by
    ext x; simp [multivarExpStarCoeffs_apply_apply]
  have h2 : (multivarExpStarCoeffs D W m).flip b = algebraMap ℚ R (m ! : ℚ)⁻¹ • ∑ I : Fin m → ι,
      ∑ J : Fin m → ι, (∏ k : Fin m, W (I k) (J k)) • (iterDeriv D J b • iterDeriv D I) := by
    ext x; simp [multivarExpStarCoeffs_apply_apply, mul_comm]
  refine ⟨h1 ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I _ ↦ Submodule.sum_mem _
      fun J _ ↦ Submodule.smul_mem _ _ (TauCeti.smul_mem_differentialOperators _
        (iterDeriv_mem_differentialOperators D J))),
      h2 ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I _ ↦ Submodule.sum_mem _
      fun J _ ↦ Submodule.smul_mem _ _ (TauCeti.smul_mem_differentialOperators _
        (iterDeriv_mem_differentialOperators D I)))⟩

/-- Transposing the weight matrix `W` swaps the two arguments of `multivarExpStarCoeffs D W m`. -/
theorem multivarExpStarCoeffs_transpose (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (m : ℕ) (a b : P) :
    multivarExpStarCoeffs D Wᵀ m a b = multivarExpStarCoeffs D W m b a := by
  simp only [multivarExpStarCoeffs_apply_apply, Matrix.transpose_apply]; congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl fun J _ ↦ sum_congr rfl fun I _ ↦ by rw [mul_comm (iterDeriv D I a)]

/-- Negating the weight matrix `W` scales `multivarExpStarCoeffs D W m` by `(-1 : R) ^ m`. -/
theorem multivarExpStarCoeffs_neg (D : ι → Derivation R P P) (W : Matrix ι ι R) (m : ℕ) :
    multivarExpStarCoeffs D (-W) m = (-1 : R) ^ m • multivarExpStarCoeffs D W m := by
  ext a b; simp only [multivarExpStarCoeffs_apply_apply, LinearMap.smul_apply, Matrix.neg_apply,
    Finset.prod_neg, Finset.card_fin]
  simp_rw [← smul_smul, ← smul_sum]; exact smul_comm _ ((-1 : R) ^ m) _

/-- For an antisymmetric matrix `Wᵀ = -W` (Moyal case), even-order cochains are symmetric in
`(a, b)`. -/
theorem multivarExpStarCoeffs_skew_even (D : ι → Derivation R P P) {W : Matrix ι ι R}
    (hW : Wᵀ = -W) (k : ℕ) (a b : P) :
    multivarExpStarCoeffs D W (2 * k) a b - multivarExpStarCoeffs D W (2 * k) b a = 0 := by
  rw [← multivarExpStarCoeffs_transpose, hW, multivarExpStarCoeffs_neg]; simp [pow_mul, sub_self]

/-- For an antisymmetric matrix `Wᵀ = -W` (Moyal case), odd-order cochains are skew-symmetric in
`(a, b)`. -/
theorem multivarExpStarCoeffs_skew_odd (D : ι → Derivation R P P) {W : Matrix ι ι R}
    (hW : Wᵀ = -W) (k : ℕ) (a b : P) :
    multivarExpStarCoeffs D W (2 * k + 1) a b - multivarExpStarCoeffs D W (2 * k + 1) b a =
      (2 : R) • multivarExpStarCoeffs D W (2 * k + 1) a b := by
  have hpow : (-1 : R) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
  have hskew : multivarExpStarCoeffs D W (2 * k + 1) b a =
      -multivarExpStarCoeffs D W (2 * k + 1) a b := by
    rw [← multivarExpStarCoeffs_transpose, hW, multivarExpStarCoeffs_neg, LinearMap.smul_apply,
      hpow, neg_one_smul]; rfl
  rw [hskew, sub_neg_eq_add, ← one_smul R (multivarExpStarCoeffs D W (2 * k + 1) a b), ← add_smul]
  norm_num

/-- Two-variable specialization: on `ι = Fin 2` with commuting derivations `Dx, Dy` and off-diagonal
matrix `Matrix.of ![![0, α], ![β, 0]]`, `multivarExpStarCoeffs` recovers `expBidiffCoeffs`. -/
theorem multivarExpStarCoeffs_finTwo (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) :
    multivarExpStarCoeffs ![Dx, Dy] (Matrix.of ![![0, α], ![β, 0]]) =
      expBidiffCoeffs Dx Dy α β := by
  let D : Fin 2 → Derivation R P P := ![Dx, Dy]
  let W : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, α], ![β, 0]]
  have hD : ∀ i j : Fin 2, ∀ a : P, D i (D j a) = D j (D i a) := fun i j a ↦ by
    fin_cases i <;> fin_cases j <;> simp [D, hcomm]
  have hcD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  let U := preArg1 Dx.toLinearMap * preArg2 Dy.toLinearMap
  let V := preArg1 Dy.toLinearMap * preArg2 Dx.toLinearMap
  have hgen : multivarGen₂ D W = α • U + β • V := by
    simp [multivarGen₂, D, W, U, V, Fin.sum_univ_two]
  have hcUV : Commute (α • U) (β • V) :=
    Commute.smul_left (Commute.smul_right (commute_mul_mul (commute_preArg1 hcD)
      (commute_preArg1_preArg2 _ _) (commute_preArg1_preArg2 _ _).symm
      (commute_preArg2 hcD.symm)) _) _
  funext m; rw [multivarExpStarCoeffs_eq_divPow D hD W m, hgen, divPow_add hcUV m]
  ext a b; rw [expBidiffCoeffs_apply_apply]; simp only [LinearMap.sum_apply]
  refine sum_congr rfl fun ij _ ↦ ?_
  rw [divPow, divPow, smul_mul_smul_comm, smul_pow, smul_pow, smul_mul_smul_comm, smul_smul]
  have hcoef : algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹ *
      (α ^ ij.1 * β ^ ij.2) =
      algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2 := by
    rw [← map_mul, Nat.cast_mul, mul_inv]; ring
  rw [hcoef]; simp only [LinearMap.smul_apply]; congr 1
  have hcomm_pow : ∀ i j x, (Dx.toLinearMap ^ i) ((Dy.toLinearMap ^ j) x) =
      (Dy.toLinearMap ^ j) ((Dx.toLinearMap ^ i) x) := fun i j x ↦ by
    rw [← mul_apply_eq_comp, ((hcD.pow_left i).pow_right j).eq, mul_apply_eq_comp]
  rw [(commute_preArg1_preArg2 _ _).mul_pow ij.1, (commute_preArg1_preArg2 _ _).mul_pow ij.2]
  simp_rw [mul_apply_eq_comp]
  rw [preArg1_pow, preArg2_pow, preArg1_pow, preArg2_pow, LinearMap.mul_apply',
    ← hcomm_pow ij.1 ij.2 a, hcomm_pow ij.2 ij.1 b]
  simp only [pow_apply_eq_iterate, Derivation.coeFn_coe]

end MultivarExpStarCoeffs

end LinearMap

namespace FormalStarSeries

section MultivarBrackets

open LinearMap

variable {R P ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P] [Fintype ι]

/-- The semiclassical Poisson bracket of `multivarExpStarCoeffs D W` equals
`∑ i, ∑ j, (W i j - W j i) • (D i a * D j b)`. -/
theorem starPoissonBracket_multivarExpStarCoeffs (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (a b : P) :
    starPoissonBracket (multivarExpStarCoeffs D W) a b =
      ∑ i : ι, ∑ j : ι, (W i j - W j i) • (D i a * D j b) := by
  rw [starPoissonBracket_apply, multivarExpStarCoeffs_one_apply_apply,
    multivarExpStarCoeffs_one_apply_apply]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_; rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [mul_comm (D j b) (D i a), sub_smul]

omit [Algebra ℚ R] in
private theorem coeff_constLinear_mul_constLinear {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (n : ℕ) (a b : P) :
    (constLinear c a * constLinear c b).coeff n = c n a b := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i1, i2⟩ hi hne; rw [mem_antidiagonal] at hi
    refine Finset.sum_eq_zero fun ⟨j1, j2⟩ hj ↦ ?_; rw [mem_antidiagonal] at hj
    rcases j1 with _ | j1 <;> rcases j2 with _ | j2
    · exact (hne (Prod.ext (by omega) (by omega))).elim
    all_goals simp
  · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (add_zero n))).elim

/-- All-order constant-series commutator formula in `FormalStarSeries (multivarExpStarCoeffs D W)`
for an arbitrary constant matrix `W`. -/
theorem coeff_succ_constLinear_commutator_multivarExpStarCoeffs (D : ι → Derivation R P P)
    (W : Matrix ι ι R) [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    (l : ℕ) (a b : P) :
    (constLinear (multivarExpStarCoeffs D W) a * constLinear (multivarExpStarCoeffs D W) b -
        constLinear (multivarExpStarCoeffs D W) b * constLinear (multivarExpStarCoeffs D W) a).coeff
        (l + 1) =
      multivarExpStarCoeffs D W (l + 1) a b - multivarExpStarCoeffs D Wᵀ (l + 1) a b := by
  rw [coeff_sub, coeff_constLinear_mul_constLinear, coeff_constLinear_mul_constLinear,
    multivarExpStarCoeffs_transpose]

/-- Even-order constant-series commutators vanish when `W` is antisymmetric (`Wᵀ = -W`). -/
theorem coeff_even_constLinear_commutator_multivarExpStarCoeffs (D : ι → Derivation R P P)
    {W : Matrix ι ι R} (hW : Wᵀ = -W)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))] (k : ℕ) (a b : P) :
    (constLinear (multivarExpStarCoeffs D W) a * constLinear (multivarExpStarCoeffs D W) b -
        constLinear (multivarExpStarCoeffs D W) b * constLinear (multivarExpStarCoeffs D W) a).coeff
        (2 * k) = 0 := by
  rw [coeff_sub, coeff_constLinear_mul_constLinear, coeff_constLinear_mul_constLinear]
  exact multivarExpStarCoeffs_skew_even D hW k a b

/-- Odd-order constant-series commutators double when `W` is antisymmetric (`Wᵀ = -W`). -/
theorem coeff_odd_constLinear_commutator_multivarExpStarCoeffs (D : ι → Derivation R P P)
    {W : Matrix ι ι R} (hW : Wᵀ = -W)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))] (k : ℕ) (a b : P) :
    (constLinear (multivarExpStarCoeffs D W) a * constLinear (multivarExpStarCoeffs D W) b -
        constLinear (multivarExpStarCoeffs D W) b * constLinear (multivarExpStarCoeffs D W) a).coeff
        (2 * k + 1) =
      (2 : R) • multivarExpStarCoeffs D W (2 * k + 1) a b := by
  rw [coeff_sub, coeff_constLinear_mul_constLinear, coeff_constLinear_mul_constLinear]
  exact multivarExpStarCoeffs_skew_odd D hW k a b

end MultivarBrackets

section MultivarTransitionAndEquiv

open LinearMap

variable {R P ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P] [Fintype ι]

private def multivarTransitionOp (D : ι → Derivation R P P) (A : Matrix ι ι R) :
    Module.End R P := ∑ i : ι, ∑ j : ι, A i j • ((D i).toLinearMap * (D j).toLinearMap)

omit [Algebra ℚ R] in
private theorem commute_multivarTransitionOp (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (A₁ A₂ : Matrix ι ι R) :
    Commute (multivarTransitionOp D A₁) (multivarTransitionOp D A₂) :=
  commute_doubleSum A₁ A₂ _ _ fun i j i' j' ↦
    have hDc : ∀ u v : ι, Commute (D u).toLinearMap (D v).toLinearMap :=
      fun u v ↦ LinearMap.ext fun a ↦ hD u v a
    commute_mul_mul (hDc i i') (hDc i j') (hDc j i') (hDc j j')

/-- The `R`-linear transition operator `exp(∑ i j, A i j D_i D_j)` mapping
`FormalStarSeries (multivarExpStarCoeffs D W)` to `FormalStarSeries (multivarExpStarCoeffs D W')`.
-/
noncomputable def multivarStarTransition (D : ι → Derivation R P P) (W W' A : Matrix ι ι R) :
    FormalStarSeries (multivarExpStarCoeffs D W) →ₗ[R]
      FormalStarSeries (multivarExpStarCoeffs D W') where
  toFun f := ⟨PowerSeries.mk fun n ↦ ∑ km ∈ antidiagonal n,
    algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • (((multivarTransitionOp D A) ^ km.1) (f.coeff km.2))⟩
  map_add' f g := ext_coeff fun n ↦ by
    simp only [coeff_mk, PowerSeries.coeff_mk, coeff_add, map_add, smul_add, sum_add_distrib]
  map_smul' r f := ext_coeff fun n ↦ by
    simp only [coeff_mk, PowerSeries.coeff_mk, coeff_smul, map_smul, smul_comm _ r, smul_sum,
      RingHom.id_apply]

/-- Coefficient formula for `multivarStarTransition`. -/
@[simp, grind =]
theorem coeff_multivarStarTransition (D : ι → Derivation R P P) (W W' A : Matrix ι ι R)
    (n : ℕ) (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    (multivarStarTransition D W W' A f).coeff n =
      ∑ km ∈ antidiagonal n, algebraMap ℚ R (km.1 ! : ℚ)⁻¹ •
        (((∑ i : ι, ∑ j : ι, A i j • ((D i).toLinearMap * (D j).toLinearMap)) ^ km.1)
          (f.coeff km.2)) := by
  dsimp only [multivarStarTransition, multivarTransitionOp, LinearMap.coe_mk, AddHom.coe_mk]
  exact (coeff_mk n _).trans (PowerSeries.coeff_mk n _)

/-- The zero-matrix transition operator `exp(0)` is the identity. -/
@[simp]
theorem multivarStarTransition_zero (D : ι → Derivation R P P) (W : Matrix ι ι R)
    (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    multivarStarTransition D W W 0 f = f := by
  refine ext_coeff fun n ↦ ?_; rw [coeff_multivarStarTransition, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [Finset.mem_antidiagonal, zero_add] at hmem; exact (hne (Prod.ext rfl hmem)).elim
    · simp [zero_pow (Nat.succ_ne_zero k)]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

/-- Scalar series are fixed by `multivarStarTransition`. -/
theorem multivarStarTransition_algebraMap (D : ι → Derivation R P P) (W W' A : Matrix ι ι R)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W'))] (r : R) :
    multivarStarTransition D W W' A (algebraMap R _ r) = algebraMap R _ r := by
  refine ext_coeff fun n ↦ ?_; rw [coeff_multivarStarTransition, Finset.sum_eq_single (0, n)]
  · rcases n with _ | n <;> simp
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [Finset.mem_antidiagonal, zero_add] at hmem; exact (hne (Prod.ext rfl hmem)).elim
    · rcases m with _ | m
      · rw [coeff_zero_algebraMap, pow_succ, mul_apply_eq_comp]; simp
      · simp
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

private theorem sum_antidiagonal_assoc {β : Type*} [AddCommMonoid β] (n : ℕ)
    (F : ℕ → ℕ → ℕ → β) :
    (∑ km ∈ antidiagonal n, ∑ ab ∈ antidiagonal km.2, F km.1 ab.1 ab.2) =
      ∑ pb ∈ antidiagonal n, ∑ ka ∈ antidiagonal pb.1, F ka.1 ka.2 pb.2 := by
  simp only [sum_sigma']
  exact Finset.sum_nbij' (fun ⟨⟨k, _⟩, ⟨a, b⟩⟩ ↦ ⟨(k + a, b), (k, a)⟩)
    (fun ⟨⟨_, b⟩, ⟨k, a⟩⟩ ↦ ⟨(k, a + b), (a, b)⟩)
    (fun ⟨_, _⟩ hx ↦ by simp only [mem_sigma, mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial⟩)
    (fun ⟨_, _⟩ hy ↦ by simp only [mem_sigma, mem_antidiagonal] at hy ⊢; exact ⟨by omega, trivial⟩)
    (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ hx ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hx
      exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
    (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ hy ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hy
      exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

private theorem sum_antidiagonal_prod {β : Type*} [AddCommMonoid β] (m : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → β) :
    (∑ u ∈ antidiagonal m, ∑ kr ∈ antidiagonal u.1, ∑ ks ∈ antidiagonal u.2,
        F kr.1 ks.1 kr.2 ks.2) =
      ∑ ab ∈ antidiagonal m, ∑ cd ∈ antidiagonal ab.1, ∑ ef ∈ antidiagonal ab.2,
        F cd.1 cd.2 ef.1 ef.2 := by
  simp only [sum_sigma']
  exact Finset.sum_nbij' (fun ⟨⟨_, _⟩, ⟨k1, r⟩, ⟨k2, s⟩⟩ ↦ ⟨(k1 + k2, r + s), (k1, k2), (r, s)⟩)
    (fun ⟨⟨_, _⟩, ⟨k1, k2⟩, ⟨r, s⟩⟩ ↦ ⟨(k1 + r, k2 + s), (k1, r), (k2, s)⟩)
    (fun ⟨_, _, _⟩ hx ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial, trivial⟩)
    (fun ⟨_, _, _⟩ hy ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hy ⊢; exact ⟨by omega, trivial, trivial⟩)
    (fun ⟨_, _, _⟩ hx ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hx
      exact Sigma.ext (Prod.ext hx.2.1 hx.2.2) (heq_of_eq rfl))
    (fun ⟨_, _, _⟩ hy ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hy
      exact Sigma.ext (Prod.ext hy.2.1 hy.2.2) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

/-- Composition of transition operators obeys the additive law
`exp(∑ A₂) ∘ exp(∑ A₁) = exp(∑ (A₁ + A₂))` when the derivations `D i` commute pairwise. -/
theorem multivarStarTransition_comp (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a))
    (W W' W'' A₁ A₂ : Matrix ι ι R) (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    multivarStarTransition D W' W'' A₂ (multivarStarTransition D W W' A₁ f) =
      multivarStarTransition D W W'' (A₁ + A₂) f := by
  let Δ₁ := multivarTransitionOp D A₁; let Δ₂ := multivarTransitionOp D A₂
  have hcΔ : Commute Δ₂ Δ₁ := commute_multivarTransitionOp D hD A₂ A₁
  refine ext_coeff fun n ↦ ?_; simp only [coeff_multivarStarTransition]
  change (∑ km ∈ antidiagonal n, algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • (Δ₂ ^ km.1)
    (∑ ab ∈ antidiagonal km.2, algebraMap ℚ R (ab.1 ! : ℚ)⁻¹ • (Δ₁ ^ ab.1) (f.coeff ab.2))) =
    ∑ pb ∈ antidiagonal n, algebraMap ℚ R (pb.1 ! : ℚ)⁻¹ •
      ((multivarTransitionOp D (A₁ + A₂) ^ pb.1) (f.coeff pb.2))
  simp only [map_sum, map_smul, smul_sum]
  rw [sum_antidiagonal_assoc n (fun k a b ↦ algebraMap ℚ R (k ! : ℚ)⁻¹ •
    (algebraMap ℚ R (a ! : ℚ)⁻¹ • (Δ₂ ^ k) ((Δ₁ ^ a) (f.coeff b))))]
  refine sum_congr rfl fun pb _ ↦ ?_
  have hid : (∑ ka ∈ antidiagonal pb.1, algebraMap ℚ R (ka.1 ! : ℚ)⁻¹ •
        (algebraMap ℚ R (ka.2 ! : ℚ)⁻¹ • (Δ₂ ^ ka.1) ((Δ₁ ^ ka.2) (f.coeff pb.2)))) =
        (∑ ka ∈ antidiagonal pb.1, divPow (R := R) ka.1 Δ₂ * divPow (R := R) ka.2 Δ₁)
          (f.coeff pb.2) := by
    rw [LinearMap.sum_apply]; exact sum_congr rfl fun ka _ ↦ by
      simp only [divPow, smul_mul_smul_comm, LinearMap.smul_apply, smul_smul, mul_apply_eq_comp]
  have hadd : multivarTransitionOp D (A₂ + A₁) = Δ₂ + Δ₁ := by
    simp only [multivarTransitionOp, Δ₁, Δ₂, Matrix.add_apply, add_smul, sum_add_distrib]
  rw [hid, ← divPow_add hcΔ pb.1, divPow, LinearMap.smul_apply, add_comm A₁ A₂, hadd]

omit [Fintype ι] in
private theorem multivarStarTransition_mul_lhs_aux {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (Δ : Module.End R P) (V G E : Module.End R (P →ₗ[R] P →ₗ[R] P))
    (hcVE : Commute V G) (hVE : V + G = E)
    (hterm : ∀ k i a b, algebraMap ℚ R (k ! : ℚ)⁻¹ • ((Δ ^ k) (c i a b)) =
      (divPow (R := R) k V * divPow (R := R) i G) (LinearMap.mul R P) a b)
    (f g : FormalStarSeries c) (n : ℕ) :
    (∑ km ∈ antidiagonal n, algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • ((Δ ^ km.1) ((f * g).coeff km.2))) =
      ∑ q ∈ antidiagonal n, ∑ rs ∈ antidiagonal q.2,
        divPow (R := R) q.1 E (LinearMap.mul R P) (f.coeff rs.1) (g.coeff rs.2) := by
  simp only [coeff_mul, map_sum, smul_sum]; simp_rw [hterm]
  rw [sum_antidiagonal_assoc n fun k i m ↦ ∑ rs ∈ antidiagonal m,
    (divPow (R := R) k V * divPow (R := R) i G) (LinearMap.mul R P) (f.coeff rs.1) (g.coeff rs.2)]
  refine sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_comm]
  refine sum_congr rfl fun rs _ ↦ ?_
  rw [← hVE, divPow_add hcVE q.1, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]

omit [Fintype ι] in
private theorem multivarStarTransition_mul_rhs_aux {c' : ℕ → P →ₗ[R] P →ₗ[R] P}
    (U₁ U₂ G' E : Module.End R (P →ₗ[R] P →ₗ[R] P))
    (hcU12 : Commute U₁ U₂) (hcUE : Commute (U₁ + U₂) G') (hUE : U₁ + U₂ + G' = E)
    (sf sg cf cg : ℕ → P)
    (hstep : ∀ (i : ℕ) (u : ℕ × ℕ), c' i (sf u.1) (sg u.2) =
      ∑ k1r ∈ antidiagonal u.1, ∑ k2s ∈ antidiagonal u.2,
        ((divPow (R := R) k1r.1 U₁ * divPow (R := R) k2s.1 U₂) * divPow (R := R) i G')
          (LinearMap.mul R P) (cf k1r.2) (cg k2s.2)) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, ∑ u ∈ antidiagonal ij.2, c' ij.1 (sf u.1) (sg u.2)) =
      ∑ q ∈ antidiagonal n, ∑ rs ∈ antidiagonal q.2,
        divPow (R := R) q.1 E (LinearMap.mul R P) (cf rs.1) (cg rs.2) := by
  simp_rw [hstep]
  have hrew : (∑ ij ∈ antidiagonal n, ∑ u ∈ antidiagonal ij.2, ∑ k1r ∈ antidiagonal u.1,
        ∑ k2s ∈ antidiagonal u.2, ((divPow (R := R) k1r.1 U₁ * divPow (R := R) k2s.1 U₂) *
          divPow (R := R) ij.1 G') (LinearMap.mul R P) (cf k1r.2) (cg k2s.2)) =
      ∑ ij ∈ antidiagonal n, ∑ ab ∈ antidiagonal ij.2, ∑ cd ∈ antidiagonal ab.1,
        ∑ ef ∈ antidiagonal ab.2, ((divPow (R := R) cd.1 U₁ * divPow (R := R) cd.2 U₂) *
          divPow (R := R) ij.1 G') (LinearMap.mul R P) (cf ef.1) (cg ef.2) :=
    sum_congr rfl fun ij _ ↦ sum_antidiagonal_prod ij.2 fun k1 k2 r s ↦
      ((divPow (R := R) k1 U₁ * divPow (R := R) k2 U₂) * divPow (R := R) ij.1 G')
        (LinearMap.mul R P) (cf r) (cg s)
  rw [hrew, sum_antidiagonal_assoc n fun i1 a b ↦ ∑ cd ∈ antidiagonal a, ∑ ef ∈ antidiagonal b,
    ((divPow (R := R) cd.1 U₁ * divPow (R := R) cd.2 U₂) * divPow (R := R) i1 G')
      (LinearMap.mul R P) (cf ef.1) (cg ef.2)]
  refine sum_congr rfl fun q _ ↦ ?_
  have hswap1 : ∀ ka ∈ antidiagonal q.1, (∑ cd ∈ antidiagonal ka.2, ∑ ef ∈ antidiagonal q.2,
        ((divPow (R := R) cd.1 U₁ * divPow (R := R) cd.2 U₂) * divPow (R := R) ka.1 G')
          (LinearMap.mul R P) (cf ef.1) (cg ef.2)) =
      ∑ ef ∈ antidiagonal q.2, ∑ cd ∈ antidiagonal ka.2,
        ((divPow (R := R) cd.1 U₁ * divPow (R := R) cd.2 U₂) * divPow (R := R) ka.1 G')
          (LinearMap.mul R P) (cf ef.1) (cg ef.2) := fun _ _ ↦ Finset.sum_comm
  rw [sum_congr rfl hswap1, Finset.sum_comm]
  refine sum_congr rfl fun rs _ ↦ ?_
  have hinner : ∀ ki ∈ antidiagonal q.1, (∑ k12 ∈ antidiagonal ki.2,
        ((divPow (R := R) k12.1 U₁ * divPow (R := R) k12.2 U₂) * divPow (R := R) ki.1 G')
          (LinearMap.mul R P) (cf rs.1) (cg rs.2)) =
      (divPow (R := R) ki.2 (U₁ + U₂) * divPow (R := R) ki.1 G')
        (LinearMap.mul R P) (cf rs.1) (cg rs.2) := fun ki _ ↦ by
    rw [divPow_add hcU12 ki.2, sum_mul, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
  have hswap2 : (∑ x ∈ antidiagonal q.1, (divPow (R := R) x.2 (U₁ + U₂) * divPow (R := R) x.1 G')
        (LinearMap.mul R P) (cf rs.1) (cg rs.2)) =
      ∑ x ∈ antidiagonal q.1, (divPow (R := R) x.1 (U₁ + U₂) * divPow (R := R) x.2 G')
        (LinearMap.mul R P) (cf rs.1) (cg rs.2) :=
    Finset.sum_nbij' Prod.swap Prod.swap
      (fun ⟨a, b⟩ hx ↦ by simp only [mem_antidiagonal, Prod.swap_prod_mk] at hx ⊢; omega)
      (fun ⟨a, b⟩ hy ↦ by simp only [mem_antidiagonal, Prod.swap_prod_mk] at hy ⊢; omega)
      (fun x _ ↦ Prod.swap_swap x) (fun x _ ↦ Prod.swap_swap x) (fun _ _ ↦ rfl)
  rw [sum_congr rfl hinner, hswap2, ← hUE, divPow_add hcUE q.1, LinearMap.sum_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]

/-- Bayen–Flato isomorphism property: `exp(∑ i j, A i j D_i D_j)` is multiplicative from
`FormalStarSeries (multivarExpStarCoeffs D W)` to
`FormalStarSeries (multivarExpStarCoeffs D (W + A + Aᵀ))`. -/
theorem multivarStarTransition_mul (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W A : Matrix ι ι R)
    (f g : FormalStarSeries (multivarExpStarCoeffs D W)) :
    multivarStarTransition D W (W + A + Aᵀ) A (f * g) =
      multivarStarTransition D W (W + A + Aᵀ) A f *
        multivarStarTransition D W (W + A + Aᵀ) A g := by
  let Δ := multivarTransitionOp D A
  let U₁ := ∑ i : ι, ∑ j : ι, A i j • (preArg1 (D i).toLinearMap * preArg1 (D j).toLinearMap)
  let U₂ := ∑ i : ι, ∑ j : ι, A i j • (preArg2 (D i).toLinearMap * preArg2 (D j).toLinearMap)
  let V := ∑ i : ι, ∑ j : ι, A i j • ((preArg1 (D i).toLinearMap + preArg2 (D i).toLinearMap) *
    (preArg1 (D j).toLinearMap + preArg2 (D j).toLinearMap))
  have hDc : ∀ i j : ι, Commute (D i).toLinearMap (D j).toLinearMap :=
    fun i j ↦ LinearMap.ext fun a ↦ hD i j a
  have hU₁_eq : U₁ = preArg1 Δ := by
    simp only [U₁, Δ, multivarTransitionOp, map_sum, LinearMap.map_smul]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [preArg1_mul_of_commute (hDc i j)]
  have hU₂_eq : U₂ = preArg2 Δ := by
    simp only [U₂, Δ, multivarTransitionOp, map_sum, LinearMap.map_smul]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [preArg2_mul_of_commute (hDc i j)]
  have hV_eq : V + multivarGen₂ D W = U₁ + U₂ + multivarGen₂ D (W + A + Aᵀ) := by
    have hswap : (∑ i : ι, ∑ j : ι, A i j • (preArg2 (D i).toLinearMap *
        preArg1 (D j).toLinearMap)) = multivarGen₂ D Aᵀ := by
      rw [Finset.sum_comm]; refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
      rw [(commute_preArg1_preArg2 (D j).toLinearMap (D i).toLinearMap).eq, Matrix.transpose_apply]
    have hV_split : V = U₁ + U₂ + multivarGen₂ D A + multivarGen₂ D Aᵀ := by
      have hV' : V = ∑ i : ι, ∑ j : ι, (A i j • (preArg1 (D i).toLinearMap *
          preArg1 (D j).toLinearMap) + A i j • (preArg1 (D i).toLinearMap *
          preArg2 (D j).toLinearMap) + A i j • (preArg2 (D i).toLinearMap *
          preArg1 (D j).toLinearMap) + A i j • (preArg2 (D i).toLinearMap *
          preArg2 (D j).toLinearMap)) := sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
        simp only [add_mul, mul_add, smul_add]; abel
      rw [hV']; simp only [sum_add_distrib]; rw [hswap]; simp only [U₁, U₂, multivarGen₂]; abel
    have hgen_add : ∀ M₁ M₂ : Matrix ι ι R,
        multivarGen₂ D (M₁ + M₂) = multivarGen₂ D M₁ + multivarGen₂ D M₂ := fun M₁ M₂ ↦ by
      simp only [multivarGen₂, Matrix.add_apply, add_smul, sum_add_distrib]
    rw [hV_split, hgen_add (W + A) Aᵀ, hgen_add W A]; abel
  have hcU12 : Commute U₁ U₂ := by rw [hU₁_eq, hU₂_eq]; exact commute_preArg1_preArg2 Δ Δ
  have hcUE : Commute (U₁ + U₂) (multivarGen₂ D (W + A + Aᵀ)) :=
    (commute_doubleSum A _ _ _ fun i j i' j' ↦ commute_mul_mul (commute_preArg1 (hDc i i'))
      (commute_preArg1_preArg2 _ _) (commute_preArg1 (hDc j i'))
      (commute_preArg1_preArg2 _ _)).add_left
    (commute_doubleSum A _ _ _ fun i j i' j' ↦ commute_mul_mul
      (commute_preArg1_preArg2 _ _).symm (commute_preArg2 (hDc i j'))
      (commute_preArg1_preArg2 _ _).symm (commute_preArg2 (hDc j j')))
  have hcVE : Commute V (multivarGen₂ D W) := commute_doubleSum A W _ _ fun i j i' j' ↦
    commute_mul_mul ((commute_preArg1 (hDc i i')).add_left (commute_preArg1_preArg2 _ _).symm)
      ((commute_preArg1_preArg2 _ _).add_left (commute_preArg2 (hDc i j')))
      ((commute_preArg1 (hDc j i')).add_left (commute_preArg1_preArg2 _ _).symm)
      ((commute_preArg1_preArg2 _ _).add_left (commute_preArg2 (hDc j j')))
  have hpostV : ∀ m : ℕ, postRes Δ (multivarExpStarCoeffs D W m) =
      V (multivarExpStarCoeffs D W m) := fun m ↦ by
    have hpr : ∀ r : ι, postRes (D r).toLinearMap (multivarExpStarCoeffs D W m) =
        (preArg1 (D r).toLinearMap + preArg2 (D r).toLinearMap) (multivarExpStarCoeffs D W m) :=
      fun r ↦ by ext a b; exact multivarExpStarCoeffs_deriv_of_comm_aux (hD r) W m a b
    simp only [Δ, multivarTransitionOp, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, V]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_; congr 1
    have hcomm_ij : Commute (preArg1 (D i).toLinearMap + preArg2 (D i).toLinearMap)
        (preArg1 (D j).toLinearMap + preArg2 (D j).toLinearMap) :=
      commute_add_add (commute_preArg1 (hDc i j)) (commute_preArg1_preArg2 _ _)
        (commute_preArg1_preArg2 _ _).symm (commute_preArg2 (hDc i j))
    rw [map_mul, mul_apply_eq_comp, hpr j, ← mul_apply_eq_comp,
      ((commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _)).eq,
      mul_apply_eq_comp, hpr i, ← mul_apply_eq_comp, hcomm_ij.eq]
  have hc_postV : Commute (postRes Δ) V :=
    Commute.sum_right univ _ _ fun _ _ ↦ Commute.sum_right univ _ _ fun _ _ ↦
      Commute.smul_right (((commute_postRes_preArg1 _ _).add_right
        (commute_postRes_preArg2 _ _)).mul_right
        ((commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _))) _
  have hpostV_pow : ∀ k m : ℕ, (postRes Δ ^ k) (multivarExpStarCoeffs D W m) =
      (V ^ k) (multivarExpStarCoeffs D W m) := fun k m ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
        ← mul_apply_eq_comp, (hc_postV.pow_right k).eq, mul_apply_eq_comp, hpostV]
  have hterm : ∀ k i a b, algebraMap ℚ R (k ! : ℚ)⁻¹ • ((Δ ^ k) (multivarExpStarCoeffs D W i a b)) =
      (divPow (R := R) k V * divPow (R := R) i (multivarGen₂ D W))
        (LinearMap.mul R P) a b := fun k i a b ↦ by
    rw [mul_apply_eq_comp, ← multivarExpStarCoeffs_eq_divPow D hD W i, divPow, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]; congr 1
    have hpow : (Δ ^ k) (multivarExpStarCoeffs D W i a b) =
        (postRes Δ ^ k) (multivarExpStarCoeffs D W i) a b := by rw [← map_pow]; rfl
    rw [hpow, hpostV_pow]
  let sf := (multivarStarTransition D W (W + A + Aᵀ) A f).coeff
  let sg := (multivarStarTransition D W (W + A + Aᵀ) A g).coeff
  have hstep : ∀ (i : ℕ) (u : ℕ × ℕ), multivarExpStarCoeffs D (W + A + Aᵀ) i (sf u.1) (sg u.2) =
      ∑ k1r ∈ antidiagonal u.1, ∑ k2s ∈ antidiagonal u.2,
        ((divPow (R := R) k1r.1 U₁ * divPow (R := R) k2s.1 U₂) *
          divPow (R := R) i (multivarGen₂ D (W + A + Aᵀ)))
          (LinearMap.mul R P) (f.coeff k1r.2) (g.coeff k2s.2) := fun i u ↦ by
    have hΔ : (∑ i : ι, ∑ j : ι, A i j • ((D i).toLinearMap * (D j).toLinearMap)) = Δ := rfl
    dsimp only [sf, sg]
    rw [coeff_multivarStarTransition, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun k1r _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, coeff_multivarStarTransition, map_sum, smul_sum]
    refine sum_congr rfl fun k2s _ ↦ ?_
    rw [hΔ, map_smul, mul_apply_eq_comp, ← multivarExpStarCoeffs_eq_divPow D hD (W + A + Aᵀ) i]
    simp only [divPow, smul_mul_smul_comm, LinearMap.smul_apply, hU₁_eq, hU₂_eq]
    rw [mul_apply_eq_comp, preArg1_pow, preArg2_pow, mul_smul]
  refine ext_coeff fun n ↦ ?_; rw [coeff_multivarStarTransition]
  change (∑ km ∈ antidiagonal n, algebraMap ℚ R (km.1 ! : ℚ)⁻¹ •
      ((Δ ^ km.1) ((f * g).coeff km.2))) = _
  rw [multivarStarTransition_mul_lhs_aux Δ V (multivarGen₂ D W)
      (U₁ + U₂ + multivarGen₂ D (W + A + Aᵀ)) hcVE hV_eq hterm f g n, coeff_mul]
  exact (multivarStarTransition_mul_rhs_aux U₁ U₂ (multivarGen₂ D (W + A + Aᵀ))
    (U₁ + U₂ + multivarGen₂ D (W + A + Aᵀ)) hcU12 hcUE rfl sf sg f.coeff g.coeff hstep n).symm

private noncomputable def mkMultivarStarCEquiv (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W W' A : Matrix ι ι R)
    (hW : W + A + Aᵀ = W')
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W'))] :
    FormalStarSeries (multivarExpStarCoeffs D W) ≃ₐ[R]
      FormalStarSeries (multivarExpStarCoeffs D W') where
  toFun := multivarStarTransition D W W' A
  invFun := multivarStarTransition D W' W (-A)
  left_inv f := by rw [multivarStarTransition_comp D hD _ _ _ A (-A) f, add_neg_cancel,
    multivarStarTransition_zero]
  right_inv f := by rw [multivarStarTransition_comp D hD _ _ _ (-A) A f, neg_add_cancel,
    multivarStarTransition_zero]
  map_mul' f g := by subst hW; exact multivarStarTransition_mul D hD W A f g
  map_add' := (multivarStarTransition D W W' A).map_add
  commutes' := multivarStarTransition_algebraMap D W W' A

/-- Multivariate Bayen–Flato `c`-equivalence `R`-algebra isomorphism `exp(∑ i j, A i j D_i D_j)`
between `FormalStarSeries (multivarExpStarCoeffs D W)` and
`FormalStarSeries (multivarExpStarCoeffs D (W + A + Aᵀ))`. -/
noncomputable def multivarStarCEquiv (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W A : Matrix ι ι R)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + A + Aᵀ)))] :
    FormalStarSeries (multivarExpStarCoeffs D W) ≃ₐ[R]
      FormalStarSeries (multivarExpStarCoeffs D (W + A + Aᵀ)) :=
  mkMultivarStarCEquiv D hD W (W + A + Aᵀ) A rfl

@[simp, grind =]
theorem multivarStarCEquiv_apply (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W A : Matrix ι ι R)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + A + Aᵀ)))]
    (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    multivarStarCEquiv D hD W A f = multivarStarTransition D W (W + A + Aᵀ) A f := (rfl)

@[simp, grind =]
theorem multivarStarCEquiv_symm_apply (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W A : Matrix ι ι R)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + A + Aᵀ)))]
    (f : FormalStarSeries (multivarExpStarCoeffs D (W + A + Aᵀ))) :
    (multivarStarCEquiv D hD W A).symm f = multivarStarTransition D (W + A + Aᵀ) W (-A) f := (rfl)

/-- The multivariate Bayen–Flato transition operator preserves the central formal parameter `ħ`.
-/
@[simp, grind =]
theorem multivarStarTransition_formalParam (D : ι → Derivation R P P) (W W' A : Matrix ι ι R) :
    multivarStarTransition D W W' A (formalParam (multivarExpStarCoeffs D W)) =
      formalParam (multivarExpStarCoeffs D W') := by
  refine ext_coeff fun n ↦ ?_; rw [coeff_multivarStarTransition, Finset.sum_eq_single (0, n)]
  · simp [coeff_formalParam]
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [Finset.mem_antidiagonal, zero_add] at hmem; exact (hne (Prod.ext rfl hmem)).elim
    · rw [coeff_formalParam]; split_ifs
      · rw [pow_succ, mul_apply_eq_comp]; simp
      · simp
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

/-- The multivariate Bayen–Flato `c`-equivalence preserves the central formal parameter `ħ`. -/
theorem multivarStarCEquiv_formalParam (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W A : Matrix ι ι R)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + A + Aᵀ)))] :
    multivarStarCEquiv D hD W A (formalParam (multivarExpStarCoeffs D W)) =
      formalParam (multivarExpStarCoeffs D (W + A + Aᵀ)) :=
  multivarStarTransition_formalParam D W (W + A + Aᵀ) A

omit [Fintype ι] in
private theorem add_half_smul_add_transpose (W S : Matrix ι ι R) (hS : Sᵀ = S) :
    W + algebraMap ℚ R (2 : ℚ)⁻¹ • S + (algebraMap ℚ R (2 : ℚ)⁻¹ • S)ᵀ = W + S := by
  rw [Matrix.transpose_smul, hS, add_assoc, ← add_smul, ← map_add,
    show (2 : ℚ)⁻¹ + 2⁻¹ = 1 by norm_num, map_one, one_smul]

/-- Symmetric-matrix specialization of the multivariate Bayen–Flato `c`-equivalence: for any
symmetric matrix `S` (`Sᵀ = S`), `exp(2⁻¹ ∑ i j, S i j D_i D_j)` gives an `R`-algebra
isomorphism between `FormalStarSeries (multivarExpStarCoeffs D W)` and
`FormalStarSeries (multivarExpStarCoeffs D (W + S))`. -/
noncomputable def multivarStarCEquivSymm (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    {S : Matrix ι ι R} (hS : Sᵀ = S)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + S)))] :
    FormalStarSeries (multivarExpStarCoeffs D W) ≃ₐ[R]
      FormalStarSeries (multivarExpStarCoeffs D (W + S)) :=
  mkMultivarStarCEquiv D hD W (W + S) (algebraMap ℚ R (2 : ℚ)⁻¹ • S)
    (add_half_smul_add_transpose W S hS)

@[simp, grind =]
theorem multivarStarCEquivSymm_apply (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    {S : Matrix ι ι R} (hS : Sᵀ = S)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + S)))]
    (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    multivarStarCEquivSymm D hD W hS f =
      multivarStarTransition D W (W + S) (algebraMap ℚ R (2 : ℚ)⁻¹ • S) f := (rfl)

@[simp, grind =]
theorem multivarStarCEquivSymm_symm_apply (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    {S : Matrix ι ι R} (hS : Sᵀ = S)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + S)))]
    (f : FormalStarSeries (multivarExpStarCoeffs D (W + S))) :
    (multivarStarCEquivSymm D hD W hS).symm f =
      multivarStarTransition D (W + S) W (-(algebraMap ℚ R (2 : ℚ)⁻¹ • S)) f := (rfl)

/-- `multivarStarCEquivSymm` preserves the central formal parameter `ħ`. -/
theorem multivarStarCEquivSymm_formalParam (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    {S : Matrix ι ι R} (hS : Sᵀ = S)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + S)))] :
    multivarStarCEquivSymm D hD W hS (formalParam (multivarExpStarCoeffs D W)) =
      formalParam (multivarExpStarCoeffs D (W + S)) :=
  multivarStarTransition_formalParam D W (W + S) (algebraMap ℚ R (2 : ℚ)⁻¹ • S)

omit [Fintype ι] in
/-- The skew-symmetric Moyal part `2⁻¹ • (W - Wᵀ)` is antisymmetric. -/
theorem moyalPart_transpose (W : Matrix ι ι R) :
    (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))ᵀ = -(algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ)) := by
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]

omit [Fintype ι] in
/-- The symmetric part `2⁻¹ • (W + Wᵀ)` is symmetric. -/
theorem symmPart_transpose (W : Matrix ι ι R) :
    (algebraMap ℚ R (2 : ℚ)⁻¹ • (W + Wᵀ))ᵀ = algebraMap ℚ R (2 : ℚ)⁻¹ • (W + Wᵀ) := by
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm Wᵀ W]

omit [Fintype ι] in
/-- Decomposition `W = W_Moyal + S` into its antisymmetric Moyal part `2⁻¹ • (W - Wᵀ)` and
symmetric part `2⁻¹ • (W + Wᵀ)`. -/
theorem moyalPart_add_symmPart (W : Matrix ι ι R) :
    algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ) + algebraMap ℚ R (2 : ℚ)⁻¹ • (W + Wᵀ) = W := by
  rw [← smul_add]
  have hsum : (W - Wᵀ) + (W + Wᵀ) = (2 : R) • W := by ext i j; simp; ring
  rw [hsum, ← map_ofNat (algebraMap ℚ R) 2, smul_smul, ← map_mul,
    show (2 : ℚ)⁻¹ * (2 : ℚ) = 1 by norm_num, map_one, one_smul]

/-- Explicit Moyal-to-Wick Bayen–Flato isomorphism identifying the antisymmetric Moyal star
product for `2⁻¹ • (W - Wᵀ)` with the general constant-tensor star product for `W`. -/
noncomputable def multivarMoyalToWickCEquiv (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    [Fact (IsStarProductCoeffs
      (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))] :
    FormalStarSeries (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))) ≃ₐ[R]
      FormalStarSeries (multivarExpStarCoeffs D W) :=
  mkMultivarStarCEquiv D hD (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ)) W
    (algebraMap ℚ R (2 : ℚ)⁻¹ • (algebraMap ℚ R (2 : ℚ)⁻¹ • (W + Wᵀ)))
    ((add_half_smul_add_transpose _ _ (symmPart_transpose W)).trans (moyalPart_add_symmPart W))

@[simp, grind =]
theorem multivarMoyalToWickCEquiv_apply (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    [Fact (IsStarProductCoeffs
      (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    (f : FormalStarSeries (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ)))) :
    multivarMoyalToWickCEquiv D hD W f =
      multivarStarTransition D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ)) W
        (algebraMap ℚ R (2 : ℚ)⁻¹ • (algebraMap ℚ R (2 : ℚ)⁻¹ • (W + Wᵀ))) f := (rfl)

@[simp, grind =]
theorem multivarMoyalToWickCEquiv_symm_apply (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    [Fact (IsStarProductCoeffs
      (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    (multivarMoyalToWickCEquiv D hD W).symm f =
      multivarStarTransition D W (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))
        (-(algebraMap ℚ R (2 : ℚ)⁻¹ • (algebraMap ℚ R (2 : ℚ)⁻¹ • (W + Wᵀ)))) f := (rfl)

/-- `multivarMoyalToWickCEquiv` preserves the central formal parameter `ħ`. -/
theorem multivarMoyalToWickCEquiv_formalParam (D : ι → Derivation R P P)
    (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a)) (W : Matrix ι ι R)
    [Fact (IsStarProductCoeffs
      (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ))))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))] :
    multivarMoyalToWickCEquiv D hD W
        (formalParam (multivarExpStarCoeffs D (algebraMap ℚ R (2 : ℚ)⁻¹ • (W - Wᵀ)))) =
      formalParam (multivarExpStarCoeffs D W) :=
  multivarStarTransition_formalParam D _ W _

/-- Every derivation `E` commuting with every `D i` satisfies the Leibniz rule with respect to
every cochain `multivarExpStarCoeffs D W m`. -/
theorem multivarExpStarCoeffs_deriv_of_comm {D : ι → Derivation R P P} {E : Derivation R P P}
    (hE : ∀ (i : ι) (a : P), E (D i a) = D i (E a)) (W : Matrix ι ι R) (m : ℕ) (a b : P) :
    E (multivarExpStarCoeffs D W m a b) =
      multivarExpStarCoeffs D W m (E a) b + multivarExpStarCoeffs D W m a (E b) :=
  multivarExpStarCoeffs_deriv_of_comm_aux hE W m a b

/-- Lifting a derivation `E` commuting with every `D i` intertwines the multivariate Bayen–Flato
transition operator `multivarStarTransition`. -/
theorem mapDeriv_multivarStarTransition (D : ι → Derivation R P P) (E : Derivation R P P)
    (hE : ∀ (i : ι) (a : P), E (D i a) = D i (E a)) (W W' A : Matrix ι ι R)
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W'))]
    (f : FormalStarSeries (multivarExpStarCoeffs D W)) :
    (mapDeriv (multivarExpStarCoeffs D W') E (multivarExpStarCoeffs_deriv_of_comm hE W') :
        Module.End R (FormalStarSeries (multivarExpStarCoeffs D W')))
      (multivarStarTransition D W W' A f) =
      multivarStarTransition D W W' A
        ((mapDeriv (multivarExpStarCoeffs D W) E (multivarExpStarCoeffs_deriv_of_comm hE W) :
          Module.End R (FormalStarSeries (multivarExpStarCoeffs D W))) f) := by
  have hcE : Commute E.toLinearMap (multivarTransitionOp D A) :=
    Commute.sum_right univ _ _ fun i _ ↦ Commute.sum_right univ _ _ fun j _ ↦ by
      have hc1 : Commute E.toLinearMap (D i).toLinearMap := LinearMap.ext fun a ↦ hE i a
      have hc2 : Commute E.toLinearMap (D j).toLinearMap := LinearMap.ext fun a ↦ hE j a
      exact Commute.smul_right (hc1.mul_right hc2) _
  refine ext_coeff fun n ↦ ?_
  simp only [coeff_mapDeriv, coeff_multivarStarTransition, map_sum, E.map_smul]
  refine sum_congr rfl fun km _ ↦ ?_; congr 1
  change E.toLinearMap ((multivarTransitionOp D A ^ km.1) (f.coeff km.2)) =
    (multivarTransitionOp D A ^ km.1) (E.toLinearMap (f.coeff km.2))
  rw [← mul_apply_eq_comp, (hcE.pow_right km.1).eq, mul_apply_eq_comp]

end MultivarTransitionAndEquiv

section MultivarMvPolynomialWitnesses

open LinearMap MvPolynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Registered `Fact` instance for `multivarExpStarCoeffs` of coordinate partial derivatives on
`MvPolynomial ι R`. -/
instance instFactIsStarProductCoeffsMultivarPDeriv {ι : Type*} [Fintype ι] (W : Matrix ι ι R) :
    Fact (IsStarProductCoeffs (multivarExpStarCoeffs (pderiv (R := R) (σ := ι)) W)) :=
  ⟨isStarProductCoeffs_multivarExpStarCoeffs (pderiv (R := R)) MvPolynomial.pderiv_comm W⟩

omit [Algebra ℚ R] in
private theorem mvPolynomial_doubleSum_pderiv_X {ι : Type*} [Fintype ι] (W : Matrix ι ι R)
    (x y : ι) :
    (∑ a : ι, ∑ b : ι, W a b • (pderiv (R := R) a (X x) * pderiv b (X y))) = C (W x y) := by
  classical
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [Algebra.smul_def]
    · exact fun _ _ hby ↦ by simp [pderiv_X_of_ne hby.symm]
    · exact fun hy ↦ (hy (Finset.mem_univ y)).elim
  · exact fun _ _ hax ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [pderiv_X_of_ne hax.symm]
  · exact fun hx ↦ (hx (Finset.mem_univ x)).elim

/-- On `MvPolynomial ι R`, the semiclassical Poisson bracket of `multivarExpStarCoeffs` for the
coordinate partial derivatives evaluates on `(X i, X j)` to `C (W i j - W j i)`. -/
theorem starPoissonBracket_multivarExpStarCoeffs_mvPolynomial_X {ι : Type*} [Fintype ι]
    (W : Matrix ι ι R) (i j : ι) :
    starPoissonBracket (multivarExpStarCoeffs (pderiv (R := R) (σ := ι)) W) (X i) (X j) =
      C (W i j - W j i) := by
  rw [starPoissonBracket_multivarExpStarCoeffs]
  simp_rw [sub_smul, Finset.sum_sub_distrib, mvPolynomial_doubleSum_pderiv_X]
  have hswap : (∑ a : ι, ∑ b : ι, W b a • (pderiv (R := R) a (X i) * pderiv b (X j))) =
      C (W j i) := mvPolynomial_doubleSum_pderiv_X Wᵀ i j
  rw [hswap, ← map_sub]

/-- On `MvPolynomial (Fin 2) R`, the semiclassical Poisson bracket of `multivarExpStarCoeffs` for
the coordinate partial derivatives evaluates on `(X 0, X 1)` to `C (W 0 1 - W 1 0)`. -/
theorem starPoissonBracket_multivarExpStarCoeffs_mvPolynomial (W : Matrix (Fin 2) (Fin 2) R) :
    starPoissonBracket (multivarExpStarCoeffs (pderiv (R := R) (σ := Fin 2)) W) (X 0) (X 1) =
      C (W 0 1 - W 1 0) :=
  starPoissonBracket_multivarExpStarCoeffs_mvPolynomial_X W 0 1

private theorem coeff_one_multivarStarCEquiv_constLinear {P ι : Type*} [CommRing P] [Algebra R P]
    [Fintype ι] (D : ι → Derivation R P P) (hD : ∀ i j : ι, ∀ a : P, D i (D j a) = D j (D i a))
    (W A : Matrix ι ι R) [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D W))]
    [Fact (IsStarProductCoeffs (multivarExpStarCoeffs D (W + A + Aᵀ)))] (p : P) :
    (multivarStarCEquiv D hD W A (constLinear (multivarExpStarCoeffs D W) p)).coeff 1 =
      ∑ i : ι, ∑ j : ι, A i j • D i (D j p) := by
  have ha1 : antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [multivarStarCEquiv_apply, coeff_multivarStarTransition, ha1, sum_pair (by decide)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, pow_one, one_smul,
    coeff_constLinear, one_ne_zero, ↓reduceIte, Nat.factorial_zero, pow_zero, map_zero,
    smul_zero, add_zero, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    Derivation.coeFn_coe]

/-- When `W 0 1 ≠ W 1 0` and `A 0 1 + A 1 0 ≠ 0`, `FormalStarSeries (multivarExpStarCoeffs ...)`
on `MvPolynomial (Fin 2) R` is noncommutative on `(X 0, X 1)` and `multivarStarCEquiv` maps
`constLinear _ (X 0 * X 1)` away from `constLinear _ (X 0 * X 1)`. -/
theorem multivarStarCEquiv_mvPolynomial_nonComm_ne_mul {W A : Matrix (Fin 2) (Fin 2) R}
    (hW : W 0 1 ≠ W 1 0) (hA : A 0 1 + A 1 0 ≠ 0) :
    let D : Fin 2 → Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) := pderiv
    let c := multivarExpStarCoeffs D W
    let c' := multivarExpStarCoeffs D (W + A + Aᵀ)
    constLinear c (X 0) * constLinear c (X 1) ≠
      constLinear c (X 1) * constLinear c (X 0) ∧
    multivarStarCEquiv D MvPolynomial.pderiv_comm W A (constLinear c (X 0 * X 1)) ≠
      constLinear c' (X 0 * X 1) := by
  intro D c c'
  refine ⟨fun h ↦ hW ?_, fun h ↦ hA ?_⟩
  · have h1 := congrArg (coeff 1) h
    rw [coeff_constLinear_mul_constLinear, coeff_constLinear_mul_constLinear, ← sub_eq_zero,
      ← starPoissonBracket_apply, starPoissonBracket_multivarExpStarCoeffs_mvPolynomial] at h1
    exact sub_eq_zero.mp (MvPolynomial.C_injective (R := R) (σ := Fin 2)
      (h1.trans (map_zero C).symm))
  · have h1 := congrArg (coeff 1) h
    dsimp only [c'] at h1
    rw [coeff_one_multivarStarCEquiv_constLinear] at h1
    simp only [coeff_constLinear, one_ne_zero, ↓reduceIte, Fin.sum_univ_two] at h1
    have hp : ∀ i j : Fin 2, D i (D j (X 0 * X 1 : MvPolynomial (Fin 2) R)) =
        if i = j then 0 else 1 := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [D]
    simp only [hp, ↓reduceIte, zero_ne_one, one_ne_zero, Algebra.smul_def, mul_one,
      MvPolynomial.algebraMap_eq, mul_zero, zero_add, add_zero, ← map_add] at h1
    exact MvPolynomial.C_injective (R := R) (σ := Fin 2) (h1.trans (map_zero C).symm)

/-- For any finite type `ι` and matrix `A` with `A + Aᵀ ≠ 0`, `multivarStarCEquiv` on
`MvPolynomial ι R` acts nontrivially on some quadratic monomial `constLinear _ (X i * X j)`. -/
theorem multivarStarCEquiv_mvPolynomial_ne_constLinear {ι : Type*} [Fintype ι]
    {W A : Matrix ι ι R} (hA : A + Aᵀ ≠ 0) :
    let D : ι → Derivation R (MvPolynomial ι R) (MvPolynomial ι R) := pderiv
    let c := multivarExpStarCoeffs D W
    let c' := multivarExpStarCoeffs D (W + A + Aᵀ)
    ∃ i j : ι, multivarStarCEquiv D MvPolynomial.pderiv_comm W A (constLinear c (X i * X j)) ≠
      constLinear c' (X i * X j) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j : ι, (A + Aᵀ) i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext hall)
  refine ⟨i, j, fun h ↦ hij ?_⟩
  have h1 := congrArg (coeff 1) h
  rw [coeff_one_multivarStarCEquiv_constLinear] at h1
  simp only [coeff_constLinear, one_ne_zero, ↓reduceIte] at h1
  have hp : ∀ a b : ι, (pderiv (R := R) a) (pderiv b (X i * X j)) =
      pderiv a (X i) * pderiv b (X j) + pderiv b (X i) * pderiv a (X j) := fun a b ↦ by
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply]; split_ifs <;> simp [add_comm]
  have hsum : (∑ a : ι, ∑ b : ι, A a b • (pderiv (R := R) a) (pderiv b (X i * X j))) =
      C ((A + Aᵀ) i j) := by
    simp only [hp, smul_add, sum_add_distrib]
    have h2 : (∑ a : ι, ∑ b : ι, A a b • (pderiv (R := R) b (X i) * pderiv a (X j))) =
        C (A j i) := by
      simp_rw [mul_comm (pderiv _ (X i))]; exact mvPolynomial_doubleSum_pderiv_X A j i
    rw [mvPolynomial_doubleSum_pderiv_X A i j, h2, ← map_add, Matrix.add_apply,
      Matrix.transpose_apply]
  rw [hsum] at h1
  exact MvPolynomial.C_injective (R := R) (σ := ι) (h1.trans (map_zero C).symm)

end MultivarMvPolynomialWitnesses

end FormalStarSeries

end
