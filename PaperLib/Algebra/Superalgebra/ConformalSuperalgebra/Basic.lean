module

public import PaperLib.Algebra.Superalgebra.ConformalSuperalgebra.Defs

/-!
# Basic Properties, Functoriality, Reflection Identities, and Conformal Supercommutators

Foundational structural results for conformal superalgebras over arbitrary commutative rings `R`:

1. **Extensionality, functoriality, and generator reduction**: homogeneous extensionality
   `conformalMap_ext_of_mem`, parity preservation of `conformalNegSub`, intertwining functoriality
   along `R[X]`-linear maps, `partialOp` shift formulas under `IsConformalSesquilinear`, and
   `R[X]`-generator-span criteria (`isEvenConformal_of_span`, `isCommutativeConformal_of_span`,
   `isSkewSymmConformal_of_span`, `isAssociativeConformal_of_span`, `isJacobiConformal_of_span`).
2. **Associative and commutative associative reflection identities**: `-∂ - λ` and `-∂ - μ`
   reflection identities (`IsAssociativeConformalSuperalgebra.assoc_neg_sub_right`,
   `assoc_neg_sub_left`, `assoc_neg_sub_both`) and Koszul left-commutativity
   (`IsCommAssocConformalSuperalgebra.left_comm`).
3. **Left-symmetric conformal superalgebras and the conformal supercommutator**: passage from
   associative to left-symmetric conformal superalgebras, the conformal supercommutator bracket
   `conformalCommBracket`, and the induced Lie conformal superalgebra structure
   `IsLeftSymmetricConformal.isLieConformalSuperalgebra_conformalCommBracket`.

## Main definitions

- `PaperLib.ConformalSuperalgebra.conformalCommBracket`: the conformal supercommutator bracket
  `[a_λ b] = a *_λ b - (-1)^{ij} b *_{-∂ - λ} a`.

## Main results

- `PaperLib.ConformalSuperalgebra.conformalMap_ext_of_mem`,
  `PaperLib.ConformalSuperalgebra.conformalCoeff_conformalNegSub_mem`,
  `PaperLib.ConformalSuperalgebra.conformalSubst_lTensor_hom`,
  `PaperLib.ConformalSuperalgebra.conformalNegSub_lTensor_hom`,
  `PaperLib.ConformalSuperalgebra.conformalRight_lTensor_hom`,
  `PaperLib.ConformalSuperalgebra.conformalLeft_lTensor_hom`.
- `PaperLib.ConformalSuperalgebra.isEvenConformal_of_span`,
  `PaperLib.ConformalSuperalgebra.isCommutativeConformal_of_span`,
  `PaperLib.ConformalSuperalgebra.isSkewSymmConformal_of_span`,
  `PaperLib.ConformalSuperalgebra.isAssociativeConformal_of_span`,
  `PaperLib.ConformalSuperalgebra.isJacobiConformal_of_span`.
- `PaperLib.ConformalSuperalgebra.IsAssociativeConformalSuperalgebra.assoc_swap`,
  `PaperLib.ConformalSuperalgebra.IsAssociativeConformalSuperalgebra.assoc_neg_sub_right`,
  `PaperLib.ConformalSuperalgebra.IsAssociativeConformalSuperalgebra.assoc_neg_sub_left`,
  `PaperLib.ConformalSuperalgebra.IsAssociativeConformalSuperalgebra.assoc_neg_sub_both`,
  `PaperLib.ConformalSuperalgebra.IsCommAssocConformalSuperalgebra.left_comm`.
- `PaperLib.ConformalSuperalgebra.IsAssociativeConformalSuperalgebra.isLeftSymmetricConformal`.
- `IsLeftSymmetricConformal.isLieConformalSuperalgebra_conformalCommBracket`,
  `IsAssociativeConformalSuperalgebra.isLieConformalSuperalgebra_conformalCommBracket`
  (in `PaperLib.ConformalSuperalgebra`).

## References

- V. G. Kac, *Vertex Algebras for Beginners*, AMS University Lecture Series 10, 1998,
  DOI `10.1090/ulect/010`.
- A. D'Andrea and V. G. Kac, *Structure theory of finite conformal algebras*, Selecta Math. (N.S.)
  4 (1998), 377–418, DOI `10.1007/s000290050036`.
- D. Fattori and V. G. Kac, *Classification of finite simple Lie conformal superalgebras*, J.
  Algebra 258 (2002), 23–59, DOI `10.1016/s0021-8693(02)00504-5`.
-/

public section
noncomputable section

open scoped TensorProduct
open Polynomial

namespace PaperLib.ConformalSuperalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma eq_of_sub_add_add_sub_eq_zero {G : Type*} [AddCommGroup G] {a b e₁ e₂ e₃ : G}
    (h₁ : e₁ = 0) (h₂ : e₂ = 0) (h₃ : e₃ = 0) (h : (a - b) + e₁ + e₂ - e₃ = 0) : a = b := by
  rw [h₁, h₂, h₃, add_zero, add_zero, sub_zero] at h; exact eq_of_sub_eq_zero h

private lemma conformalAct_C_apply {R L σ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Module R[X] L] [IsScalarTower R R[X] L] (r : R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalAct (MvPolynomial.C r) z = r • z := by
  rw [conformalAct_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]; rfl

private lemma rx_smul_induction {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Module R[X] L] [IsScalarTower R R[X] L] {P : L → Prop} (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) (x : L), P x → P (r • x))
    (hpart : ∀ x : L, P x → P (partialOp R L x)) {x : L} (hx : P x) (p : R[X]) :
    P (p • x) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [add_smul]; exact hadd _ _ h₁ h₂
  | monomial n r =>
    have hpow : ∀ m : ℕ, P (((Polynomial.X : R[X]) ^ m) • x) := fun m ↦ by
      induction m with
      | zero => simpa using hx
      | succ m ihm => rw [pow_succ', mul_smul, ← partialOp_apply]; exact hpart _ ihm
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
      algebraMap_smul]
    exact hsmul r _ (hpow n)

/-! ### Extensionality, functoriality, and generator reduction -/

section Ext
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [AddCommGroup M] [Module R M]

/-- Two `R`-bilinear conformal maps out of a `ZMod 2`-graded `R[X]`-module `(L, ℒ)` coincide when
they agree on all pairs of homogeneous elements. -/
theorem conformalMap_ext_of_mem (ℒ : ZMod 2 → Submodule R[X] L) [DirectSum.Decomposition ℒ]
    {op₁ op₂ : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] M)}
    (h : ∀ (i j : ZMod 2), ∀ a ∈ ℒ i, ∀ b ∈ ℒ j, op₁ a b = op₂ a b) : op₁ = op₂ := by
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  rw [← Superalgebra.proj_zero_add_proj_one ℒ a, ← Superalgebra.proj_zero_add_proj_one ℒ b]
  simp only [map_add, LinearMap.add_apply]
  rw [h 0 0 _ (Superalgebra.proj_mem ℒ 0 a) _ (Superalgebra.proj_mem ℒ 0 b),
    h 0 1 _ (Superalgebra.proj_mem ℒ 0 a) _ (Superalgebra.proj_mem ℒ 1 b),
    h 1 0 _ (Superalgebra.proj_mem ℒ 1 a) _ (Superalgebra.proj_mem ℒ 0 b),
    h 1 1 _ (Superalgebra.proj_mem ℒ 1 a) _ (Superalgebra.proj_mem ℒ 1 b)]

end Ext

section NegSubMem
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

private lemma conformalCoeff_conformalNegSub_X_pow_tmul_mem {ℒ : ZMod 2 → Submodule R[X] L}
    {k : ZMod 2} {a : L} (ha : a ∈ ℒ k) (m : ℕ) :
    ∀ n : ℕ, conformalCoeff n (conformalNegSub (((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] a)) ∈ ℒ k := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, conformalNegSub_one_tmul, ← pow_zero (Polynomial.X : R[X]),
      conformalCoeff_X_pow_tmul]
    split_ifs
    · exact ha
    · exact zero_mem _
  | succ m ih =>
    intro n
    have hpow : ((Polynomial.X : R[X]) ^ (m + 1)) ⊗ₜ[R] a =
        (Polynomial.X : R[X]) • (((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, pow_succ']
    rw [hpow, conformalNegSub_smul_X, map_sub, map_neg, conformalCoeff_partialPoly, partialOp_apply]
    refine sub_mem (neg_mem (Submodule.smul_mem _ _ (ih n))) ?_
    cases n with
    | zero => rw [conformalCoeff_zero_X_smul]; exact zero_mem _
    | succ n => rw [conformalCoeff_succ_X_smul]; exact ih n

/-- `conformalNegSub` preserves coefficient membership in any `R[X]`-submodule `ℒ k`. -/
theorem conformalCoeff_conformalNegSub_mem {ℒ : ZMod 2 → Submodule R[X] L} {k : ZMod 2}
    {F : R[X] ⊗[R] L} (hF : ∀ n : ℕ, conformalCoeff n F ∈ ℒ k) (n : ℕ) :
    conformalCoeff n (conformalNegSub F) ∈ ℒ k := by
  rcases exists_conformal_eq_sum F with ⟨N, hsum⟩
  have hF' : conformalCoeff n (conformalNegSub F) =
      conformalCoeff n (conformalNegSub
        (∑ m ∈ Finset.range N, ((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] conformalCoeff m F)) :=
    congrArg (fun G ↦ conformalCoeff n (conformalNegSub G)) hsum
  rw [hF', map_sum, map_sum]
  exact sum_mem fun m _ ↦ conformalCoeff_conformalNegSub_X_pow_tmul_mem (hF m) m n

end NegSubMem

private lemma lTensor_smul_mvPolynomial {R L M : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup M] [Module R M] {σ : Type*} (f : L →ₗ[R] M)
    (p : MvPolynomial σ R) (z : MvPolynomial σ R ⊗[R] L) :
    LinearMap.lTensor (MvPolynomial σ R) f (p • z) =
      p • LinearMap.lTensor (MvPolynomial σ R) f z :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

private lemma lTensor_smul_poly {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (f : L →ₗ[R] M) (p : R[X]) (G : R[X] ⊗[R] L) :
    LinearMap.lTensor R[X] f (p • G) = p • LinearMap.lTensor R[X] f G :=
  TensorProduct.inductionOn G (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])

section Intertwining
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L] [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

private lemma lTensor_partialPoly_hom (f : L →ₗ[R[X]] M) (G : R[X] ⊗[R] L) :
    LinearMap.lTensor R[X] (f.restrictScalars R) (partialPoly G) =
      partialPoly (LinearMap.lTensor R[X] (f.restrictScalars R) G) :=
  TensorProduct.inductionOn G (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp [hx, hy])

private lemma conformalAct_lTensor_hom {σ : Type*} (f : L →ₗ[R[X]] M)
    (P : MvPolynomial (Option σ) R) (z : MvPolynomial σ R ⊗[R] L) :
    conformalAct P (LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) z) =
      LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) (conformalAct P z) := by
  have hX : ∀ (o : Option σ) (w : MvPolynomial σ R ⊗[R] L),
      conformalAct (MvPolynomial.X o)
          (LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) w) =
        LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R)
          (conformalAct (MvPolynomial.X o) w) := fun o w ↦
    TensorProduct.inductionOn w (fun _ _ ↦ by cases o <;> simp) (fun _ _ hx hy ↦ by simp [hx, hy])
  induction P using MvPolynomial.induction_on generalizing z with
  | C r => rw [conformalAct_C_apply, conformalAct_C_apply, map_smul]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X Q o ih =>
    rw [map_mul, mul_apply_eq_comp, hX, ih, ← mul_apply_eq_comp (conformalAct Q), ← map_mul]

/-- `conformalSubst s` commutes with `LinearMap.lTensor` along any `R[X]`-linear map `f`. -/
theorem conformalSubst_lTensor_hom {σ : Type*} (s : MvPolynomial (Option σ) R) (f : L →ₗ[R[X]] M)
    (F : R[X] ⊗[R] L) :
    conformalSubst s (LinearMap.lTensor R[X] (f.restrictScalars R) F) =
      LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) (conformalSubst s F) :=
  TensorProduct.inductionOn F (fun _ _ ↦ by simp [← conformalAct_lTensor_hom])
    (fun _ _ hx hy ↦ by simp [hx, hy])

/-- `conformalNegSub` commutes with `LinearMap.lTensor` along any `R[X]`-linear map `f`. -/
theorem conformalNegSub_lTensor_hom (f : L →ₗ[R[X]] M) (F : R[X] ⊗[R] L) :
    conformalNegSub (LinearMap.lTensor R[X] (f.restrictScalars R) F) =
      LinearMap.lTensor R[X] (f.restrictScalars R) (conformalNegSub F) := by
  have hpow : ∀ (m : ℕ) (a : L),
      conformalNegSub (LinearMap.lTensor R[X] (f.restrictScalars R)
        (((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] a)) =
      LinearMap.lTensor R[X] (f.restrictScalars R)
        (conformalNegSub (((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] a)) := by
    intro m a; induction m with
    | zero => simp
    | succ m ihm =>
      simp only [LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars] at ihm ⊢
      have hM : ((Polynomial.X : R[X]) ^ (m + 1)) ⊗ₜ[R] f a =
          (Polynomial.X : R[X]) • (((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] f a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, pow_succ']
      have hL : ((Polynomial.X : R[X]) ^ (m + 1)) ⊗ₜ[R] a =
          (Polynomial.X : R[X]) • (((Polynomial.X : R[X]) ^ m) ⊗ₜ[R] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, pow_succ']
      rw [hM, hL, conformalNegSub_smul_X, conformalNegSub_smul_X, map_sub, map_neg, ihm,
        ← lTensor_partialPoly_hom, lTensor_smul_poly]
  rcases exists_conformal_eq_sum F with ⟨N, hsum⟩
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, hpow]

/-- Intertwining of `conformalRight` along an `R[X]`-linear homomorphism of conformal maps. -/
theorem conformalRight_lTensor_hom {σ : Type*} {opL : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    {opM : M →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (f : L →ₗ[R[X]] M)
    (hf : ∀ a b : L, LinearMap.lTensor R[X] (f.restrictScalars R) (opL a b) = opM (f a) (f b))
    (s : MvPolynomial (Option σ) R) (a : L) (B : MvPolynomial σ R ⊗[R] L) :
    LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) (conformalRight opL s a B) =
      conformalRight opM s (f a)
        (LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) B) :=
  TensorProduct.inductionOn B
    (fun p w ↦ by
      simp only [conformalRight_tmul, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars]
      rw [lTensor_smul_mvPolynomial, ← conformalSubst_lTensor_hom, hf])
    (fun _ _ hx hy ↦ by simp [hx, hy])

/-- Intertwining of `conformalLeft` along an `R[X]`-linear homomorphism of conformal maps. -/
theorem conformalLeft_lTensor_hom {σ : Type*} {opL : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    {opM : M →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (f : L →ₗ[R[X]] M)
    (hf : ∀ a b : L, LinearMap.lTensor R[X] (f.restrictScalars R) (opL a b) = opM (f a) (f b))
    (s : MvPolynomial (Option σ) R) (A : MvPolynomial σ R ⊗[R] L) (c : L) :
    LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) (conformalLeft opL s A c) =
      conformalLeft opM s (LinearMap.lTensor (MvPolynomial σ R) (f.restrictScalars R) A) (f c) :=
  TensorProduct.inductionOn A
    (fun p u ↦ by
      simp only [conformalLeft_tmul, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars]
      rw [lTensor_smul_mvPolynomial, ← conformalSubst_lTensor_hom, hf])
    (fun _ _ hx hy ↦ by simp [hx, hy])

end Intertwining

section GeneratorReduction
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Right `partialOp` shift under `conformalNegSub` for a sesquilinear conformal map. -/
theorem IsConformalSesquilinear.conformalNegSub_partialOp_right
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op) (b a : L) :
    conformalNegSub (op b (partialOp R L a)) =
      -((Polynomial.X : R[X]) • conformalNegSub (op b a)) := by
  rw [h.partialOp_right, map_add, conformalNegSub_partialPoly, conformalNegSub_smul_X]; abel

/-- Left `partialOp` shift under `conformalNegSub` for a sesquilinear conformal map. -/
theorem IsConformalSesquilinear.conformalNegSub_partialOp_left
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op) (b a : L) :
    conformalNegSub (op (partialOp R L b) a) =
      partialPoly (conformalNegSub (op b a)) +
        (Polynomial.X : R[X]) • conformalNegSub (op b a) := by
  rw [h.partialOp_left, map_neg, conformalNegSub_smul_X]; abel

/-- Left `partialOp` shift in the outer argument of `conformalRight`. -/
theorem IsConformalSesquilinear.conformalRight_partialOp_left {σ : Type*}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (u : MvPolynomial (Option σ) R) (a : L) (B : MvPolynomial σ R ⊗[R] L) :
    conformalRight op u (partialOp R L a) B = -conformalAct u (conformalRight op u a B) :=
  TensorProduct.inductionOn B
    (fun p w ↦ by
      rw [conformalRight_tmul, h.partialOp_left, map_neg, conformalSubst_smul_poly,
        Polynomial.aeval_X, smul_neg, ← conformalAct_smul_mvPolynomial, conformalRight_tmul])
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]; abel)

/-- Inner-left `partialOp` shift inside `conformalRight op u a (conformalSubst s (op b c))`. -/
theorem IsConformalSesquilinear.conformalRight_conformalSubst_partialOp_left {σ : Type*}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (u s : MvPolynomial (Option σ) R) (a b c : L) :
    conformalRight op u a (conformalSubst s (op (partialOp R L b) c)) =
      -conformalAct (MvPolynomial.aeval
          (fun o ↦ o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i))) s)
        (conformalRight op u a (conformalSubst s (op b c))) := by
  have hψ : ∀ y : L, ((conformalSubst u).comp (op a)) (partialOp R L y) =
      conformalAct (MvPolynomial.X none + u) (((conformalSubst u).comp (op a)) y) := fun y ↦ by
    simp only [LinearMap.comp_apply, h.partialOp_right a y, map_add, conformalSubst_partialPoly,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.add_apply]
  rw [h.partialOp_left, map_neg, conformalSubst_smul_poly, Polynomial.aeval_X, map_neg,
    conformalRight_def, conformalExtend_conformalAct hψ, ← conformalRight_def]

/-- Inner-right `partialOp` shift inside `conformalRight op u a (conformalSubst s (op b c))`. -/
theorem IsConformalSesquilinear.conformalRight_conformalSubst_partialOp_right {σ : Type*}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (u s : MvPolynomial (Option σ) R) (a b c : L) :
    conformalRight op u a (conformalSubst s (op b (partialOp R L c))) =
      conformalAct (MvPolynomial.X none + u + MvPolynomial.aeval
          (fun o ↦ o.elim (MvPolynomial.X none + u) (fun i ↦ MvPolynomial.X (some i))) s)
        (conformalRight op u a (conformalSubst s (op b c))) := by
  have hψ : ∀ y : L, ((conformalSubst u).comp (op a)) (partialOp R L y) =
      conformalAct (MvPolynomial.X none + u) (((conformalSubst u).comp (op a)) y) := fun y ↦ by
    simp only [LinearMap.comp_apply, h.partialOp_right a y, map_add, conformalSubst_partialPoly,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.add_apply]
  rw [h.partialOp_right, map_add, conformalSubst_partialPoly, conformalSubst_smul_poly,
    Polynomial.aeval_X, ← LinearMap.add_apply, ← map_add, conformalRight_def,
    conformalExtend_conformalAct hψ, map_add, MvPolynomial.aeval_X, Option.elim_none,
    ← conformalRight_def]

/-- Right `partialOp` shift in the outer argument of `conformalLeft`. -/
theorem IsConformalSesquilinear.conformalLeft_partialOp_right {σ : Type*}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (t : MvPolynomial (Option σ) R) (A : MvPolynomial σ R ⊗[R] L) (c : L) :
    conformalLeft op t A (partialOp R L c) =
      conformalAct (MvPolynomial.X none + t) (conformalLeft op t A c) :=
  TensorProduct.inductionOn A
    (fun p u ↦ by
      rw [conformalLeft_tmul, h.partialOp_right, map_add, conformalSubst_partialPoly,
        conformalSubst_smul_poly, Polynomial.aeval_X, ← LinearMap.add_apply, ← map_add,
        ← conformalAct_smul_mvPolynomial, conformalLeft_tmul])
    (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])

/-- Inner-left `partialOp` shift inside `conformalLeft op t (conformalSubst s (op a b)) c`. -/
theorem IsConformalSesquilinear.conformalLeft_conformalSubst_partialOp_left {σ : Type*}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (t s : MvPolynomial (Option σ) R) (a b c : L) :
    conformalLeft op t (conformalSubst s (op (partialOp R L a) b)) c =
      -conformalAct (MvPolynomial.aeval (fun o ↦ o.elim (-t) (fun i ↦ MvPolynomial.X (some i))) s)
        (conformalLeft op t (conformalSubst s (op a b)) c) := by
  have hψ : ∀ x : L, ((conformalSubst t).comp (op.flip c)) (partialOp R L x) =
      conformalAct (-t) (((conformalSubst t).comp (op.flip c)) x) := fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, h.partialOp_left x c, map_neg,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.neg_apply]
  rw [h.partialOp_left, map_neg, conformalSubst_smul_poly, Polynomial.aeval_X, map_neg,
    LinearMap.neg_apply, conformalLeft_def, conformalExtend_conformalAct hψ, ← conformalLeft_def]

/-- Inner-right `partialOp` shift inside `conformalLeft op t (conformalSubst s (op a b)) c`. -/
theorem IsConformalSesquilinear.conformalLeft_conformalSubst_partialOp_right {σ : Type*}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsConformalSesquilinear R op)
    (t s : MvPolynomial (Option σ) R) (a b c : L) :
    conformalLeft op t (conformalSubst s (op a (partialOp R L b))) c =
      conformalAct (-t +
          MvPolynomial.aeval (fun o ↦ o.elim (-t) (fun i ↦ MvPolynomial.X (some i))) s)
        (conformalLeft op t (conformalSubst s (op a b)) c) := by
  have hψ : ∀ x : L, ((conformalSubst t).comp (op.flip c)) (partialOp R L x) =
      conformalAct (-t) (((conformalSubst t).comp (op.flip c)) x) := fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, h.partialOp_left x c, map_neg,
      conformalSubst_smul_poly, Polynomial.aeval_X, LinearMap.neg_apply]
  rw [h.partialOp_right, map_add, conformalSubst_partialPoly, conformalSubst_smul_poly,
    Polynomial.aeval_X, ← LinearMap.add_apply, ← map_add, conformalLeft_def,
    conformalExtend_conformalAct hψ, map_add, MvPolynomial.aeval_X, Option.elim_none,
    ← conformalLeft_def]

private lemma span_mem_induction {ℒ : ZMod 2 → Submodule R[X] L} {S : ZMod 2 → Set L}
    (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i)) {i : ZMod 2} {P : L → Prop}
    (hmem : ∀ s ∈ S i, P s) (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) (x : L), P x → P (r • x))
    (hpart : ∀ x : L, P x → P (partialOp R L x)) {a : L} (ha : a ∈ ℒ i) : P a :=
  Submodule.span_induction (p := fun x _ ↦ P x) (fun s hs ↦ hmem s hs) hzero
    (fun x y _ _ hx hy ↦ hadd x y hx hy)
    (fun p _ _ hx ↦ rx_smul_induction hadd hsmul hpart hx p) (hspan i ha)

private lemma trilinear_eq_of_span {V : Type*} [AddCommGroup V] [Module R V]
    {ℒ : ZMod 2 → Submodule R[X] L} {S : ZMod 2 → Set L}
    (hspan : ∀ p, ℒ p ≤ Submodule.span R[X] (S p))
    (F G : L →ₗ[R] L →ₗ[R] L →ₗ[R] V) {i j k : ZMod 2}
    (hgen : ∀ a ∈ S i, ∀ b ∈ S j, ∀ c ∈ S k, F a b c = G a b c)
    (hpa : ∀ a b c : L, F a b c = G a b c → F (partialOp R L a) b c = G (partialOp R L a) b c)
    (hpb : ∀ a b c : L, F a b c = G a b c → F a (partialOp R L b) c = G a (partialOp R L b) c)
    (hpc : ∀ a b c : L, F a b c = G a b c → F a b (partialOp R L c) = G a b (partialOp R L c))
    {a b c : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (hc : c ∈ ℒ k) :
    F a b c = G a b c :=
  span_mem_induction hspan
    (fun sa hsa ↦ span_mem_induction hspan
      (fun sb hsb ↦ span_mem_induction hspan (fun sc hsc ↦ hgen sa hsa sb hsb sc hsc)
        (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
        (fun x hx ↦ hpc sa sb x hx) hc)
      (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
      (fun x hx ↦ hpb sa x c hx) hb)
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (fun x hx ↦ hpa x b c hx) ha

/-- Generator-span criterion for `IsEvenConformal` under `IsConformalSesquilinear`. -/
theorem isEvenConformal_of_span {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (hsesq : IsConformalSesquilinear R op)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i))
    (hgen : ∀ (i j : ZMod 2), ∀ a ∈ S i, ∀ b ∈ S j,
      ∀ n : ℕ, conformalCoeff n (op a b) ∈ ℒ (i + j)) :
    IsEvenConformal ℒ op := by
  rw [isEvenConformal_iff]; intro i j a b ha hb
  refine span_mem_induction hspan
    (fun s hs ↦ span_mem_induction hspan (fun t ht n ↦ hgen i j s hs t ht n) (fun _ ↦ by simp)
      (fun _ _ hx hy n ↦ by rw [map_add, map_add]; exact add_mem (hx n) (hy n))
      (fun r _ hx n ↦ by
        rw [map_smul, map_smul, ← algebraMap_smul R[X]]; exact Submodule.smul_mem _ _ (hx n))
      (fun _ hx n ↦ by
        rw [hsesq.partialOp_right, map_add, conformalCoeff_partialPoly, partialOp_apply]
        refine add_mem (Submodule.smul_mem _ _ (hx n)) ?_
        cases n with
        | zero => rw [conformalCoeff_zero_X_smul]; exact zero_mem _
        | succ m => rw [conformalCoeff_succ_X_smul]; exact hx m) hb)
    (fun _ ↦ by simp)
    (fun _ _ hx hy n ↦ by rw [map_add, LinearMap.add_apply, map_add]; exact add_mem (hx n) (hy n))
    (fun r _ hx n ↦ by
      rw [map_smul, LinearMap.smul_apply, map_smul, ← algebraMap_smul R[X]]
      exact Submodule.smul_mem _ _ (hx n))
    (fun _ hx n ↦ by
      rw [hsesq.partialOp_left, map_neg]; refine neg_mem ?_
      cases n with
      | zero => rw [conformalCoeff_zero_X_smul]; exact zero_mem _
      | succ m => rw [conformalCoeff_succ_X_smul]; exact hx m) ha

private lemma bilinear_sign_negSub_of_span {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (hsesq : IsConformalSesquilinear R op)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i)) (u : ℤˣ) {i j : ZMod 2}
    (hgen : ∀ a ∈ S i, ∀ b ∈ S j, op a b = u • conformalNegSub (op b a))
    {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) : op a b = u • conformalNegSub (op b a) :=
  span_mem_induction hspan
    (fun s hs ↦ span_mem_induction hspan (fun t ht ↦ hgen s hs t ht) (by simp)
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hx, hy])
      (fun r _ hx ↦ by simp only [map_smul, LinearMap.smul_apply, hx, smul_comm r u])
      (fun _ hx ↦ by
        rw [hsesq.partialOp_right, hsesq.conformalNegSub_partialOp_left, smul_add, hx]
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [smul_neg]) hb)
    (by simp) (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hx, hy])
    (fun r _ hx ↦ by simp only [map_smul, LinearMap.smul_apply, hx, smul_comm r u])
    (fun _ hx ↦ by
      rw [hsesq.partialOp_left, hsesq.conformalNegSub_partialOp_right, smul_neg, hx]
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [smul_neg]) ha

/-- Generator-span criterion for `IsCommutativeConformal` under `IsConformalSesquilinear`. -/
theorem isCommutativeConformal_of_span {ℒ : ZMod 2 → Submodule R[X] L}
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (hsesq : IsConformalSesquilinear R op)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i))
    (hgen : ∀ (i j : ZMod 2), ∀ a ∈ S i, ∀ b ∈ S j,
      op a b = Superalgebra.koszulSign i j • conformalNegSub (op b a)) :
    IsCommutativeConformal ℒ op :=
  isCommutativeConformal_iff.mpr fun i j _ _ ha hb ↦
    bilinear_sign_negSub_of_span hsesq hspan (Superalgebra.koszulSign i j) (hgen i j) ha hb

/-- Generator-span criterion for `IsSkewSymmConformal` under `IsConformalSesquilinear`. -/
theorem isSkewSymmConformal_of_span {ℒ : ZMod 2 → Submodule R[X] L}
    {br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (hsesq : IsConformalSesquilinear R br)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i))
    (hgen : ∀ (i j : ZMod 2), ∀ a ∈ S i, ∀ b ∈ S j,
      br a b = -(Superalgebra.koszulSign i j • conformalNegSub (br b a))) :
    IsSkewSymmConformal ℒ br :=
  isSkewSymmConformal_iff.mpr fun i j a b ha hb ↦ by
    simpa only [Units.neg_smul] using bilinear_sign_negSub_of_span hsesq hspan
      (-Superalgebra.koszulSign i j)
      (fun s hs t ht ↦ by rw [Units.neg_smul]; exact hgen i j s hs t ht) ha hb

private def conformalRightTrilinear (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (u s : MvPolynomial (Option (Fin 2)) R) :
    L →ₗ[R] L →ₗ[R] L →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] L) :=
  LinearMap.mk₂ R (fun a b ↦ (conformalRight op u a).comp ((conformalSubst s).comp (op b)))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

private def conformalLeftTrilinear (op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (t s : MvPolynomial (Option (Fin 2)) R) :
    L →ₗ[R] L →ₗ[R] L →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] L) :=
  LinearMap.mk₂ R (fun a b ↦ conformalLeft op t (conformalSubst s (op a b)))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Generator-span criterion for `IsAssociativeConformal` under `IsConformalSesquilinear`. -/
theorem isAssociativeConformal_of_span (ℒ : ZMod 2 → Submodule R[X] L) [DirectSum.Decomposition ℒ]
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (hsesq : IsConformalSesquilinear R op)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i))
    (hgen : ∀ (i j k : ZMod 2), ∀ a ∈ S i, ∀ b ∈ S j, ∀ c ∈ S k,
      conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
        conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c) :
    IsAssociativeConformal R op := by
  let F := conformalRightTrilinear op (MvPolynomial.X (some 0)) (MvPolynomial.X (some 1))
  let G := conformalLeftTrilinear op
    (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) (MvPolynomial.X (some 0))
  have hF : ∀ x y z : L, F x y z =
      conformalRight op (MvPolynomial.X (some 0)) x
        (conformalSubst (MvPolynomial.X (some 1)) (op y z)) := fun _ _ _ ↦ rfl
  have hG : ∀ x y z : L, G x y z =
      conformalLeft op (MvPolynomial.X (some 0) + MvPolynomial.X (some 1))
        (conformalSubst (MvPolynomial.X (some 0)) (op x y)) z := fun _ _ _ ↦ rfl
  have hhom : ∀ {i j k : ZMod 2} {a b c : L}, a ∈ ℒ i → b ∈ ℒ j → c ∈ ℒ k → F a b c = G a b c :=
    fun {i j k a b c} ha hb hc ↦ trilinear_eq_of_span hspan F G (hgen i j k)
      (fun x y z h ↦ by
        rw [hF, hG] at h ⊢
        rw [hsesq.conformalRight_partialOp_left, hsesq.conformalLeft_conformalSubst_partialOp_left,
          MvPolynomial.aeval_X, Option.elim_some, h])
      (fun x y z h ↦ by
        rw [hF, hG] at h ⊢
        rw [hsesq.conformalRight_conformalSubst_partialOp_left,
          hsesq.conformalLeft_conformalSubst_partialOp_right, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X, Option.elim_some, Option.elim_some, h]
        have hsub : -(MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)) :
              MvPolynomial (Option (Fin 2)) R) + MvPolynomial.X (some (0 : Fin 2)) =
            -MvPolynomial.X (some (1 : Fin 2)) := by abel
        rw [hsub, map_neg, LinearMap.neg_apply])
      (fun x y z h ↦ by
        rw [hF, hG] at h ⊢
        rw [hsesq.conformalRight_conformalSubst_partialOp_right,
          hsesq.conformalLeft_partialOp_right, MvPolynomial.aeval_X, Option.elim_some, h,
          add_assoc]) ha hb hc
  rw [isAssociativeConformal_iff]; intro a b c
  rw [← hF, ← hG, ← Superalgebra.proj_zero_add_proj_one ℒ a,
    ← Superalgebra.proj_zero_add_proj_one ℒ b, ← Superalgebra.proj_zero_add_proj_one ℒ c]
  simp only [map_add, LinearMap.add_apply]
  repeat rw [hhom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)
    (Superalgebra.proj_mem ℒ _ _)]

/-- Generator-span criterion for `IsJacobiConformal` under `IsConformalSesquilinear`. -/
theorem isJacobiConformal_of_span {ℒ : ZMod 2 → Submodule R[X] L} [DirectSum.Decomposition ℒ]
    {br : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (hsesq : IsConformalSesquilinear R br)
    {S : ZMod 2 → Set L} (hspan : ∀ i, ℒ i ≤ Submodule.span R[X] (S i))
    (hgen : ∀ (i j k : ZMod 2), ∀ a ∈ S i, ∀ b ∈ S j, ∀ c ∈ S k,
      conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
          (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
        conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
          Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
            (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c))) :
    IsJacobiConformal ℒ br := by
  rw [isJacobiConformal_iff]; intro i j a b c ha hb
  let F := conformalRightTrilinear br (MvPolynomial.X (some 0)) (MvPolynomial.X (some 1))
  let G : L →ₗ[R] L →ₗ[R] L →ₗ[R] (MvPolynomial (Fin 2) R ⊗[R] L) :=
    conformalLeftTrilinear br
      (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) (MvPolynomial.X (some 0)) +
      (Superalgebra.koszulSign i j : ℤ) •
        (conformalRightTrilinear br (MvPolynomial.X (some 1)) (MvPolynomial.X (some 0))).flip
  have hG : ∀ x y z : L, G x y z =
      conformalLeft br (MvPolynomial.X (some 0) + MvPolynomial.X (some 1))
          (conformalSubst (MvPolynomial.X (some 0)) (br x y)) z +
        Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some 1)) y
          (conformalSubst (MvPolynomial.X (some 0)) (br x z)) := fun _ _ _ ↦ by
    simp [G, conformalLeftTrilinear, conformalRightTrilinear, Units.smul_def]
  have hF : ∀ x y z : L, F x y z =
      conformalRight br (MvPolynomial.X (some 0)) x
        (conformalSubst (MvPolynomial.X (some 1)) (br y z)) := fun _ _ _ ↦ rfl
  have hhom : ∀ {k : ZMod 2} {z : L}, z ∈ ℒ k → F a b z = G a b z := fun {k z} hz ↦
    trilinear_eq_of_span hspan F G (hgen i j k)
      (fun x y w h ↦ by
        rw [hF, hG] at h ⊢
        rw [hsesq.conformalRight_partialOp_left, hsesq.conformalLeft_conformalSubst_partialOp_left,
          hsesq.conformalRight_conformalSubst_partialOp_left]
        simp only [MvPolynomial.aeval_X, Option.elim_some]
        rw [smul_neg, ← map_units_smul (conformalAct _), ← neg_add, ← map_add, h])
      (fun x y w h ↦ by
        rw [hF, hG] at h ⊢
        rw [hsesq.conformalRight_conformalSubst_partialOp_left,
          hsesq.conformalLeft_conformalSubst_partialOp_right,
          hsesq.conformalRight_partialOp_left]
        simp only [MvPolynomial.aeval_X, Option.elim_some]
        have hsub : -(MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)) :
              MvPolynomial (Option (Fin 2)) R) + MvPolynomial.X (some (0 : Fin 2)) =
            -MvPolynomial.X (some (1 : Fin 2)) := by abel
        rw [hsub, map_neg, LinearMap.neg_apply, smul_neg, ← map_units_smul (conformalAct _),
          ← neg_add, ← map_add, h])
      (fun x y w h ↦ by
        rw [hF, hG] at h ⊢
        rw [hsesq.conformalRight_conformalSubst_partialOp_right,
          hsesq.conformalLeft_partialOp_right,
          hsesq.conformalRight_conformalSubst_partialOp_right]
        simp only [MvPolynomial.aeval_X, Option.elim_some]
        have hp : (MvPolynomial.X none + MvPolynomial.X (some (1 : Fin 2)) +
            MvPolynomial.X (some (0 : Fin 2)) : MvPolynomial (Option (Fin 2)) R) =
            MvPolynomial.X none +
              (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2))) := by abel
        rw [add_assoc, hp, ← map_units_smul (conformalAct _), ← map_add, h]) ha hb hz
  rw [← hF, ← hG, ← Superalgebra.proj_zero_add_proj_one ℒ c, map_add, map_add,
    hhom (Superalgebra.proj_mem ℒ 0 c), hhom (Superalgebra.proj_mem ℒ 1 c)]

end GeneratorReduction

/-! ### Associative and commutative associative reflection identities -/

section AssocIdentities
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L] {ℒ : ZMod 2 → Submodule R[X] L}
  {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}

/-- Spectral-parameter-swapped conformal associativity `a ∘_μ (b ∘_λ c) = (a ∘_μ b) ∘_{λ + μ} c`. -/
theorem IsAssociativeConformalSuperalgebra.assoc_swap
    (h : IsAssociativeConformalSuperalgebra ℒ op) (a b c : L) :
    conformalRight op (MvPolynomial.X (some (1 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op b c)) =
      conformalLeft op (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op a b)) c := by
  let f : Fin 2 → MvPolynomial (Option (Fin 2)) R :=
    ![MvPolynomial.X (some 1), MvPolynomial.X (some 0)]
  have hev := congrArg (conformalEvalMv f) (h.assoc a b c)
  rwa [conformalEvalMv_conformalRight f h.1.partialOp_right op _ _
      (u' := MvPolynomial.X (some 1)) (s' := MvPolynomial.X (some 0))
      (by simp [f]) (by simp [f]),
    conformalEvalMv_conformalLeft f h.1.partialOp_left op _ _
      (t' := MvPolynomial.X (some 0) + MvPolynomial.X (some 1))
      (s' := MvPolynomial.X (some 1)) (by simp [f, add_comm]) (by simp [f])] at hev

/-- Right `-∂ - μ` reflection identity `a ∘_λ (b ∘_{-∂ - μ} c) = (a ∘_λ b) ∘_{-∂ - μ} c`. -/
theorem IsAssociativeConformalSuperalgebra.assoc_neg_sub_right
    (h : IsAssociativeConformalSuperalgebra ℒ op) (a b c : L) :
    conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
      conformalLeft op (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a b)) c := by
  let f : Fin 2 → MvPolynomial (Option (Fin 2)) R :=
    ![MvPolynomial.X (some 0),
      -MvPolynomial.X none - MvPolynomial.X (some 0) - MvPolynomial.X (some 1)]
  have hev := congrArg (conformalEvalMv f) (h.assoc a b c)
  rwa [conformalEvalMv_conformalRight f h.1.partialOp_right op _ _
      (u' := MvPolynomial.X (some 0))
      (s' := -MvPolynomial.X none - MvPolynomial.X (some 1)) (by simp [f])
      (by simp only [f, map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some, Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel),
    conformalEvalMv_conformalLeft f h.1.partialOp_left op _ _
      (t' := -MvPolynomial.X none - MvPolynomial.X (some 1))
      (s' := MvPolynomial.X (some 0))
      (by simp only [f, map_add, MvPolynomial.aeval_X, Option.elim_some, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel) (by simp [f])] at hev

/-- Left `-∂ - λ` reflection identity `a ∘_{-∂ - λ} (b ∘_μ c) = (a ∘_{-∂ - μ} b) ∘_{-∂ + μ - λ} c`.
-/
theorem IsAssociativeConformalSuperalgebra.assoc_neg_sub_left
    (h : IsAssociativeConformalSuperalgebra ℒ op) (a b c : L) :
    conformalRight op (-MvPolynomial.X none - MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
      conformalLeft op
          (-MvPolynomial.X none + MvPolynomial.X (some (1 : Fin 2)) -
            MvPolynomial.X (some (0 : Fin 2)))
        (conformalSubst (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2))) (op a b)) c := by
  let f : Fin 2 → MvPolynomial (Option (Fin 2)) R :=
    ![-MvPolynomial.X none - MvPolynomial.X (some 0), MvPolynomial.X (some 1)]
  have hev := congrArg (conformalEvalMv f) (h.assoc a b c)
  rwa [conformalEvalMv_conformalRight f h.1.partialOp_right op _ _
      (u' := -MvPolynomial.X none - MvPolynomial.X (some 0))
      (s' := MvPolynomial.X (some 1)) (by simp [f]) (by simp [f]),
    conformalEvalMv_conformalLeft f h.1.partialOp_left op _ _
      (t' := -MvPolynomial.X none + MvPolynomial.X (some 1) - MvPolynomial.X (some 0))
      (s' := -MvPolynomial.X none - MvPolynomial.X (some 1))
      (by simp only [f, map_add, MvPolynomial.aeval_X, Option.elim_some, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel)
      (by simp only [f, map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some, Matrix.cons_val_zero]; abel)] at hev

/-- Double reflection identity
`a ∘_{-∂ - λ} (b ∘_{-∂ - μ} c) = (a ∘_{-∂ + μ - λ} b) ∘_{-∂ - μ} c`. -/
theorem IsAssociativeConformalSuperalgebra.assoc_neg_sub_both
    (h : IsAssociativeConformalSuperalgebra ℒ op) (a b c : L) :
    conformalRight op (-MvPolynomial.X none - MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
      conformalLeft op (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2)))
        (conformalSubst
          (-MvPolynomial.X none + MvPolynomial.X (some (1 : Fin 2)) -
            MvPolynomial.X (some (0 : Fin 2))) (op a b)) c := by
  let f : Fin 2 → MvPolynomial (Option (Fin 2)) R :=
    ![-MvPolynomial.X none - MvPolynomial.X (some 0),
      MvPolynomial.X (some 0) - MvPolynomial.X (some 1)]
  have hev := congrArg (conformalEvalMv f) (h.assoc a b c)
  rwa [conformalEvalMv_conformalRight f h.1.partialOp_right op _ _
      (u' := -MvPolynomial.X none - MvPolynomial.X (some 0))
      (s' := -MvPolynomial.X none - MvPolynomial.X (some 1)) (by simp [f])
      (by simp only [f, map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some, Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel),
    conformalEvalMv_conformalLeft f h.1.partialOp_left op _ _
      (t' := -MvPolynomial.X none - MvPolynomial.X (some 1))
      (s' := -MvPolynomial.X none + MvPolynomial.X (some 1) - MvPolynomial.X (some 0))
      (by simp only [f, map_add, MvPolynomial.aeval_X, Option.elim_some, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel)
      (by simp only [f, map_add, map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some, Matrix.cons_val_zero]; abel)] at hev

/-- Koszul left-commutativity `a ∘_λ (b ∘_μ c) = (-1)^{ij} b ∘_μ (a ∘_λ c)` in a commutative
associative conformal superalgebra. -/
theorem IsCommAssocConformalSuperalgebra.left_comm
    (h : IsCommAssocConformalSuperalgebra ℒ op) {i j : ZMod 2} {a b : L}
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (c : L) :
    conformalRight op (MvPolynomial.X (some (0 : Fin 2))) a
        (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (op b c)) =
      Superalgebra.koszulSign i j •
        conformalRight op (MvPolynomial.X (some (1 : Fin 2))) b
          (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (op a c)) := by
  rw [h.toAssociative.assoc, h.comm ha hb, map_units_smul, map_units_smul,
    units_smul_linearMap_apply, conformalSubst_conformalNegSub,
    conformalLeft_conformalSubst_congr h.toConformalSuperalgebra.partialOp_left
      (MvPolynomial.X (some 0) + MvPolynomial.X (some 1))
      (s₁ := -MvPolynomial.X none - MvPolynomial.X (some 0))
      (s₂ := MvPolynomial.X (some 1)) (by simp),
    ← h.toAssociative.assoc_swap]

end AssocIdentities

/-! ### Left-symmetric conformal superalgebras and the conformal supercommutator -/

section LeftSymmetricAndCommBracket
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Module R[X] L]
  [IsScalarTower R R[X] L]

/-- Every associative conformal superalgebra is a left-symmetric conformal superalgebra. -/
theorem IsAssociativeConformalSuperalgebra.isLeftSymmetricConformal
    {ℒ : ZMod 2 → Submodule R[X] L} {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)}
    (h : IsAssociativeConformalSuperalgebra ℒ op) : IsLeftSymmetricConformal ℒ op := by
  rw [isLeftSymmetricConformal_iff]
  refine ⟨h.toConformalSuperalgebra, fun _ _ a b c _ _ ↦ ?_⟩
  rw [← h.assoc, sub_self, ← h.assoc_swap, sub_self, smul_zero]

/-- Conformal supercommutator bracket `[a_λ b] = a *_λ b - (-1)^{ij} b *_{-∂ - λ} a`, extended
`R`-bilinearly from homogeneous components via `Superalgebra.proj ℒ`. -/
@[expose] def conformalCommBracket (ℒ : ZMod 2 → Submodule R[X] L) [DirectSum.Decomposition ℒ]
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L) :=
  LinearMap.mk₂ R
    (fun a b ↦ ∑ i : ZMod 2, ∑ j : ZMod 2,
      (star (Superalgebra.proj ℒ i a) (Superalgebra.proj ℒ j b) -
        Superalgebra.koszulSign i j •
          conformalNegSub (star (Superalgebra.proj ℒ j b) (Superalgebra.proj ℒ i a))))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by abel)
    (fun r _ _ ↦ by
      simp only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, Finset.smul_sum,
        smul_sub]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_comm r (Superalgebra.koszulSign i j)])
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by abel)
    (fun r _ _ ↦ by
      simp only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, Finset.smul_sum,
        smul_sub]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_comm r (Superalgebra.koszulSign i j)])

theorem conformalCommBracket_def (ℒ : ZMod 2 → Submodule R[X] L) [DirectSum.Decomposition ℒ]
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) :
    conformalCommBracket ℒ star =
      LinearMap.mk₂ R
        (fun a b ↦ ∑ i : ZMod 2, ∑ j : ZMod 2,
          (star (Superalgebra.proj ℒ i a) (Superalgebra.proj ℒ j b) -
            Superalgebra.koszulSign i j •
              conformalNegSub (star (Superalgebra.proj ℒ j b) (Superalgebra.proj ℒ i a))))
        (fun a₁ a₂ b ↦ by
          simp only [map_add, LinearMap.add_apply, smul_add]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by abel)
        (fun r a b ↦ by
          simp only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, Finset.smul_sum,
            smul_sub]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_comm r (Superalgebra.koszulSign i j)])
        (fun a b₁ b₂ ↦ by
          simp only [map_add, LinearMap.add_apply, smul_add]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by abel)
        (fun r a b ↦ by
          simp only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, Finset.smul_sum,
            smul_sub]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_comm r (Superalgebra.koszulSign i j)]) := rfl

/-- On homogeneous inputs `a ∈ ℒ i` and `b ∈ ℒ j`, `conformalCommBracket ℒ star a b` evaluates to
`star a b - (-1)^{ij} • conformalNegSub (star b a)`. -/
theorem conformalCommBracket_apply_of_mem (ℒ : ZMod 2 → Submodule R[X] L)
    [DirectSum.Decomposition ℒ] (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    conformalCommBracket ℒ star a b =
      star a b - Superalgebra.koszulSign i j • conformalNegSub (star b a) := by
  rw [conformalCommBracket_def, LinearMap.mk₂_apply,
    Finset.sum_eq_single i
      (fun p _ hpi ↦ Finset.sum_eq_zero fun q _ ↦ by
        simp [Superalgebra.proj_of_mem_ne ℒ ha hpi.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j
      (fun q _ hqj ↦ by simp [Superalgebra.proj_of_mem_ne ℒ hb hqj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Superalgebra.proj_of_mem_same ℒ ha, Superalgebra.proj_of_mem_same ℒ hb]

@[simp, grind =] theorem conformalCommBracket_proj (ℒ : ZMod 2 → Submodule R[X] L)
    [DirectSum.Decomposition ℒ] (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L))
    (i j : ZMod 2) (a b : L) :
    conformalCommBracket ℒ star (Superalgebra.proj ℒ i a) (Superalgebra.proj ℒ j b) =
      star (Superalgebra.proj ℒ i a) (Superalgebra.proj ℒ j b) -
        Superalgebra.koszulSign i j •
          conformalNegSub (star (Superalgebra.proj ℒ j b) (Superalgebra.proj ℒ i a)) :=
  conformalCommBracket_apply_of_mem ℒ star (Superalgebra.proj_mem ℒ i a)
    (Superalgebra.proj_mem ℒ j b)

private lemma conformalRight_conformalCommBracket {σ : Type*}
    (ℒ : ZMod 2 → Submodule R[X] L) [DirectSum.Decomposition ℒ]
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) {i p : ZMod 2} {a : L} (ha : a ∈ ℒ i)
    (u s : MvPolynomial (Option σ) R) {F : R[X] ⊗[R] L}
    (hF : ∀ n : ℕ, conformalCoeff n F ∈ ℒ p) :
    conformalRight (conformalCommBracket ℒ star) u a (conformalSubst s F) =
      conformalRight star u a (conformalSubst s F) -
        Superalgebra.koszulSign i p •
          conformalLeft star (-MvPolynomial.X none - u) (conformalSubst s F) a := by
  let π : (MvPolynomial σ R ⊗[R] L) →ₗ[R] (MvPolynomial σ R ⊗[R] L) :=
    LinearMap.lTensor (MvPolynomial σ R) ((Superalgebra.proj ℒ p).restrictScalars R)
  have hπF : π (conformalSubst s F) = conformalSubst s F := by
    rw [← conformalSubst_lTensor_hom]
    refine congrArg (conformalSubst s) (conformalExt fun n ↦ ?_)
    rw [conformalCoeff_lTensor, LinearMap.coe_restrictScalars,
      Superalgebra.proj_of_mem_same ℒ (hF n)]
  have hπ : ∀ z : MvPolynomial σ R ⊗[R] L,
      conformalRight (conformalCommBracket ℒ star) u a (π z) =
        conformalRight star u a (π z) -
          Superalgebra.koszulSign i p • conformalLeft star (-MvPolynomial.X none - u) (π z) a :=
    fun z ↦ TensorProduct.inductionOn z
      (fun q y ↦ by
        simp only [π, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars, conformalRight_tmul,
          conformalLeft_tmul, conformalCommBracket_apply_of_mem ℒ star ha
            (Superalgebra.proj_mem ℒ p y),
          map_sub, map_units_smul, conformalSubst_conformalNegSub, smul_sub,
          smul_comm q (Superalgebra.koszulSign i p)])
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]; abel)
  simpa only [hπF] using hπ (conformalSubst s F)

private lemma conformalLeft_conformalCommBracket {σ : Type*}
    (ℒ : ZMod 2 → Submodule R[X] L) [DirectSum.Decomposition ℒ]
    (star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)) {p k : ZMod 2} {c : L} (hc : c ∈ ℒ k)
    (t s : MvPolynomial (Option σ) R) {F : R[X] ⊗[R] L}
    (hF : ∀ n : ℕ, conformalCoeff n F ∈ ℒ p) :
    conformalLeft (conformalCommBracket ℒ star) t (conformalSubst s F) c =
      conformalLeft star t (conformalSubst s F) c -
        Superalgebra.koszulSign p k •
          conformalRight star (-MvPolynomial.X none - t) c (conformalSubst s F) := by
  let π : (MvPolynomial σ R ⊗[R] L) →ₗ[R] (MvPolynomial σ R ⊗[R] L) :=
    LinearMap.lTensor (MvPolynomial σ R) ((Superalgebra.proj ℒ p).restrictScalars R)
  have hπF : π (conformalSubst s F) = conformalSubst s F := by
    rw [← conformalSubst_lTensor_hom]
    refine congrArg (conformalSubst s) (conformalExt fun n ↦ ?_)
    rw [conformalCoeff_lTensor, LinearMap.coe_restrictScalars,
      Superalgebra.proj_of_mem_same ℒ (hF n)]
  have hπ : ∀ z : MvPolynomial σ R ⊗[R] L,
      conformalLeft (conformalCommBracket ℒ star) t (π z) c =
        conformalLeft star t (π z) c -
          Superalgebra.koszulSign p k •
            conformalRight star (-MvPolynomial.X none - t) c (π z) :=
    fun z ↦ TensorProduct.inductionOn z
      (fun q y ↦ by
        simp only [π, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars, conformalRight_tmul,
          conformalLeft_tmul,
          conformalCommBracket_apply_of_mem ℒ star (Superalgebra.proj_mem ℒ p y) hc,
          map_sub, map_units_smul, conformalSubst_conformalNegSub, smul_sub,
          smul_comm q (Superalgebra.koszulSign p k)])
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]; abel)
  simpa only [hπF] using hπ (conformalSubst s F)

private lemma left_symm_eval_neg_sub {ℒ : ZMod 2 → Submodule R[X] L}
    {star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsLeftSymmetricConformal ℒ star)
    {p q : ZMod 2} {x y : L} (z : L) (hx : x ∈ ℒ p) (hy : y ∈ ℒ q) (i₀ i₁ : Fin 2) :
    conformalLeft star (-MvPolynomial.X none - MvPolynomial.X (some i₁))
        (conformalSubst (MvPolynomial.X (some i₀)) (star x y)) z -
      conformalRight star (MvPolynomial.X (some i₀)) x
        (conformalSubst (-MvPolynomial.X none - MvPolynomial.X (some i₁)) (star y z)) -
      Superalgebra.koszulSign p q •
        (conformalLeft star (-MvPolynomial.X none - MvPolynomial.X (some i₁))
            (conformalSubst (-MvPolynomial.X none - MvPolynomial.X (some i₀)) (star y x)) z -
          conformalRight star
            (-MvPolynomial.X none - (MvPolynomial.X (some i₀) + MvPolynomial.X (some i₁))) y
            (conformalSubst (MvPolynomial.X (some i₀)) (star x z))) = 0 := by
  let f : Fin 2 → MvPolynomial (Option (Fin 2)) R :=
    ![MvPolynomial.X (some i₀),
      -MvPolynomial.X none - MvPolynomial.X (some i₀) - MvPolynomial.X (some i₁)]
  have hev := congrArg (conformalEvalMv f) (sub_eq_zero.mpr (h.left_symm z hx hy))
  simp only [map_sub, map_units_smul, map_zero] at hev
  rwa [conformalEvalMv_conformalLeft f h.1.partialOp_left star _ _
      (t' := -MvPolynomial.X none - MvPolynomial.X (some i₁))
      (s' := MvPolynomial.X (some i₀))
      (by simp only [f, map_add, MvPolynomial.aeval_X, Option.elim_some, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel) (by simp [f]),
    conformalEvalMv_conformalRight f h.1.partialOp_right star _ _
      (u' := MvPolynomial.X (some i₀))
      (s' := -MvPolynomial.X none - MvPolynomial.X (some i₁)) (by simp [f])
      (by simp only [f, map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some, Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel),
    conformalEvalMv_conformalLeft f h.1.partialOp_left star _ _
      (t' := -MvPolynomial.X none - MvPolynomial.X (some i₁))
      (s' := -MvPolynomial.X none - MvPolynomial.X (some i₀))
      (by simp only [f, map_add, MvPolynomial.aeval_X, Option.elim_some, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel)
      (by simp only [f, map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
        Option.elim_some, Matrix.cons_val_one, Matrix.cons_val_fin_one]; abel),
    conformalEvalMv_conformalRight f h.1.partialOp_right star _ _
      (u' := -MvPolynomial.X none - (MvPolynomial.X (some i₀) + MvPolynomial.X (some i₁)))
      (s' := MvPolynomial.X (some i₀))
      (by simp only [f, MvPolynomial.aeval_X, Option.elim_some, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; abel) (by simp [f])] at hev

/-- Every left-symmetric conformal superalgebra `(L, ℒ, star)` becomes a Lie conformal superalgebra
under `conformalCommBracket ℒ star`. -/
theorem IsLeftSymmetricConformal.isLieConformalSuperalgebra_conformalCommBracket
    {ℒ : ZMod 2 → Submodule R[X] L} [DirectSum.Decomposition ℒ]
    {star : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsLeftSymmetricConformal ℒ star) :
    IsLieConformalSuperalgebra ℒ (conformalCommBracket ℒ star) := by
  let br := conformalCommBracket ℒ star
  have heven : IsEvenConformal ℒ br := isEvenConformal_iff.mpr fun i j a b ha hb n ↦ by
    rw [conformalCommBracket_apply_of_mem ℒ star ha hb, map_sub, map_units_smul]
    refine sub_mem (h.1.isEven.coeff_mem ha hb n) ?_
    have hneg := conformalCoeff_conformalNegSub_mem
      (fun m ↦ add_comm j i ▸ h.1.isEven.coeff_mem hb ha m) n
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hsgn | hsgn
    · simp [hsgn, hneg]
    · simp [hsgn, neg_mem hneg]
  have hsesq : IsConformalSesquilinear R br := by
    have hleft_hom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
        br (partialOp R L a) b = -((Polynomial.X : R[X]) • br a b) := fun {i j a b} ha hb ↦ by
      have ha' : partialOp R L a ∈ ℒ i := by rw [partialOp_apply]; exact Submodule.smul_mem _ _ ha
      rw [show br (partialOp R L a) b = conformalCommBracket ℒ star (partialOp R L a) b from rfl,
        show br a b = conformalCommBracket ℒ star a b from rfl,
        conformalCommBracket_apply_of_mem ℒ star ha' hb,
        conformalCommBracket_apply_of_mem ℒ star ha hb, h.1.partialOp_left,
        h.1.2.conformalNegSub_partialOp_right, smul_sub, neg_sub]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hsgn | hsgn <;>
        simp only [hsgn, one_smul, smul_neg, Units.neg_smul, neg_neg] <;> abel
    have hright_hom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
        br a (partialOp R L b) = partialPoly (br a b) + (Polynomial.X : R[X]) • br a b :=
      fun {i j a b} ha hb ↦ by
        have hb' : partialOp R L b ∈ ℒ j := by
          rw [partialOp_apply]; exact Submodule.smul_mem _ _ hb
        rw [show br a (partialOp R L b) = conformalCommBracket ℒ star a (partialOp R L b) from rfl,
          show br a b = conformalCommBracket ℒ star a b from rfl,
          conformalCommBracket_apply_of_mem ℒ star ha hb',
          conformalCommBracket_apply_of_mem ℒ star ha hb, h.1.partialOp_right,
          h.1.2.conformalNegSub_partialOp_left, map_sub, map_units_smul, smul_sub]
        rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hsgn | hsgn <;>
          simp only [hsgn, one_smul, smul_add, Units.neg_smul, smul_neg] <;> abel
    rw [isConformalSesquilinear_iff]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
      rw [← Superalgebra.proj_zero_add_proj_one ℒ a, ← Superalgebra.proj_zero_add_proj_one ℒ b]
    · simp only [map_add, LinearMap.add_apply, smul_add, neg_add]
      repeat rw [hleft_hom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)]
    · simp only [map_add, LinearMap.add_apply, smul_add]
      repeat rw [hright_hom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)]
      abel
  have hskew : IsSkewSymmConformal ℒ br := isSkewSymmConformal_iff.mpr fun i j a b ha hb ↦ by
    rw [conformalCommBracket_apply_of_mem ℒ star ha hb,
      conformalCommBracket_apply_of_mem ℒ star hb ha, map_sub, map_units_smul,
      conformalNegSub_conformalNegSub, smul_sub, smul_smul, Superalgebra.koszulSign_comm j i,
      Superalgebra.koszulSign_mul_self, one_smul, neg_sub]
  have hjac : IsJacobiConformal ℒ br := by
    have hhom : ∀ {i j k : ZMod 2} {a b c : L}, a ∈ ℒ i → b ∈ ℒ j → c ∈ ℒ k →
        conformalRight br (MvPolynomial.X (some (0 : Fin 2))) a
            (conformalSubst (MvPolynomial.X (some (1 : Fin 2))) (br b c)) =
          conformalLeft br (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
              (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a b)) c +
            Superalgebra.koszulSign i j • conformalRight br (MvPolynomial.X (some (1 : Fin 2))) b
              (conformalSubst (MvPolynomial.X (some (0 : Fin 2))) (br a c)) := by
      intro i j k a b c ha hb hc
      have hLHS := conformalRight_conformalCommBracket ℒ star ha
        (MvPolynomial.X (some (0 : Fin 2))) (MvPolynomial.X (some (1 : Fin 2)))
        (heven.coeff_mem hb hc)
      have hRHS₁ := conformalLeft_conformalCommBracket ℒ star hc
        (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
        (MvPolynomial.X (some (0 : Fin 2))) (heven.coeff_mem ha hb)
      have hRHS₂ := conformalRight_conformalCommBracket ℒ star hb
        (MvPolynomial.X (some (1 : Fin 2))) (MvPolynomial.X (some (0 : Fin 2)))
        (heven.coeff_mem ha hc)
      dsimp only [br] at *
      rw [hLHS, hRHS₁, hRHS₂,
        conformalCommBracket_apply_of_mem ℒ star hb hc,
        conformalCommBracket_apply_of_mem ℒ star ha hb,
        conformalCommBracket_apply_of_mem ℒ star ha hc]
      simp only [map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply,
        conformalSubst_conformalNegSub, smul_sub, smul_smul]
      rw [conformalLeft_conformalSubst_congr h.1.partialOp_left
          (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2)))
          (s₁ := -MvPolynomial.X none - MvPolynomial.X (some (0 : Fin 2)))
          (s₂ := MvPolynomial.X (some (1 : Fin 2))) (by simp),
        conformalRight_conformalSubst_congr h.1.partialOp_right
          (-MvPolynomial.X none -
            (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some (1 : Fin 2))))
          (s₁ := -MvPolynomial.X none - MvPolynomial.X (some (0 : Fin 2)))
          (s₂ := MvPolynomial.X (some (1 : Fin 2)))
          (by simp only [map_sub, map_neg, MvPolynomial.aeval_X, Option.elim_none,
            Option.elim_some]; abel)]
      have hls₁ := sub_eq_zero.mpr (h.left_symm c ha hb)
      have hls₂ := congrArg (fun z ↦ Superalgebra.koszulSign i (j + k) • z)
        (left_symm_eval_neg_sub h a hb hc 1 0)
      have hls₃ := congrArg (fun z ↦ Superalgebra.koszulSign j k • z)
        (left_symm_eval_neg_sub h b ha hc 0 1)
      simp only [smul_sub, smul_smul, smul_zero] at hls₁ hls₂ hls₃
      have hadd_comm : (MvPolynomial.X (some (1 : Fin 2)) + MvPolynomial.X (some (0 : Fin 2)) :
          MvPolynomial (Option (Fin 2)) R) =
          MvPolynomial.X (some 0) + MvPolynomial.X (some 1) := add_comm _ _
      rw [hadd_comm] at hls₂
      have ks₁ : Superalgebra.koszulSign (i + j) k * Superalgebra.koszulSign i j =
          Superalgebra.koszulSign i (j + k) * Superalgebra.koszulSign j k := by
        rw [Superalgebra.koszulSign_add_left, Superalgebra.koszulSign_add_right]; ac_rfl
      have ks₂ : Superalgebra.koszulSign i j * Superalgebra.koszulSign i k =
          Superalgebra.koszulSign i (j + k) :=
        (Superalgebra.koszulSign_add_right i j k).symm
      have ks₃ : Superalgebra.koszulSign i j * Superalgebra.koszulSign j (i + k) =
          Superalgebra.koszulSign j k := by
        rw [Superalgebra.koszulSign_add_right, Superalgebra.koszulSign_comm j i, ← mul_assoc,
          Superalgebra.koszulSign_mul_self, one_mul]
      have ks₄ : Superalgebra.koszulSign i j *
            (Superalgebra.koszulSign j (i + k) * Superalgebra.koszulSign i k) =
          Superalgebra.koszulSign j k * Superalgebra.koszulSign i k := by rw [← mul_assoc, ks₃]
      have ks₅ : Superalgebra.koszulSign (i + j) k =
          Superalgebra.koszulSign j k * Superalgebra.koszulSign i k := by
        rw [Superalgebra.koszulSign_add_left, mul_comm]
      rw [ks₁, ks₂, ks₃, ks₄, ks₅]
      exact eq_of_sub_add_add_sub_eq_zero hls₁ hls₂ hls₃ (by abel)
    rw [isJacobiConformal_iff]; intro i j a b c ha hb
    rw [← Superalgebra.proj_zero_add_proj_one ℒ c]
    simp only [map_add, smul_add]
    rw [hhom ha hb (Superalgebra.proj_mem ℒ 0 c), hhom ha hb (Superalgebra.proj_mem ℒ 1 c)]
    abel
  exact ⟨⟨heven, hsesq⟩, hskew, hjac⟩

/-- Every associative conformal superalgebra `(L, ℒ, op)` becomes a Lie conformal superalgebra
under `conformalCommBracket ℒ op`. -/
theorem IsAssociativeConformalSuperalgebra.isLieConformalSuperalgebra_conformalCommBracket
    {ℒ : ZMod 2 → Submodule R[X] L} [DirectSum.Decomposition ℒ]
    {op : L →ₗ[R] L →ₗ[R] (R[X] ⊗[R] L)} (h : IsAssociativeConformalSuperalgebra ℒ op) :
    IsLieConformalSuperalgebra ℒ (conformalCommBracket ℒ op) :=
  h.isLeftSymmetricConformal.isLieConformalSuperalgebra_conformalCommBracket

end LeftSymmetricAndCommBracket

end PaperLib.ConformalSuperalgebra
