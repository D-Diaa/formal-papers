module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod

import TauCeti.Algebra.Module.Torsion.Localization

/-!
# Rationalization of Abelian Groups

This module develops the rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} A$ of additive
commutative groups, including functoriality on additive homomorphisms and equivalences, torsion
vanishing, compatibility with binary and finite indexed products, and explicit rational
identifications and dimension formulas on $\mathbb{Z}$, $\iota \to \mathbb{Z}$, and
$\iota \to_0 \mathbb{Z}$.

## Main declarations
- `AddMonoidHom.ratTensorMap`: rationalization
  $\mathrm{id}_{\mathbb{Q}} \otimes_{\mathbb{Z}} f : (\mathbb{Q} \otimes_{\mathbb{Z}} A)
  \to_{\mathbb{Q}} (\mathbb{Q} \otimes_{\mathbb{Z}} B)$ of an additive group homomorphism
  $f : A \to+ B$.
- `AddEquiv.ratTensorEquiv`: $\mathbb{Q}$-linear isomorphism
  $(\mathbb{Q} \otimes_{\mathbb{Z}} A) \simeq_{\mathbb{Q}} (\mathbb{Q} \otimes_{\mathbb{Z}} B)$
  induced by an additive group isomorphism $e : A \simeq+ B$, preserving finite-dimensionality and
  $\mathrm{finrank}_{\mathbb{Q}}$.
- `TensorProduct.tmul_eq_zero_of_zsmul_eq_zero`, `TensorProduct.tmul_eq_zero_of_nsmul_eq_zero`,
  `TensorProduct.finrank_ratTensor_eq_zero_of_isAddTorsion`: torsion vanishing under
  rationalization.
- `TensorProduct.ratTensorProdEquiv`, `TensorProduct.ratTensorPiEquiv`: compatibility of
  rationalization with binary and finite indexed products, together with finite-dimensionality and
  `finrank` additivity.
- `TensorProduct.ratTensorIntEquiv`, `TensorProduct.ratTensorPiIntEquiv`,
  `TensorProduct.ratTensorFinsuppIntEquiv`, `TensorProduct.not_finite_ratTensor_finsupp_nat`,
  `TensorProduct.not_finite_ratTensor_finsupp_prod`: explicit rationalizations of standard free
  abelian groups and infinite-rank witnesses.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

/-! ### Rationalization of Abelian Groups -/

namespace AddMonoidHom

section RatTensorMap

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The rationalization $\mathrm{id}_{\mathbb{Q}} \otimes_{\mathbb{Z}} f :
(\mathbb{Q} \otimes_{\mathbb{Z}} A) \to_{\mathbb{Q}} (\mathbb{Q} \otimes_{\mathbb{Z}} B)$ of an
additive group homomorphism $f : A \to+ B$. -/
def ratTensorMap (f : A →+ B) : (ℚ ⊗[ℤ] A) →ₗ[ℚ] (ℚ ⊗[ℤ] B) :=
  LinearMap.baseChange ℚ f.toIntLinearMap

/-- Definitional expansion of `AddMonoidHom.ratTensorMap` as `LinearMap.baseChange ℚ`. -/
lemma ratTensorMap_def (f : A →+ B) :
    f.ratTensorMap = LinearMap.baseChange ℚ f.toIntLinearMap :=
  rfl

/-- Evaluation of `f.ratTensorMap` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
lemma ratTensorMap_tmul (f : A →+ B) (q : ℚ) (a : A) :
    f.ratTensorMap (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] f a :=
  rfl

/-- Rationalization sends the identity homomorphism $\mathrm{id}_A$ to the identity
$\mathbb{Q}$-linear map on $\mathbb{Q} \otimes_{\mathbb{Z}} A$. -/
@[simp, grind =]
theorem ratTensorMap_id : (AddMonoidHom.id A).ratTensorMap = LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q a => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Rationalization is covariant with respect to composition of additive group homomorphisms:
$(g \circ f)_{\mathbb{Q}} = g_{\mathbb{Q}} \circ f_{\mathbb{Q}}$. -/
@[simp, grind =]
theorem ratTensorMap_comp (g : B →+ C) (f : A →+ B) :
    (g.comp f).ratTensorMap = g.ratTensorMap ∘ₗ f.ratTensorMap := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul q a => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Rationalization preserves surjectivity of additive group homomorphisms. -/
theorem ratTensorMap_surjective {f : A →+ B} (hf : Function.Surjective f) :
    Function.Surjective f.ratTensorMap :=
  LinearMap.lTensor_surjective ℚ hf

end RatTensorMap

end AddMonoidHom

namespace AddEquiv

section RatTensorEquiv

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The $\mathbb{Q}$-linear isomorphism
$(\mathbb{Q} \otimes_{\mathbb{Z}} A) \simeq_{\mathbb{Q}} (\mathbb{Q} \otimes_{\mathbb{Z}} B)$
induced by an isomorphism of additive commutative groups $e : A \simeq+ B$. -/
def ratTensorEquiv (e : A ≃+ B) : (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B) :=
  LinearEquiv.baseChange ℤ ℚ A B e.toIntLinearEquiv

/-- Definitional expansion of `AddEquiv.ratTensorEquiv` as `LinearEquiv.baseChange`. -/
lemma ratTensorEquiv_def (e : A ≃+ B) :
    e.ratTensorEquiv = LinearEquiv.baseChange ℤ ℚ A B e.toIntLinearEquiv :=
  rfl

/-- The underlying `ℚ`-linear map of `e.ratTensorEquiv` is `e.toAddMonoidHom.ratTensorMap`. -/
@[simp]
lemma ratTensorEquiv_toLinearMap (e : A ≃+ B) :
    e.ratTensorEquiv.toLinearMap = e.toAddMonoidHom.ratTensorMap :=
  rfl

/-- Evaluation of `e.ratTensorEquiv` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
lemma ratTensorEquiv_tmul (e : A ≃+ B) (q : ℚ) (a : A) :
    e.ratTensorEquiv (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] e a :=
  rfl

/-- The inverse of `e.ratTensorEquiv` is `e.symm.ratTensorEquiv`. -/
@[simp]
lemma ratTensorEquiv_symm (e : A ≃+ B) :
    e.ratTensorEquiv.symm = e.symm.ratTensorEquiv :=
  rfl

/-- Rationalization sends `AddEquiv.refl A` to `LinearEquiv.refl ℚ (ℚ ⊗[ℤ] A)`. -/
@[simp, grind =]
lemma ratTensorEquiv_refl :
    (AddEquiv.refl A).ratTensorEquiv = LinearEquiv.refl ℚ (ℚ ⊗[ℤ] A) :=
  LinearEquiv.toLinearMap_injective AddMonoidHom.ratTensorMap_id

/-- Rationalization is compatible with composition of additive equivalences. -/
@[simp, grind =]
lemma ratTensorEquiv_trans (e₁ : A ≃+ B) (e₂ : B ≃+ C) :
    (e₁.trans e₂).ratTensorEquiv = e₁.ratTensorEquiv.trans e₂.ratTensorEquiv :=
  LinearEquiv.toLinearMap_injective
    (AddMonoidHom.ratTensorMap_comp e₂.toAddMonoidHom e₁.toAddMonoidHom)

/-- An isomorphism of additive commutative groups preserves finite-dimensionality of
$\mathbb{Q} \otimes_{\mathbb{Z}} (-)$ over $\mathbb{Q}$. -/
theorem finite_ratTensor_iff (e : A ≃+ B) :
    Module.Finite ℚ (ℚ ⊗[ℤ] A) ↔ Module.Finite ℚ (ℚ ⊗[ℤ] B) :=
  Module.Finite.equiv_iff e.ratTensorEquiv

/-- An isomorphism of additive commutative groups preserves the $\mathbb{Q}$-dimension
$\mathrm{finrank}_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} (-))$. -/
theorem finrank_ratTensor_eq (e : A ≃+ B) :
    Module.finrank ℚ (ℚ ⊗[ℤ] A) = Module.finrank ℚ (ℚ ⊗[ℤ] B) :=
  e.ratTensorEquiv.finrank_eq

end RatTensorEquiv

end AddEquiv

namespace TensorProduct

section Torsion

variable {A : Type*} [AddCommGroup A]

/-- Every element $a \in A$ annihilated by a nonzero integer $n \in \mathbb{Z}$ vanishes in the
rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} A$. -/
theorem tmul_eq_zero_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0) {a : A} (ha : n • a = 0) (q : ℚ) :
    q ⊗ₜ[ℤ] a = (0 : ℚ ⊗[ℤ] A) := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hq : q = n • (q / (n : ℚ)) := by
    rw [zsmul_eq_mul, mul_div_cancel₀ _ hnq]
  rw [hq, smul_tmul, ha, tmul_zero]

/-- Every element $a \in A$ annihilated by a nonzero natural number $n \in \mathbb{N}$ vanishes in
the rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} A$. -/
theorem tmul_eq_zero_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {a : A} (ha : n • a = 0) (q : ℚ) :
    q ⊗ₜ[ℤ] a = (0 : ℚ ⊗[ℤ] A) :=
  tmul_eq_zero_of_zsmul_eq_zero (Int.natCast_ne_zero.mpr hn) (by simpa [natCast_zsmul] using ha) q

/-- Every torsion additive commutative group has rational rank $0$. -/
theorem finrank_ratTensor_eq_zero_of_isAddTorsion (hA : IsAddTorsion A) :
    Module.finrank ℚ (ℚ ⊗[ℤ] A) = 0 := by
  have := TauCeti.isAddTorsion_iff_subsingleton_rat_tensorProduct.mp hA
  exact Module.finrank_zero_of_subsingleton

end Torsion

section BinaryProd

variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

/-- Rationalization commutes with binary direct products:
$\mathbb{Q} \otimes_{\mathbb{Z}} (A \times B) \simeq_{\mathbb{Q}}
(\mathbb{Q} \otimes_{\mathbb{Z}} A) \times (\mathbb{Q} \otimes_{\mathbb{Z}} B)$. -/
def ratTensorProdEquiv :
    (ℚ ⊗[ℤ] (A × B)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] A) × (ℚ ⊗[ℤ] B) :=
  TensorProduct.prodRight ℤ ℚ ℚ A B

/-- Definitional expansion of `TensorProduct.ratTensorProdEquiv` as `TensorProduct.prodRight`. -/
lemma ratTensorProdEquiv_def :
    ratTensorProdEquiv A B = TensorProduct.prodRight ℤ ℚ ℚ A B :=
  rfl

variable {A B}

/-- Evaluation of `ratTensorProdEquiv A B` on a pure tensor `q ⊗ₜ[ℤ] ab`. -/
@[simp, grind =]
lemma ratTensorProdEquiv_tmul (q : ℚ) (ab : A × B) :
    ratTensorProdEquiv A B (q ⊗ₜ[ℤ] ab) = (q ⊗ₜ[ℤ] ab.1, q ⊗ₜ[ℤ] ab.2) :=
  rfl

/-- Evaluation of `(ratTensorProdEquiv A B).symm` on a pair of pure tensors with equal scalar. -/
@[simp, grind =]
lemma ratTensorProdEquiv_symm_tmul (q : ℚ) (a : A) (b : B) :
    (ratTensorProdEquiv A B).symm (q ⊗ₜ[ℤ] a, q ⊗ₜ[ℤ] b) = q ⊗ₜ[ℤ] (a, b) :=
  TensorProduct.prodRight_symm_tmul ℤ ℚ ℚ A B q a b

/-- The rationalization of $A \times B$ is finite-dimensional over $\mathbb{Q}$ if and only if both
$\mathbb{Q} \otimes_{\mathbb{Z}} A$ and $\mathbb{Q} \otimes_{\mathbb{Z}} B$ are finite-dimensional
over $\mathbb{Q}$. -/
theorem finite_ratTensor_prod_iff :
    Module.Finite ℚ (ℚ ⊗[ℤ] (A × B)) ↔
      Module.Finite ℚ (ℚ ⊗[ℤ] A) ∧ Module.Finite ℚ (ℚ ⊗[ℤ] B) := by
  rw [Module.Finite.equiv_iff (ratTensorProdEquiv A B)]
  refine ⟨fun h ↦ ⟨Module.Finite.of_surjective (LinearMap.fst ℚ (ℚ ⊗[ℤ] A) (ℚ ⊗[ℤ] B))
      Prod.fst_surjective,
    Module.Finite.of_surjective (LinearMap.snd ℚ (ℚ ⊗[ℤ] A) (ℚ ⊗[ℤ] B))
      Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- When $\mathbb{Q} \otimes_{\mathbb{Z}} A$ and $\mathbb{Q} \otimes_{\mathbb{Z}} B$ are
finite-dimensional over $\mathbb{Q}$, the rational rank of $A \times B$ is the sum of the rational
ranks of $A$ and $B$. -/
theorem finrank_ratTensor_prod [Module.Finite ℚ (ℚ ⊗[ℤ] A)] [Module.Finite ℚ (ℚ ⊗[ℤ] B)] :
    Module.finrank ℚ (ℚ ⊗[ℤ] (A × B)) =
      Module.finrank ℚ (ℚ ⊗[ℤ] A) + Module.finrank ℚ (ℚ ⊗[ℤ] B) := by
  rw [(ratTensorProdEquiv A B).finrank_eq, Module.finrank_prod]

end BinaryProd

section FinitePi

/-- Rationalization commutes with finite indexed products: for a finite index type $\iota$,
$\mathbb{Q} \otimes_{\mathbb{Z}} (\prod_{i \in \iota} A_i) \simeq_{\mathbb{Q}}
\prod_{i \in \iota} (\mathbb{Q} \otimes_{\mathbb{Z}} A_i)$. -/
def ratTensorPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] :
    (ℚ ⊗[ℤ] (∀ i, A i)) ≃ₗ[ℚ] ∀ i, ℚ ⊗[ℤ] A i :=
  TensorProduct.piRight ℤ ℚ ℚ A

/-- Definitional expansion of `TensorProduct.ratTensorPiEquiv` as `TensorProduct.piRight`. -/
lemma ratTensorPiEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] :
    ratTensorPiEquiv A = TensorProduct.piRight ℤ ℚ ℚ A :=
  rfl

/-- Evaluation of `ratTensorPiEquiv A` on a pure tensor `q ⊗ₜ[ℤ] f`. -/
@[simp, grind =]
lemma ratTensorPiEquiv_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (q : ℚ) (f : ∀ i, A i) :
    ratTensorPiEquiv A (q ⊗ₜ[ℤ] f) = fun i ↦ q ⊗ₜ[ℤ] f i :=
  rfl

/-- Evaluation of `(ratTensorPiEquiv A).symm` on a uniform-scalar family `fun i ↦ q ⊗ₜ[ℤ] f i`. -/
@[simp]
lemma ratTensorPiEquiv_symm_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (q : ℚ) (f : ∀ i, A i) :
    (ratTensorPiEquiv A).symm (fun i ↦ q ⊗ₜ[ℤ] f i) = q ⊗ₜ[ℤ] f :=
  TensorProduct.piRight_symm_apply ℤ ℚ ℚ A q f

/-- Evaluation of `(ratTensorPiEquiv A).symm` on a single-coordinate pure tensor. -/
@[simp, grind =]
lemma ratTensorPiEquiv_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (q : ℚ) (i : ι) (a : A i) :
    (ratTensorPiEquiv A).symm (Pi.single i (q ⊗ₜ[ℤ] a)) = q ⊗ₜ[ℤ] Pi.single i a :=
  TensorProduct.piRight_symm_single ℤ ℚ ℚ A q i a

/-- For a finite index type $\iota$, the rationalization of $\prod_{i \in \iota} A_i$ is
finite-dimensional over $\mathbb{Q}$ if and only if each factor
$\mathbb{Q} \otimes_{\mathbb{Z}} A_i$ is finite-dimensional over $\mathbb{Q}$. -/
theorem finite_ratTensor_pi_iff {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] :
    Module.Finite ℚ (ℚ ⊗[ℤ] (∀ i, A i)) ↔ ∀ i, Module.Finite ℚ (ℚ ⊗[ℤ] A i) := by
  classical
  have := Fintype.ofFinite ι
  rw [Module.Finite.equiv_iff (ratTensorPiEquiv A)]
  refine ⟨fun h i ↦ Module.Finite.of_surjective
    (LinearMap.proj (R := ℚ) (φ := fun j ↦ ℚ ⊗[ℤ] A j) i) (Function.surjective_eval i),
    fun _ ↦ inferInstance⟩

/-- When each $\mathbb{Q} \otimes_{\mathbb{Z}} A_i$ over a finite index type $\iota$ is
finite-dimensional over $\mathbb{Q}$, the rational rank of $\prod_{i \in \iota} A_i$ equals
$\sum_{i \in \iota} \mathrm{finrank}_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} A_i)$. -/
theorem finrank_ratTensor_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module.Finite ℚ (ℚ ⊗[ℤ] A i)] :
    Module.finrank ℚ (ℚ ⊗[ℤ] (∀ i, A i)) =
      ∑ i : ι, Module.finrank ℚ (ℚ ⊗[ℤ] A i) := by
  classical
  rw [(ratTensorPiEquiv A).finrank_eq, Module.finrank_pi_fintype]

end FinitePi

section StandardGroups

/-- The canonical $\mathbb{Q}$-linear isomorphism $\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{Z}
\simeq_{\mathbb{Q}} \mathbb{Q}$ sending $q \otimes n \mapsto n \cdot q$. -/
def ratTensorIntEquiv : (ℚ ⊗[ℤ] ℤ) ≃ₗ[ℚ] ℚ :=
  TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ

/-- Definitional expansion of `TensorProduct.ratTensorIntEquiv`. -/
lemma ratTensorIntEquiv_def :
    ratTensorIntEquiv = TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ :=
  rfl

/-- Evaluation of `ratTensorIntEquiv` on a pure tensor `q ⊗ₜ[ℤ] n`. -/
@[simp, grind =]
lemma ratTensorIntEquiv_tmul (q : ℚ) (n : ℤ) :
    ratTensorIntEquiv (q ⊗ₜ[ℤ] n) = n • q :=
  rfl

/-- Evaluation of `ratTensorIntEquiv.symm` on `q : ℚ`. -/
@[simp, grind =]
lemma ratTensorIntEquiv_symm_apply (q : ℚ) :
    ratTensorIntEquiv.symm q = q ⊗ₜ[ℤ] (1 : ℤ) :=
  rfl

/-- The rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{Z}$ has $\mathbb{Q}$-dimension
$1$. -/
@[grind =]
theorem finrank_ratTensor_int : Module.finrank ℚ (ℚ ⊗[ℤ] ℤ) = 1 := by
  rw [ratTensorIntEquiv.finrank_eq, Module.finrank_self]

/-- For a finite index type $\iota$, the canonical $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} (\iota \to \mathbb{Z}) \simeq_{\mathbb{Q}}
(\iota \to \mathbb{Q})$. -/
def ratTensorPiIntEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ℚ ⊗[ℤ] (ι → ℤ)) ≃ₗ[ℚ] (ι → ℚ) :=
  TensorProduct.piScalarRight ℤ ℚ ℚ ι

/-- Definitional expansion of `TensorProduct.ratTensorPiIntEquiv`. -/
lemma ratTensorPiIntEquiv_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ratTensorPiIntEquiv ι = TensorProduct.piScalarRight ℤ ℚ ℚ ι :=
  rfl

/-- Evaluation of `ratTensorPiIntEquiv ι` on a pure tensor `q ⊗ₜ[ℤ] f`. -/
@[simp, grind =]
lemma ratTensorPiIntEquiv_tmul (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℚ) (f : ι → ℤ) :
    ratTensorPiIntEquiv ι (q ⊗ₜ[ℤ] f) = fun i ↦ f i • q := by
  simp [ratTensorPiIntEquiv]

/-- Evaluation of `(ratTensorPiIntEquiv ι).symm` on a single-coordinate vector `Pi.single i q`. -/
@[simp, grind =]
lemma ratTensorPiIntEquiv_symm_single (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℚ) (i : ι) :
    (ratTensorPiIntEquiv ι).symm (Pi.single i q) = q ⊗ₜ[ℤ] Pi.single i 1 :=
  TensorProduct.piScalarRight_symm_single ℤ ℚ ℚ ι q i

/-- For a finite index type $\iota$, $\mathbb{Q} \otimes_{\mathbb{Z}} (\iota \to \mathbb{Z})$ has
$\mathbb{Q}$-dimension $|\iota|$. -/
theorem finrank_ratTensor_pi_int (ι : Type*) [Fintype ι] :
    Module.finrank ℚ (ℚ ⊗[ℤ] (ι → ℤ)) = Fintype.card ι := by
  classical
  rw [(ratTensorPiIntEquiv ι).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Scalar extension commutes with direct sums: $\mathbb{Q} \otimes_{\mathbb{Z}} (\iota \to_0
\mathbb{Z}) \simeq_{\mathbb{Q}} (\iota \to_0 \mathbb{Q})$. -/
def ratTensorFinsuppIntEquiv (ι : Type*) [DecidableEq ι] :
    (ℚ ⊗[ℤ] (ι →₀ ℤ)) ≃ₗ[ℚ] (ι →₀ ℚ) :=
  TensorProduct.finsuppScalarRight ℤ ℚ ℚ ι

/-- Definitional expansion of `TensorProduct.ratTensorFinsuppIntEquiv`. -/
lemma ratTensorFinsuppIntEquiv_def (ι : Type*) [DecidableEq ι] :
    ratTensorFinsuppIntEquiv ι = TensorProduct.finsuppScalarRight ℤ ℚ ℚ ι :=
  rfl

/-- Coordinatewise evaluation of `ratTensorFinsuppIntEquiv ι` on a pure tensor `q ⊗ₜ[ℤ] f`. -/
@[simp, grind =]
lemma ratTensorFinsuppIntEquiv_tmul_apply (ι : Type*) [DecidableEq ι] (q : ℚ) (f : ι →₀ ℤ)
    (i : ι) :
    ratTensorFinsuppIntEquiv ι (q ⊗ₜ[ℤ] f) i = f i • q :=
  TensorProduct.finsuppScalarRight_apply_tmul_apply q f i

/-- Evaluation of `(ratTensorFinsuppIntEquiv ι).symm` on `Finsupp.single i q`. -/
@[simp, grind =]
lemma ratTensorFinsuppIntEquiv_symm_single (ι : Type*) [DecidableEq ι] (i : ι) (q : ℚ) :
    (ratTensorFinsuppIntEquiv ι).symm (Finsupp.single i q) = q ⊗ₜ[ℤ] Finsupp.single i 1 :=
  TensorProduct.finsuppScalarRight_symm_apply_single i q

/-- The rationalization $\mathbb{Q} \otimes_{\mathbb{Z}} (\mathbb{N} \to_0 \mathbb{Z})$ of the
countably infinite free abelian group $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}$ is not
finite-dimensional over $\mathbb{Q}$. -/
theorem not_finite_ratTensor_finsupp_nat : ¬Module.Finite ℚ (ℚ ⊗[ℤ] (ℕ →₀ ℤ)) := by
  rw [Module.Finite.equiv_iff (ratTensorFinsuppIntEquiv ℕ)]
  intro h
  have : Finite ℕ :=
    Module.Basis.finite_index_of_rank_lt_aleph0 (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
      (Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ))
  exact Infinite.not_finite this

/-- For every $d \ge 1$ and $r \in \mathbb{N}$, the rationalization of
$(\bigoplus_{n \in \mathbb{N}} \mathbb{Z})^d \times \mathbb{Z}^r$ is infinite-dimensional over
$\mathbb{Q}$. -/
theorem not_finite_ratTensor_finsupp_prod {d r : ℕ} (hd : 0 < d) :
    ¬Module.Finite ℚ (ℚ ⊗[ℤ] ((Fin d → (ℕ →₀ ℤ)) × (Fin r → ℤ))) := by
  rw [finite_ratTensor_prod_iff, finite_ratTensor_pi_iff]
  rintro ⟨hpi, -⟩
  exact not_finite_ratTensor_finsupp_nat (hpi ⟨0, hd⟩)

end StandardGroups

end TensorProduct
