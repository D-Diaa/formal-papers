module

public import PaperLib.GroupTheory.FreeGroup.FoxCalculus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Fox Jacobian Matrices, Reidemeister–Schreier Cyclic Coverings, and Linear Pencils

Building on `PaperLib.GroupTheory.FreeGroup.FoxCalculus`, this module develops the matrix
calculus of evaluated Fox Jacobians over rings, the Reidemeister–Schreier generator and relator
lifts for finite cyclic coverings of deficiency-$1$ Seifert presentations, block flattening and
companion cyclic shift matrices $C_q(x)$, and the Reidemeister–Schreier Fox Jacobian linear pencil
theorem identifying the cyclic-covering Fox Jacobian with $\Upsilon(V - t U)(x)$.

## Main declarations

- `PaperLib.FreeGroup.foxJacobianMatrix`, `PaperLib.FreeGroup.foxJacobianMatrix_def`,
  `PaperLib.FreeGroup.foxJacobianMatrix_apply`,
  `PaperLib.FreeGroup.foxJacobianMatrix_eq_foxDeriv`,
  `PaperLib.FreeGroup.sum_foxJacobianMatrix_mul_sub_one`,
  `PaperLib.FreeGroup.foxJacobianMatrix_mulVec_sub_one`,
  `PaperLib.FreeGroup.foxJacobianMatrix_mulVec_sub_one_eq_zero`,
  `PaperLib.FreeGroup.foxJacobianMatrix_inv_of_map_eq_one`,
  `PaperLib.FreeGroup.foxJacobianMatrix_mul_of_map_eq_one`,
  `PaperLib.FreeGroup.foxJacobianMatrix_conj_of_map_eq_one`,
  `PaperLib.FreeGroup.foxJacobianMatrix_lift`,
  `PaperLib.FreeGroup.foxGroupDeriv_commutator_left_of_ne`,
  `PaperLib.FreeGroup.foxGroupDeriv_commutator_ne_zero`,
  `PaperLib.FreeGroup.exists_foxGroupDeriv_commutator_ne_zero`: evaluated Fox Jacobian matrices of
  relator families, Fox's fundamental row-sum and matrix-vector identities, Tietze-type
  relator-product, inverse, and conjugation formulas, the multivariable Fox Jacobian chain rule,
  and general-alphabet commutator witnesses.
- `PaperLib.FreeGroup.reidemeisterSchreierMeridian`,
  `PaperLib.FreeGroup.reidemeisterSchreierGenerator`,
  `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom`,
  `PaperLib.FreeGroup.reidemeisterSchreierSheetWord`,
  `PaperLib.FreeGroup.reidemeisterSchreierRelator`,
  `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom_meridian`,
  `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom_generator`,
  `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom_sheetWord`,
  `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom_relator`,
  `PaperLib.FreeGroup.foxGroupDeriv_reidemeisterSchreierSheetWord`,
  `PaperLib.FreeGroup.foxGroupDeriv_meridian_reidemeisterSchreierSheetWord`,
  `PaperLib.FreeGroup.map_foxGroupDeriv_reidemeisterSchreierSheetWord`,
  `PaperLib.FreeGroup.foxGroupDeriv_meridian_reidemeisterSchreierRelator`,
  `PaperLib.FreeGroup.map_foxGroupDeriv_meridian_reidemeisterSchreierRelator`: Reidemeister–Schreier
  cyclic covering lifts, conjugation equivariance of the covering homomorphism, and Fox partial
  derivatives of sheet-lifted words and relators with respect to sheet and meridian generators.
- `PaperLib.Matrix.flattenBlock`, `PaperLib.Matrix.companionCyclicShift`,
  `PaperLib.Matrix.upsilonLinearPencil`, `PaperLib.Matrix.reidemeisterSchreierJacobian`,
  `PaperLib.Matrix.companionCyclicShift_one_apply`,
  `PaperLib.Matrix.trace_companionCyclicShift_of_one_lt`,
  `PaperLib.Matrix.det_companionCyclicShift_two`,
  `PaperLib.Matrix.upsilonLinearPencil_eq_reidemeisterSchreierJacobian`,
  `PaperLib.Matrix.flattenBlock_upsilonLinearPencil`,
  `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian`,
  `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian_eq_reidemeisterSchreierJacobian`,
  `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian_eq_upsilonLinearPencil`,
  `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian_augmentation`,
  `PaperLib.FreeGroup.exists_reidemeisterSchreierFoxJacobian_nontrivial`: block matrix flattening,
  companion cyclic shift matrices $C_q(x)$ and their trace and determinant laws,
  the Reidemeister–Schreier Fox Jacobian linear pencil theorem, canonical cyclic-cover
  augmentation representations, and `[Nontrivial]` witnesses.
-/

public section

namespace PaperLib.FreeGroup

open _root_.FreeGroup

/-! ### Evaluated Fox Jacobian Matrices and General-Alphabet Commutator Calculus -/

section FoxJacobianMatrix

variable {J α β R S : Type*} [Ring R] [Ring S]

private lemma map_of_inv_eq_one_of_map_of_eq_one {G : Type*} [Group G]
    (ρ : MonoidAlgebra ℤ G →+* R) {g : G} (hg : ρ (MonoidAlgebra.of ℤ G g) = 1) :
    ρ (MonoidAlgebra.of ℤ G g⁻¹) = 1 := by
  have hmul : ρ (MonoidAlgebra.of ℤ G g⁻¹) * ρ (MonoidAlgebra.of ℤ G g) = 1 := by
    rw [← _root_.map_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, _root_.map_one]
  rwa [hg, mul_one] at hmul

/-- The evaluated Fox Jacobian matrix $\mathrm{Jac}(r, \rho) \in M_{J \times \alpha}(R)$ of a
family of free-group words $r : J \to \mathrm{F}(\alpha)$ under a ring homomorphism
$\rho : \mathbb{Z}[\mathrm{F}(\alpha)] \to R$, with $(a, b)$-entry
$\rho(\partial r_a / \partial b)$. -/
noncomputable def foxJacobianMatrix (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) : Matrix J α R :=
  _root_.Matrix.of fun a b ↦ ρ (foxGroupDeriv b (r a))

/-- Definitional unfolding of `PaperLib.FreeGroup.foxJacobianMatrix`. -/
lemma foxJacobianMatrix_def (r : J → FreeGroup α) (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) :
    foxJacobianMatrix r ρ = _root_.Matrix.of fun a b ↦ ρ (foxGroupDeriv b (r a)) := by
  rw [foxJacobianMatrix]

/-- Entrywise evaluation of `PaperLib.FreeGroup.foxJacobianMatrix r ρ` at `(a, b)`. -/
@[simp, grind =]
theorem foxJacobianMatrix_apply (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (a : J) (b : α) :
    foxJacobianMatrix r ρ a b = ρ (foxGroupDeriv b (r a)) := by
  rw [foxJacobianMatrix, _root_.Matrix.of_apply]

/-- Entrywise bridge expressing `PaperLib.FreeGroup.foxJacobianMatrix` via the
$\mathbb{Z}$-linear Fox partial derivative `FreeGroup.foxDeriv` applied to
`MonoidAlgebra.of ℤ _ (r a)`. -/
theorem foxJacobianMatrix_eq_foxDeriv (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (a : J) (b : α) :
    foxJacobianMatrix r ρ a b = ρ (foxDeriv b (MonoidAlgebra.of ℤ (FreeGroup α) (r a))) := by
  rw [foxJacobianMatrix_apply, foxDeriv_of]

/-- The evaluated Fox Jacobian of the constant identity relator family vanishes identically. -/
@[simp, grind =]
theorem foxJacobianMatrix_one (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) :
    foxJacobianMatrix (fun _ : J ↦ (1 : FreeGroup α)) ρ = 0 := by
  ext a b
  simp only [foxJacobianMatrix_apply, foxGroupDeriv_one, map_zero, _root_.Matrix.zero_apply]

/-- Functoriality of `PaperLib.FreeGroup.foxJacobianMatrix` under post-composition with
$f : R \to+* S$. -/
theorem map_foxJacobianMatrix (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (f : R →+* S) :
    (foxJacobianMatrix r ρ).map f = foxJacobianMatrix r (f.comp ρ) := by
  ext a b; simp only [_root_.Matrix.map_apply, foxJacobianMatrix_apply, RingHom.comp_apply]

/-- Functoriality of `PaperLib.FreeGroup.foxJacobianMatrix` along an injective generator map
$f : \alpha \to \beta$: restricting columns along $f$ recovers the Fox Jacobian over $\alpha$
evaluated under $\rho \circ \mathbb{Z}[\mathrm{F}(f)]$. -/
theorem foxJacobianMatrix_map_of_injective {f : α → β} (hf : Function.Injective f)
    (r : J → FreeGroup α) (ρ : MonoidAlgebra ℤ (FreeGroup β) →+* R) :
    (foxJacobianMatrix (fun a ↦ _root_.FreeGroup.map f (r a)) ρ).submatrix id f =
      foxJacobianMatrix r
        (ρ.comp (MonoidAlgebra.mapDomainRingHom ℤ (_root_.FreeGroup.map f))) := by
  ext a b
  simp only [_root_.Matrix.submatrix_apply, id_eq, foxJacobianMatrix_apply,
    foxGroupDeriv_map_of_injective hf, RingHom.comp_apply]

/-- Row-wise Fox fundamental identity for `PaperLib.FreeGroup.foxJacobianMatrix` over
`[Fintype α]`: $\sum_{b \in \alpha} \mathrm{Jac}(r, \rho)_{a, b} (\rho(b) - 1) = \rho(r_a) - 1$. -/
theorem sum_foxJacobianMatrix_mul_sub_one [Fintype α] (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) (a : J) :
    ∑ b : α, foxJacobianMatrix r ρ a b *
        (ρ (MonoidAlgebra.of ℤ (FreeGroup α) (_root_.FreeGroup.of b)) - 1) =
      ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r a)) - 1 := by
  simp only [foxJacobianMatrix_apply]; exact sum_map_foxGroupDeriv_mul_sub_one ρ (r a)

/-- When $\rho(r_a) = 1$, the $a$-th row of `PaperLib.FreeGroup.foxJacobianMatrix` annihilates
$b \mapsto \rho(b) - 1$. -/
theorem sum_foxJacobianMatrix_mul_sub_one_eq_zero [Fintype α] (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) {a : J}
    (hr : ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r a)) = 1) :
    ∑ b : α, foxJacobianMatrix r ρ a b *
        (ρ (MonoidAlgebra.of ℤ (FreeGroup α) (_root_.FreeGroup.of b)) - 1) = 0 := by
  rw [sum_foxJacobianMatrix_mul_sub_one, hr, sub_self]

/-- Matrix-vector Fox fundamental identity for `PaperLib.FreeGroup.foxJacobianMatrix`: multiplying
by the column vector $b \mapsto \rho(b) - 1$ yields $a \mapsto \rho(r_a) - 1$. -/
theorem foxJacobianMatrix_mulVec_sub_one [Fintype α] (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R) :
    (foxJacobianMatrix r ρ).mulVec
        (fun b : α ↦ ρ (MonoidAlgebra.of ℤ (FreeGroup α) (_root_.FreeGroup.of b)) - 1) =
      fun a : J ↦ ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r a)) - 1 := by
  funext a; exact sum_foxJacobianMatrix_mul_sub_one r ρ a

/-- When $\rho$ sends every relator $r_a$ to $1$, $b \mapsto \rho(b) - 1$ lies in the right kernel
of `PaperLib.FreeGroup.foxJacobianMatrix r ρ`. -/
theorem foxJacobianMatrix_mulVec_sub_one_eq_zero [Fintype α] (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R)
    (hr : ∀ a : J, ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r a)) = 1) :
    (foxJacobianMatrix r ρ).mulVec
        (fun b : α ↦ ρ (MonoidAlgebra.of ℤ (FreeGroup α) (_root_.FreeGroup.of b)) - 1) = 0 := by
  rw [foxJacobianMatrix_mulVec_sub_one]; funext a; simp only [hr a, sub_self, Pi.zero_apply]

/-- Inverting relators $r_a \mapsto r_a^{-1}$ negates `PaperLib.FreeGroup.foxJacobianMatrix`
whenever $\rho(r_a) = 1$ for all $a \in J$. -/
theorem foxJacobianMatrix_inv_of_map_eq_one (r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R)
    (hr : ∀ a : J, ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r a)) = 1) :
    foxJacobianMatrix (fun a ↦ (r a)⁻¹) ρ = -foxJacobianMatrix r ρ := by
  ext a b
  have hrinv := map_of_inv_eq_one_of_map_of_eq_one ρ (hr a)
  simp only [foxJacobianMatrix_apply, _root_.Matrix.neg_apply, foxGroupDeriv_inv, neg_mul,
    _root_.map_neg, _root_.map_mul, hrinv, one_mul]

/-- Multiplying relator families $a \mapsto r_{1, a} r_{2, a}$ adds their Fox Jacobian matrices
whenever $\rho(r_{1, a}) = 1$ for all $a \in J$. -/
theorem foxJacobianMatrix_mul_of_map_eq_one (r₁ r₂ : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R)
    (hr₁ : ∀ a : J, ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r₁ a)) = 1) :
    foxJacobianMatrix (fun a ↦ r₁ a * r₂ a) ρ =
      foxJacobianMatrix r₁ ρ + foxJacobianMatrix r₂ ρ := by
  ext a b
  simp only [foxJacobianMatrix_apply, _root_.Matrix.add_apply,
    map_foxGroupDeriv_mul_of_map_left_eq_one ρ b (r₁ a) (r₂ a) (hr₁ a)]

/-- Conjugating each relator $r_a$ by $w_a \in \mathrm{F}(\alpha)$ scales the $a$-th row of
`PaperLib.FreeGroup.foxJacobianMatrix` on the left by $\rho(w_a)$ whenever $\rho(r_a) = 1$ for
all $a$. -/
theorem foxJacobianMatrix_conj_of_map_eq_one (w r : J → FreeGroup α)
    (ρ : MonoidAlgebra ℤ (FreeGroup α) →+* R)
    (hr : ∀ a : J, ρ (MonoidAlgebra.of ℤ (FreeGroup α) (r a)) = 1) :
    foxJacobianMatrix (fun a ↦ w a * r a * (w a)⁻¹) ρ =
      _root_.Matrix.of fun a b ↦
        ρ (MonoidAlgebra.of ℤ (FreeGroup α) (w a)) * foxJacobianMatrix r ρ a b := by
  ext a b
  simp only [foxJacobianMatrix_apply, _root_.Matrix.of_apply,
    map_foxGroupDeriv_conj_of_map_eq_one ρ b (w a) (r a) (hr a)]

/-- **Multivariable Fox Jacobian Chain Rule**: for `[Fintype α]`, $r : J \to \mathrm{F}(\alpha)$,
and substitution $\varphi : \alpha \to \mathrm{F}(\beta)$, the Fox Jacobian of
$\mathrm{lift}\,\varphi \circ r$ factors as the matrix product of the pulled-back Fox Jacobian of
$r$ and the Fox Jacobian of $\varphi$. -/
theorem foxJacobianMatrix_lift [Fintype α] (r : J → FreeGroup α) (φ : α → FreeGroup β)
    (ρ : MonoidAlgebra ℤ (FreeGroup β) →+* R) :
    foxJacobianMatrix (fun a ↦ _root_.FreeGroup.lift φ (r a)) ρ =
      foxJacobianMatrix r
          (ρ.comp (MonoidAlgebra.mapDomainRingHom ℤ (_root_.FreeGroup.lift φ))) *
        foxJacobianMatrix φ ρ := by
  ext a c
  simp only [foxJacobianMatrix_apply, _root_.Matrix.mul_apply, foxGroupDeriv_lift, _root_.map_sum,
    _root_.map_mul, RingHom.comp_apply]

end FoxJacobianMatrix

section GeneralCommutatorCalculus

variable {α : Type*}

/-- For distinct generators $a \ne b$ in $\alpha$, the Fox partial derivative of the commutator
$a b a^{-1} b^{-1}$ with respect to $a$ equals $1 - a b a^{-1}$. -/
theorem foxGroupDeriv_commutator_left_of_ne {a b : α} (hab : a ≠ b) :
    foxGroupDeriv a (_root_.FreeGroup.of a * _root_.FreeGroup.of b *
        (_root_.FreeGroup.of a)⁻¹ * (_root_.FreeGroup.of b)⁻¹) =
      1 - MonoidAlgebra.of ℤ (FreeGroup α)
        (_root_.FreeGroup.of a * _root_.FreeGroup.of b * (_root_.FreeGroup.of a)⁻¹) := by
  simpa only [one_mul, _root_.map_one] using
    foxGroupDeriv_mul_of_mul_of_inv_mul a (foxGroupDeriv_one a)
      (foxGroupDeriv_of_ne hab.symm) (foxGroupDeriv_of_inv_ne hab.symm)

/-- For distinct generators $a \ne b$ in $\alpha$, the Fox partial derivative of the commutator
$a b a^{-1} b^{-1}$ with respect to $a$ is nonzero in $\mathbb{Z}[\mathrm{F}(\alpha)]$. -/
theorem foxGroupDeriv_commutator_ne_zero {a b : α} (hab : a ≠ b) :
    foxGroupDeriv a (_root_.FreeGroup.of a * _root_.FreeGroup.of b *
        (_root_.FreeGroup.of a)⁻¹ * (_root_.FreeGroup.of b)⁻¹) ≠ 0 := by
  intro h
  rw [foxGroupDeriv_commutator_left_of_ne hab, sub_eq_zero] at h
  have hne :
      (1 : FreeGroup α) ≠
        _root_.FreeGroup.of a * _root_.FreeGroup.of b * (_root_.FreeGroup.of a)⁻¹ := by
    intro heq
    have hconj : (1 : FreeGroup α) = _root_.FreeGroup.of b := by
      calc (1 : FreeGroup α)
        _ = (_root_.FreeGroup.of a)⁻¹ * 1 * _root_.FreeGroup.of a := by group
        _ = (_root_.FreeGroup.of a)⁻¹ *
              (_root_.FreeGroup.of a * _root_.FreeGroup.of b * (_root_.FreeGroup.of a)⁻¹) *
              _root_.FreeGroup.of a := by rw [← heq]
        _ = _root_.FreeGroup.of b := by group
    exact _root_.FreeGroup.one_ne_of b hconj
  have hcoeff := congrArg (fun z : MonoidAlgebra ℤ (FreeGroup α) ↦ z.coeff 1) h
  classical
  rw [MonoidAlgebra.one_def, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hcoeff
  omega

/-- Non-vacuity witness on any `[Nontrivial]` generator alphabet $\alpha$: there exist distinct
generators $a \ne b$ whose commutator $a b a^{-1} b^{-1}$ has nonzero Fox partial derivative with
respect to $a$, while $\partial b / \partial a = 0$. -/
theorem exists_foxGroupDeriv_commutator_ne_zero (α : Type*) [Nontrivial α] :
    ∃ a b : α, a ≠ b ∧
      foxGroupDeriv a (_root_.FreeGroup.of a * _root_.FreeGroup.of b *
        (_root_.FreeGroup.of a)⁻¹ * (_root_.FreeGroup.of b)⁻¹) ≠ 0 ∧
      foxGroupDeriv a (_root_.FreeGroup.of b) = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨a, b, hab, foxGroupDeriv_commutator_ne_zero hab, foxGroupDeriv_of_ne hab.symm⟩

end GeneralCommutatorCalculus

/-! ### Reidemeister–Schreier Cyclic Coverings -/

section ReidemeisterSchreier

/-- The covering meridian generator $\tau_q = \mathrm{inl}\,()$ of the $q$-fold cyclic cover free
group $\mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I))$. -/
def reidemeisterSchreierMeridian (q : ℕ) (I : Type*) : FreeGroup (Unit ⊕ (Fin q × I)) :=
  _root_.FreeGroup.of (Sum.inl ())

/-- Definitional unfolding of `PaperLib.FreeGroup.reidemeisterSchreierMeridian`. -/
lemma reidemeisterSchreierMeridian_def (q : ℕ) (I : Type*) :
    reidemeisterSchreierMeridian q I = _root_.FreeGroup.of (Sum.inl ()) := by
  rw [reidemeisterSchreierMeridian]

/-- The $j$-th sheet generator lift $a_{i, j} = \mathrm{inr}\,(j, i)$ in the $q$-fold cyclic cover
free group $\mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I))$. -/
def reidemeisterSchreierGenerator {q : ℕ} {I : Type*} (j : Fin q) (i : I) :
    FreeGroup (Unit ⊕ (Fin q × I)) :=
  _root_.FreeGroup.of (Sum.inr (j, i))

/-- Definitional unfolding of `PaperLib.FreeGroup.reidemeisterSchreierGenerator`. -/
lemma reidemeisterSchreierGenerator_def {q : ℕ} {I : Type*} (j : Fin q) (i : I) :
    reidemeisterSchreierGenerator j i = _root_.FreeGroup.of (Sum.inr (j, i)) := by
  rw [reidemeisterSchreierGenerator]

/-- The Reidemeister–Schreier covering homomorphism
$\iota_q : \mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I)) \to
\mathrm{F}(\mathrm{Unit} \oplus I)$ sending $\tau_q \mapsto x^q$ and
$a_{i, j} \mapsto x^j a_i x^{-j}$. -/
def reidemeisterSchreierCoveringHom (q : ℕ) (I : Type*) :
    FreeGroup (Unit ⊕ (Fin q × I)) →* FreeGroup (Unit ⊕ I) :=
  _root_.FreeGroup.lift (Sum.elim
    (fun _ ↦ (_root_.FreeGroup.of (Sum.inl ())) ^ q)
    (fun p ↦ (_root_.FreeGroup.of (Sum.inl ())) ^ (p.1 : ℕ) *
      _root_.FreeGroup.of (Sum.inr p.2) * ((_root_.FreeGroup.of (Sum.inl ())) ^ (p.1 : ℕ))⁻¹))

/-- Definitional unfolding of `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom`. -/
lemma reidemeisterSchreierCoveringHom_def (q : ℕ) (I : Type*) :
    reidemeisterSchreierCoveringHom q I =
      _root_.FreeGroup.lift (Sum.elim
        (fun _ ↦ (_root_.FreeGroup.of (Sum.inl ())) ^ q)
        (fun p ↦ (_root_.FreeGroup.of (Sum.inl ())) ^ (p.1 : ℕ) *
          _root_.FreeGroup.of (Sum.inr p.2) *
          ((_root_.FreeGroup.of (Sum.inl ())) ^ (p.1 : ℕ))⁻¹)) := by
  rw [reidemeisterSchreierCoveringHom]

/-- Under `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom`, $\tau_q$ maps to $x^q$. -/
@[simp, grind =]
theorem reidemeisterSchreierCoveringHom_meridian (q : ℕ) (I : Type*) :
    reidemeisterSchreierCoveringHom q I (reidemeisterSchreierMeridian q I) =
      (_root_.FreeGroup.of (Sum.inl ())) ^ q := by
  simp [reidemeisterSchreierCoveringHom, reidemeisterSchreierMeridian]

/-- Under `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom`, $a_{i, j}$ maps to
$x^j a_i x^{-j}$. -/
@[simp, grind =]
theorem reidemeisterSchreierCoveringHom_generator {q : ℕ} {I : Type*} (j : Fin q) (i : I) :
    reidemeisterSchreierCoveringHom q I (reidemeisterSchreierGenerator j i) =
      (_root_.FreeGroup.of (Sum.inl ())) ^ (j : ℕ) *
        _root_.FreeGroup.of (Sum.inr i) * ((_root_.FreeGroup.of (Sum.inl ())) ^ (j : ℕ))⁻¹ := by
  simp [reidemeisterSchreierCoveringHom, reidemeisterSchreierGenerator]

/-- Group homomorphism lifting words $w \in \mathrm{F}(I)$ in the commutator surface generators to
the $j$-th sheet $w^{(j)} \in \mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I))$. -/
def reidemeisterSchreierSheetWord (q : ℕ) {I : Type*} (j : Fin q) :
    FreeGroup I →* FreeGroup (Unit ⊕ (Fin q × I)) :=
  _root_.FreeGroup.map fun i : I ↦ (Sum.inr (j, i) : Unit ⊕ (Fin q × I))

/-- Definitional unfolding of `PaperLib.FreeGroup.reidemeisterSchreierSheetWord`. -/
lemma reidemeisterSchreierSheetWord_def (q : ℕ) {I : Type*} (j : Fin q) :
    reidemeisterSchreierSheetWord q j =
      _root_.FreeGroup.map fun i : I ↦ (Sum.inr (j, i) : Unit ⊕ (Fin q × I)) := by
  rw [reidemeisterSchreierSheetWord]

/-- Lifting a generator `FreeGroup.of i` to sheet `j` yields `reidemeisterSchreierGenerator j i`. -/
@[simp, grind =]
theorem reidemeisterSchreierSheetWord_of (q : ℕ) {I : Type*} (j : Fin q) (i : I) :
    reidemeisterSchreierSheetWord q j (_root_.FreeGroup.of i) =
      reidemeisterSchreierGenerator j i := by
  rw [reidemeisterSchreierSheetWord, reidemeisterSchreierGenerator, _root_.FreeGroup.map.of]

/-- Equivariance of `PaperLib.FreeGroup.reidemeisterSchreierSheetWord` under
`PaperLib.FreeGroup.reidemeisterSchreierCoveringHom`: lifting $w \in \mathrm{F}(I)$ to sheet $j$
maps to the $x^j$-conjugate of $w$ in $\mathrm{F}(\mathrm{Unit} \oplus I)$. -/
theorem reidemeisterSchreierCoveringHom_sheetWord (q : ℕ) {I : Type*} (j : Fin q)
    (w : FreeGroup I) :
    reidemeisterSchreierCoveringHom q I (reidemeisterSchreierSheetWord q j w) =
      (_root_.FreeGroup.of (Sum.inl ())) ^ (j : ℕ) *
        _root_.FreeGroup.map Sum.inr w * ((_root_.FreeGroup.of (Sum.inl ())) ^ (j : ℕ))⁻¹ := by
  induction w using _root_.FreeGroup.induction_on with
  | one => simp only [_root_.map_one, mul_one, mul_inv_cancel]
  | of i =>
    simp only [reidemeisterSchreierSheetWord_of, reidemeisterSchreierCoveringHom_generator,
      _root_.FreeGroup.map.of]
  | inv_of i ih => rw [_root_.map_inv, _root_.map_inv, ih, _root_.map_inv]; group
  | mul w₁ w₂ ih₁ ih₂ => rw [_root_.map_mul, _root_.map_mul, ih₁, ih₂, _root_.map_mul]; group

/-- The Reidemeister–Schreier lifted Seifert relator $r_{a, j}$ on sheet $j \in \mathrm{Fin}\,q$
for $q > 0$ (`[NeZero q]`) associated to push-off word families $u, v : I \to \mathrm{F}(I)$:
$r_{a, j} = u_a^{(j)} (v_a^{(j+1)})^{-1}$ when $j + 1 < q$, and
$r_{a, q-1} = u_a^{(q-1)} \tau_q (v_a^{(0)})^{-1} \tau_q^{-1}$ when $j + 1 = q$. -/
def reidemeisterSchreierRelator {q : ℕ} [NeZero q] {I : Type*} (u v : I → FreeGroup I)
    (j : Fin q) (a : I) : FreeGroup (Unit ⊕ (Fin q × I)) :=
  if h : (j : ℕ) + 1 < q then
    reidemeisterSchreierSheetWord q j (u a) *
      (reidemeisterSchreierSheetWord q ⟨(j : ℕ) + 1, h⟩ (v a))⁻¹
  else
    reidemeisterSchreierSheetWord q j (u a) *
      reidemeisterSchreierMeridian q I *
      (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
      (reidemeisterSchreierMeridian q I)⁻¹

/-- Definitional unfolding of `PaperLib.FreeGroup.reidemeisterSchreierRelator`. -/
lemma reidemeisterSchreierRelator_def {q : ℕ} [NeZero q] {I : Type*} (u v : I → FreeGroup I)
    (j : Fin q) (a : I) :
    reidemeisterSchreierRelator u v j a =
      if h : (j : ℕ) + 1 < q then
        reidemeisterSchreierSheetWord q j (u a) *
          (reidemeisterSchreierSheetWord q ⟨(j : ℕ) + 1, h⟩ (v a))⁻¹
      else
        reidemeisterSchreierSheetWord q j (u a) *
          reidemeisterSchreierMeridian q I *
          (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
          (reidemeisterSchreierMeridian q I)⁻¹ := by
  rw [reidemeisterSchreierRelator]

/-- Formula for `PaperLib.FreeGroup.reidemeisterSchreierRelator` on non-final sheets
`j + 1 < q`. -/
theorem reidemeisterSchreierRelator_of_lt {q : ℕ} [NeZero q] {I : Type*} (u v : I → FreeGroup I)
    {j : Fin q} (h : (j : ℕ) + 1 < q) (a : I) :
    reidemeisterSchreierRelator u v j a =
      reidemeisterSchreierSheetWord q j (u a) *
        (reidemeisterSchreierSheetWord q ⟨(j : ℕ) + 1, h⟩ (v a))⁻¹ := by
  rw [reidemeisterSchreierRelator_def]; simp only [h, ↓reduceDIte]

/-- Wrap-around formula for `PaperLib.FreeGroup.reidemeisterSchreierRelator` on the final sheet
`¬ j + 1 < q`. -/
theorem reidemeisterSchreierRelator_of_not_lt {q : ℕ} [NeZero q] {I : Type*}
    (u v : I → FreeGroup I) {j : Fin q} (h : ¬ (j : ℕ) + 1 < q) (a : I) :
    reidemeisterSchreierRelator u v j a =
      reidemeisterSchreierSheetWord q j (u a) *
        reidemeisterSchreierMeridian q I *
        (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
        (reidemeisterSchreierMeridian q I)⁻¹ := by
  rw [reidemeisterSchreierRelator_def]; simp only [h, ↓reduceDIte]

/-- Under `PaperLib.FreeGroup.reidemeisterSchreierCoveringHom`, every lifted relator $r_{a, j}$ on
sheet $j$ maps to the $x^j$-conjugate of the base Seifert relator $u_a x v_a^{-1} x^{-1}$ in
$\mathrm{F}(\mathrm{Unit} \oplus I)$. -/
theorem reidemeisterSchreierCoveringHom_relator {q : ℕ} [NeZero q] {I : Type*}
    (u v : I → FreeGroup I) (j : Fin q) (a : I) :
    reidemeisterSchreierCoveringHom q I (reidemeisterSchreierRelator u v j a) =
      (_root_.FreeGroup.of (Sum.inl ())) ^ (j : ℕ) *
        (_root_.FreeGroup.map Sum.inr (u a) *
          _root_.FreeGroup.of (Sum.inl ()) *
          (_root_.FreeGroup.map Sum.inr (v a))⁻¹ *
          (_root_.FreeGroup.of (Sum.inl ()))⁻¹) *
        ((_root_.FreeGroup.of (Sum.inl ())) ^ (j : ℕ))⁻¹ := by
  rw [reidemeisterSchreierRelator_def]
  split_ifs with h
  · rw [_root_.map_mul, _root_.map_inv, reidemeisterSchreierCoveringHom_sheetWord,
      reidemeisterSchreierCoveringHom_sheetWord]
    simp only [pow_succ]; group
  · have hj : q = (j : ℕ) + 1 := by omega
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv,
      reidemeisterSchreierCoveringHom_sheetWord, reidemeisterSchreierCoveringHom_meridian,
      reidemeisterSchreierCoveringHom_sheetWord]
    simp only [hj, pow_succ, pow_zero]; group

/-- Fox partial derivative of a lifted sheet word $w^{(j)}$ with respect to a sheet generator
$a_{b, k}$: it equals the sheet-embedded Fox derivative of $w$ when $k = j$, and $0$ otherwise. -/
theorem foxGroupDeriv_reidemeisterSchreierSheetWord {q : ℕ} {I : Type*} (j k : Fin q) (b : I)
    (w : FreeGroup I) :
    foxGroupDeriv (Sum.inr (k, b) : Unit ⊕ (Fin q × I)) (reidemeisterSchreierSheetWord q j w) =
      if k = j then
        MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q j) (foxGroupDeriv b w)
      else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    rw [reidemeisterSchreierSheetWord_def,
      foxGroupDeriv_map_of_injective (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2) b w,
      MonoidAlgebra.mapDomainRingHom_apply]
  · simp only [hkj, ↓reduceIte]
    rw [reidemeisterSchreierSheetWord_def]
    exact foxGroupDeriv_map_eq_zero_of_notMem_range
      (fun ⟨_, h⟩ ↦ hkj (Prod.mk.inj (Sum.inr.inj h)).1.symm) w

/-- The Fox partial derivative of any lifted sheet word $w^{(j)}$ with respect to the covering
meridian $\tau_q = \mathrm{inl}\,()$ vanishes identically. -/
@[simp, grind =]
theorem foxGroupDeriv_meridian_reidemeisterSchreierSheetWord {q : ℕ} {I : Type*}
    (j : Fin q) (w : FreeGroup I) :
    foxGroupDeriv (Sum.inl () : Unit ⊕ (Fin q × I)) (reidemeisterSchreierSheetWord q j w) = 0 := by
  rw [reidemeisterSchreierSheetWord_def]
  exact foxGroupDeriv_map_eq_zero_of_notMem_range (fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h) w

/-- Under a ring homomorphism $\rho$ agreeing with $\rho_0$ on every sheet $j \in \mathrm{Fin}\,q$,
the Fox derivative of $w^{(j)}$ with respect to $a_{b, k}$ evaluates to
$\delta_{j, k} \rho_0(\partial w / \partial b)$. -/
theorem map_foxGroupDeriv_reidemeisterSchreierSheetWord {q : ℕ} {I R : Type*} [Ring R]
    (ρ₀ : MonoidAlgebra ℤ (FreeGroup I) →+* R)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R)
    (h_sheet : ∀ (j : Fin q) (z : MonoidAlgebra ℤ (FreeGroup I)),
      ρ (MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q j) z) = ρ₀ z)
    (j k : Fin q) (b : I) (w : FreeGroup I) :
    ρ (foxGroupDeriv (Sum.inr (k, b) : Unit ⊕ (Fin q × I))
        (reidemeisterSchreierSheetWord q j w)) =
      if j = k then ρ₀ (foxGroupDeriv b w) else 0 := by
  rw [foxGroupDeriv_reidemeisterSchreierSheetWord]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, h_sheet]
  · simp only [hjk, Ne.symm hjk, ↓reduceIte, map_zero]

/-- Exact group-ring formula for $\partial r_{a, j} / \partial \tau_q$: $0$ when $j + 1 < q$, and
$u_a^{(j)} (1 - \tau_q (v_a^{(0)})^{-1} \tau_q^{-1})$ when $j + 1 = q$. -/
theorem foxGroupDeriv_meridian_reidemeisterSchreierRelator {q : ℕ} [NeZero q] {I : Type*}
    (u v : I → FreeGroup I) (j : Fin q) (a : I) :
    foxGroupDeriv (Sum.inl () : Unit ⊕ (Fin q × I)) (reidemeisterSchreierRelator u v j a) =
      if (j : ℕ) + 1 < q then 0
      else
        MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
            (reidemeisterSchreierSheetWord q j (u a)) *
          (1 - MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
            (reidemeisterSchreierMeridian q I *
              (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
              (reidemeisterSchreierMeridian q I)⁻¹)) := by
  by_cases h : (j : ℕ) + 1 < q
  · rw [reidemeisterSchreierRelator_of_lt u v h a]
    simp only [h, ↓reduceIte, foxGroupDeriv_mul, foxGroupDeriv_inv,
      foxGroupDeriv_meridian_reidemeisterSchreierSheetWord, mul_zero, add_zero]
  · rw [reidemeisterSchreierRelator_of_not_lt u v h a]
    have hassoc :
        reidemeisterSchreierSheetWord q j (u a) * reidemeisterSchreierMeridian q I *
            (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
            (reidemeisterSchreierMeridian q I)⁻¹ =
          reidemeisterSchreierSheetWord q j (u a) *
            (reidemeisterSchreierMeridian q I *
              (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
              (reidemeisterSchreierMeridian q I)⁻¹) := by group
    rw [hassoc, foxGroupDeriv_mul, foxGroupDeriv_meridian_reidemeisterSchreierSheetWord, zero_add,
      foxGroupDeriv_conj]
    simp only [h, ↓reduceIte, foxGroupDeriv_inv,
      foxGroupDeriv_meridian_reidemeisterSchreierSheetWord, mul_zero, add_zero,
      reidemeisterSchreierMeridian_def, foxGroupDeriv_of_self, mul_one]

/-- Under any ring homomorphism $\rho$ agreeing with $\rho_0$ on every sheet, if $\rho_0(v_a) = 1$,
then $\rho(\partial r_{a, j} / \partial \tau_q) = 0$ on every sheet $j \in \mathrm{Fin}\,q$. -/
theorem map_foxGroupDeriv_meridian_reidemeisterSchreierRelator {q : ℕ} [NeZero q]
    {I R : Type*} [Ring R] (u v : I → FreeGroup I)
    (ρ₀ : MonoidAlgebra ℤ (FreeGroup I) →+* R)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R)
    (h_sheet : ∀ (j : Fin q) (z : MonoidAlgebra ℤ (FreeGroup I)),
      ρ (MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q j) z) = ρ₀ z)
    {a : I} (hva : ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) (v a)) = 1) (j : Fin q) :
    ρ (foxGroupDeriv (Sum.inl () : Unit ⊕ (Fin q × I))
        (reidemeisterSchreierRelator u v j a)) = 0 := by
  rw [foxGroupDeriv_meridian_reidemeisterSchreierRelator]
  split_ifs with h
  · exact map_zero ρ
  · have hv0 :
        ρ (MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
          (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))) = 1 := by
      have hmap : MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
          (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a)) =
        MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩)
          (MonoidAlgebra.of ℤ (FreeGroup I) (v a)) := by simp [MonoidAlgebra.of_apply]
      rw [hmap, h_sheet, hva]
    have hv0_inv := map_of_inv_eq_one_of_map_of_eq_one ρ hv0
    have hconj :
        ρ (MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
          (reidemeisterSchreierMeridian q I *
            (reidemeisterSchreierSheetWord q ⟨0, NeZero.pos q⟩ (v a))⁻¹ *
            (reidemeisterSchreierMeridian q I)⁻¹)) = 1 := by
      rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, hv0_inv, mul_one,
        ← _root_.map_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, _root_.map_one]
    rw [_root_.map_mul, _root_.map_sub, _root_.map_one, hconj, sub_self, mul_zero]

end ReidemeisterSchreier

end PaperLib.FreeGroup

/-! ### Block Flattening, Companion Cyclic Shift Matrices, and Linear Matrix Pencils -/

namespace PaperLib.Matrix

section FlattenBlock

/-- Flatten a $q \times q$ block matrix of $I \times I$ matrices into a single
$(\mathrm{Fin}\,q \times I) \times (\mathrm{Fin}\,q \times I)$ matrix over $R$. -/
def flattenBlock {q : ℕ} {I R : Type*}
    (M : Matrix (Fin q) (Fin q) (Matrix I I R)) : Matrix (Fin q × I) (Fin q × I) R :=
  _root_.Matrix.of fun p₁ p₂ ↦ M p₁.1 p₂.1 p₁.2 p₂.2

/-- Definitional unfolding of `PaperLib.Matrix.flattenBlock`. -/
lemma flattenBlock_def {q : ℕ} {I R : Type*} (M : Matrix (Fin q) (Fin q) (Matrix I I R)) :
    flattenBlock M = _root_.Matrix.of fun p₁ p₂ ↦ M p₁.1 p₂.1 p₁.2 p₂.2 := by rw [flattenBlock]

/-- Entrywise evaluation of `PaperLib.Matrix.flattenBlock M` at
`(p₁, p₂) : (Fin q × I) × (Fin q × I)`. -/
@[simp, grind =]
lemma flattenBlock_apply {q : ℕ} {I R : Type*}
    (M : Matrix (Fin q) (Fin q) (Matrix I I R)) (p₁ p₂ : Fin q × I) :
    flattenBlock M p₁ p₂ = M p₁.1 p₂.1 p₁.2 p₂.2 := by rw [flattenBlock, _root_.Matrix.of_apply]

end FlattenBlock

section CompanionAndPencil

variable {I R : Type*} [Ring R]

/-- The $q \times q$ companion cyclic shift matrix $C_q(x)$ over $R$, with superdiagonal entries $1$
at $(j, j + 1)$ for $j + 1 < q$, bottom-left wrap-around entry $x$ at $(q - 1, 0)$, and $0$
elsewhere. -/
def companionCyclicShift (q : ℕ) (x : R) : Matrix (Fin q) (Fin q) R :=
  _root_.Matrix.of fun j k : Fin q ↦
    if j.val + 1 < q then
      if k.val = j.val + 1 then 1 else 0
    else
      if k.val = 0 then x else 0

/-- Definitional unfolding of `PaperLib.Matrix.companionCyclicShift`. -/
lemma companionCyclicShift_def (q : ℕ) (x : R) :
    companionCyclicShift q x =
      _root_.Matrix.of fun j k : Fin q ↦
        if j.val + 1 < q then
          if k.val = j.val + 1 then 1 else 0
        else
          if k.val = 0 then x else 0 := by rw [companionCyclicShift]

/-- Entrywise evaluation of `PaperLib.Matrix.companionCyclicShift q x` at `(j, k)`. -/
@[simp, grind =]
lemma companionCyclicShift_apply (q : ℕ) (x : R) (j k : Fin q) :
    companionCyclicShift q x j k =
      if j.val + 1 < q then
        if k.val = j.val + 1 then 1 else 0
      else
        if k.val = 0 then x else 0 := by rw [companionCyclicShift, _root_.Matrix.of_apply]

/-- For $q = 1$, the $1 \times 1$ companion cyclic shift matrix $C_1(x)$ has sole entry $x$. -/
theorem companionCyclicShift_one_apply (x : R) (j k : Fin 1) :
    companionCyclicShift 1 x j k = x := by rw [companionCyclicShift_apply]; simp

/-- When $q > 1$, every diagonal entry of `PaperLib.Matrix.companionCyclicShift q x` vanishes. -/
theorem companionCyclicShift_diag_of_one_lt {q : ℕ} (hq : 1 < q) (x : R) (j : Fin q) :
    companionCyclicShift q x j j = 0 := by
  rw [companionCyclicShift_apply]; split_ifs <;> first | omega | rfl

/-- When $q > 1$, the trace of `PaperLib.Matrix.companionCyclicShift q x` vanishes. -/
theorem trace_companionCyclicShift_of_one_lt {q : ℕ} (hq : 1 < q) (x : R) :
    (companionCyclicShift q x).trace = 0 := by
  simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, companionCyclicShift_diag_of_one_lt hq,
    Finset.sum_const_zero]

/-- Cyclic shift evaluation $\Upsilon(V - t U)(x)$ of the linear matrix pencil $V - t U$ at
$t \mapsto C_q(x)$, with $(j, k)$-block $\delta_{j, k} V - C_q(x)_{j, k} U$. -/
def upsilonLinearPencil (q : ℕ) (V U : Matrix I I R) (x : R) :
    Matrix (Fin q) (Fin q) (Matrix I I R) :=
  _root_.Matrix.of fun j k : Fin q ↦
    (if j = k then V else 0) - _root_.Matrix.of fun a b ↦ companionCyclicShift q x j k * U a b

/-- Definitional unfolding of `PaperLib.Matrix.upsilonLinearPencil`. -/
lemma upsilonLinearPencil_def (q : ℕ) (V U : Matrix I I R) (x : R) :
    upsilonLinearPencil q V U x =
      _root_.Matrix.of fun j k : Fin q ↦
        (if j = k then V else 0) -
          _root_.Matrix.of fun a b ↦ companionCyclicShift q x j k * U a b := by
  rw [upsilonLinearPencil]

/-- Entrywise evaluation of `PaperLib.Matrix.upsilonLinearPencil q V U x` at block `(j, k)` and
`(a, b)`. -/
@[simp, grind =]
lemma upsilonLinearPencil_apply (q : ℕ) (V U : Matrix I I R) (x : R)
    (j k : Fin q) (a b : I) :
    upsilonLinearPencil q V U x j k a b =
      (if j = k then V else 0) a b - companionCyclicShift q x j k * U a b := by
  rw [upsilonLinearPencil, _root_.Matrix.of_apply, _root_.Matrix.sub_apply, _root_.Matrix.of_apply]

/-- Algebraic Reidemeister–Schreier Jacobian block matrix $\mathcal{J}_q(V, U, x)$ of $I \times I$
blocks over $R$:
$\mathcal{J}_q(V, U, x)_{j, k} = \delta_{j, k} V - \delta_{k, j+1} U$ when $j + 1 < q$, and
$\delta_{j, k} V - \delta_{k, 0} (x \cdot U)$ when $j + 1 = q$. -/
def reidemeisterSchreierJacobian (q : ℕ) (V U : Matrix I I R) (x : R) :
    Matrix (Fin q) (Fin q) (Matrix I I R) :=
  _root_.Matrix.of fun j k : Fin q ↦
    (if j = k then V else 0) -
      if j.val + 1 < q then
        if k.val = j.val + 1 then U else 0
      else
        if k.val = 0 then _root_.Matrix.of (fun a b ↦ x * U a b) else 0

/-- Definitional unfolding of `PaperLib.Matrix.reidemeisterSchreierJacobian`. -/
lemma reidemeisterSchreierJacobian_def (q : ℕ) (V U : Matrix I I R) (x : R) :
    reidemeisterSchreierJacobian q V U x =
      _root_.Matrix.of fun j k : Fin q ↦
        (if j = k then V else 0) -
          if j.val + 1 < q then
            if k.val = j.val + 1 then U else 0
          else
            if k.val = 0 then _root_.Matrix.of (fun a b ↦ x * U a b) else 0 := by
  rw [reidemeisterSchreierJacobian]

/-- Entrywise evaluation of `PaperLib.Matrix.reidemeisterSchreierJacobian q V U x` at block
`(j, k)` and `(a, b)`. -/
@[simp, grind =]
lemma reidemeisterSchreierJacobian_apply (q : ℕ) (V U : Matrix I I R) (x : R)
    (j k : Fin q) (a b : I) :
    reidemeisterSchreierJacobian q V U x j k a b =
      (if j = k then V else 0) a b -
        (if j.val + 1 < q then
          if k.val = j.val + 1 then U else 0
        else
          if k.val = 0 then _root_.Matrix.of (fun a' b' ↦ x * U a' b') else 0) a b := by
  rw [reidemeisterSchreierJacobian, _root_.Matrix.of_apply, _root_.Matrix.sub_apply]

/-- Evaluating the linear matrix pencil $V - t U$ at the companion cyclic shift matrix $C_q(x)$
coincides entrywise with $\mathcal{J}_q(V, U, x)$. -/
theorem upsilonLinearPencil_eq_reidemeisterSchreierJacobian (q : ℕ) (V U : Matrix I I R) (x : R) :
    upsilonLinearPencil q V U x = reidemeisterSchreierJacobian q V U x := by
  ext j k a b
  simp only [upsilonLinearPencil_apply, reidemeisterSchreierJacobian_apply,
    companionCyclicShift_apply]
  apply congr_arg₂ (· - ·) rfl
  split_ifs <;> simp

/-- Flattening $\Upsilon(V - t U)(x)$ yields the flattened algebraic Reidemeister–Schreier Jacobian
$\mathcal{J}_q(V, U, x)$. -/
theorem flattenBlock_upsilonLinearPencil (q : ℕ) (V U : Matrix I I R) (x : R) :
    flattenBlock (upsilonLinearPencil q V U x) =
      flattenBlock (reidemeisterSchreierJacobian q V U x) := by
  rw [upsilonLinearPencil_eq_reidemeisterSchreierJacobian]

/-- Over any nontrivial ring $R$, $C_2(1) \ne 0$ and $C_2(1) \ne I_2$. -/
theorem companionCyclicShift_two_one_ne [Nontrivial R] :
    companionCyclicShift 2 (1 : R) ≠ 0 ∧ companionCyclicShift 2 (1 : R) ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h0
    simp only [companionCyclicShift_apply, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
      Nat.one_lt_ofNat, ↓reduceIte, _root_.Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h1
    simp only [companionCyclicShift_apply, Fin.val_zero, Nat.reduceAdd, Nat.one_lt_ofNat,
      ↓reduceIte, _root_.Matrix.one_apply] at h
    exact one_ne_zero h.symm

end CompanionAndPencil

section CompanionDeterminant

variable {R : Type*} [CommRing R]

/-- Determinant of the $1 \times 1$ companion cyclic shift matrix: $\det C_1(x) = x$. -/
theorem det_companionCyclicShift_one (x : R) :
    (companionCyclicShift 1 x).det = x := by
  rw [_root_.Matrix.det_fin_one, companionCyclicShift_one_apply]

/-- Determinant of the $2 \times 2$ companion cyclic shift matrix: $\det C_2(x) = -x$. -/
theorem det_companionCyclicShift_two (x : R) :
    (companionCyclicShift 2 x).det = -x := by
  rw [_root_.Matrix.det_fin_two]; simp [companionCyclicShift_apply]

/-- Over any nontrivial commutative ring $R$, $\det C_2(1) = -1 \ne 0$ and $\det C_2(0) = 0$. -/
theorem det_companionCyclicShift_two_ne_zero_and_eq_zero [Nontrivial R] :
    (companionCyclicShift 2 (1 : R)).det ≠ 0 ∧ (companionCyclicShift 2 (0 : R)).det = 0 := by
  rw [det_companionCyclicShift_two, det_companionCyclicShift_two, neg_zero]
  exact ⟨neg_ne_zero.mpr one_ne_zero, rfl⟩

end CompanionDeterminant

end PaperLib.Matrix

/-! ### Reidemeister–Schreier Fox Jacobian Linear Pencil Theorem -/

namespace PaperLib.FreeGroup

open _root_.FreeGroup

section FoxJacobianPencil

variable {I R : Type*} [Ring R]

/-- The Fox Jacobian block matrix of the Reidemeister–Schreier cyclic cover relators $r_{a, j}$
with respect to the sheet generators $a_{b, k}$, evaluated under a ring homomorphism
$\rho : \mathbb{Z}[\mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I))] \to R$. -/
noncomputable def reidemeisterSchreierFoxJacobian (q : ℕ) [NeZero q] (u v : I → FreeGroup I)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R) :
    Matrix (Fin q) (Fin q) (Matrix I I R) :=
  _root_.Matrix.of fun j k ↦ _root_.Matrix.of fun a b ↦
    ρ (foxGroupDeriv (Sum.inr (k, b) : Unit ⊕ (Fin q × I)) (reidemeisterSchreierRelator u v j a))

/-- Definitional unfolding of `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian`. -/
lemma reidemeisterSchreierFoxJacobian_def (q : ℕ) [NeZero q] (u v : I → FreeGroup I)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R) :
    reidemeisterSchreierFoxJacobian q u v ρ =
      _root_.Matrix.of fun j k ↦ _root_.Matrix.of fun a b ↦
        ρ (foxGroupDeriv (Sum.inr (k, b) : Unit ⊕ (Fin q × I))
          (reidemeisterSchreierRelator u v j a)) := by
  rw [reidemeisterSchreierFoxJacobian]

/-- Entrywise evaluation of `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian` at block `(j, k)`
and generator pair `(a, b)`. -/
@[simp, grind =]
lemma reidemeisterSchreierFoxJacobian_apply (q : ℕ) [NeZero q] (u v : I → FreeGroup I)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R)
    (j k : Fin q) (a b : I) :
    reidemeisterSchreierFoxJacobian q u v ρ j k a b =
      ρ (foxGroupDeriv (Sum.inr (k, b) : Unit ⊕ (Fin q × I))
        (reidemeisterSchreierRelator u v j a)) := by
  rw [reidemeisterSchreierFoxJacobian, _root_.Matrix.of_apply, _root_.Matrix.of_apply]

/-- **Reidemeister–Schreier Fox Jacobian Theorem**: for any $q > 0$ (`[NeZero q]`), push-off word
families $u, v : I \to \mathrm{F}(I)$, and ring homomorphisms
$\rho_0 : \mathbb{Z}[\mathrm{F}(I)] \to R$ and
$\rho : \mathbb{Z}[\mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I))] \to R$ such that
$\rho$ agrees with $\rho_0$ on each sheet, sends $\tau_q \mapsto x$, and sends $u_a, v_a \mapsto 1$,
the Fox Jacobian of the lifted relators equals `PaperLib.Matrix.reidemeisterSchreierJacobian` at
$V_{a, b} = \rho_0(\partial u_a / \partial b)$ and
$U_{a, b} = \rho_0(\partial v_a / \partial b)$. -/
theorem reidemeisterSchreierFoxJacobian_eq_reidemeisterSchreierJacobian
    (q : ℕ) [NeZero q] (u v : I → FreeGroup I)
    (ρ₀ : MonoidAlgebra ℤ (FreeGroup I) →+* R)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R) (x : R)
    (h_sheet : ∀ (j : Fin q) (z : MonoidAlgebra ℤ (FreeGroup I)),
      ρ (MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q j) z) = ρ₀ z)
    (h_mer : ρ (MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
      (reidemeisterSchreierMeridian q I)) = x)
    (hu : ∀ a : I, ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) (u a)) = 1)
    (hv : ∀ a : I, ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) (v a)) = 1) :
    reidemeisterSchreierFoxJacobian q u v ρ =
      PaperLib.Matrix.reidemeisterSchreierJacobian q
        (_root_.Matrix.of fun a b ↦ ρ₀ (foxGroupDeriv b (u a)))
        (_root_.Matrix.of fun a b ↦ ρ₀ (foxGroupDeriv b (v a))) x := by
  have h_word_one : ∀ (j : Fin q) (w : FreeGroup I),
      ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) w) = 1 →
      ρ (MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
        (reidemeisterSchreierSheetWord q j w)) = 1 := by
    intro j w hw
    have hmap : MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
        (reidemeisterSchreierSheetWord q j w) =
      MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q j)
        (MonoidAlgebra.of ℤ (FreeGroup I) w) := by simp [MonoidAlgebra.of_apply]
    rw [hmap, h_sheet, hw]
  have h_word_inv_one : ∀ (j : Fin q) (w : FreeGroup I),
      ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) w) = 1 →
      ρ (MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
        (reidemeisterSchreierSheetWord q j w)⁻¹) = 1 :=
    fun j w hw ↦ map_of_inv_eq_one_of_map_of_eq_one ρ (h_word_one j w hw)
  have h_mer_deriv : ∀ (k : Fin q) (b : I),
      foxGroupDeriv (Sum.inr (k, b) : Unit ⊕ (Fin q × I))
        (reidemeisterSchreierMeridian q I) = 0 := fun _ _ ↦ by
    rw [reidemeisterSchreierMeridian_def]; exact foxGroupDeriv_of_ne Sum.inl_ne_inr
  ext j k a b
  rw [reidemeisterSchreierFoxJacobian_apply, PaperLib.Matrix.reidemeisterSchreierJacobian_apply]
  by_cases h : j.val + 1 < q
  · rw [reidemeisterSchreierRelator_of_lt u v h a]
    simp only [h, ↓reduceIte]
    rw [foxGroupDeriv_mul, foxGroupDeriv_inv, _root_.map_add, _root_.map_mul,
      neg_mul, _root_.map_neg, _root_.map_mul,
      h_word_one j (u a) (hu a), h_word_inv_one ⟨j.val + 1, h⟩ (v a) (hv a),
      one_mul, one_mul, ← sub_eq_add_neg,
      map_foxGroupDeriv_reidemeisterSchreierSheetWord ρ₀ ρ h_sheet j k b (u a),
      map_foxGroupDeriv_reidemeisterSchreierSheetWord ρ₀ ρ h_sheet ⟨j.val + 1, h⟩ k b (v a)]
    apply congr_arg₂ (· - ·)
    · by_cases hjk : j = k <;>
        simp only [hjk, ↓reduceIte, _root_.Matrix.of_apply, _root_.Matrix.zero_apply]
    · by_cases hk : k.val = j.val + 1
      · have hjk : (⟨j.val + 1, h⟩ : Fin q) = k := Fin.ext hk.symm
        simp only [hk, hjk, ↓reduceIte, _root_.Matrix.of_apply]
      · have hjk : (⟨j.val + 1, h⟩ : Fin q) ≠ k := fun h_eq ↦ hk (congr_arg Fin.val h_eq).symm
        simp only [hk, hjk, ↓reduceIte, _root_.Matrix.zero_apply]
  · rw [reidemeisterSchreierRelator_of_not_lt u v h a]
    simp only [h, ↓reduceIte]
    rw [foxGroupDeriv_mul, foxGroupDeriv_mul, foxGroupDeriv_mul, foxGroupDeriv_inv,
      foxGroupDeriv_inv, h_mer_deriv k b, mul_zero, mul_zero, mul_zero, add_zero, add_zero,
      _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_mul, neg_mul, _root_.map_neg,
      _root_.map_mul, h_word_one j (u a) (hu a), h_mer,
      h_word_inv_one ⟨0, NeZero.pos q⟩ (v a) (hv a),
      one_mul, one_mul, mul_neg, ← sub_eq_add_neg,
      map_foxGroupDeriv_reidemeisterSchreierSheetWord ρ₀ ρ h_sheet j k b (u a),
      map_foxGroupDeriv_reidemeisterSchreierSheetWord ρ₀ ρ h_sheet ⟨0, NeZero.pos q⟩ k b (v a)]
    apply congr_arg₂ (· - ·)
    · by_cases hjk : j = k <;>
        simp only [hjk, ↓reduceIte, _root_.Matrix.of_apply, _root_.Matrix.zero_apply]
    · by_cases hk : k.val = 0
      · have h0k : (⟨0, NeZero.pos q⟩ : Fin q) = k := Fin.ext hk.symm
        simp only [hk, h0k, ↓reduceIte, _root_.Matrix.of_apply]
      · have h0k : (⟨0, NeZero.pos q⟩ : Fin q) ≠ k := fun h_eq ↦ hk (congr_arg Fin.val h_eq).symm
        simp only [hk, h0k, ↓reduceIte, _root_.Matrix.zero_apply, mul_zero]

/-- **Reidemeister–Schreier Fox Jacobian Linear Pencil Theorem**: under a sheet-compatible
representation $\rho$ sending $\tau_q \mapsto x$ and $u_a, v_a \mapsto 1$, the Fox Jacobian of the
cyclic covering relators coincides with `PaperLib.Matrix.upsilonLinearPencil` of $V - t U$. -/
theorem reidemeisterSchreierFoxJacobian_eq_upsilonLinearPencil
    (q : ℕ) [NeZero q] (u v : I → FreeGroup I)
    (ρ₀ : MonoidAlgebra ℤ (FreeGroup I) →+* R)
    (ρ : MonoidAlgebra ℤ (FreeGroup (Unit ⊕ (Fin q × I))) →+* R) (x : R)
    (h_sheet : ∀ (j : Fin q) (z : MonoidAlgebra ℤ (FreeGroup I)),
      ρ (MonoidAlgebra.mapDomain (reidemeisterSchreierSheetWord q j) z) = ρ₀ z)
    (h_mer : ρ (MonoidAlgebra.of ℤ (FreeGroup (Unit ⊕ (Fin q × I)))
      (reidemeisterSchreierMeridian q I)) = x)
    (hu : ∀ a : I, ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) (u a)) = 1)
    (hv : ∀ a : I, ρ₀ (MonoidAlgebra.of ℤ (FreeGroup I) (v a)) = 1) :
    reidemeisterSchreierFoxJacobian q u v ρ =
      PaperLib.Matrix.upsilonLinearPencil q
        (_root_.Matrix.of fun a b ↦ ρ₀ (foxGroupDeriv b (u a)))
        (_root_.Matrix.of fun a b ↦ ρ₀ (foxGroupDeriv b (v a))) x := by
  rw [PaperLib.Matrix.upsilonLinearPencil_eq_reidemeisterSchreierJacobian,
    reidemeisterSchreierFoxJacobian_eq_reidemeisterSchreierJacobian q u v ρ₀ ρ x h_sheet h_mer
      hu hv]

/-- Specialization of `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian_eq_upsilonLinearPencil`
to the trivial $R$-valued augmentation homomorphism
$\varepsilon_R : \mathbb{Z}[\mathrm{F}(\mathrm{Unit} \oplus (\mathrm{Fin}\,q \times I))] \to R$. -/
theorem reidemeisterSchreierFoxJacobian_augmentation
    (q : ℕ) [NeZero q] (u v : I → FreeGroup I) :
    reidemeisterSchreierFoxJacobian q u v
        ((Int.castRingHom R).comp
          (MonoidAlgebra.augmentation ℤ (FreeGroup (Unit ⊕ (Fin q × I))))) =
      PaperLib.Matrix.upsilonLinearPencil q
        (_root_.Matrix.of fun a b ↦
          ((Int.castRingHom R).comp (MonoidAlgebra.augmentation ℤ (FreeGroup I)))
            (foxGroupDeriv b (u a)))
        (_root_.Matrix.of fun a b ↦
          ((Int.castRingHom R).comp (MonoidAlgebra.augmentation ℤ (FreeGroup I)))
            (foxGroupDeriv b (v a))) 1 := by
  refine reidemeisterSchreierFoxJacobian_eq_upsilonLinearPencil q u v
    ((Int.castRingHom R).comp (MonoidAlgebra.augmentation ℤ (FreeGroup I)))
    ((Int.castRingHom R).comp
      (MonoidAlgebra.augmentation ℤ (FreeGroup (Unit ⊕ (Fin q × I))))) 1
    (fun j z ↦ ?_) (by rw [RingHom.comp_apply, augmentation_of, _root_.map_one])
    (fun _ ↦ by rw [RingHom.comp_apply, augmentation_of, _root_.map_one])
    (fun _ ↦ by rw [RingHom.comp_apply, augmentation_of, _root_.map_one])
  rw [← MonoidAlgebra.mapDomainRingHom_apply]
  have hext :
      ((Int.castRingHom R).comp
          (MonoidAlgebra.augmentation ℤ (FreeGroup (Unit ⊕ (Fin q × I))))).comp
        (MonoidAlgebra.mapDomainRingHom ℤ (reidemeisterSchreierSheetWord q j)) =
      (Int.castRingHom R).comp (MonoidAlgebra.augmentation ℤ (FreeGroup I)) := by
    refine MonoidAlgebra.ringHom_ext (fun c ↦ ?_) (fun w ↦ ?_)
    · simp
    · simp only [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply]
      rw [MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply,
        augmentation_of, augmentation_of]
  exact RingHom.congr_fun hext z

/-- Active non-vacuity witness for `PaperLib.FreeGroup.reidemeisterSchreierFoxJacobian` on any
`[Nontrivial]` surface alphabet $I$ and `[Nontrivial]` ring $R$: on the $2$-fold cover with
$u_a = v_a = a$ under trivial augmentation, entry $(0, 0, a, a) = 1 \ne 0$, wrap-around entry
$(1, 0, a, a) = -1 \ne 0$, and off-diagonal generator entry $(0, 0, a, b) = 0$ ($a \ne b$). -/
theorem exists_reidemeisterSchreierFoxJacobian_nontrivial [Nontrivial I] [Nontrivial R] :
    ∃ a b : I, a ≠ b ∧
      reidemeisterSchreierFoxJacobian 2 _root_.FreeGroup.of _root_.FreeGroup.of
        ((Int.castRingHom R).comp
          (MonoidAlgebra.augmentation ℤ (FreeGroup (Unit ⊕ (Fin 2 × I))))) 0 0 a a ≠ 0 ∧
      reidemeisterSchreierFoxJacobian 2 _root_.FreeGroup.of _root_.FreeGroup.of
        ((Int.castRingHom R).comp
          (MonoidAlgebra.augmentation ℤ (FreeGroup (Unit ⊕ (Fin 2 × I))))) 1 0 a a ≠ 0 ∧
      reidemeisterSchreierFoxJacobian 2 _root_.FreeGroup.of _root_.FreeGroup.of
        ((Int.castRingHom R).comp
          (MonoidAlgebra.augmentation ℤ (FreeGroup (Unit ⊕ (Fin 2 × I))))) 0 0 a b = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  refine ⟨a, b, hab, ?_, ?_, ?_⟩
  · rw [reidemeisterSchreierFoxJacobian_augmentation]
    simp only [PaperLib.Matrix.upsilonLinearPencil_apply, ↓reduceIte, _root_.Matrix.of_apply,
      foxGroupDeriv_of_self, _root_.map_one, PaperLib.Matrix.companionCyclicShift_apply,
      Fin.val_zero, Nat.reduceAdd, Nat.one_lt_ofNat]
    have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
    simp only [h01, ↓reduceIte, zero_mul, sub_zero]
    exact one_ne_zero
  · rw [reidemeisterSchreierFoxJacobian_augmentation]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [PaperLib.Matrix.upsilonLinearPencil_apply, h10, ↓reduceIte,
      _root_.Matrix.zero_apply, _root_.Matrix.of_apply, foxGroupDeriv_of_self, _root_.map_one,
      PaperLib.Matrix.companionCyclicShift_apply, Fin.val_one, Fin.val_zero, Nat.reduceAdd,
      lt_self_iff_false, mul_one, zero_sub, neg_ne_zero]
    exact one_ne_zero
  · rw [reidemeisterSchreierFoxJacobian_augmentation]
    simp only [PaperLib.Matrix.upsilonLinearPencil_apply, ↓reduceIte, _root_.Matrix.of_apply,
      foxGroupDeriv_of_ne hab, _root_.map_zero, mul_zero, sub_self]

end FoxJacobianPencil

end PaperLib.FreeGroup
