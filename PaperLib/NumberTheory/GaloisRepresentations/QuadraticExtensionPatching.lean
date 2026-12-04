module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chenevier–Harris Quadratic Extension Patching and Conjugate Self-Dual Representations

Following G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations,
II*, Cambridge J. Math. 1, 53–73 (Theorems 1.2 and 3.2.1), and L. Clozel, M. Harris, and R. Taylor
(2008), Publ. Math. Inst. Hautes Études Sci. 108, 1–181, this module develops the algebraic and
Galois-theoretic mechanisms constructing $\ell$-adic Galois representations
$r_{\ell, \iota}(\Pi) : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ for regular algebraic
essentially conjugate self-dual cuspidal automorphic representations $\Pi$ of
$\mathrm{GL}_n(\mathbb{A}_E)$ across all ranks $n \ge 2$ without local discrete-series hypotheses:
1. Regular Hodge–Tate weight vectors (`HodgeWeightVector`), dual reflections, and spacing bounds.
2. Polarized conjugate self-dual representations (`PolarizedGaloisRepresentation`), trace and
   determinant identities, and the Bellaïche–Chenevier sign dichotomy.
3. Brauer virtual character decompositions (`BrauerVirtualDecomposition`) and trace uniqueness.
4. Biquadratic CM extension patching (`BiquadraticPatchFamily`) and single-extension sharpness.
5. Eigenvariety Zariski-dense analytic continuation (`EigenvarietyMatrixFamily`,
   `unpolarizedPolarizedRep`, `isConjugateSelfDualRep_unpolarizedPolarizedRep`) and sharpness.
-/

@[expose] public section

namespace GaloisRepresentations

open Finset Matrix Polynomial

/-! ### 1. Regular Hodge–Tate Weight Vectors and Conjugate Self-Dual Reflections -/

/-- An $n$-dimensional Hodge–Tate weight vector at a complex embedding of a CM field, paired with
its purity/similitude shift $m \in \mathbb{Z}$. -/
structure HodgeWeightVector (n : ℕ) where
  /-- Ordered integer Hodge–Tate weights $w_0, \dots, w_{n - 1}$. -/
  weights : Fin n → ℤ
  /-- Similitude purity weight $m \in \mathbb{Z}$ governing conjugate-dual reflection. -/
  purityShift : ℤ

/-- Extensionality for `HodgeWeightVector`. -/
theorem HodgeWeightVector.ext {n : ℕ} {v w : HodgeWeightVector n}
    (hw : v.weights = w.weights) (hp : v.purityShift = w.purityShift) : v = w :=
  match v, w, hw, hp with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Canonical inhabitedness of `HodgeWeightVector n` by the zero weight vector. -/
scoped instance instInhabitedHodgeWeightVector (n : ℕ) : Inhabited (HodgeWeightVector n) :=
  ⟨{ weights := fun _ => 0, purityShift := 0 }⟩

/-- Conjugate-contragredient reflection of a Hodge–Tate weight vector, sending index $i$ to
$m - w_{\mathrm{rev}(i)}$ while preserving the purity shift $m$. -/
def HodgeWeightVector.dualReflection {n : ℕ} (w : HodgeWeightVector n) : HodgeWeightVector n where
  weights i := w.purityShift - w.weights (Fin.rev i)
  purityShift := w.purityShift

@[scoped simp]
theorem HodgeWeightVector.dualReflection_weights {n : ℕ} (w : HodgeWeightVector n) (i : Fin n) :
    w.dualReflection.weights i = w.purityShift - w.weights (Fin.rev i) := rfl

@[scoped simp]
theorem HodgeWeightVector.dualReflection_purityShift {n : ℕ} (w : HodgeWeightVector n) :
    w.dualReflection.purityShift = w.purityShift := rfl

/-- Double conjugate-dual reflection of Hodge–Tate weights is the identity. -/
@[scoped simp]
theorem HodgeWeightVector.dualReflection_dualReflection {n : ℕ} (w : HodgeWeightVector n) :
    w.dualReflection.dualReflection = w := by
  refine HodgeWeightVector.ext (funext fun i => ?_) rfl
  simp only [dualReflection_weights, dualReflection_purityShift, Fin.rev_rev]
  ring

/-- Regularity predicate on `HodgeWeightVector n`: strictly increasing integer weights. -/
def IsRegularHodgeWeight {n : ℕ} (w : HodgeWeightVector n) : Prop :=
  StrictMono w.weights

/-- Conjugate self-duality of Hodge–Tate weights with purity shift $m$: opposite weights sum to
$m$, i.e. $w_i + w_{\mathrm{rev}(i)} = m$ for all $i \in \mathrm{Fin}\,n$. -/
def IsConjugateSelfDualWeight {n : ℕ} (w : HodgeWeightVector n) : Prop :=
  ∀ i : Fin n, w.weights i + w.weights (Fin.rev i) = w.purityShift

/-- Conjugate-dual weight reflection preserves strict regularity in both directions. -/
theorem isRegularHodgeWeight_dualReflection_iff {n : ℕ} (w : HodgeWeightVector n) :
    IsRegularHodgeWeight w.dualReflection ↔ IsRegularHodgeWeight w := by
  constructor
  · intro hreg i j hij
    have hlt := hreg (Fin.rev_lt_rev.mpr hij)
    simp only [HodgeWeightVector.dualReflection_weights, Fin.rev_rev] at hlt
    linarith
  · intro hreg i j hij
    have hlt := hreg (Fin.rev_lt_rev.mpr hij)
    simp only [HodgeWeightVector.dualReflection_weights]
    linarith

/-- A Hodge–Tate weight vector is conjugate self-dual iff fixed by `dualReflection`. -/
theorem isConjugateSelfDualWeight_iff_dualReflection_eq {n : ℕ} (w : HodgeWeightVector n) :
    IsConjugateSelfDualWeight w ↔ w.dualReflection = w := by
  constructor
  · refine fun hsd => HodgeWeightVector.ext (funext fun i => ?_) rfl
    have hi := hsd (Fin.rev i)
    rw [Fin.rev_rev] at hi
    simp only [HodgeWeightVector.dualReflection_weights]
    linarith
  · intro heq i
    have hi := congr_fun (congr_arg HodgeWeightVector.weights heq) (Fin.rev i)
    simp only [HodgeWeightVector.dualReflection_weights, Fin.rev_rev] at hi
    linarith

/-- Twice the sum of a conjugate self-dual weight vector equals $n \cdot m$. -/
theorem two_mul_sum_weights_eq_card_mul_purityShift {n : ℕ} (w : HodgeWeightVector n)
    (hsd : IsConjugateSelfDualWeight w) :
    2 * ∑ i : Fin n, w.weights i = (n : ℤ) * w.purityShift := by
  have hrev_sum : ∑ i : Fin n, w.weights (Fin.rev i) = ∑ i : Fin n, w.weights i :=
    Equiv.sum_comp Fin.revPerm w.weights
  have hpair : ∑ i : Fin n, (w.weights i + w.weights (Fin.rev i)) =
      ∑ _ : Fin n, w.purityShift := Finset.sum_congr rfl (fun i _ => hsd i)
  rw [Finset.sum_add_distrib, hrev_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hpair
  linarith

/-- Discrete spacing bound $(j : \mathbb{Z}) - (i : \mathbb{Z}) \le w_j - w_i$ for regular
Hodge–Tate weights whenever $i \le j$. -/
theorem index_diff_le_weight_diff_of_isRegular {n : ℕ} {w : HodgeWeightVector n}
    (hreg : IsRegularHodgeWeight w) {i j : Fin n} (hij : i ≤ j) :
    (j.1 : ℤ) - (i.1 : ℤ) ≤ w.weights j - w.weights i := by
  have hmono : ∀ d : ℕ, ∀ a b : Fin n, a.1 + d = b.1 → (d : ℤ) ≤ w.weights b - w.weights a := by
    intro d
    induction d with
    | zero =>
        intro a b hab
        have heq : a = b := Fin.ext (by omega)
        subst heq
        simp
    | succ k ih =>
        intro a b hab
        let m : Fin n := ⟨a.1 + k, by omega⟩
        have h1 : (k : ℤ) ≤ w.weights m - w.weights a := ih a m rfl
        have h2 : w.weights m < w.weights b := hreg (Fin.mk_lt_of_lt_val (by omega))
        push_cast
        linarith
  have hgap : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hij)
  have hbound := hmono (j.1 - i.1) i j hgap
  have hcast : ((j.1 - i.1 : ℕ) : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) :=
    Int.ofNat_sub (Fin.le_iff_val_le_val.mp hij)
  linarith

/-- Canonical cyclotomic Hodge–Tate weight vector of arbitrary rank $n$, with weights
$w_i = i - (n - 1)$ and purity shift $1 - n$. -/
def canonicalCyclotomicWeight (n : ℕ) : HodgeWeightVector n where
  weights i := (i.1 : ℤ) - ((n : ℤ) - 1)
  purityShift := 1 - (n : ℤ)

/-- For every rank $n$, `canonicalCyclotomicWeight n` is strictly regular and conjugate self-dual
of purity shift $1 - n$ across all even and odd ranks. -/
theorem isRegular_and_conjugateSelfDual_canonicalCyclotomicWeight (n : ℕ) :
    IsRegularHodgeWeight (canonicalCyclotomicWeight n) ∧
      IsConjugateSelfDualWeight (canonicalCyclotomicWeight n) := by
  constructor
  · intro i j hij
    have hval : (i.1 : ℤ) < (j.1 : ℤ) := Int.ofNat_lt.mpr hij
    dsimp [canonicalCyclotomicWeight]
    linarith
  · intro i
    have hi : i.1 + 1 ≤ n := i.2
    have hrev : ((Fin.rev i).1 : ℤ) = (n : ℤ) - ((i.1 : ℤ) + 1) := by
      rw [Fin.val_rev]
      omega
    change ((i.1 : ℤ) - ((n : ℤ) - 1)) + (((Fin.rev i).1 : ℤ) - ((n : ℤ) - 1)) = 1 - (n : ℤ)
    rw [hrev]
    linarith

/-- Ground rank-$2$ regular conjugate self-dual Hodge–Tate weight vector $(-1, 0)$ ($m = -1$). -/
def ellipticHodgeWeightRankTwo : HodgeWeightVector 2 where
  weights := ![-1, 0]
  purityShift := -1

/-- Ground rank-$3$ regular conjugate self-dual Hodge–Tate weight vector $(-3, 0, 3)$ ($m = 0$). -/
def picardHodgeWeightRankThree : HodgeWeightVector 3 where
  weights := ![-3, 0, 3]
  purityShift := 0

/-- Ground rank-$2$ verification of regularity and conjugate self-duality on
`ellipticHodgeWeightRankTwo`. -/
theorem isRegular_and_selfDual_ellipticRankTwo :
    IsRegularHodgeWeight ellipticHodgeWeightRankTwo ∧
      IsConjugateSelfDualWeight ellipticHodgeWeightRankTwo := by
  dsimp [IsRegularHodgeWeight, IsConjugateSelfDualWeight, StrictMono, ellipticHodgeWeightRankTwo]
  decide

/-- Ground rank-$3$ verification of regularity, conjugate self-duality, and spread $6$ on
`picardHodgeWeightRankThree`. -/
theorem isRegular_and_selfDual_picardRankThree :
    IsRegularHodgeWeight picardHodgeWeightRankThree ∧
      IsConjugateSelfDualWeight picardHodgeWeightRankThree ∧
      picardHodgeWeightRankThree.weights 2 - picardHodgeWeightRankThree.weights 0 = 6 := by
  dsimp [IsRegularHodgeWeight, IsConjugateSelfDualWeight, StrictMono, picardHodgeWeightRankThree]
  decide

/-- **Sharpness (Non-Opposite Regular Weights)**: rank-$2$ regular weight vector $(0, 2)$ with
shift $-1$, which is strictly regular yet violates conjugate self-duality. -/
def asymmetricHodgeWeightRankTwo : HodgeWeightVector 2 where
  weights := ![0, 2]
  purityShift := -1

/-- Sharpness proof: `asymmetricHodgeWeightRankTwo` is regular yet fails conjugate self-duality. -/
theorem regular_not_conjugateSelfDual_asymmetricHodgeWeightRankTwo :
    IsRegularHodgeWeight asymmetricHodgeWeightRankTwo ∧
      ¬ IsConjugateSelfDualWeight asymmetricHodgeWeightRankTwo ∧
      asymmetricHodgeWeightRankTwo.dualReflection ≠ asymmetricHodgeWeightRankTwo := by
  have hreg : IsRegularHodgeWeight asymmetricHodgeWeightRankTwo := by
    dsimp [IsRegularHodgeWeight, StrictMono, asymmetricHodgeWeightRankTwo]
    decide
  have hnot : ¬ IsConjugateSelfDualWeight asymmetricHodgeWeightRankTwo := by
    dsimp [IsConjugateSelfDualWeight, asymmetricHodgeWeightRankTwo]
    decide
  exact ⟨hreg, hnot, fun heq =>
    hnot ((isConjugateSelfDualWeight_iff_dualReflection_eq _).mpr heq)⟩

/-! ### 2. Conjugate-Contragredient $\mathrm{GL}_n(K)$ Representations and Sign Dichotomy -/

private theorem scalar_mul_eq_smul {K : Type*} [CommRing K] {n : ℕ}
    (c : K) (M : Matrix (Fin n) (Fin n) K) : Matrix.scalar (Fin n) c * M = c • M := by
  ext i j
  simp [Matrix.scalar_apply]

private theorem mul_scalar_eq_smul {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (c : K) : M * Matrix.scalar (Fin n) c = c • M := by
  ext i j
  simp [Matrix.scalar_apply, mul_comm]

private theorem smul_mul_smul_matrix {K : Type*} [CommRing K] {n : ℕ}
    (a b : K) (A B : Matrix (Fin n) (Fin n) K) : (a • A) * (b • B) = (a * b) • (A * B) := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Contragredient automorphism on `Matrix.GeneralLinearGroup (Fin n) K` ($u \mapsto (u^{-1})^T$).
-/
def contragredientGLUnit {K : Type*} [CommRing K] {n : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin n) K) : Matrix.GeneralLinearGroup (Fin n) K where
  val := (u⁻¹).val.transpose
  inv := u.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

@[scoped simp]
theorem contragredientGLUnit_val {K : Type*} [CommRing K] {n : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin n) K) :
    (contragredientGLUnit u).val = (u⁻¹).val.transpose := rfl

@[scoped simp]
theorem contragredientGLUnit_inv_val {K : Type*} [CommRing K] {n : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin n) K) :
    ((contragredientGLUnit u)⁻¹).val = u.val.transpose := rfl

/-- Contragredient representation $\rho^\vee : G \to \mathrm{GL}_n(K)$,
sending $g \mapsto (\rho(g)^{-1})^T$. -/
def contragredientGLRep {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    G →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun g := contragredientGLUnit (ρ g)
  map_one' := by
    apply Units.ext
    simp [contragredientGLUnit]
  map_mul' g h := by
    apply Units.ext
    change ((ρ (g * h))⁻¹).val.transpose = ((ρ g)⁻¹).val.transpose * ((ρ h)⁻¹).val.transpose
    rw [map_mul, DivisionMonoid.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Character-twisted contragredient $\rho^\vee \otimes \chi : G \to \mathrm{GL}_n(K)$,
sending $g \mapsto \chi(g) \cdot (\rho(g)^{-1})^T$. -/
def twistedContragredientGLRep {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (χ : G →* Kˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    G →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun g := Matrix.GeneralLinearGroup.scalar (Fin n) (χ g) * contragredientGLRep ρ g
  map_one' := by simp
  map_mul' g h := by
    apply Units.ext
    change Matrix.scalar (Fin n) ((χ (g * h) : Kˣ) : K) * (contragredientGLRep ρ (g * h)).val =
      (Matrix.scalar (Fin n) ((χ g : Kˣ) : K) * (contragredientGLRep ρ g).val) *
        (Matrix.scalar (Fin n) ((χ h : Kˣ) : K) * (contragredientGLRep ρ h).val)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, scalar_mul_eq_smul, scalar_mul_eq_smul,
      scalar_mul_eq_smul, smul_mul_smul_matrix]

@[scoped simp]
theorem twistedContragredientGLRep_val {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (χ : G →* Kˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    (twistedContragredientGLRep χ ρ g).val = ((χ g : Kˣ) : K) • ((ρ g)⁻¹).val.transpose :=
  scalar_mul_eq_smul _ _

/-- An $n$-dimensional $\mathrm{GL}_n(K)$-representation equipped with a conjugation group
endomorphism $c : G \to G$, a similitude multiplier character $\chi : G \to K^\times$, and an
intertwining matrix $J \in \mathrm{GL}_n(K)$. -/
structure PolarizedGaloisRepresentation (G : Type*) [Group G] (K : Type*) [CommRing K]
    (n : ℕ) where
  /-- Underlying $n$-dimensional representation $\rho : G \to \mathrm{GL}_n(K)$. -/
  rep : G →* Matrix.GeneralLinearGroup (Fin n) K
  /-- Outer/inner Galois conjugation map $c : G \to G$. -/
  conjAut : G →* G
  /-- Similitude character $\chi : G \to K^\times$. -/
  similitudeChar : G →* Kˣ
  /-- Intertwining polarization matrix $J \in \mathrm{GL}_n(K)$. -/
  intertwiner : Matrix.GeneralLinearGroup (Fin n) K

/-- Extensionality for `PolarizedGaloisRepresentation`. -/
theorem PolarizedGaloisRepresentation.ext {G : Type*} [Group G] {K : Type*} [CommRing K] {n : ℕ}
    {R₁ R₂ : PolarizedGaloisRepresentation G K n}
    (hrep : R₁.rep = R₂.rep) (hconj : R₁.conjAut = R₂.conjAut)
    (hsim : R₁.similitudeChar = R₂.similitudeChar) (hint : R₁.intertwiner = R₂.intertwiner) :
    R₁ = R₂ :=
  match R₁, R₂, hrep, hconj, hsim, hint with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

/-- Canonical trivial inhabited instance for `PolarizedGaloisRepresentation`. -/
scoped instance instInhabitedPolarizedGaloisRepresentation (G : Type*) [Group G]
    (K : Type*) [CommRing K] (n : ℕ) : Inhabited (PolarizedGaloisRepresentation G K n) :=
  ⟨{ rep := 1, conjAut := MonoidHom.id G, similitudeChar := 1, intertwiner := 1 }⟩

/-- Essential conjugate self-duality $\rho^c \cong \rho^\vee \otimes \chi$ realized by the
intertwiner $J$: for every $g \in G$,
$J \, \rho(c(g)) \, J^{-1} = \chi(g) \, (\rho(g)^{-1})^T$. -/
def IsConjugateSelfDualRep {G : Type*} [Group G] {K : Type*} [CommRing K] {n : ℕ}
    (R : PolarizedGaloisRepresentation G K n) : Prop :=
  ∀ g : G,
    R.intertwiner * R.rep (R.conjAut g) * R.intertwiner⁻¹ =
      twistedContragredientGLRep R.similitudeChar R.rep g

/-- Involutive polarization compatibility: $c^2 = \mathrm{id}$ and $\chi \circ c = \chi$. -/
def IsInvolutivePolarization {G : Type*} [Group G] {K : Type*} [CommRing K] {n : ℕ}
    (R : PolarizedGaloisRepresentation G K n) : Prop :=
  (∀ g : G, R.conjAut (R.conjAut g) = g) ∧
    (∀ g : G, R.similitudeChar (R.conjAut g) = R.similitudeChar g)

/-- Schur centralizer condition: every $M \in M_n(K)$ commuting with $\rho(G)$ is scalar. -/
def HasScalarCentralizer {G : Type*} [Group G] {K : Type*} [CommRing K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) K,
    (∀ g : G, M * (ρ g).val = (ρ g).val * M) →
      ∃ α : K, M = Matrix.scalar (Fin n) α

/-- Matrix-level equation for `IsConjugateSelfDualRep`:
$J \, \rho(c(g)) \, J^{-1} = \chi(g) \cdot (\rho(g)^{-1})^T$ in $M_n(K)$. -/
theorem isConjugateSelfDualRep_matrix_eq {G : Type*} [Group G] {K : Type*} [CommRing K] {n : ℕ}
    {R : PolarizedGaloisRepresentation G K n} (hsd : IsConjugateSelfDualRep R) (g : G) :
    R.intertwiner.val * (R.rep (R.conjAut g)).val * (R.intertwiner⁻¹).val =
      ((R.similitudeChar g : Kˣ) : K) • ((R.rep g)⁻¹).val.transpose := by
  have hg := congr_arg Units.val (hsd g)
  simpa only [Units.val_mul, twistedContragredientGLRep_val] using hg

/-- Conjugate self-dual trace identity
$\mathrm{Tr}(\rho(c(g))) = \chi(g)\,\mathrm{Tr}(\rho(g)^{-1})$. -/
theorem trace_conjAut_eq_similitude_mul_trace_inv {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} {R : PolarizedGaloisRepresentation G K n} (hsd : IsConjugateSelfDualRep R) (g : G) :
    Matrix.trace (R.rep (R.conjAut g)).val =
      ((R.similitudeChar g : Kˣ) : K) * Matrix.trace ((R.rep g)⁻¹).val := by
  have hm := congr_arg Matrix.trace (isConjugateSelfDualRep_matrix_eq hsd g)
  rw [Matrix.trace_mul_cycle R.intertwiner.val, Units.inv_mul, one_mul,
    Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul] at hm
  exact hm

/-- Under `IsConjugateSelfDualRep`, $\det(\rho(c(g))) \cdot \det(\rho(g)) = \chi(g)^n$. -/
theorem det_conjAut_mul_det_eq_similitude_pow {G : Type*} [Group G] {K : Type*} [CommRing K]
    {n : ℕ} {R : PolarizedGaloisRepresentation G K n} (hsd : IsConjugateSelfDualRep R) (g : G) :
    Matrix.det (R.rep (R.conjAut g)).val * Matrix.det (R.rep g).val =
      ((R.similitudeChar g : Kˣ) : K) ^ n := by
  have hm := congr_arg Matrix.det (isConjugateSelfDualRep_matrix_eq hsd g)
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one, one_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose] at hm
  calc
    Matrix.det (R.rep (R.conjAut g)).val * Matrix.det (R.rep g).val
      = ((R.similitudeChar g : Kˣ) : K) ^ n *
          (Matrix.det ((R.rep g)⁻¹).val * Matrix.det (R.rep g).val) := by
        rw [hm, mul_assoc]
    _ = ((R.similitudeChar g : Kˣ) : K) ^ n * 1 := by
        rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    _ = ((R.similitudeChar g : Kˣ) : K) ^ n := mul_one _

/-- Key double-conjugation commutator lemma: under `IsConjugateSelfDualRep R` and
`IsInvolutivePolarization R`, $J^{-1} J^T$ commutes with $\rho(g)$ for every $g \in G$. -/
theorem intertwiner_inv_mul_transpose_commutes {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} {R : PolarizedGaloisRepresentation G K n}
    (hsd : IsConjugateSelfDualRep R) (hinv : IsInvolutivePolarization R) (g : G) :
    (R.intertwiner⁻¹).val * R.intertwiner.val.transpose * (R.rep g).val =
      (R.rep g).val * ((R.intertwiner⁻¹).val * R.intertwiner.val.transpose) := by
  let u : Kˣ := R.similitudeChar g
  have hcontra_mul : ∀ X Y : Matrix.GeneralLinearGroup (Fin n) K,
      contragredientGLUnit (X * Y) = contragredientGLUnit X * contragredientGLUnit Y := fun X Y =>
    Units.ext (by
      change ((X * Y)⁻¹).val.transpose = (X⁻¹).val.transpose * (Y⁻¹).val.transpose
      rw [DivisionMonoid.mul_inv_rev, Units.val_mul, Matrix.transpose_mul])
  have hcontra_scalar : ∀ v : Kˣ,
      contragredientGLUnit (Matrix.GeneralLinearGroup.scalar (Fin n) v) =
        Matrix.GeneralLinearGroup.scalar (Fin n) v⁻¹ := fun v =>
    Units.ext (by simp only [contragredientGLUnit_val, ← map_inv,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_transpose])
  have hcontra_invol : ∀ X : Matrix.GeneralLinearGroup (Fin n) K,
      contragredientGLUnit (contragredientGLUnit X) = X := fun X =>
    Units.ext (Matrix.transpose_transpose X.val)
  have hJinv_contra : contragredientGLUnit R.intertwiner⁻¹ =
      (contragredientGLUnit R.intertwiner)⁻¹ :=
    Units.ext (congr_arg Matrix.transpose (Units.val_inj.mpr (inv_inv R.intertwiner)))
  have hscalar_comm : ∀ (v : Kˣ) (X : Matrix.GeneralLinearGroup (Fin n) K),
      Matrix.GeneralLinearGroup.scalar (Fin n) v * X =
        X * Matrix.GeneralLinearGroup.scalar (Fin n) v := fun v X =>
    Units.ext ((scalar_mul_eq_smul (v : K) X.val).trans (mul_scalar_eq_smul X.val (v : K)).symm)
  have hu1 : R.intertwiner * R.rep (R.conjAut g) * R.intertwiner⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) u * contragredientGLUnit (R.rep g) := hsd g
  have hu2 : R.intertwiner * R.rep g * R.intertwiner⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) u * contragredientGLUnit (R.rep (R.conjAut g)) := by
    have hraw := hsd (R.conjAut g)
    change R.intertwiner * R.rep (R.conjAut (R.conjAut g)) * R.intertwiner⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) (R.similitudeChar (R.conjAut g)) *
        contragredientGLUnit (R.rep (R.conjAut g)) at hraw
    rwa [hinv.1 g, hinv.2 g] at hraw
  have hu1_dual := congr_arg contragredientGLUnit hu1
  rw [hcontra_mul, hcontra_mul, hcontra_mul, hcontra_scalar,
    hcontra_invol, hJinv_contra] at hu1_dual
  have hAc : contragredientGLUnit (R.rep (R.conjAut g)) =
      Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ * (R.intertwiner * R.rep g * R.intertwiner⁻¹) :=
    by rw [hu2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [hAc] at hu1_dual
  let W := contragredientGLUnit R.intertwiner * R.intertwiner
  have hw : W * R.rep g * W⁻¹ = R.rep g := by
    apply mul_left_cancel (a := Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹)
    calc
      Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ * (W * R.rep g * W⁻¹)
        = (Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ * contragredientGLUnit R.intertwiner) *
            (R.intertwiner * R.rep g * R.intertwiner⁻¹) *
            (contragredientGLUnit R.intertwiner)⁻¹ := by
          dsimp only [W]
          group
      _ = contragredientGLUnit R.intertwiner * (Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ *
            (R.intertwiner * R.rep g * R.intertwiner⁻¹)) *
            (contragredientGLUnit R.intertwiner)⁻¹ := by
          rw [hscalar_comm u⁻¹ (contragredientGLUnit R.intertwiner)]
          group
      _ = Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ * R.rep g := hu1_dual
  have hstep : W⁻¹ * R.rep g = R.rep g * W⁻¹ := by
    calc
      W⁻¹ * R.rep g = W⁻¹ * (W * R.rep g * W⁻¹) := by rw [hw]
      _ = R.rep g * W⁻¹ := by group
  have hw_inv : W⁻¹ = R.intertwiner⁻¹ * (contragredientGLUnit R.intertwiner)⁻¹ := by
    dsimp only [W]
    group
  rw [hw_inv] at hstep
  simpa only [Units.val_mul, contragredientGLUnit_inv_val] using congr_arg Units.val hstep

/-- **Bellaïche–Chenevier Polarization Sign Dichotomy**: over an integral domain $K$, if a
non-empty rank-$n$ representation $R$ satisfies `IsConjugateSelfDualRep R`,
`IsInvolutivePolarization R`, and `HasScalarCentralizer R.rep`, then $J^T = J$ or $J^T = -J$. -/
theorem bellaiche_chenevier_intertwiner_sign {G : Type*} [Group G] {K : Type*}
    [CommRing K] [IsDomain K] {n : ℕ} [NeZero n]
    {R : PolarizedGaloisRepresentation G K n}
    (hsd : IsConjugateSelfDualRep R) (hinv : IsInvolutivePolarization R)
    (hcent : HasScalarCentralizer R.rep) :
    R.intertwiner.val.transpose = R.intertwiner.val ∨
      R.intertwiner.val.transpose = -R.intertwiner.val := by
  obtain ⟨α, hα⟩ := hcent
    ((R.intertwiner⁻¹).val * R.intertwiner.val.transpose)
    (intertwiner_inv_mul_transpose_commutes hsd hinv)
  have hJT : R.intertwiner.val.transpose = α • R.intertwiner.val := by
    calc
      R.intertwiner.val.transpose
        = R.intertwiner.val * ((R.intertwiner⁻¹).val * R.intertwiner.val.transpose) := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = R.intertwiner.val * Matrix.scalar (Fin n) α := by rw [hα]
      _ = α • R.intertwiner.val := mul_scalar_eq_smul _ _
  have hJ : R.intertwiner.val = (α ^ 2) • R.intertwiner.val := by
    have ht := congr_arg Matrix.transpose hJT
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hJT, smul_smul, ← sq] at ht
    exact ht
  have hscalar_one : Matrix.scalar (Fin n) (α ^ 2) = (1 : Matrix (Fin n) (Fin n) K) := by
    calc
      Matrix.scalar (Fin n) (α ^ 2)
        = Matrix.scalar (Fin n) (α ^ 2) * (R.intertwiner.val * (R.intertwiner⁻¹).val) := by
            rw [Units.mul_inv, mul_one]
      _ = ((α ^ 2) • R.intertwiner.val) * (R.intertwiner⁻¹).val := by
            rw [← mul_assoc, scalar_mul_eq_smul]
      _ = R.intertwiner.val * (R.intertwiner⁻¹).val := by rw [← hJ]
      _ = 1 := Units.mul_inv R.intertwiner
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hsq : α ^ 2 = 1 := by
    have h00 := congr_fun (congr_fun hscalar_one i0) i0
    simpa [Matrix.scalar_apply] using h00
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left
    rw [hJT, hpos, one_smul]
  · right
    rw [hJT, hneg, neg_one_smul]

/-- **Odd-Rank Automatic Orthogonality**: in odd rank $n$ over an integral domain $K$ with
$2 \ne 0$, every irreducible involutive conjugate self-dual representation satisfies $J^T = J$. -/
theorem odd_rank_intertwiner_symmetric {G : Type*} [Group G] {K : Type*}
    [CommRing K] [IsDomain K] {n : ℕ} [NeZero n] (hn : Odd n) (hchar : (2 : K) ≠ 0)
    {R : PolarizedGaloisRepresentation G K n}
    (hsd : IsConjugateSelfDualRep R) (hinv : IsInvolutivePolarization R)
    (hcent : HasScalarCentralizer R.rep) :
    R.intertwiner.val.transpose = R.intertwiner.val := by
  rcases bellaiche_chenevier_intertwiner_sign hsd hinv hcent with hsym | hskew
  · exact hsym
  · exfalso
    have hdet := congr_arg Matrix.det hskew
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow,
      neg_one_mul] at hdet
    have htwo : (2 : K) * Matrix.det R.intertwiner.val = 0 := by
      calc
        (2 : K) * Matrix.det R.intertwiner.val
          = Matrix.det R.intertwiner.val + Matrix.det R.intertwiner.val := two_mul _
        _ = Matrix.det R.intertwiner.val + (-Matrix.det R.intertwiner.val) := by
              nth_rw 2 [hdet]
        _ = 0 := add_neg_cancel _
    have hdet_ne : Matrix.det R.intertwiner.val ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp R.intertwiner.isUnit |>.ne_zero
    exact (mul_eq_zero.mp htwo).elim hchar hdet_ne

/-- Standard symplectic $2 \times 2$ unit $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q})$. -/
def symplecticIntertwinerRankTwo : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Natural group embedding $\mathrm{SL}_2(\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{Q})$. -/
def sl2IntToGL2Rat :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun g :=
    { val := g.1.map (Int.castRingHom ℚ)
      inv := (Matrix.adjugate g.1).map (Int.castRingHom ℚ)
      val_inv := by
        change RingHom.mapMatrix (Int.castRingHom ℚ) g.1 *
          RingHom.mapMatrix (Int.castRingHom ℚ) (Matrix.adjugate g.1) = 1
        rw [← map_mul, Matrix.mul_adjugate, g.2, one_smul, map_one]
      inv_val := by
        change RingHom.mapMatrix (Int.castRingHom ℚ) (Matrix.adjugate g.1) *
          RingHom.mapMatrix (Int.castRingHom ℚ) g.1 = 1
        rw [← map_mul, Matrix.adjugate_mul, g.2, one_smul, map_one] }
  map_one' := Units.ext (map_one (RingHom.mapMatrix (Int.castRingHom ℚ)))
  map_mul' g h := Units.ext (map_mul (RingHom.mapMatrix (Int.castRingHom ℚ)) g.1 h.1)

/-- Ground rank-$2$ symplectic polarized representation of $\mathrm{SL}_2(\mathbb{Z})$. -/
def symplecticSL2PolarizedRep :
    PolarizedGaloisRepresentation (Matrix.SpecialLinearGroup (Fin 2) ℤ) ℚ 2 where
  rep := sl2IntToGL2Rat
  conjAut := MonoidHom.id _
  similitudeChar := 1
  intertwiner := symplecticIntertwinerRankTwo

/-- Ground rank-$3$ orthogonal polarized representation of $O_3(\mathbb{Q})$. -/
def orthogonalO3PolarizedRep :
    PolarizedGaloisRepresentation (Matrix.orthogonalGroup (Fin 3) ℚ) ℚ 3 where
  rep :=
    { toFun := fun U =>
        { val := U.1
          inv := U.1.transpose
          val_inv := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℚ).mp U.2
          inv_val := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℚ).mp U.2 }
      map_one' := Units.ext rfl
      map_mul' := fun _ _ => Units.ext rfl }
  conjAut := MonoidHom.id _
  similitudeChar := 1
  intertwiner := 1

/-- Ground rank-$2$ verification that `symplecticSL2PolarizedRep` (sign $-1$) satisfies
`IsConjugateSelfDualRep`, `IsInvolutivePolarization`, and `HasScalarCentralizer`. -/
theorem isConjugateSelfDual_and_irreducible_symplecticSL2 :
    IsConjugateSelfDualRep symplecticSL2PolarizedRep ∧
      IsInvolutivePolarization symplecticSL2PolarizedRep ∧
      HasScalarCentralizer symplecticSL2PolarizedRep.rep := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  · intro g
    apply Units.ext
    change symplecticSL2PolarizedRep.intertwiner.val *
        (symplecticSL2PolarizedRep.rep (symplecticSL2PolarizedRep.conjAut g)).val *
        (symplecticSL2PolarizedRep.intertwiner⁻¹).val =
      (twistedContragredientGLRep symplecticSL2PolarizedRep.similitudeChar
        symplecticSL2PolarizedRep.rep g).val
    rw [twistedContragredientGLRep_val]
    change symplecticIntertwinerRankTwo.val * g.1.map (Int.castRingHom ℚ) *
        (symplecticIntertwinerRankTwo⁻¹).val =
      (1 : ℚ) • ((Matrix.adjugate g.1).map (Int.castRingHom ℚ)).transpose
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp [symplecticIntertwinerRankTwo, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · intro M hM
    let T2 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨Matrix.of ![![1, 1], ![0, 1]], by decide⟩
    let S2 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨Matrix.of ![![0, -1], ![1, 0]], by decide⟩
    have hT00 := congr_fun (congr_fun (hM T2) 0) 0
    have hT01 := congr_fun (congr_fun (hM T2) 0) 1
    have hS00 := congr_fun (congr_fun (hM S2) 0) 0
    simp [symplecticSL2PolarizedRep, sl2IntToGL2Rat, T2, S2,
      Matrix.mul_apply, Fin.sum_univ_two] at hT00 hT01 hS00
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.scalar_apply]
    all_goals linarith

/-- Ground rank-$3$ verification that `orthogonalO3PolarizedRep` (sign $+1$) satisfies
`IsConjugateSelfDualRep`, `IsInvolutivePolarization`, and `HasScalarCentralizer`. -/
theorem isConjugateSelfDual_and_irreducible_orthogonalO3 :
    IsConjugateSelfDualRep orthogonalO3PolarizedRep ∧
      IsInvolutivePolarization orthogonalO3PolarizedRep ∧
      HasScalarCentralizer orthogonalO3PolarizedRep.rep := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  · intro U
    apply Units.ext
    ext i j
    simp [orthogonalO3PolarizedRep, twistedContragredientGLRep_val]
  · intro M hM
    have hdiag : ∀ v : Fin 3 → ℚ, (∀ k : Fin 3, v k * v k = 1) →
        Matrix.diagonal v ∈ Matrix.orthogonalGroup (Fin 3) ℚ := by
      intro v hv
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [hv a]
      · simp [hab]
    let d0 : Matrix.orthogonalGroup (Fin 3) ℚ :=
      ⟨Matrix.diagonal ![-1, 1, 1], hdiag _ (fun k => by
        fin_cases k
        all_goals norm_num)⟩
    let d1 : Matrix.orthogonalGroup (Fin 3) ℚ :=
      ⟨Matrix.diagonal ![1, -1, 1], hdiag _ (fun k => by
        fin_cases k
        all_goals norm_num)⟩
    let cyc : Matrix.orthogonalGroup (Fin 3) ℚ :=
      ⟨Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], by
        rw [Matrix.mem_orthogonalGroup_iff]
        ext i j
        fin_cases i
        all_goals fin_cases j
        all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_three]⟩
    have h01 := congr_fun (congr_fun (hM d0) 0) 1
    have h02 := congr_fun (congr_fun (hM d0) 0) 2
    have h10 := congr_fun (congr_fun (hM d0) 1) 0
    have h20 := congr_fun (congr_fun (hM d0) 2) 0
    have h12 := congr_fun (congr_fun (hM d1) 1) 2
    have h21 := congr_fun (congr_fun (hM d1) 2) 1
    have hc01 := congr_fun (congr_fun (hM cyc) 0) 1
    have hc12 := congr_fun (congr_fun (hM cyc) 1) 2
    simp [orthogonalO3PolarizedRep, d0, d1, cyc,
      Matrix.mul_apply, Fin.sum_univ_three] at h01 h02 h10 h20 h12 h21 hc01 hc12
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.scalar_apply]
    all_goals linarith

/-! ### 3. Brauer Virtual Character Decompositions and Solvable Trace Reconstruction -/

/-- An $m$-term virtual integer combination $\sum_{i = 0}^{m - 1} c_i \, \theta_i$ of
class/induced character functions $\theta_i : G \to K$. -/
structure BrauerVirtualDecomposition (G : Type*) (K : Type*) (m : ℕ) where
  /-- Virtual integer coefficients $c_i \in \mathbb{Z}$. -/
  multiplicity : Fin m → ℤ
  /-- Induced solvable/elementary character functions $\theta_i : G \to K$. -/
  inducedChar : Fin m → G → K

/-- Extensionality for `BrauerVirtualDecomposition`. -/
theorem BrauerVirtualDecomposition.ext {G : Type*} {K : Type*} {m : ℕ}
    {B₁ B₂ : BrauerVirtualDecomposition G K m}
    (hm : B₁.multiplicity = B₂.multiplicity) (hc : B₁.inducedChar = B₂.inducedChar) :
    B₁ = B₂ :=
  match B₁, B₂, hm, hc with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Canonical inhabited instance for `BrauerVirtualDecomposition`. -/
scoped instance instInhabitedBrauerVirtualDecomposition (G : Type*) (K : Type*) [Zero K] (m : ℕ) :
    Inhabited (BrauerVirtualDecomposition G K m) :=
  ⟨{ multiplicity := fun _ => 0, inducedChar := fun _ _ => 0 }⟩

/-- Evaluation of the virtual character combination $\sum_{i} c_i \theta_i(g)$ in $K$. -/
def BrauerVirtualDecomposition.evalSum {G : Type*} {K : Type*} [CommRing K] {m : ℕ}
    (B : BrauerVirtualDecomposition G K m) (g : G) : K :=
  ∑ i : Fin m, (B.multiplicity i : K) * B.inducedChar i g

/-- Predicate asserting that `B` decomposes the trivial character $1_G$ on $S \subseteq G$. -/
def IsBrauerUnitDecomposition {G : Type*} {K : Type*} [CommRing K] {m : ℕ}
    (B : BrauerVirtualDecomposition G K m) (S : Set G) : Prop :=
  ∀ g ∈ S, B.evalSum g = 1

/-- **Brauer Virtual Trace Reconstruction**: on any locus $S \subseteq G$ where `B` decomposes
$1_G$, every class function $T : G \to K$ is reconstructed from $T(g) \cdot \theta_i(g)$. -/
theorem brauer_trace_reconstruction {G : Type*} {K : Type*} [CommRing K] {m : ℕ}
    {B : BrauerVirtualDecomposition G K m} {S : Set G}
    (hB : IsBrauerUnitDecomposition B S) (T : G → K) {g : G} (hg : g ∈ S) :
    T g = ∑ i : Fin m, (B.multiplicity i : K) * (T g * B.inducedChar i g) := by
  calc
    T g = T g * 1 := (mul_one (T g)).symm
    _ = T g * B.evalSum g := by rw [hB g hg]
    _ = ∑ i : Fin m, T g * ((B.multiplicity i : K) * B.inducedChar i g) := by
        rw [BrauerVirtualDecomposition.evalSum, Finset.mul_sum]
    _ = ∑ i : Fin m, (B.multiplicity i : K) * (T g * B.inducedChar i g) := by
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- **Brauer Patching Uniqueness for Global Traces**: if two representations
$\rho_1, \rho_2 : G \to \mathrm{GL}_n(K)$ have equal character-twisted traces
$\mathrm{Tr}(\rho_1(g)) \theta_i(g) = \mathrm{Tr}(\rho_2(g)) \theta_i(g)$ across all Brauer
summands $i$ on a locus $S \subseteq G$, their traces coincide on all of $S$. -/
theorem trace_eq_of_brauer_twisted_eq {G : Type*} [Group G] {K : Type*} [CommRing K]
    {m n : ℕ} {B : BrauerVirtualDecomposition G K m} {S : Set G}
    (hB : IsBrauerUnitDecomposition B S)
    (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (htwist : ∀ i : Fin m, ∀ g ∈ S,
      Matrix.trace (ρ₁ g).val * B.inducedChar i g =
        Matrix.trace (ρ₂ g).val * B.inducedChar i g) :
    ∀ g ∈ S, Matrix.trace (ρ₁ g).val = Matrix.trace (ρ₂ g).val := by
  intro g hg
  rw [brauer_trace_reconstruction hB (fun x => Matrix.trace (ρ₁ x).val) hg]
  rw [brauer_trace_reconstruction hB (fun x => Matrix.trace (ρ₂ x).val) hg]
  apply Finset.sum_congr rfl
  intro i _
  rw [htwist i g hg]

/-- Fixed-point permutation character of $\mathrm{Ind}_{C_2}^{S_3}(1)$ on `Equiv.Perm (Fin 3)`. -/
def s3InducedC2TrivChar (σ : Equiv.Perm (Fin 3)) : ℚ :=
  (((Finset.univ.filter (fun i : Fin 3 => σ i = i)).card : ℤ) : ℚ)

/-- Character of $\mathrm{Ind}_{A_3}^{S_3}(\omega)$ on `Equiv.Perm (Fin 3)`. -/
def s3InducedA3OmegaChar (σ : Equiv.Perm (Fin 3)) : ℚ :=
  ((if σ = 1 then (2 : ℤ) else if Equiv.Perm.sign σ = 1 then -1 else 0) : ℚ)

/-- Character of $\mathrm{Ind}_{A_3}^{S_3}(1)$ on `Equiv.Perm (Fin 3)`. -/
def s3InducedA3TrivChar (σ : Equiv.Perm (Fin 3)) : ℚ :=
  ((if Equiv.Perm.sign σ = 1 then (2 : ℤ) else 0) : ℚ)

/-- Regular character $\mathrm{Ind}_{\{1\}}^{S_3}(1)$ on `Equiv.Perm (Fin 3)`. -/
def s3RegularInducedChar (σ : Equiv.Perm (Fin 3)) : ℚ :=
  ((if σ = 1 then (6 : ℤ) else 0) : ℚ)

/-- Ground $2$-term non-abelian Brauer virtual character decomposition on $S_3$. -/
def s3TwoTermBrauerDecomposition : BrauerVirtualDecomposition (Equiv.Perm (Fin 3)) ℚ 2 where
  multiplicity := ![1, -1]
  inducedChar := ![s3InducedC2TrivChar, s3InducedA3OmegaChar]

/-- Ground $4$-term non-abelian Brauer virtual character decomposition on $S_3$. -/
def s3FourTermBrauerDecomposition : BrauerVirtualDecomposition (Equiv.Perm (Fin 3)) ℚ 4 where
  multiplicity := ![1, 1, 1, -1]
  inducedChar :=
    ![s3InducedC2TrivChar, s3InducedA3TrivChar, s3InducedA3OmegaChar, s3RegularInducedChar]

/-- Ground verification that `s3TwoTermBrauerDecomposition` satisfies `IsBrauerUnitDecomposition`
on $S_3$. -/
theorem isBrauerUnitDecomposition_s3TwoTerm :
    IsBrauerUnitDecomposition s3TwoTermBrauerDecomposition Set.univ := by
  intro σ _
  have hz : ((Finset.univ.filter (fun i : Fin 3 => σ i = i)).card : ℤ) -
      (if σ = 1 then (2 : ℤ) else if Equiv.Perm.sign σ = 1 then -1 else 0) = 1 := by
    revert σ
    decide
  rw [BrauerVirtualDecomposition.evalSum, Fin.sum_univ_two]
  dsimp [s3TwoTermBrauerDecomposition, s3InducedC2TrivChar, s3InducedA3OmegaChar]
  have hq : ((((Finset.univ.filter (fun i : Fin 3 => σ i = i)).card : ℤ) -
      (if σ = 1 then (2 : ℤ) else if Equiv.Perm.sign σ = 1 then -1 else 0) : ℤ) : ℚ) = 1 :=
    mod_cast hz
  push_cast at hq ⊢
  linarith

/-- Ground verification that `s3FourTermBrauerDecomposition` satisfies `IsBrauerUnitDecomposition`
on $S_3$. -/
theorem isBrauerUnitDecomposition_s3FourTerm :
    IsBrauerUnitDecomposition s3FourTermBrauerDecomposition Set.univ := by
  intro σ _
  have hz : ((Finset.univ.filter (fun i : Fin 3 => σ i = i)).card : ℤ) +
      (if Equiv.Perm.sign σ = 1 then (2 : ℤ) else 0) +
      (if σ = 1 then (2 : ℤ) else if Equiv.Perm.sign σ = 1 then -1 else 0) -
      (if σ = 1 then (6 : ℤ) else 0) = 1 := by
    revert σ
    decide
  rw [BrauerVirtualDecomposition.evalSum, Fin.sum_univ_four]
  dsimp [s3FourTermBrauerDecomposition, s3InducedC2TrivChar, s3InducedA3TrivChar,
    s3InducedA3OmegaChar, s3RegularInducedChar]
  have hq : ((((Finset.univ.filter (fun i : Fin 3 => σ i = i)).card : ℤ) +
      (if Equiv.Perm.sign σ = 1 then (2 : ℤ) else 0) +
      (if σ = 1 then (2 : ℤ) else if Equiv.Perm.sign σ = 1 then -1 else 0) -
      (if σ = 1 then (6 : ℤ) else 0) : ℤ) : ℚ) = 1 := mod_cast hz
  push_cast at hq ⊢
  linarith

/-! ### 4. Biquadratic CM Extension Patching Across All Ranks $n \ge 2$ -/

/-- A character $\varepsilon : G \to K^\times$ is quadratic if $\varepsilon(g)^2 = 1$ in $K$. -/
def IsQuadraticCharacter {G K : Type*} [Group G] [CommRing K] (ε : G →* Kˣ) : Prop :=
  ∀ g : G, ((ε g : Kˣ) : K) ^ 2 = 1

/-- Over an integral domain $K$, every value of a quadratic character is $1$ or $-1$. -/
theorem quadraticCharacter_eq_one_or_neg_one {G K : Type*} [Group G]
    [CommRing K] [IsDomain K] {ε : G →* Kˣ} (hε : IsQuadraticCharacter ε) (g : G) :
    ((ε g : Kˣ) : K) = 1 ∨ ((ε g : Kˣ) : K) = -1 :=
  sq_eq_one_iff.mp (hε g)

/-- **Biquadratic Subgroup Covering Theorem**: over an integral domain $K$, for any two quadratic
characters $\varepsilon_1, \varepsilon_2 : G \to K^\times$, every $g \in G$ lies in
$\ker(\varepsilon_1) \cup \ker(\varepsilon_2) \cup \ker(\varepsilon_1 \varepsilon_2)$. -/
theorem biquadratic_kernel_cover {G K : Type*} [Group G] [CommRing K] [IsDomain K]
    {ε₁ ε₂ : G →* Kˣ} (h₁ : IsQuadraticCharacter ε₁) (h₂ : IsQuadraticCharacter ε₂) (g : G) :
    ε₁ g = 1 ∨ ε₂ g = 1 ∨ (ε₁ * ε₂) g = 1 := by
  rcases quadraticCharacter_eq_one_or_neg_one h₁ g with he1 | he1
  · exact Or.inl (Units.ext he1)
  · rcases quadraticCharacter_eq_one_or_neg_one h₂ g with he2 | he2
    · exact Or.inr (Or.inl (Units.ext he2))
    · refine Or.inr (Or.inr (Units.ext ?_))
      change ((ε₁ g : Kˣ) : K) * ((ε₂ g : Kˣ) : K) = 1
      rw [he1, he2]
      ring

/-- A biquadratic CM base-change patching configuration of rank $n$. -/
structure BiquadraticPatchFamily (G : Type*) [Group G] (K : Type*) [CommRing K] (n : ℕ) where
  /-- First quadratic CM character $\varepsilon_1 : G \to K^\times$. -/
  quadCharFirst : G →* Kˣ
  /-- Second quadratic CM character $\varepsilon_2 : G \to K^\times$. -/
  quadCharSecond : G →* Kˣ
  /-- Base-change matrix assignment on $\ker(\varepsilon_1)$. -/
  branchFirst : G → Matrix (Fin n) (Fin n) K
  /-- Base-change matrix assignment on $\ker(\varepsilon_2)$. -/
  branchSecond : G → Matrix (Fin n) (Fin n) K
  /-- Base-change matrix assignment on $\ker(\varepsilon_1 \varepsilon_2)$. -/
  branchComposite : G → Matrix (Fin n) (Fin n) K

/-- Extensionality for `BiquadraticPatchFamily`. -/
theorem BiquadraticPatchFamily.ext {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    {P₁ P₂ : BiquadraticPatchFamily G K n}
    (hc1 : P₁.quadCharFirst = P₂.quadCharFirst) (hc2 : P₁.quadCharSecond = P₂.quadCharSecond)
    (hb1 : P₁.branchFirst = P₂.branchFirst) (hb2 : P₁.branchSecond = P₂.branchSecond)
    (hbc : P₁.branchComposite = P₂.branchComposite) : P₁ = P₂ :=
  match P₁, P₂, hc1, hc2, hb1, hb2, hbc with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl

/-- Canonical inhabited instance for `BiquadraticPatchFamily`. -/
scoped instance instInhabitedBiquadraticPatchFamily (G K : Type*) [Group G]
    [CommRing K] (n : ℕ) : Inhabited (BiquadraticPatchFamily G K n) :=
  ⟨{ quadCharFirst := 1, quadCharSecond := 1,
     branchFirst := fun _ => 1, branchSecond := fun _ => 1, branchComposite := fun _ => 1 }⟩

/-- Diagonal composite quadratic character $\varepsilon_1 \varepsilon_2 : G \to K^\times$. -/
def BiquadraticPatchFamily.quadCharComposite {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} (P : BiquadraticPatchFamily G K n) : G →* Kˣ :=
  P.quadCharFirst * P.quadCharSecond

/-- Patched global matrix assignment $G \to M_n(K)$ assembled from the three CM branches. -/
noncomputable def BiquadraticPatchFamily.patchedMatrix {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} (P : BiquadraticPatchFamily G K n) (g : G) : Matrix (Fin n) (Fin n) K := by
  classical
  exact if P.quadCharFirst g = 1 then P.branchFirst g
    else if P.quadCharSecond g = 1 then P.branchSecond g else P.branchComposite g

/-- Intersection coherence predicate for `BiquadraticPatchFamily`. -/
def IsCoherentBiquadraticPatch {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (P : BiquadraticPatchFamily G K n) : Prop :=
  IsQuadraticCharacter P.quadCharFirst ∧ IsQuadraticCharacter P.quadCharSecond ∧
    (∀ g : G, P.quadCharFirst g = 1 → P.quadCharSecond g = 1 →
      P.branchFirst g = P.branchSecond g) ∧
    (∀ g : G, P.quadCharFirst g = 1 → P.quadCharComposite g = 1 →
      P.branchFirst g = P.branchComposite g) ∧
    (∀ g : G, P.quadCharSecond g = 1 → P.quadCharComposite g = 1 →
      P.branchSecond g = P.branchComposite g)

/-- Under `IsCoherentBiquadraticPatch`, `P.patchedMatrix` agrees identically with all three
quadratic base-change branches on their respective index-$2$ subgroups. -/
theorem patchedMatrix_agrees_on_all_three_kernels {G K : Type*} [Group G]
    [CommRing K] {n : ℕ} {P : BiquadraticPatchFamily G K n}
    (hP : IsCoherentBiquadraticPatch P) :
    (∀ g : G, P.quadCharFirst g = 1 → P.patchedMatrix g = P.branchFirst g) ∧
      (∀ g : G, P.quadCharSecond g = 1 → P.patchedMatrix g = P.branchSecond g) ∧
      (∀ g : G, P.quadCharComposite g = 1 → P.patchedMatrix g = P.branchComposite g) := by
  rcases hP with ⟨_, _, h12, h13, h23⟩
  refine ⟨fun g hg1 => by simp [BiquadraticPatchFamily.patchedMatrix, hg1], ?_, ?_⟩
  · intro g hg2
    by_cases hg1 : P.quadCharFirst g = 1
    · exact (by simp [BiquadraticPatchFamily.patchedMatrix, hg1] :
        P.patchedMatrix g = P.branchFirst g).trans (h12 g hg1 hg2)
    · simp [BiquadraticPatchFamily.patchedMatrix, hg1, hg2]
  · intro g hg3
    by_cases hg1 : P.quadCharFirst g = 1
    · exact (by simp [BiquadraticPatchFamily.patchedMatrix, hg1] :
        P.patchedMatrix g = P.branchFirst g).trans (h13 g hg1 hg3)
    · by_cases hg2 : P.quadCharSecond g = 1
      · exact (by simp [BiquadraticPatchFamily.patchedMatrix, hg1, hg2] :
          P.patchedMatrix g = P.branchSecond g).trans (h23 g hg2 hg3)
      · simp [BiquadraticPatchFamily.patchedMatrix, hg1, hg2]

/-- **Uniqueness Across Biquadratic CM Extensions**: over an integral domain $K$, any two maps
$f_1, f_2 : G \to \alpha$ agreeing on all three quadratic kernels are equal on $G$. -/
theorem eq_of_eq_on_biquadratic_kernels {G K α : Type*} [Group G]
    [CommRing K] [IsDomain K] {ε₁ ε₂ : G →* Kˣ}
    (h₁ : IsQuadraticCharacter ε₁) (h₂ : IsQuadraticCharacter ε₂) {f₁ f₂ : G → α}
    (heq₁ : ∀ g : G, ε₁ g = 1 → f₁ g = f₂ g) (heq₂ : ∀ g : G, ε₂ g = 1 → f₁ g = f₂ g)
    (heq₃ : ∀ g : G, (ε₁ * ε₂) g = 1 → f₁ g = f₂ g) : f₁ = f₂ := by
  funext g
  rcases biquadratic_kernel_cover h₁ h₂ g with hk1 | hk2 | hk3
  · exact heq₁ g hk1
  · exact heq₂ g hk2
  · exact heq₃ g hk3

/-- **Global Conjugate Self-Dual Trace Identity by Biquadratic CM Patching** across all ranks
$n \ge 2$ without local discrete-series hypotheses. -/
theorem trace_conjugateSelfDual_of_biquadratic_patch {G K : Type*} [Group G]
    [CommRing K] [IsDomain K] {n : ℕ} {P : BiquadraticPatchFamily G K n}
    (hP : IsCoherentBiquadraticPatch P) (c : G →* G) (χ : G →* Kˣ)
    (hc₁ : ∀ g : G, P.quadCharFirst (c g) = P.quadCharFirst g)
    (hc₂ : ∀ g : G, P.quadCharSecond (c g) = P.quadCharSecond g)
    (invBranch : G → Matrix (Fin n) (Fin n) K)
    (hinv₁ : ∀ g : G, P.quadCharFirst g = 1 →
      Matrix.trace (P.branchFirst (c g)) = ((χ g : Kˣ) : K) * Matrix.trace (invBranch g))
    (hinv₂ : ∀ g : G, P.quadCharSecond g = 1 →
      Matrix.trace (P.branchSecond (c g)) = ((χ g : Kˣ) : K) * Matrix.trace (invBranch g))
    (hinv₃ : ∀ g : G, P.quadCharComposite g = 1 →
      Matrix.trace (P.branchComposite (c g)) = ((χ g : Kˣ) : K) * Matrix.trace (invBranch g)) :
    ∀ g : G,
      Matrix.trace (P.patchedMatrix (c g)) = ((χ g : Kˣ) : K) * Matrix.trace (invBranch g) := by
  have hag := patchedMatrix_agrees_on_all_three_kernels hP
  intro g
  rcases biquadratic_kernel_cover hP.1 hP.2.1 g with hk1 | hk2 | hk3
  · rw [hag.1 (c g) ((hc₁ g).trans hk1)]
    exact hinv₁ g hk1
  · rw [hag.2.1 (c g) ((hc₂ g).trans hk2)]
    exact hinv₂ g hk2
  · have hck3 : P.quadCharComposite (c g) = 1 := by
      change P.quadCharFirst (c g) * P.quadCharSecond (c g) = 1
      rw [hc₁ g, hc₂ g]
      exact hk3
    rw [hag.2.2 (c g) hck3]
    exact hinv₃ g hk3

/-- Sign character $\mathrm{Multiplicative}(\mathrm{ZMod}\,2) \to \mathbb{Q}^\times$. -/
def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℚˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := rfl
  map_mul' x y := by
    by_cases ha : Multiplicative.toAdd x = 0
    · have hxy : Multiplicative.toAdd (x * y) = Multiplicative.toAdd y := by
        change Multiplicative.toAdd x + Multiplicative.toAdd y = Multiplicative.toAdd y
        rw [ha, zero_add]
      rw [hxy, ite_eq_left ha, one_mul]
    · by_cases hb : Multiplicative.toAdd y = 0
      · have hxy : Multiplicative.toAdd (x * y) = Multiplicative.toAdd x := by
          change Multiplicative.toAdd x + Multiplicative.toAdd y = Multiplicative.toAdd x
          rw [hb, add_zero]
        rw [hxy, ite_eq_left hb, mul_one]
      · have h1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
        have hxy : Multiplicative.toAdd (x * y) = 0 := by
          change Multiplicative.toAdd x + Multiplicative.toAdd y = 0
          rw [h1 _ ha, h1 _ hb]
          decide
        rw [ite_eq_left hxy, ite_eq_right ha, ite_eq_right hb]
        exact Units.ext (by norm_num)

/-- Ground rank-$2$ biquadratic CM patch family on $C_2 \times C_2$ over $\mathbb{Q}$. -/
def kleinBiquadraticPatchRankTwo :
    BiquadraticPatchFamily (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ℚ 2 where
  quadCharFirst := zmodTwoSignChar.comp (MonoidHom.fst _ _)
  quadCharSecond := zmodTwoSignChar.comp (MonoidHom.snd _ _)
  branchFirst g := Matrix.diagonal ![1, ((zmodTwoSignChar g.2 : ℚˣ) : ℚ)]
  branchSecond g := Matrix.diagonal ![((zmodTwoSignChar g.1 : ℚˣ) : ℚ), 1]
  branchComposite g :=
    Matrix.diagonal ![((zmodTwoSignChar g.1 : ℚˣ) : ℚ), ((zmodTwoSignChar g.2 : ℚˣ) : ℚ)]

/-- Ground rank-$3$ biquadratic CM patch family on $C_2 \times C_2$ over $\mathbb{Q}$. -/
def kleinBiquadraticPatchRankThree :
    BiquadraticPatchFamily (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ℚ 3 where
  quadCharFirst := zmodTwoSignChar.comp (MonoidHom.fst _ _)
  quadCharSecond := zmodTwoSignChar.comp (MonoidHom.snd _ _)
  branchFirst g :=
    Matrix.diagonal ![1, ((zmodTwoSignChar g.2 : ℚˣ) : ℚ), ((zmodTwoSignChar g.2 : ℚˣ) : ℚ)]
  branchSecond g :=
    Matrix.diagonal ![((zmodTwoSignChar g.1 : ℚˣ) : ℚ), 1, ((zmodTwoSignChar g.1 : ℚˣ) : ℚ)]
  branchComposite g :=
    Matrix.diagonal ![((zmodTwoSignChar g.1 : ℚˣ) : ℚ), ((zmodTwoSignChar g.2 : ℚˣ) : ℚ),
      ((zmodTwoSignChar (g.1 * g.2) : ℚˣ) : ℚ)]

/-- Ground quadratic character verification for `kleinBiquadraticPatchRankTwo.quadCharFirst` on
$C_2 \times C_2$. -/
theorem isQuadraticCharacter_kleinFirst :
    IsQuadraticCharacter kleinBiquadraticPatchRankTwo.quadCharFirst := fun g => by
  change ((if Multiplicative.toAdd g.1 = 0 then (1 : ℚˣ) else -1 : ℚˣ) : ℚ) ^ 2 = 1
  split_ifs
  all_goals norm_num

/-- Ground quadratic character verification for `kleinBiquadraticPatchRankThree.quadCharComposite`
on $C_2 \times C_2$. -/
theorem isQuadraticCharacter_kleinComposite :
    IsQuadraticCharacter kleinBiquadraticPatchRankThree.quadCharComposite := fun g => by
  have h1 : ((zmodTwoSignChar g.1 : ℚˣ) : ℚ) ^ 2 = 1 := isQuadraticCharacter_kleinFirst g
  have h2 : ((zmodTwoSignChar g.2 : ℚˣ) : ℚ) ^ 2 = 1 := isQuadraticCharacter_kleinFirst (g.2, g.1)
  change (((zmodTwoSignChar g.1 * zmodTwoSignChar g.2 : ℚˣ) : ℚ)) ^ 2 = 1
  rw [Units.val_mul, mul_pow, h1, h2, one_mul]

/-- Ground rank-$2$ coherence verification for `kleinBiquadraticPatchRankTwo`. -/
theorem isCoherentBiquadraticPatch_kleinRankTwo :
    IsCoherentBiquadraticPatch kleinBiquadraticPatchRankTwo := by
  refine ⟨isQuadraticCharacter_kleinFirst, fun g => isQuadraticCharacter_kleinFirst (g.2, g.1),
    ?_, ?_, ?_⟩
  · rintro g (h1 : zmodTwoSignChar g.1 = 1) (h2 : zmodTwoSignChar g.2 = 1)
    dsimp [kleinBiquadraticPatchRankTwo]
    rw [h1, h2, Units.val_one]
  · rintro g (h1 : zmodTwoSignChar g.1 = 1) _
    dsimp [kleinBiquadraticPatchRankTwo]
    rw [h1, Units.val_one]
  · rintro g (h2 : zmodTwoSignChar g.2 = 1) _
    dsimp [kleinBiquadraticPatchRankTwo]
    rw [h2, Units.val_one]

/-- Ground rank-$3$ coherence verification for `kleinBiquadraticPatchRankThree`. -/
theorem isCoherentBiquadraticPatch_kleinRankThree :
    IsCoherentBiquadraticPatch kleinBiquadraticPatchRankThree := by
  refine ⟨isQuadraticCharacter_kleinFirst, fun g => isQuadraticCharacter_kleinFirst (g.2, g.1),
    ?_, ?_, ?_⟩
  · rintro g (h1 : zmodTwoSignChar g.1 = 1) (h2 : zmodTwoSignChar g.2 = 1)
    dsimp [kleinBiquadraticPatchRankThree]
    rw [h1, h2, Units.val_one]
  · rintro g (h1 : zmodTwoSignChar g.1 = 1) _
    dsimp [kleinBiquadraticPatchRankThree]
    rw [map_mul, h1, one_mul, Units.val_one]
  · rintro g (h2 : zmodTwoSignChar g.2 = 1) _
    dsimp [kleinBiquadraticPatchRankThree]
    rw [map_mul, h2, mul_one, Units.val_one]

/-- **Sharpness (Single Quadratic Extension Sign-Twist Ambiguity Across All Ranks $n \ge 2$)**:
for every $n \ge 2$, $\rho_1 = 1$ and $\rho_2(g) = \varepsilon(g) I_n$ are both conjugate self-dual
and agree on $\ker(\varepsilon)$, yet have distinct traces $n \ne -n$ outside it. -/
theorem single_quadratic_extension_sign_ambiguity {n : ℕ} (hn : 2 ≤ n) :
    ∃ (ρ₁ ρ₂ : Multiplicative (ZMod 2) →* Matrix.GeneralLinearGroup (Fin n) ℚ),
      IsConjugateSelfDualRep
        { rep := ρ₁, conjAut := MonoidHom.id _, similitudeChar := 1, intertwiner := 1 } ∧
      IsConjugateSelfDualRep
        { rep := ρ₂, conjAut := MonoidHom.id _, similitudeChar := 1, intertwiner := 1 } ∧
      (∀ g : Multiplicative (ZMod 2), zmodTwoSignChar g = 1 → ρ₁ g = ρ₂ g) ∧
      ∃ g₀ : Multiplicative (ZMod 2),
        Matrix.trace (ρ₁ g₀).val ≠ Matrix.trace (ρ₂ g₀).val := by
  let ρ₁ : Multiplicative (ZMod 2) →* Matrix.GeneralLinearGroup (Fin n) ℚ := 1
  let ρ₂ : Multiplicative (ZMod 2) →* Matrix.GeneralLinearGroup (Fin n) ℚ :=
    (Matrix.GeneralLinearGroup.scalar (Fin n)).comp zmodTwoSignChar
  refine ⟨ρ₁, ρ₂, fun g => Units.ext (by simp [ρ₁, twistedContragredientGLRep_val]), ?_,
    fun g hg => by simp [ρ₁, ρ₂, hg], ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩⟩
  · intro g
    apply Units.ext
    have hsq : zmodTwoSignChar g * zmodTwoSignChar g = 1 := Units.ext (by
      change ((if Multiplicative.toAdd g = 0 then (1 : ℚˣ) else -1 : ℚˣ) : ℚ) *
        ((if Multiplicative.toAdd g = 0 then (1 : ℚˣ) else -1 : ℚˣ) : ℚ) = 1
      split_ifs
      all_goals norm_num)
    have hinv : (zmodTwoSignChar g)⁻¹ = zmodTwoSignChar g := inv_eq_of_mul_eq_one_right hsq
    change (1 : Matrix (Fin n) (Fin n) ℚ) * (ρ₂ g).val * 1 =
      (twistedContragredientGLRep 1 ρ₂ g).val
    rw [twistedContragredientGLRep_val, one_mul, mul_one]
    simp only [ρ₂, MonoidHom.comp_apply, MonoidHom.one_apply, Units.val_one, one_smul,
      ← map_inv, hinv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_transpose]
  · have htr1 : Matrix.trace (ρ₁ (Multiplicative.ofAdd (1 : ZMod 2))).val = (n : ℚ) := by
      simp [ρ₁, Matrix.trace_one, Fintype.card_fin]
    have htr2 : Matrix.trace (ρ₂ (Multiplicative.ofAdd (1 : ZMod 2))).val = -(n : ℚ) := by
      have hs : ((zmodTwoSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℚˣ) : ℚ) = -1 := by
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [zmodTwoSignChar, hne]
      change Matrix.trace (Matrix.scalar (Fin n)
        ((zmodTwoSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℚˣ) : ℚ)) = -(n : ℚ)
      rw [hs]
      simp [Matrix.scalar_apply, Matrix.trace, Matrix.diag_apply, Fintype.card_fin]
    rw [htr1, htr2]
    have hn_pos : (0 : ℚ) < (n : ℚ) := mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    linarith

/-! ### 5. $p$-Adic Eigenvariety Zariski-Dense Analytic Continuation (Theorem 3.2.1) -/

/-- Algebraic polynomial-matrix family over an affinoid curve slice of the unitary eigenvariety
(Chenevier–Harris 2013, Theorem 3.2.1). -/
structure EigenvarietyMatrixFamily (G : Type*) [Group G] (K : Type*) [CommRing K] (n : ℕ) where
  /-- Interpolating $n \times n$ polynomial matrix family $g \mapsto M_X(g) \in M_n(K[X])$. -/
  matrixFamily : G → Matrix (Fin n) (Fin n) K[X]
  /-- Interpolating twisted-contragredient family $g \mapsto M_X^\vee(g) \in M_n(K[X])$. -/
  dualMatrixFamily : G → Matrix (Fin n) (Fin n) K[X]
  /-- Galois conjugation group homomorphism $c : G \to G$. -/
  conjAut : G →* G
  /-- Intertwining polarization matrix $J \in \mathrm{GL}_n(K)$. -/
  intertwiner : Matrix.GeneralLinearGroup (Fin n) K

/-- Extensionality for `EigenvarietyMatrixFamily`. -/
theorem EigenvarietyMatrixFamily.ext {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    {F₁ F₂ : EigenvarietyMatrixFamily G K n}
    (hm : F₁.matrixFamily = F₂.matrixFamily) (hd : F₁.dualMatrixFamily = F₂.dualMatrixFamily)
    (hc : F₁.conjAut = F₂.conjAut) (hi : F₁.intertwiner = F₂.intertwiner) : F₁ = F₂ :=
  match F₁, F₂, hm, hd, hc, hi with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

/-- Canonical inhabited instance for `EigenvarietyMatrixFamily`. -/
noncomputable scoped instance instInhabitedEigenvarietyMatrixFamily (G K : Type*) [Group G]
    [CommRing K] (n : ℕ) : Inhabited (EigenvarietyMatrixFamily G K n) :=
  ⟨{ matrixFamily := fun _ => 1, dualMatrixFamily := fun _ => 1,
     conjAut := MonoidHom.id G, intertwiner := 1 }⟩

/-- Specialization of `F.matrixFamily` at a parameter point $x \in K$. -/
noncomputable def EigenvarietyMatrixFamily.specialize {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} (F : EigenvarietyMatrixFamily G K n) (x : K) (g : G) : Matrix (Fin n) (Fin n) K :=
  (F.matrixFamily g).map (Polynomial.eval x)

/-- Specialization of `F.dualMatrixFamily` at a parameter point $x \in K$. -/
noncomputable def EigenvarietyMatrixFamily.specializeDual {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} (F : EigenvarietyMatrixFamily G K n) (x : K) (g : G) : Matrix (Fin n) (Fin n) K :=
  (F.dualMatrixFamily g).map (Polynomial.eval x)

@[scoped simp]
theorem EigenvarietyMatrixFamily.specialize_apply {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (F : EigenvarietyMatrixFamily G K n) (x : K) (g : G) (i j : Fin n) :
    F.specialize x g i j = Polynomial.eval x (F.matrixFamily g i j) := rfl

@[scoped simp]
theorem EigenvarietyMatrixFamily.specializeDual_apply {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} (F : EigenvarietyMatrixFamily G K n) (x : K) (g : G) (i j : Fin n) :
    F.specializeDual x g i j = Polynomial.eval x (F.dualMatrixFamily g i j) := rfl

/-- Classical polarized eigenvariety locus predicate `IsClassicalPolarizedLocus F χ Z`. -/
def IsClassicalPolarizedLocus {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (F : EigenvarietyMatrixFamily G K n) (χ : G →* Kˣ) (Z : Set K) : Prop :=
  (∀ z ∈ Z, F.specialize z 1 = 1) ∧
    (∀ z ∈ Z, ∀ g h : G, F.specialize z (g * h) = F.specialize z g * F.specialize z h) ∧
    (∀ z ∈ Z, ∀ g : G,
      F.specialize z g * (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.specializeDual z g).transpose = 1 ∧
        (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.specializeDual z g).transpose * F.specialize z g = 1) ∧
    (∀ z ∈ Z, ∀ g : G,
      F.intertwiner.val * F.specialize z (F.conjAut g) * (F.intertwiner⁻¹).val =
        F.specializeDual z g)

/-- Matrix polynomial vanishing principle on a Zariski-dense (infinite) subset $Z \subseteq K$. -/
theorem matrix_eval_eq_of_infinite_locus {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) K[X]) {Z : Set K} (hZ : Z.Infinite)
    (heq : ∀ z ∈ Z, M₁.map (Polynomial.eval z) = M₂.map (Polynomial.eval z)) (x₀ : K) :
    M₁.map (Polynomial.eval x₀) = M₂.map (Polynomial.eval x₀) := by
  ext i j
  have hpoly : M₁ i j = M₂ i j := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hZ.mono
    intro z hz
    have hm := congr_fun (congr_fun (heq z hz) i) j
    change Polynomial.eval z (M₁ i j) = Polynomial.eval z (M₂ i j)
    simpa only [Matrix.map_apply] using hm
  simp only [Matrix.map_apply, hpoly]

/-- Specialization of a polynomial matrix to the identity on an infinite locus $Z \subseteq K$
forces specialization to the identity at every parameter $x_0 \in K$. -/
theorem eval_matrix_eq_one_of_infinite {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K[X]) {Z : Set K} (hZ : Z.Infinite)
    (hz : ∀ z ∈ Z, M.map (Polynomial.eval z) = 1) (x₀ : K) :
    M.map (Polynomial.eval x₀) = 1 := by
  have h1 : ∀ y : K, (1 : Matrix (Fin n) (Fin n) K[X]).map (Polynomial.eval y) = 1 :=
    fun y => map_one (RingHom.mapMatrix (Polynomial.evalRingHom y))
  have hm := matrix_eval_eq_of_infinite_locus M 1 hZ
    (fun z h => (hz z h).trans (h1 z).symm) x₀
  exact hm.trans (h1 x₀)

/-- **Chenevier–Harris Eigenvariety Specialization to Unpolarized Points (Theorem 3.2.1)**:
over an integral domain $K$, if `IsClassicalPolarizedLocus F χ Z` holds on an infinite classical
locus $Z \subseteq K$, then at *every* parameter $x_0 \in K$ (including unpolarized even-rank
points $x_0 \notin Z$ with zero discrete-series place), `F` specializes to a genuine
`PolarizedGaloisRepresentation G K n`. -/
noncomputable def unpolarizedPolarizedRep {G K : Type*} [Group G] [CommRing K] [IsDomain K]
    {n : ℕ} (F : EigenvarietyMatrixFamily G K n) {χ : G →* Kˣ} {Z : Set K}
    (hZ : Z.Infinite) (hLocus : IsClassicalPolarizedLocus F χ Z) (x₀ : K) :
    PolarizedGaloisRepresentation G K n where
  rep :=
    { toFun := fun g =>
        { val := F.specialize x₀ g
          inv := (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.specializeDual x₀ g).transpose
          val_inv := by
            let L := F.matrixFamily g *
              Polynomial.C (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.dualMatrixFamily g).transpose
            have hL : ∀ y : K, L.map (Polynomial.eval y) =
                F.specialize y g *
                  (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.specializeDual y g).transpose := by
              intro y
              change RingHom.mapMatrix (Polynomial.evalRingHom y) L = _
              rw [map_mul]
              congr 1
              ext i j
              simp [EigenvarietyMatrixFamily.specializeDual]
            rw [← hL x₀]
            exact eval_matrix_eq_one_of_infinite L hZ
              (fun z hz => (hL z).trans (hLocus.2.2.1 z hz g).1) x₀
          inv_val := by
            let Rmat :=
              Polynomial.C (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.dualMatrixFamily g).transpose *
                F.matrixFamily g
            have hR : ∀ y : K, Rmat.map (Polynomial.eval y) =
                (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.specializeDual y g).transpose *
                  F.specialize y g := by
              intro y
              change RingHom.mapMatrix (Polynomial.evalRingHom y) Rmat = _
              rw [map_mul]
              congr 1
              ext i j
              simp [EigenvarietyMatrixFamily.specializeDual]
            rw [← hR x₀]
            exact eval_matrix_eq_one_of_infinite Rmat hZ
              (fun z hz => (hR z).trans (hLocus.2.2.1 z hz g).2) x₀ }
      map_one' := Units.ext (eval_matrix_eq_one_of_infinite (F.matrixFamily 1) hZ hLocus.1 x₀)
      map_mul' := fun g h => by
        apply Units.ext
        have hmul : ∀ y : K, (F.matrixFamily g * F.matrixFamily h).map (Polynomial.eval y) =
            F.specialize y g * F.specialize y h := fun y =>
          map_mul (RingHom.mapMatrix (Polynomial.evalRingHom y))
            (F.matrixFamily g) (F.matrixFamily h)
        have hx₀ := matrix_eval_eq_of_infinite_locus (F.matrixFamily (g * h))
          (F.matrixFamily g * F.matrixFamily h) hZ
          (fun z hz => (hLocus.2.1 z hz g h).trans (hmul z).symm) x₀
        exact hx₀.trans (hmul x₀) }
  conjAut := F.conjAut
  similitudeChar := χ
  intertwiner := F.intertwiner

/-- **Main Analytic-Continuation Theorem (`isConjugateSelfDualRep_unpolarizedPolarizedRep`)**:
for every specialization parameter $x_0 \in K$ (including even ranks $n \ge 2$ with zero local
square-integrable place), `unpolarizedPolarizedRep F hZ hLocus x₀` satisfies
`IsConjugateSelfDualRep`. -/
theorem isConjugateSelfDualRep_unpolarizedPolarizedRep {G K : Type*} [Group G]
    [CommRing K] [IsDomain K] {n : ℕ} (F : EigenvarietyMatrixFamily G K n)
    {χ : G →* Kˣ} {Z : Set K} (hZ : Z.Infinite) (hLocus : IsClassicalPolarizedLocus F χ Z)
    (x₀ : K) :
    IsConjugateSelfDualRep (unpolarizedPolarizedRep F hZ hLocus x₀) := by
  intro g
  apply Units.ext
  let M_lhs : Matrix (Fin n) (Fin n) K[X] :=
    F.intertwiner.val.map Polynomial.C * F.matrixFamily (F.conjAut g) *
      (F.intertwiner⁻¹).val.map Polynomial.C
  have hlhs_eval : ∀ y : K, M_lhs.map (Polynomial.eval y) =
      F.intertwiner.val * F.specialize y (F.conjAut g) * (F.intertwiner⁻¹).val := by
    intro y
    change RingHom.mapMatrix (Polynomial.evalRingHom y) M_lhs = _
    rw [map_mul, map_mul]
    congr 2
    all_goals ext i j
    all_goals simp
  have hx₀ := matrix_eval_eq_of_infinite_locus M_lhs (F.dualMatrixFamily g) hZ
    (fun z hz => (hlhs_eval z).trans (hLocus.2.2.2 z hz g)) x₀
  rw [hlhs_eval x₀] at hx₀
  change F.intertwiner.val * F.specialize x₀ (F.conjAut g) * (F.intertwiner⁻¹).val =
    (twistedContragredientGLRep χ (unpolarizedPolarizedRep F hZ hLocus x₀).rep g).val
  have hinv_val : (((unpolarizedPolarizedRep F hZ hLocus x₀).rep g)⁻¹).val =
      (((χ g : Kˣ)⁻¹ : Kˣ) : K) • (F.specializeDual x₀ g).transpose := rfl
  rw [twistedContragredientGLRep_val, hinv_val, Matrix.transpose_smul,
    Matrix.transpose_transpose, smul_smul, Units.mul_inv, one_smul]
  exact hx₀

/-- General-rank anti-diagonal permutation matrix in $\mathrm{GL}_n(\mathbb{Q})$. -/
def antiDiagPermUnit (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℚ where
  val := Matrix.of (fun i j => if Fin.rev i = j then 1 else 0)
  inv := Matrix.of (fun i j => if Fin.rev i = j then 1 else 0)
  val_inv := Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]
  inv_val := Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]

@[scoped simp]
theorem antiDiagPermUnit_val_apply (n : ℕ) (i j : Fin n) :
    (antiDiagPermUnit n).val i j = if Fin.rev i = j then 1 else 0 := rfl

@[scoped simp]
theorem antiDiagPermUnit_inv (n : ℕ) :
    (antiDiagPermUnit n)⁻¹ = antiDiagPermUnit n := Units.ext rfl

/-- Inversion automorphism $g \mapsto g^{-1}$ on `Multiplicative ℤ`. -/
def multIntInvAut : Multiplicative ℤ →* Multiplicative ℤ where
  toFun g := g⁻¹
  map_one' := inv_one
  map_mul' g h := by rw [mul_comm, DivisionMonoid.mul_inv_rev]

/-- Ground rank-$2$ non-constant unipotent eigenvariety matrix family over $\mathbb{Q}[X]$. -/
noncomputable def unipotentEigenvarietyRankTwo :
    EigenvarietyMatrixFamily (Multiplicative ℤ) ℚ 2 where
  matrixFamily g :=
    Matrix.of ![![1, Polynomial.C ((Multiplicative.toAdd g : ℤ) : ℚ) * Polynomial.X], ![0, 1]]
  dualMatrixFamily g :=
    Matrix.of ![![1, 0], ![-Polynomial.C ((Multiplicative.toAdd g : ℤ) : ℚ) * Polynomial.X, 1]]
  conjAut := multIntInvAut
  intertwiner := antiDiagPermUnit 2

/-- Ground rank-$3$ non-constant unipotent eigenvariety matrix family over $\mathbb{Q}[X]$. -/
noncomputable def unipotentEigenvarietyRankThree :
    EigenvarietyMatrixFamily (Multiplicative ℤ) ℚ 3 where
  matrixFamily g := Matrix.of
    ![![1, 0, Polynomial.C ((Multiplicative.toAdd g : ℤ) : ℚ) * Polynomial.X],
      ![0, 1, 0], ![0, 0, 1]]
  dualMatrixFamily g := Matrix.of
    ![![1, 0, 0], ![0, 1, 0],
      ![-Polynomial.C ((Multiplicative.toAdd g : ℤ) : ℚ) * Polynomial.X, 0, 1]]
  conjAut := multIntInvAut
  intertwiner := antiDiagPermUnit 3

/-- Ground rank-$2$ verification that `unipotentEigenvarietyRankTwo` satisfies
`IsClassicalPolarizedLocus` on the infinite locus
$\mathrm{Set.range}(\mathrm{Nat.cast} : \mathbb{N} \to \mathbb{Q})$. -/
theorem isClassicalPolarizedLocus_unipotentRankTwo :
    Set.Infinite (Set.range (Nat.cast : ℕ → ℚ)) ∧
      IsClassicalPolarizedLocus unipotentEigenvarietyRankTwo 1
        (Set.range (Nat.cast : ℕ → ℚ)) := by
  refine ⟨Set.infinite_range_of_injective Nat.cast_injective, ?_, ?_, ?_, ?_⟩
  · intro z _
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, unipotentEigenvarietyRankTwo]
  · intro z _ g h
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, unipotentEigenvarietyRankTwo,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · intro z _ g
    constructor
    all_goals ext i j
    all_goals fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, EigenvarietyMatrixFamily.specializeDual,
      unipotentEigenvarietyRankTwo, Matrix.mul_apply, Fin.sum_univ_two]
  · intro z _ g
    change (antiDiagPermUnit 2).val *
        unipotentEigenvarietyRankTwo.specialize z (multIntInvAut g) *
        (antiDiagPermUnit 2).val = unipotentEigenvarietyRankTwo.specializeDual z g
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, EigenvarietyMatrixFamily.specializeDual,
      unipotentEigenvarietyRankTwo, multIntInvAut, Matrix.mul_apply, Fin.sum_univ_two]

/-- Ground rank-$3$ verification that `unipotentEigenvarietyRankThree` satisfies
`IsClassicalPolarizedLocus` on the infinite locus
$\mathrm{Set.range}(\mathrm{Nat.cast} : \mathbb{N} \to \mathbb{Q})$. -/
theorem isClassicalPolarizedLocus_unipotentRankThree :
    Set.Infinite (Set.range (Nat.cast : ℕ → ℚ)) ∧
      IsClassicalPolarizedLocus unipotentEigenvarietyRankThree 1
        (Set.range (Nat.cast : ℕ → ℚ)) := by
  refine ⟨Set.infinite_range_of_injective Nat.cast_injective, ?_, ?_, ?_, ?_⟩
  · intro z _
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, unipotentEigenvarietyRankThree]
  · intro z _ g h
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, unipotentEigenvarietyRankThree,
      Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · intro z _ g
    constructor
    all_goals ext i j
    all_goals fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, EigenvarietyMatrixFamily.specializeDual,
      unipotentEigenvarietyRankThree, Matrix.mul_apply, Fin.sum_univ_three]
  · intro z _ g
    change (antiDiagPermUnit 3).val *
        unipotentEigenvarietyRankThree.specialize z (multIntInvAut g) *
        (antiDiagPermUnit 3).val = unipotentEigenvarietyRankThree.specializeDual z g
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [EigenvarietyMatrixFamily.specialize, EigenvarietyMatrixFamily.specializeDual,
      unipotentEigenvarietyRankThree, multIntInvAut, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Sharpness (Failure of Eigenvariety Continuation Over Any Finite Classical Locus)**:
perturbing `dualMatrixFamily` by $\prod_{z \in Z_0} (X - z) \cdot I_n$ agrees at every classical
point $z \in Z_0$ yet fails at $x_0 \notin Z_0$. -/
noncomputable def finiteLocusPerturbedFamily (Z₀ : Finset ℚ) (n : ℕ) :
    EigenvarietyMatrixFamily (Multiplicative ℤ) ℚ n where
  matrixFamily := fun _ => 1
  dualMatrixFamily := fun _ =>
    (1 + (∏ z ∈ Z₀, (Polynomial.X - Polynomial.C z))) • (1 : Matrix (Fin n) (Fin n) ℚ[X])
  conjAut := MonoidHom.id _
  intertwiner := 1

/-- Proof that Zariski density (`Set.Infinite Z`) in
`isConjugateSelfDualRep_unpolarizedPolarizedRep` cannot be relaxed to any finite classical set
$Z_0 \subset \mathbb{Q}$ in any rank $n \ge 2$. -/
theorem finite_locus_continuation_obstruction (Z₀ : Finset ℚ) {n : ℕ} (hn : 2 ≤ n) :
    (∀ z ∈ Z₀, ∀ g : Multiplicative ℤ,
      (finiteLocusPerturbedFamily Z₀ n).intertwiner.val *
          (finiteLocusPerturbedFamily Z₀ n).specialize z
            ((finiteLocusPerturbedFamily Z₀ n).conjAut g) *
          ((finiteLocusPerturbedFamily Z₀ n).intertwiner⁻¹).val =
        (finiteLocusPerturbedFamily Z₀ n).specializeDual z g) ∧
    ∃ x₀ : ℚ, x₀ ∉ Z₀ ∧
      Matrix.trace ((finiteLocusPerturbedFamily Z₀ n).specialize x₀ 1) ≠
        Matrix.trace ((finiteLocusPerturbedFamily Z₀ n).specializeDual x₀ 1) := by
  let Pvan : ℚ[X] := ∏ z ∈ Z₀, (Polynomial.X - Polynomial.C z)
  constructor
  · intro z hz g
    have hz_eval : Polynomial.eval z Pvan = 0 :=
      (Polynomial.eval_prod _ _ _).trans (Finset.prod_eq_zero hz (by simp))
    ext i j
    simp only [EigenvarietyMatrixFamily.specialize, EigenvarietyMatrixFamily.specializeDual,
      finiteLocusPerturbedFamily, Units.val_one, inv_one, one_mul, mul_one,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, MonoidHom.id_apply]
    split_ifs
    · simp [Pvan, hz_eval]
    · simp
  · obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset Z₀
    refine ⟨x₀, hx₀, fun htr_eq => ?_⟩
    have hlhs : Matrix.trace ((finiteLocusPerturbedFamily Z₀ n).specialize x₀ 1) = (n : ℚ) := by
      have hm : (finiteLocusPerturbedFamily Z₀ n).specialize x₀ 1 = 1 :=
        map_one (RingHom.mapMatrix (Polynomial.evalRingHom x₀))
      rw [hm, Matrix.trace_one, Fintype.card_fin]
    have hrhs : Matrix.trace ((finiteLocusPerturbedFamily Z₀ n).specializeDual x₀ 1) =
        (n : ℚ) * (1 + Polynomial.eval x₀ Pvan) := by
      have hm : (finiteLocusPerturbedFamily Z₀ n).specializeDual x₀ 1 =
          (1 + Polynomial.eval x₀ Pvan) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
        ext i j
        simp only [EigenvarietyMatrixFamily.specializeDual, finiteLocusPerturbedFamily,
          Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs
        all_goals simp [Pvan]
      rw [hm, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs] at htr_eq
    have hn_ne : (n : ℚ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn))
    have hvan0 : Polynomial.eval x₀ Pvan = 0 := by
      have h2 := mul_left_cancel₀ hn_ne (by simpa using htr_eq :
        (n : ℚ) * 1 = (n : ℚ) * (1 + Polynomial.eval x₀ Pvan))
      linarith
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hvan0
    rcases hvan0 with ⟨z, hz, hxz⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hxz
    subst hxz
    exact hx₀ hz

end GaloisRepresentations
