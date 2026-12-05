module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Thorne's Adequacy Criterion and Monomial-Subgroup Adequacy

Adequate subgroups of `GL_n(k)`, spectral-projector separation on `M_n(k)`, first group cohomology
`H¹(H, k)` and `H¹(H, ad)`, Maschke coboundary averaging, and adequacy of the coprime-order
monomial Weyl-torus subgroup `monomialSubgroup n (ZMod l)` under the GHTT prime bound
`ℓ ≥ 2(n + 1)` (together with non-regular semisimple spanning and hypothesis-sharpness
counterexamples), inspired by J. Thorne (*J. Inst. Math. Jussieu* **11**, 2012, 855–920, Sec. 2)
and R. Guralnick, F. Herzig, R. Taylor, and J. Thorne (*ibid.*, 907–920, Appendix Thm. 9).

Note: Full GHTT Theorem 9 for arbitrary irreducible subgroups `H ≤ GL_n(k)` is not formalized here;
the `ℓ ≥ 2(n + 1)` adequacy result is proved specifically for `monomialSubgroup n (ZMod l)`.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.GhttAdequateCrit

private theorem ite_true_eq {α : Type*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl
private theorem ite_false_eq {α : Type*} (P : Prop) [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl
private theorem trace_mul_single {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    Matrix.trace (X * Matrix.single j i (1 : R)) = X i j := by
  rw [Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, Matrix.mul_single_apply_same, mul_one]
  · exact fun a _ hai ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Matrix.single_apply, ite_false_eq _ (fun h : j = b ∧ i = a ↦ hai h.2.symm), mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
private theorem matrix_eq_sum_single {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : R) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Matrix.ext fun r c ↦ ?_
  simp [Matrix.single_apply]
private theorem gl_mul_inv_val {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin n) R) : P.1 * (P⁻¹).1 = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
private theorem gl_inv_mul_val {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin n) R) : (P⁻¹).1 * P.1 = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
private theorem conj_diag_mul_conj_diag {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin n) R) (d₁ d₂ : Fin n → R) :
    (P.1 * Matrix.diagonal d₁ * (P⁻¹).1) * (P.1 * Matrix.diagonal d₂ * (P⁻¹).1) =
      P.1 * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * (P⁻¹).1 := by
  calc
    (P.1 * Matrix.diagonal d₁ * (P⁻¹).1) * (P.1 * Matrix.diagonal d₂ * (P⁻¹).1)
      = P.1 * Matrix.diagonal d₁ * ((P⁻¹).1 * P.1) * Matrix.diagonal d₂ * (P⁻¹).1 := by
        simp only [Matrix.mul_assoc]
    _ = P.1 * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * (P⁻¹).1 := by
        rw [gl_inv_mul_val P, mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]
private theorem smul_conj_diag {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (c : R) :
    c • (A * Matrix.diagonal d * B) = A * Matrix.diagonal (fun i ↦ c * d i) * B := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

/-! ### 1. Trace Pairing, Scalar-Traceless Splitting, and Semisimple Projectors -/

/-- The trace-zero Lie subspace `sl_n(k) = ker(tr : M_n(k) → k)`. -/
def slSubmodule (n : ℕ) (k : Type*) [CommRing k] : Submodule k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)
/-- Membership in `slSubmodule n k` is equivalent to vanishing matrix trace. -/
@[scoped simp] theorem mem_slSubmodule_iff {n : ℕ} {k : Type*} [CommRing k]
    (X : Matrix (Fin n) (Fin n) k) : X ∈ slSubmodule n k ↔ Matrix.trace X = 0 := Iff.rfl
/-- The `1`-dimensional scalar matrix line `k · I_n ⊆ M_n(k)`. -/
def scalarSubmodule (n : ℕ) (k : Type*) [CommRing k] : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k {(1 : Matrix (Fin n) (Fin n) k)}
/-- Membership in `scalarSubmodule n k` is equivalent to being a scalar multiple of `I_n`. -/
@[scoped simp] theorem mem_scalarSubmodule_iff {n : ℕ} {k : Type*} [CommRing k]
    (X : Matrix (Fin n) (Fin n) k) :
    X ∈ scalarSubmodule n k ↔ ∃ c : k, c • (1 : Matrix (Fin n) (Fin n) k) = X :=
  Submodule.mem_span_singleton
/-- The `k`-bilinear invariant trace pairing `(X, Y) ↦ tr(X Y)` on `M_n(k)`. -/
def tracePairing (n : ℕ) (k : Type*) [CommRing k] :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k →ₗ[k] k where
  toFun X :=
    { toFun := fun Y ↦ Matrix.trace (X * Y)
      map_add' := fun Y₁ Y₂ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, Matrix.trace_add]
  map_smul' c X := LinearMap.ext fun Y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Matrix.smul_mul,
      Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
/-- Simp evaluation of `tracePairing n k X Y`. -/
@[scoped simp] theorem tracePairing_apply {n : ℕ} {k : Type*} [CommRing k]
    (X Y : Matrix (Fin n) (Fin n) k) : tracePairing n k X Y = Matrix.trace (X * Y) := rfl
/-- Symmetry and left nondegeneracy of `tracePairing` on `M_n(k)`. -/
theorem tracePairing_symm_and_nondeg {n : ℕ} {k : Type*} [CommRing k]
    (X Y : Matrix (Fin n) (Fin n) k) :
    tracePairing n k X Y = tracePairing n k Y X ∧
      ((∀ Z : Matrix (Fin n) (Fin n) k, tracePairing n k X Z = 0) → X = 0) :=
  ⟨Matrix.trace_mul_comm X Y, fun hX ↦ Matrix.ext fun i j ↦ by
    simpa only [tracePairing_apply, trace_mul_single, Matrix.zero_apply] using
      hX (Matrix.single j i 1)⟩
/-- Explicit Riesz matrix representation of every `k`-linear form `ψ : M_n(k) →ₗ[k] k`. -/
theorem exists_unique_matrix_of_dual {n : ℕ} {k : Type*} [CommRing k]
    (ψ : Matrix (Fin n) (Fin n) k →ₗ[k] k) :
    ∃! A : Matrix (Fin n) (Fin n) k, ∀ Y, ψ Y = tracePairing n k A Y := by
  let A₀ : Matrix (Fin n) (Fin n) k := Matrix.of fun i j ↦ ψ (Matrix.single j i 1)
  have hA₀ : ∀ Y : Matrix (Fin n) (Fin n) k, ψ Y = tracePairing n k A₀ Y := fun Y ↦ by
    conv_lhs => rw [matrix_eq_sum_single Y]
    conv_rhs => rw [matrix_eq_sum_single Y]
    simp_rw [map_sum, LinearMap.map_smul, tracePairing_apply, trace_mul_single]
    rfl
  refine ⟨A₀, hA₀, fun B hB ↦ sub_eq_zero.mp ((tracePairing_symm_and_nondeg (B - A₀) 0).2 ?_)⟩
  exact fun Y ↦ by rw [map_sub, LinearMap.sub_apply, ← hB Y, ← hA₀ Y, sub_self]
/-- Nondegeneracy of the restricted trace pairing on `sl_n(k)` when `(n : k) ≠ 0`. -/
theorem slSubmodule_tracePairing_nondegenerate {n : ℕ} {k : Type*} [Field k] (hn : (n : k) ≠ 0)
    {X : Matrix (Fin n) (Fin n) k} (hXsl : X ∈ slSubmodule n k)
    (horth : ∀ Y ∈ slSubmodule n k, tracePairing n k X Y = 0) : X = 0 := by
  have hoff : ∀ i j : Fin n, i ≠ j → X i j = 0 := fun i j hij ↦ by
    have htr := horth (Matrix.single j i 1) (Matrix.trace_single_eq_of_ne j i 1 hij.symm)
    rwa [tracePairing_apply, trace_mul_single] at htr
  have hdiag_eq : ∀ i j : Fin n, X i i = X j j := fun i j ↦ by
    have hmem : Matrix.single i i (1 : k) - Matrix.single j j (1 : k) ∈ slSubmodule n k := by
      rw [mem_slSubmodule_iff, Matrix.trace_sub, Matrix.trace_single_eq_same,
        Matrix.trace_single_eq_same, sub_self]
    have htr := horth (Matrix.single i i 1 - Matrix.single j j 1) hmem
    rwa [map_sub, tracePairing_apply, tracePairing_apply, trace_mul_single, trace_mul_single,
      sub_eq_zero] at htr
  cases n with
  | zero => exact Matrix.ext fun i _ ↦ False.elim (Nat.not_lt_zero i.1 i.2)
  | succ m =>
    have hsc : X = X 0 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) := Matrix.ext fun i j ↦
      if hij : i = j then hij ▸ by simp [hdiag_eq i 0] else by simp [hoff i j hij, hij]
    have htr0 : Matrix.trace X = 0 := hXsl
    rw [hsc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr0
    exact (mul_eq_zero.mp htr0).elim (fun hc ↦ by rw [hsc, hc, zero_smul]) (absurd · hn)
/-- Traceless projection `X ↦ X - (n⁻¹ · tr X) I_n` on `M_n(k)` over a field `k`. -/
def tracelessProj (n : ℕ) (k : Type*) [Field k] (X : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k := X - ((n : k)⁻¹ * Matrix.trace X) • (1 : Matrix (Fin n) (Fin n) k)
/-- Simp formula for `tracelessProj n k X`. -/
@[scoped simp] theorem tracelessProj_apply {n : ℕ} {k : Type*} [Field k]
    (X : Matrix (Fin n) (Fin n) k) :
    tracelessProj n k X = X - ((n : k)⁻¹ * Matrix.trace X) • (1 : Matrix (Fin n) (Fin n) k) := rfl
/-- When `(n : k) ≠ 0`, `I_n ∈ k I_n`, `tracelessProj n k X ∈ sl_n`, and `M_n = k I_n ⊕ sl_n`. -/
theorem scalar_sl_direct_sum {n : ℕ} {k : Type*} [Field k] (hn : (n : k) ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) k) ∈ scalarSubmodule n k ∧
      (∀ X : Matrix (Fin n) (Fin n) k, tracelessProj n k X ∈ slSubmodule n k) ∧
      scalarSubmodule n k ⊓ slSubmodule n k = ⊥ ∧ scalarSubmodule n k ⊔ slSubmodule n k = ⊤ := by
  have hproj : ∀ X : Matrix (Fin n) (Fin n) k, tracelessProj n k X ∈ slSubmodule n k := fun X ↦ by
    rw [mem_slSubmodule_iff, tracelessProj_apply, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hn,
      one_mul, sub_self]
  refine ⟨Submodule.subset_span rfl, hproj, eq_bot_iff.mpr fun X hX ↦ ?_,
    eq_top_iff.mpr fun X _ ↦ ?_⟩
  · rcases (mem_scalarSubmodule_iff X).mp hX.1 with ⟨c, rfl⟩
    have htr : Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) k)) = 0 := hX.2
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    exact (mul_eq_zero.mp htr).elim (fun hc ↦ by simp [hc]) (absurd · hn)
  · have hdecomp : X = ((n : k)⁻¹ * Matrix.trace X) • (1 : Matrix (Fin n) (Fin n) k) +
        tracelessProj n k X := by simp [tracelessProj_apply]
    exact hdecomp ▸ Submodule.add_mem_sup ((mem_scalarSubmodule_iff _).mpr ⟨_, rfl⟩) (hproj X)
/-- Split semisimplicity (`IsDiagSim`): `GL_n(k)`-conjugacy to a diagonal matrix over `k`. -/
def IsDiagSim {n : ℕ} {k : Type*} [CommRing k] (A : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k), P.1 * Matrix.diagonal d * (P⁻¹).1 = A
private theorem conj_diagonal_pow {n : ℕ} {k : Type*} [CommRing k]
    (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k) (r : ℕ) :
    (P.1 * Matrix.diagonal d * (P⁻¹).1) ^ r =
      P.1 * Matrix.diagonal (fun i ↦ d i ^ r) * (P⁻¹).1 := by
  induction r with
  | zero =>
    have hd0 : (fun i : Fin n ↦ d i ^ 0) = fun _ ↦ (1 : k) := funext fun i ↦ pow_zero (d i)
    rw [pow_zero, hd0, Matrix.diagonal_one, mul_one, gl_mul_inv_val P]
  | succ m ihm =>
    have hdsucc : (fun i : Fin n ↦ d i ^ (m + 1)) = fun i ↦ d i ^ m * d i :=
      funext fun i ↦ pow_succ (d i) m
    rw [pow_succ, ihm, conj_diag_mul_conj_diag, hdsucc]
/-- Diagonal, identity, conjugation, and power closure properties of `IsDiagSim`. -/
theorem isDiagSim_closure_laws {n : ℕ} {k : Type*} [CommRing k] (d : Fin n → k)
    {A : Matrix (Fin n) (Fin n) k} (hA : IsDiagSim A)
    (g : Matrix.GeneralLinearGroup (Fin n) k) (r : ℕ) :
    IsDiagSim (Matrix.diagonal d) ∧ IsDiagSim (1 : Matrix (Fin n) (Fin n) k) ∧
      IsDiagSim (g.1 * A * (g⁻¹).1) ∧ IsDiagSim (A ^ r) := by
  have hdiag : ∀ c : Fin n → k, IsDiagSim (Matrix.diagonal c) := fun c ↦ ⟨1, c, by simp⟩
  refine ⟨hdiag d, Matrix.diagonal_one (n := Fin n) (α := k) ▸ hdiag (fun _ ↦ 1), ?_, ?_⟩
  · rcases hA with ⟨P, c, rfl⟩
    have hinv : ((g * P)⁻¹).1 = (P⁻¹).1 * (g⁻¹).1 := congr_arg Units.val (mul_inv_rev g P)
    exact ⟨g * P, c, by simp only [Units.val_mul, hinv, Matrix.mul_assoc]⟩
  · rcases hA with ⟨P, c, rfl⟩
    exact ⟨P, fun i ↦ c i ^ r, (conj_diagonal_pow P c r).symm⟩
/-- Explicit spectral eigen-decomposition datum `(A, P, λ)` of an `n × n` matrix over `k`. -/
@[scoped ext] structure SpecDecomp (n : ℕ) (k : Type*) [CommRing k] where
  /-- Underlying `n × n` matrix over `k`. -/
  mat : Matrix (Fin n) (Fin n) k
  /-- Invertible eigenbasis matrix in `GL_n(k)`. -/
  basis : Matrix.GeneralLinearGroup (Fin n) k
  /-- Tuple of eigenvalues along the diagonal in `basis`. -/
  eigenvals : Fin n → k
/-- Identity spectral decomposition `(I_n, I_n, 1)` on `M_n(k)`. -/
scoped instance instOneSpecDecomp {n : ℕ} {k : Type*} [CommRing k] : One (SpecDecomp n k) :=
  ⟨⟨1, 1, fun _ ↦ 1⟩⟩
/-- Predicate certifying that `D.basis` diagonalizes `D.mat` with diagonal `D.eigenvals`. -/
def IsEigenDecomp {n : ℕ} {k : Type*} [CommRing k] (D : SpecDecomp n k) : Prop :=
  D.basis.1 * Matrix.diagonal D.eigenvals * (D.basis⁻¹).1 = D.mat
/-- `(I_n, I_n, 1)` satisfies `IsEigenDecomp`, and every `IsEigenDecomp D` yields `IsDiagSim`. -/
theorem isEigenDecomp_one_and_isDiagSim {n : ℕ} {k : Type*} [CommRing k]
    {D : SpecDecomp n k} (hD : IsEigenDecomp D) :
    IsEigenDecomp (1 : SpecDecomp n k) ∧ IsDiagSim D.mat :=
  ⟨show (1 : Matrix.GeneralLinearGroup (Fin n) k).1 * Matrix.diagonal 1 *
      ((1 : Matrix.GeneralLinearGroup (Fin n) k)⁻¹).1 = 1 by simp, ⟨D.basis, D.eigenvals, hD⟩⟩
/-- Spectral idempotent projector onto the `μ`-eigenspace associated to `D : SpecDecomp n k`. -/
def eigenIdem {n : ℕ} {k : Type*} [CommRing k] [DecidableEq k]
    (D : SpecDecomp n k) (μ : k) : Matrix (Fin n) (Fin n) k :=
  D.basis.1 * Matrix.diagonal (fun i ↦ if D.eigenvals i = μ then (1 : k) else 0) * (D.basis⁻¹).1
/-- Mutual idempotence and orthogonality of spectral projectors `eigenIdem D μ`. -/
theorem eigenIdem_mul_props {n : ℕ} {k : Type*} [CommRing k] [DecidableEq k]
    (D : SpecDecomp n k) (μ ν : k) :
    eigenIdem D μ * eigenIdem D μ = eigenIdem D μ ∧
      (μ ≠ ν → eigenIdem D μ * eigenIdem D ν = 0) := by
  refine ⟨?_, fun hne ↦ ?_⟩
  · unfold eigenIdem
    rw [conj_diag_mul_conj_diag]
    refine congr_arg (D.basis.1 * · * (D.basis⁻¹).1) (congr_arg Matrix.diagonal (funext fun i ↦ ?_))
    by_cases hμ : D.eigenvals i = μ
    · rw [ite_true_eq _ hμ, mul_one]
    · rw [ite_false_eq _ hμ, mul_zero]
  · unfold eigenIdem
    rw [conj_diag_mul_conj_diag]
    have hzero : (fun i : Fin n ↦ (if D.eigenvals i = μ then (1 : k) else 0) *
        (if D.eigenvals i = ν then (1 : k) else 0)) = fun _ ↦ 0 := funext fun i ↦ by
      by_cases hμ : D.eigenvals i = μ
      · rw [ite_true_eq _ hμ, ite_false_eq _ (fun h ↦ hne (hμ.symm.trans h)), mul_zero]
      · rw [ite_false_eq _ hμ, zero_mul]
    rw [hzero, Matrix.diagonal_zero, mul_zero, zero_mul]
/-- Spectral expansion `D.mat = ∑ μ ∈ image(D.eigenvals), μ • eigenIdem D μ`. -/
theorem mat_eq_sum_eigenIdem {n : ℕ} {k : Type*} [CommRing k] [DecidableEq k]
    {D : SpecDecomp n k} (hD : IsEigenDecomp D) :
    D.mat = ∑ μ ∈ Finset.image D.eigenvals Finset.univ, μ • eigenIdem D μ := by
  rw [← hD]
  have hterm : ∀ μ : k, μ • eigenIdem D μ =
      D.basis.1 * Matrix.diagonal (fun i ↦ μ * if D.eigenvals i = μ then (1 : k) else 0) *
        (D.basis⁻¹).1 := fun μ ↦ smul_conj_diag _ _ _ μ
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.sum_apply]
    simp_rw [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (D.eigenvals i)]
    · rw [ite_true_eq _ rfl, mul_one]
    · exact fun μ _ hμne ↦ by rw [ite_false_eq _ (Ne.symm hμne), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem D.eigenvals (Finset.mem_univ i)))
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply]
    exact (Finset.sum_eq_zero fun μ _ ↦ Matrix.diagonal_apply_ne _ hij).symm
private theorem aeval_conj_diagonal {n : ℕ} {k : Type*} [CommRing k]
    (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k) (f : Polynomial k) :
    Polynomial.aeval (P.1 * Matrix.diagonal d * (P⁻¹).1) f =
      P.1 * Matrix.diagonal (fun i ↦ Polynomial.eval (d i) f) * (P⁻¹).1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have hdiag : (fun i ↦ Polynomial.eval (d i) (p + q)) =
        fun i ↦ Polynomial.eval (d i) p + Polynomial.eval (d i) q :=
      funext fun _ ↦ Polynomial.eval_add
    rw [map_add, hp, hq, hdiag, ← Matrix.diagonal_add, mul_add, add_mul]
  | monomial m a =>
    have hmon : (fun i ↦ a * d i ^ m) = fun i ↦ Polynomial.eval (d i) (Polynomial.monomial m a) :=
      funext fun _ ↦ (Polynomial.eval_monomial).symm
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, conj_diagonal_pow,
      smul_mul_assoc, one_mul, smul_conj_diag, hmon]
/-- Lagrange interpolation: every spectral projector `eigenIdem D μ` is a polynomial in `D.mat`. -/
theorem exists_poly_aeval_eq_eigenIdem {n : ℕ} {k : Type*} [Field k] [DecidableEq k]
    {D : SpecDecomp n k} (hD : IsEigenDecomp D) (μ : k) :
    ∃ f : Polynomial k, Polynomial.aeval D.mat f = eigenIdem D μ := by
  let s : Finset k := Finset.image D.eigenvals Finset.univ
  by_cases hμ : μ ∈ s
  · refine ⟨Lagrange.basis s id μ, ?_⟩
    rw [← hD, aeval_conj_diagonal]
    unfold eigenIdem
    refine congr_arg (D.basis.1 * · * (D.basis⁻¹).1) (congr_arg Matrix.diagonal (funext fun i ↦ ?_))
    have hi : D.eigenvals i ∈ s := Finset.mem_image_of_mem D.eigenvals (Finset.mem_univ i)
    by_cases heq : D.eigenvals i = μ
    · rw [ite_true_eq _ heq, heq]
      exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hμ
    · rw [ite_false_eq _ heq]
      exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm heq) hi
  · refine ⟨0, ?_⟩
    rw [map_zero]
    unfold eigenIdem
    have hzero : (fun i : Fin n ↦ if D.eigenvals i = μ then (1 : k) else 0) = fun _ ↦ 0 :=
      funext fun i ↦ ite_false_eq _ (fun heq : D.eigenvals i = μ ↦
        hμ (heq ▸ Finset.mem_image_of_mem D.eigenvals (Finset.mem_univ i))) _ _
    rw [hzero, Matrix.diagonal_zero, mul_zero, zero_mul]

/-! ### 2. First Group Cohomology, Adjoint Representation, and Maschke Averaging -/

/-- Submodule `Z¹(Γ, M)` of inhomogeneous `1`-cocycles `z(g h) = z(g) + ρ(g)(z(h))`. -/
def cocycleSubmod {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Γ →* (M →ₗ[k] M)) : Submodule k (Γ → M) where
  carrier := {z | ∀ g h : Γ, z (g * h) = z g + ρ g (z h)}
  zero_mem' _ _ := by simp
  add_mem' {z₁ z₂} hz₁ hz₂ g h := by
    simp only [Pi.add_apply, hz₁ g h, hz₂ g h, map_add]
    abel
  smul_mem' c {z} hz g h := by simp only [Pi.smul_apply, hz g h, smul_add, LinearMap.map_smul]
/-- Every inhomogeneous `1`-cocycle vanishes on `1 ∈ Γ`. -/
theorem cocycle_one_eq_zero {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    {ρ : Γ →* (M →ₗ[k] M)} {z : Γ → M} (hz : z ∈ cocycleSubmod ρ) : z 1 = 0 :=
  (add_left_cancel ((add_zero (z 1)).trans (by simpa [mul_one, map_one] using hz 1 1))).symm
/-- Submodule `B¹(Γ, M)` of principal `1`-coboundaries `g ↦ ρ(g)(m) - m`. -/
def coboundarySubmod {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Γ →* (M →ₗ[k] M)) : Submodule k (Γ → M) where
  carrier := {b | ∃ m : M, ∀ g : Γ, b g = ρ g m - m}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' {_ _} := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, fun g ↦ by
    rw [Pi.add_apply, hm₁ g, hm₂ g, map_add]
    abel⟩
  smul_mem' c {_} := fun ⟨m, hm⟩ ↦ ⟨c • m, fun g ↦ by
    rw [Pi.smul_apply, hm g, LinearMap.map_smul, smul_sub]⟩
/-- Every principal `1`-coboundary is a `1`-cocycle (`B¹(Γ, M) ≤ Z¹(Γ, M)`). -/
theorem coboundary_le_cocycle {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Γ →* (M →ₗ[k] M)) : coboundarySubmod ρ ≤ cocycleSubmod ρ := by
  rintro b ⟨m, hm⟩ g h
  rw [hm (g * h), hm g, hm h, map_mul]
  change ρ g (ρ h m) - m = ρ g m - m + ρ g (ρ h m - m)
  rw [map_sub]
  abel
/-- Pullback of `coboundarySubmod ρ` inside `cocycleSubmod ρ`. -/
def coboundaryInZ1 {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Γ →* (M →ₗ[k] M)) : Submodule k (cocycleSubmod ρ) :=
  (coboundarySubmod ρ).comap (cocycleSubmod ρ).subtype
/-- First group cohomology `k`-module `H¹(Γ, M) = Z¹(Γ, M) / B¹(Γ, M)`. -/
def GroupH1 {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Γ →* (M →ₗ[k] M)) : Type _ := (cocycleSubmod ρ) ⧸ (coboundaryInZ1 ρ)
/-- Additive commutative group structure on `GroupH1 ρ`. -/
scoped instance instAddCommGroupH1 {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M]
    [Module k M] (ρ : Γ →* (M →ₗ[k] M)) : AddCommGroup (GroupH1 ρ) :=
  Submodule.Quotient.addCommGroup (coboundaryInZ1 ρ)
/-- `k`-module structure on `GroupH1 ρ`. -/
scoped instance instModuleH1 {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M]
    [Module k M] (ρ : Γ →* (M →ₗ[k] M)) : Module k (GroupH1 ρ) :=
  Submodule.Quotient.module' (coboundaryInZ1 ρ)
/-- Canonical cohomology class `[z] ∈ H¹(Γ, M)` of a `1`-cocycle `z : cocycleSubmod ρ`. -/
def cohomClass {k Γ M : Type*} [CommRing k] [Group Γ] [AddCommGroup M] [Module k M]
    (ρ : Γ →* (M →ₗ[k] M)) (z : cocycleSubmod ρ) : GroupH1 ρ := Submodule.Quotient.mk z
/-- Zero-class and `Subsingleton` criteria for `GroupH1 ρ`. -/
theorem cohomClass_zero_and_subsingleton_iff {k Γ M : Type*} [CommRing k] [Group Γ]
    [AddCommGroup M] [Module k M] (ρ : Γ →* (M →ₗ[k] M)) (z : cocycleSubmod ρ) :
    (cohomClass ρ z = 0 ↔ z.1 ∈ coboundarySubmod ρ) ∧
      (Subsingleton (GroupH1 ρ) ↔ cocycleSubmod ρ ≤ coboundarySubmod ρ) := by
  have hz0 : ∀ w : cocycleSubmod ρ, cohomClass ρ w = 0 ↔ w.1 ∈ coboundarySubmod ρ :=
    fun w ↦ Submodule.Quotient.mk_eq_zero (coboundaryInZ1 ρ)
  refine ⟨hz0 z, ⟨fun _ w hw ↦ (hz0 ⟨w, hw⟩).mp (Subsingleton.elim _ _), fun hle ↦ ⟨fun x y ↦ ?_⟩⟩⟩
  rcases Submodule.Quotient.mk_surjective (coboundaryInZ1 ρ) x with ⟨zx, rfl⟩
  rcases Submodule.Quotient.mk_surjective (coboundaryInZ1 ρ) y with ⟨zy, rfl⟩
  have hmk0 : Submodule.Quotient.mk (p := coboundaryInZ1 ρ) (zx - zy) = 0 :=
    (Submodule.Quotient.mk_eq_zero (coboundaryInZ1 ρ)).mpr (hle (zx - zy).2)
  rwa [Submodule.Quotient.mk_sub, sub_eq_zero] at hmk0
/-- Trivial `1`-dimensional `k`-linear representation of a group `Γ` on `k`. -/
def trivLinRep (k Γ : Type*) [CommRing k] [Group Γ] : Γ →* (k →ₗ[k] k) :=
  ⟨⟨fun _ ↦ 1, rfl⟩, fun _ _ ↦ (mul_one 1).symm⟩
/-- For the trivial action on `k`, `B¹(Γ, k) = 0` and `Z¹(Γ, k) = Hom(Γ, (k, +))`. -/
theorem trivLinRep_coboundary_and_cocycle (k Γ : Type*) [CommRing k] [Group Γ] :
    coboundarySubmod (trivLinRep k Γ) = ⊥ ∧
      ∀ z : Γ → k, z ∈ cocycleSubmod (trivLinRep k Γ) ↔ ∀ g h : Γ, z (g * h) = z g + z h :=
  ⟨eq_bot_iff.mpr fun _ ⟨m, hm⟩ ↦ funext fun g ↦ (hm g).trans (sub_self m), fun _ ↦ Iff.rfl⟩
/-- Adjoint conjugation `g · X = g X g⁻¹` of `GL_n(k)` on `M_n(k)`. -/
def adConj {n : ℕ} {k : Type*} [CommRing k] (g : Matrix.GeneralLinearGroup (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) k := g.1 * X * (g⁻¹).1
/-- Simp formula for `adConj g X`. -/
@[scoped simp] theorem adConj_apply {n : ℕ} {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) (X : Matrix (Fin n) (Fin n) k) :
    adConj g X = g.1 * X * (g⁻¹).1 := rfl
/-- Identity, multiplicativity, trace-invariance, and scalar-fixing laws for `adConj`. -/
theorem adConj_laws {n : ℕ} {k : Type*} [CommRing k]
    (g h : Matrix.GeneralLinearGroup (Fin n) k) (X : Matrix (Fin n) (Fin n) k) (c : k) :
    adConj 1 X = X ∧ adConj (g * h) X = adConj g (adConj h X) ∧
      Matrix.trace (adConj g X) = Matrix.trace X ∧
      adConj g (c • (1 : Matrix (Fin n) (Fin n) k)) = c • 1 := by
  refine ⟨by simp [adConj], ?_, ?_, ?_⟩
  · have hinv : ((g * h)⁻¹).1 = (h⁻¹).1 * (g⁻¹).1 := congr_arg Units.val (mul_inv_rev g h)
    simp only [adConj_apply, Units.val_mul, hinv, Matrix.mul_assoc]
  · rw [adConj_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_inv_mul_val g, one_mul]
  · rw [adConj_apply, Matrix.mul_smul, mul_one, Matrix.smul_mul, gl_mul_inv_val g]
/-- Adjoint `k`-linear representation `ad` of a subgroup `H ≤ GL_n(k)` on `M_n(k)`. -/
def adLinRep {n : ℕ} {k : Type*} [CommRing k] (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    H →* (Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k) where
  toFun g := ⟨⟨adConj g.1, fun X Y ↦ by simp only [adConj_apply, mul_add, add_mul]⟩, fun c X ↦ by
    simp only [adConj_apply, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  map_one' := LinearMap.ext fun X ↦ by simp [adConj]
  map_mul' g h := LinearMap.ext fun X ↦ (adConj_laws g.1 h.1 X 0).2.1
/-- Restricted adjoint `k`-linear representation `ad⁰` of `H ≤ GL_n(k)` on `sl_n(k)`. -/
def slAdLinRep {n : ℕ} {k : Type*} [CommRing k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    H →* (slSubmodule n k →ₗ[k] slSubmodule n k) where
  toFun g := ⟨⟨fun X ↦ ⟨adConj g.1 X.1, (adConj_laws g.1 1 X.1 0).2.2.1.trans X.2⟩,
    fun X Y ↦ Subtype.ext (by simp only [adConj_apply, Submodule.coe_add, mul_add, add_mul])⟩,
    fun c X ↦ Subtype.ext (by
      simp only [adConj_apply, SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul,
        RingHom.id_apply])⟩
  map_one' := LinearMap.ext fun X ↦ Subtype.ext (by simp [adConj])
  map_mul' g h := LinearMap.ext fun X ↦ Subtype.ext (adConj_laws g.1 h.1 X.1 0).2.1
/-- Submodule `H⁰(H, ad)` of `H`-centralizing matrices in `M_n(k)`. -/
def adInvariants {n : ℕ} {k : Type*} [CommRing k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X | ∀ h ∈ H, adConj h X = X}
  zero_mem' _ _ := by simp [adConj]
  add_mem' {X Y} hX hY h hh := by
    rw [adConj_apply, mul_add, add_mul, ← adConj_apply, ← adConj_apply, hX h hh, hY h hh]
  smul_mem' c {X} hX h hh := by
    rw [adConj_apply, Matrix.mul_smul, Matrix.smul_mul, ← adConj_apply, hX h hh]
/-- Submodule `H⁰(H, ad⁰)` of trace-zero `H`-centralizing matrices in `sl_n(k)`. -/
def slInvariants {n : ℕ} {k : Type*} [CommRing k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Submodule k (Matrix (Fin n) (Fin n) k) := adInvariants H ⊓ slSubmodule n k
/-- Direct-sum cohomology splitting: for `(n : k) ≠ 0`, `H¹(ad) = 0 ↔ H¹(k) = 0 ∧ H¹(sl_n) = 0`. -/
theorem h1_adLinRep_vanish_iff_triv_and_sl {n : ℕ} {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) (hn : (n : k) ≠ 0) :
    cocycleSubmod (adLinRep H) ≤ coboundarySubmod (adLinRep H) ↔
      cocycleSubmod (trivLinRep k H) = ⊥ ∧
        cocycleSubmod (slAdLinRep H) ≤ coboundarySubmod (slAdLinRep H) := by
  constructor
  · intro had
    refine ⟨eq_bot_iff.mpr fun φ hφ ↦ ?_, fun z₀ hz₀ ↦ ?_⟩
    · have hz : (fun g : H ↦ φ g • (1 : Matrix (Fin n) (Fin n) k)) ∈
          cocycleSubmod (adLinRep H) := fun g h ↦ by
        change φ (g * h) • (1 : Matrix (Fin n) (Fin n) k) = φ g • 1 + adConj g.1 (φ h • 1)
        rw [show φ (g * h) = φ g + φ h from hφ g h, add_smul, (adConj_laws g.1 1 1 (φ h)).2.2.2]
      rcases had hz with ⟨M, hM⟩
      ext g
      have htr : Matrix.trace (φ g • (1 : Matrix (Fin n) (Fin n) k)) =
          Matrix.trace (adConj g.1 M - M) := congr_arg Matrix.trace (hM g)
      rw [Matrix.trace_sub, (adConj_laws g.1 1 M 0).2.2.1, sub_self, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
      exact (mul_eq_zero.mp htr).resolve_right hn
    · have hz : (fun g : H ↦ (z₀ g).1) ∈ cocycleSubmod (adLinRep H) :=
        fun g h ↦ congr_arg Subtype.val (hz₀ g h)
      rcases had hz with ⟨M, hM⟩
      refine ⟨⟨tracelessProj n k M, (scalar_sl_direct_sum hn).2.1 M⟩, fun g ↦ Subtype.ext ?_⟩
      change (z₀ g).1 = adConj g.1 (tracelessProj n k M) - tracelessProj n k M
      rw [tracelessProj_apply, adConj_apply, mul_sub, sub_mul, ← adConj_apply, ← adConj_apply,
        (adConj_laws g.1 1 1 ((n : k)⁻¹ * Matrix.trace M)).2.2.2, sub_sub_sub_cancel_right]
      exact hM g
  · rintro ⟨htriv, hsl⟩ z hz
    have hφ : (fun g : H ↦ Matrix.trace (z g)) ∈ cocycleSubmod (trivLinRep k H) := fun g h ↦ by
      change Matrix.trace (z (g * h)) = Matrix.trace (z g) + Matrix.trace (z h)
      rw [hz g h, Matrix.trace_add]
      exact congr_arg (Matrix.trace (z g) + ·) (adConj_laws g.1 1 (z h) 0).2.2.1
    have hφ0 : (fun g : H ↦ Matrix.trace (z g)) = 0 := (Submodule.mem_bot k).mp (htriv ▸ hφ)
    have hz₀ : (fun g : H ↦ (⟨z g, congr_fun hφ0 g⟩ : slSubmodule n k)) ∈
        cocycleSubmod (slAdLinRep H) := fun g h ↦ Subtype.ext (hz g h)
    rcases hsl hz₀ with ⟨M₀, hM₀⟩
    exact ⟨M₀.1, fun g ↦ congr_arg Subtype.val (hM₀ g)⟩
/-- **Maschke Averaging**: coprime finite group order `(Fintype.card Γ : k) ≠ 0` kills `H¹`. -/
theorem maschke_h1_eq_bot_of_card_ne_zero {k Γ M : Type*} [Field k] [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module k M] (ρ : Γ →* (M →ₗ[k] M)) (hcard : (Fintype.card Γ : k) ≠ 0) :
    cocycleSubmod ρ ≤ coboundarySubmod ρ ∧ coboundaryInZ1 ρ = ⊤ ∧
      (∀ z : cocycleSubmod ρ, cohomClass ρ z = 0) ∧ Subsingleton (GroupH1 ρ) := by
  have hle : cocycleSubmod ρ ≤ coboundarySubmod ρ := fun z hz ↦ by
    refine ⟨-(Fintype.card Γ : k)⁻¹ • ∑ h : Γ, z h, fun g ↦ ?_⟩
    rw [neg_smul, LinearMap.map_neg, LinearMap.map_smul, map_sum]
    have hstep : ∀ h : Γ, ρ g (z h) = z (g * h) - z g := fun h ↦ by rw [hz g h, add_sub_cancel_left]
    have hbij : (∑ h : Γ, z (g * h)) = ∑ u : Γ, z u := Equiv.sum_comp (Equiv.mulLeft g) z
    simp_rw [hstep, Finset.sum_sub_distrib]
    rw [hbij, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_sub, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
    abel
  exact ⟨hle, eq_top_iff.mpr fun z _ ↦ hle z.2,
    fun z ↦ (cohomClass_zero_and_subsingleton_iff ρ z).1.mpr (hle z.2),
    (cohomClass_zero_and_subsingleton_iff ρ 0).2.mpr hle⟩
/-- Coprime order `(Fintype.card H : k) ≠ 0` kills `Z¹(H, k)`, `H¹(H, ad)`, and `H¹(H, sl_n)`. -/
theorem coprime_order_kills_triv_and_ad_h1 {n : ℕ} {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) [Fintype H]
    (hcard : (Fintype.card H : k) ≠ 0) :
    cocycleSubmod (trivLinRep k H) = ⊥ ∧
      cocycleSubmod (adLinRep H) ≤ coboundarySubmod (adLinRep H) ∧
      cocycleSubmod (slAdLinRep H) ≤ coboundarySubmod (slAdLinRep H) :=
  ⟨eq_bot_iff.mpr ((trivLinRep_coboundary_and_cocycle k H).1 ▸
      (maschke_h1_eq_bot_of_card_ne_zero (trivLinRep k H) hcard).1),
    (maschke_h1_eq_bot_of_card_ne_zero (adLinRep H) hcard).1,
    (maschke_h1_eq_bot_of_card_ne_zero (slAdLinRep H) hcard).1⟩

/-! ### 3. Thorne Definition 2.3 Adequacy, Schur Rigidity, and Spectral-Projector Separation -/

/-- Irreducibility (`IsIrredSubgroup`): `0 < n` and only `⊥` and `⊤` are `H`-stable subspaces. -/
def IsIrredSubgroup {n : ℕ} {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Prop :=
  0 < n ∧ ∀ W : Submodule k (Fin n → k), (∀ h ∈ H, ∀ v ∈ W, h.1.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Spanning `M_n(k)` forces irreducibility on `k^n` and scalar centralizer `H⁰(ad) = k · I_n`. -/
theorem irred_and_scalar_centralizer_of_span_eq_top {n : ℕ} {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) (hn_pos : 0 < n)
    (hspan : Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, h.1 = A} = ⊤) :
    IsIrredSubgroup H ∧ adInvariants H = scalarSubmodule n k := by
  have hmem_top : ∀ M : Matrix (Fin n) (Fin n) k,
      M ∈ Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, h.1 = A} :=
    fun M ↦ hspan.symm ▸ Submodule.mem_top
  refine ⟨⟨hn_pos, fun W hW ↦ ?_⟩, le_antisymm ?_ ?_⟩
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨v, hvW, hv0⟩
      rcases Function.ne_iff.mp hv0 with ⟨j₀, hvj₀⟩
      have hallM : ∀ A : Matrix (Fin n) (Fin n) k, A.mulVec v ∈ W := fun A ↦
        Submodule.span_induction (fun _ ⟨h, hh, hA⟩ ↦ hA ▸ hW h hh v hvW) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ (Matrix.add_mulVec _ _ v).symm ▸ W.add_mem h₁ h₂)
          (fun c _ _ hB ↦ (Matrix.smul_mulVec c _ v).symm ▸ W.smul_mem c hB) (hmem_top A)
      refine eq_top_iff.mpr fun w _ ↦ ?_
      let M : Matrix (Fin n) (Fin n) k := Matrix.of (fun i j ↦ if j = j₀ then w i * (v j₀)⁻¹ else 0)
      have hMv : M.mulVec v = w := funext fun i ↦ by
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single j₀]
        · rw [ite_true_eq _ rfl, mul_assoc, inv_mul_cancel₀ hvj₀, mul_one]
        · exact fun j _ hjj₀ ↦ by rw [ite_false_eq _ hjj₀, zero_mul]
        · exact fun hj₀ ↦ False.elim (hj₀ (Finset.mem_univ j₀))
      exact hMv ▸ hallM M
  · intro X hX
    have hcomm : ∀ A : Matrix (Fin n) (Fin n) k, A * X = X * A := fun A ↦ Submodule.span_induction
        (fun _ ⟨h, hh, hA⟩ ↦ by
          simpa only [← hA, adConj_apply, Matrix.mul_assoc, gl_inv_mul_val h, mul_one] using
            congr_arg (· * h.1) (hX h hh))
        (by simp) (fun B₁ B₂ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂])
        (fun c B _ hB ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, hB]) (hmem_top A)
    cases n with
    | zero => exact absurd hn_pos (lt_irrefl 0)
    | succ m =>
      refine (mem_scalarSubmodule_iff X).mpr ⟨X 0 0, Matrix.ext fun i j ↦ ?_⟩
      by_cases hij : i = j
      · subst j
        have heq := congr_fun (congr_fun (hcomm (Matrix.single i 0 1)) i) 0
        rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, one_mul, mul_one] at heq
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, heq]
      · have heq := congr_fun (congr_fun (hcomm (Matrix.single j j 1)) i) j
        rw [Matrix.mul_single_apply_same, mul_one, Matrix.mul_apply,
          Finset.sum_eq_zero fun b _ ↦ by
            rw [Matrix.single_apply, ite_false_eq _ (fun h ↦ hij h.1.symm), zero_mul]] at heq
        simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, heq.symm]
  · rw [scalarSubmodule, Submodule.span_le]
    rintro X rfl h _
    simpa only [one_smul] using (adConj_laws h 1 1 1).2.2.2
/-- The `k`-linear span in `M_n(k)` of all split semisimple elements belonging to `H ≤ GL_n(k)`. -/
def semisimpleSpan {n : ℕ} {k : Type*} [CommRing k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, IsDiagSim h.1 ∧ h.1 = A}
/-- Polynomial closure and spectral-projector membership in `semisimpleSpan H`. -/
theorem aeval_and_eigenIdem_mem_semisimpleSpan {n : ℕ} {k : Type*} [Field k] [DecidableEq k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    (1 : Matrix (Fin n) (Fin n) k) ∈ semisimpleSpan H ∧
      ∀ {h : Matrix.GeneralLinearGroup (Fin n) k}, h ∈ H →
        ∀ {D : SpecDecomp n k}, IsEigenDecomp D → D.mat = h.1 →
          ∀ μ : k, eigenIdem D μ ∈ semisimpleSpan H := by
  refine ⟨Submodule.subset_span ⟨1, H.one_mem, ⟨1, fun _ ↦ 1, by simp⟩, rfl⟩,
    fun {h} hh {D} hD hmat μ ↦ ?_⟩
  have hss : IsDiagSim h.1 := hmat ▸ (isEigenDecomp_one_and_isDiagSim hD).2
  have haeval : ∀ f : Polynomial k, Polynomial.aeval h.1 f ∈ semisimpleSpan H := fun f ↦ by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => exact (map_add (Polynomial.aeval h.1) p q) ▸ (semisimpleSpan H).add_mem hp hq
    | monomial r a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (semisimpleSpan H).smul_mem _ (Submodule.subset_span
        ⟨h ^ r, H.pow_mem hh r, (isDiagSim_closure_laws (fun _ ↦ 0) hss 1 r).2.2.2,
          Units.val_pow_eq_pow_val h r⟩)
  rcases exists_poly_aeval_eq_eigenIdem hD μ with ⟨f, hf⟩
  exact hf ▸ hmat ▸ haeval f
/-- **Thorne Definition 2.3 (`IsAdequateSubgroup`)**: `H¹(k) = 0 = H¹(ad)` and semisimple span. -/
def IsAdequateSubgroup {n : ℕ} {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Prop :=
  0 < n ∧ cocycleSubmod (trivLinRep k H) = ⊥ ∧
    cocycleSubmod (adLinRep H) ≤ coboundarySubmod (adLinRep H) ∧ semisimpleSpan H = ⊤
/-- When `(n : k) ≠ 0`, `H¹(ad) = 0` in `IsAdequateSubgroup H` is equivalent to `H¹(sl_n) = 0`. -/
theorem isAdequateSubgroup_sl_iff {n : ℕ} {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) (hn : (n : k) ≠ 0) :
    IsAdequateSubgroup H ↔ 0 < n ∧ cocycleSubmod (trivLinRep k H) = ⊥ ∧
      cocycleSubmod (slAdLinRep H) ≤ coboundarySubmod (slAdLinRep H) ∧ semisimpleSpan H = ⊤ := by
  unfold IsAdequateSubgroup
  rw [h1_adLinRep_vanish_iff_triv_and_sl H hn]
  tauto
/-- **Thorne Lemma 2.5**: adequacy forces irreducibility, `H⁰(ad) = k I_n`, and `H⁰(ad⁰) = 0`. -/
theorem isAdequate_irred_and_invariants {n : ℕ} {k : Type*} [Field k]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)} (hadq : IsAdequateSubgroup H) :
    IsIrredSubgroup H ∧ adInvariants H = scalarSubmodule n k ∧
      ((n : k) ≠ 0 → slInvariants H = ⊥) := by
  have hfull : Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, h.1 = A} = ⊤ :=
    top_unique (hadq.2.2.2 ▸ Submodule.span_mono fun _ ⟨h, hh, _, hA⟩ ↦ ⟨h, hh, hA⟩)
  have hirr := irred_and_scalar_centralizer_of_span_eq_top H hadq.1 hfull
  exact ⟨hirr.1, hirr.2, fun hn ↦ by rw [slInvariants, hirr.2, (scalar_sl_direct_sum hn).2.2.1]⟩
/-- **Thorne Lemma 2.4 (Spectral-Projector Separation)**: `semisimpleSpan H = ⊤` iff spectral
idempotents of semisimple elements in `H` separate every nonzero matrix `X ∈ M_n(k)`. -/
theorem thorne_projector_separation_iff {n : ℕ} {k : Type*} [Field k] [DecidableEq k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    semisimpleSpan H = ⊤ ↔ ∀ X : Matrix (Fin n) (Fin n) k, X ≠ 0 →
      ∃ (h₀ : Matrix.GeneralLinearGroup (Fin n) k) (D : SpecDecomp n k) (i : Fin n),
        h₀ ∈ H ∧ IsEigenDecomp D ∧ D.mat = h₀.1 ∧
          tracePairing n k X (eigenIdem D (D.eigenvals i)) ≠ 0 := by
  constructor
  · intro hspan X hX0
    by_contra hall
    push Not at hall
    have horth_ss : ∀ A ∈ semisimpleSpan H, tracePairing n k X A = 0 := fun A hA ↦ by
      refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hA
      · rintro B ⟨h₀, hh₀, ⟨P, d, hd⟩, rfl⟩
        change tracePairing n k X (⟨h₀.1, P, d⟩ : SpecDecomp n k).mat = 0
        rw [mat_eq_sum_eigenIdem (D := ⟨h₀.1, P, d⟩) hd, map_sum]
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        rcases Finset.mem_image.mp hμ with ⟨i, _, rfl⟩
        rw [LinearMap.map_smul, hall h₀ ⟨h₀.1, P, d⟩ i hh₀ hd rfl, smul_zero]
      · exact fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]
      · exact fun _ _ _ hB ↦ by rw [LinearMap.map_smul, hB, smul_zero]
    exact hX0 ((tracePairing_symm_and_nondeg X 0).2
      fun Y ↦ horth_ss Y (hspan.symm ▸ Submodule.mem_top))
  · intro hsep
    by_contra hlt_not
    have hproj : Module.Projective k (Matrix (Fin n) (Fin n) k ⧸ semisimpleSpan H) :=
      Module.Projective.of_free
    rcases Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt_not) hproj with
      ⟨ψ, hψ0, hψker⟩
    rcases (exists_unique_matrix_of_dual ψ).exists with ⟨X, hX⟩
    have hX0 : X ≠ 0 := fun hXz ↦ hψ0 (LinearMap.ext fun Y ↦ by simp [hX Y, hXz])
    rcases hsep X hX0 with ⟨h₀, D, i, hh₀, hD, hmat, htr_ne⟩
    have himg : ψ (eigenIdem D (D.eigenvals i)) ∈ Submodule.map ψ (semisimpleSpan H) :=
      Submodule.mem_map_of_mem
        ((aeval_and_eigenIdem_mem_semisimpleSpan H).2 hh₀ hD hmat (D.eigenvals i))
    rw [hψker, Submodule.mem_bot, hX] at himg
    exact htr_ne himg

/-! ### 4. GHTT `ℓ ≥ 2(n + 1)` Bound, Monomial-Subgroup Adequacy, and Non-Regular Spanning -/

/-- Strictly bounded positive naturals `0 < a < l` cast to nonzero elements of `ZMod l`. -/
theorem zmod_natCast_ne_zero {a l : ℕ} (hpos : 0 < a) (hlt : a < l) :
    (a : ZMod l) ≠ 0 := fun hz ↦ by
  have hle : l ≤ a := Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff (ZMod l) l a).mp hz)
  omega
private theorem nat_factorial_cast_ne_zero {n l : ℕ} [Fact l.Prime] (hlt : n < l) :
    (n.factorial : ZMod l) ≠ 0 := by
  induction n with
  | zero => exact (Nat.cast_one (R := ZMod l)).symm ▸ one_ne_zero
  | succ m ihm =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (zmod_natCast_ne_zero (Nat.succ_pos m) hlt) (ihm (Nat.lt_of_succ_lt hlt))
private theorem card_units_zmod_cast_ne_zero (l : ℕ) [Fact l.Prime] :
    (Fintype.card (ZMod l)ˣ : ZMod l) ≠ 0 := by
  have hlt' : Fintype.card (ZMod l)ˣ < Fintype.card (ZMod l) :=
    Fintype.card_lt_of_injective_of_notMem (Units.val : (ZMod l)ˣ → ZMod l)
      (fun _ _ ↦ Units.ext) (fun ⟨u, hu⟩ ↦ Units.ne_zero u hu)
  rw [ZMod.card l] at hlt'
  exact zmod_natCast_ne_zero Fintype.card_pos hlt'
/-- Arithmetic threshold predicate `ℓ ≥ 2(n + 1)` of Guralnick-Herzig-Taylor-Thorne Theorem 9. -/
def IsGhttPrimeBound (n l : ℕ) : Prop := 0 < n ∧ Nat.Prime l ∧ 2 * (n + 1) ≤ l
/-- Arithmetic consequences of `IsGhttPrimeBound`: `n < l`, `5 ≤ l`, `(n : ZMod l) ≠ 0`. -/
theorem ghtt_bound_arithmetic {n l : ℕ} (hb : IsGhttPrimeBound n l) :
    n < l ∧ 5 ≤ l ∧ (n : ZMod l) ≠ 0 ∧ ((2 : ZMod l) ^ 2 ≠ 1) := by
  rcases hb with ⟨hn0, hp, h2n⟩
  have hl5 : 5 ≤ l := by
    by_cases heq4 : l = 4
    · exact False.elim (absurd (heq4 ▸ hp) (by norm_num))
    · omega
  refine ⟨by omega, hl5, zmod_natCast_ne_zero hn0 (by omega), fun hsq ↦ ?_⟩
  have h3 : ((3 : ℕ) : ZMod l) = 0 := by
    have hsub : (2 : ZMod l) ^ 2 - 1 = 0 := sub_eq_zero.mpr hsq
    norm_num at hsub ⊢
    exact hsub
  exact zmod_natCast_ne_zero (a := 3) (by omega) (by omega) h3
/-- Rank-`3` GHTT threshold (`2(3 + 1) = 8`, so `9 ≤ l ↔ 11 ≤ l` for primes `l`). -/
theorem ghtt_rank3_threshold {l : ℕ} (hp : Nat.Prime l) :
    (IsGhttPrimeBound 3 l ↔ 9 ≤ l) ∧ (IsGhttPrimeBound 3 l ↔ 11 ≤ l) ∧
      IsGhttPrimeBound 3 11 ∧ IsGhttPrimeBound 3 13 := by
  refine ⟨⟨fun ⟨_, _, h8⟩ ↦ ?_, fun h9 ↦ ⟨by omega, hp, by omega⟩⟩,
    ⟨fun ⟨_, _, h8⟩ ↦ ?_, fun h11le ↦ ⟨by omega, hp, by omega⟩⟩,
    ⟨by omega, by norm_num, by omega⟩, ⟨by omega, by norm_num, by omega⟩⟩
  · by_cases heq8 : l = 8
    · exact False.elim (absurd (heq8 ▸ hp) (by norm_num))
    · omega
  · by_cases hlt11 : l < 11
    · interval_cases l
      · exact False.elim (absurd hp (by norm_num))
      · exact False.elim (absurd hp (by norm_num))
      · exact False.elim (absurd hp (by norm_num))
    · omega
/-- Monomial Weyl-torus element `(σ, d) ∈ S_n ltimes (kˣ)^n`. -/
@[scoped ext] structure MonomialElem (n : ℕ) (k : Type*) [CommRing k] where
  /-- Coordinate permutation `σ ∈ Perm(Fin n)`. -/
  perm : Equiv.Perm (Fin n)
  /-- Nonzero torus scaling entries `d : Fin n → kˣ`. -/
  diag : Fin n → kˣ
/-- Semidirect group structure `(σ, d) * (τ, c) = (σ * τ, (d ∘ τ) * c)` on `MonomialElem n k`. -/
scoped instance instGroupMonomialElem {n : ℕ} {k : Type*} [CommRing k] :
    Group (MonomialElem n k) where
  one := ⟨1, fun _ ↦ 1⟩
  mul x y := ⟨x.perm * y.perm, fun j ↦ x.diag (y.perm j) * y.diag j⟩
  inv x := ⟨x.perm⁻¹, fun j ↦ (x.diag (x.perm⁻¹ j))⁻¹⟩
  mul_assoc x y z := MonomialElem.ext (mul_assoc x.perm y.perm z.perm)
    (funext fun j ↦ mul_assoc (x.diag (y.perm (z.perm j))) (y.diag (z.perm j)) (z.diag j))
  one_mul x := MonomialElem.ext (one_mul x.perm) (funext fun j ↦ one_mul (x.diag j))
  mul_one x := MonomialElem.ext (mul_one x.perm) (funext fun j ↦ mul_one (x.diag j))
  inv_mul_cancel x := MonomialElem.ext (inv_mul_cancel x.perm) (funext fun j ↦ by
    change (x.diag (x.perm.symm (x.perm j)))⁻¹ * x.diag j = 1
    rw [Equiv.symm_apply_apply, inv_mul_cancel])
/-- Underlying `n × n` monomial matrix `(monomialMat x)_{i j} = d_j δ_{σ(j), i}`. -/
def monomialMat {n : ℕ} {k : Type*} [CommRing k] (x : MonomialElem n k) :
    Matrix (Fin n) (Fin n) k := Matrix.of (fun i j ↦ if x.perm j = i then (x.diag j : k) else 0)
/-- Simp entry formula for `monomialMat x`. -/
@[scoped simp] theorem monomialMat_apply {n : ℕ} {k : Type*} [CommRing k]
    (x : MonomialElem n k) (i j : Fin n) :
    monomialMat x i j = if x.perm j = i then (x.diag j : k) else 0 := rfl
/-- Multiplicativity and identity laws of `monomialMat`. -/
theorem monomialMat_one_and_mul {n : ℕ} {k : Type*} [CommRing k] (x y : MonomialElem n k) :
    monomialMat (1 : MonomialElem n k) = 1 ∧
      monomialMat (x * y) = monomialMat x * monomialMat y := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [Matrix.one_apply]
    change (if j = i then (1 : k) else 0) = if i = j then 1 else 0
    by_cases hij : i = j
    · exact hij ▸ rfl
    · rw [ite_false_eq _ (Ne.symm hij), ite_false_eq _ hij]
  · simp only [monomialMat_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (y.perm j)]
    · change (if x.perm (y.perm j) = i then ((x.diag (y.perm j) * y.diag j : kˣ) : k) else 0) = _
      rw [ite_true_eq _ rfl]
      by_cases hx : x.perm (y.perm j) = i
      · rw [ite_true_eq _ hx, ite_true_eq _ hx, Units.val_mul]
      · rw [ite_false_eq _ hx, ite_false_eq _ hx, zero_mul]
    · exact fun m _ hmy ↦ by rw [ite_false_eq _ (Ne.symm hmy), mul_zero]
    · exact fun hy ↦ False.elim (hy (Finset.mem_univ (y.perm j)))
/-- Faithful group homomorphism `MonomialElem n k →* GL_n(k)`. -/
def monomialToGL (n : ℕ) (k : Type*) [CommRing k] :
    MonomialElem n k →* Matrix.GeneralLinearGroup (Fin n) k where
  toFun x := ⟨monomialMat x, monomialMat x⁻¹,
    by rw [← (monomialMat_one_and_mul x x⁻¹).2, mul_inv_cancel, (monomialMat_one_and_mul 1 1).1],
    by rw [← (monomialMat_one_and_mul x⁻¹ x).2, inv_mul_cancel, (monomialMat_one_and_mul 1 1).1]⟩
  map_one' := Units.ext (monomialMat_one_and_mul 1 1).1
  map_mul' x y := Units.ext (monomialMat_one_and_mul x y).2
private theorem monomialToGL_diag_eq {n : ℕ} {k : Type*} [CommRing k] (d : Fin n → kˣ) :
    (monomialToGL n k ⟨1, d⟩).1 = Matrix.diagonal (fun m ↦ (d m : k)) :=
  Matrix.ext fun r s ↦ by
    change (if s = r then (d s : k) else 0) = Matrix.diagonal (fun m ↦ (d m : k)) r s
    by_cases hrs : r = s
    · rw [hrs, ite_true_eq _ rfl, Matrix.diagonal_apply_eq]
    · rw [ite_false_eq _ (Ne.symm hrs), Matrix.diagonal_apply_ne _ hrs]
/-- Monomial Weyl-torus subgroup `M_n(k) = S_n ltimes (kˣ)^n ≤ GL_n(k)`. -/
def monomialSubgroup (n : ℕ) (k : Type*) [CommRing k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) k) := (monomialToGL n k).range
/-- Injectivity of `monomialToGL n k` over any nontrivial commutative ring `k`. -/
theorem monomialToGL_injective (n : ℕ) (k : Type*) [CommRing k] [Nontrivial k] :
    Function.Injective (monomialToGL n k) := fun x y hxy ↦ by
  have hmat : monomialMat x = monomialMat y := congr_arg Units.val hxy
  have hperm : x.perm = y.perm := Equiv.ext fun j ↦ by
    have heq := congr_fun (congr_fun hmat (x.perm j)) j
    rw [monomialMat_apply, monomialMat_apply, ite_true_eq _ rfl] at heq
    by_cases hyj : y.perm j = x.perm j
    · exact hyj.symm
    · rw [ite_false_eq _ hyj] at heq
      exact False.elim (Units.ne_zero (x.diag j) heq)
  refine MonomialElem.ext hperm (funext fun j ↦ Units.ext ?_)
  have heq := congr_fun (congr_fun hmat (x.perm j)) j
  rwa [monomialMat_apply, monomialMat_apply, hperm, ite_true_eq _ rfl, ite_true_eq _ rfl] at heq
/-- Canonical equivalence `(Perm(Fin n) × (Fin n → kˣ)) ≃ monomialSubgroup n k`. -/
noncomputable def monomialSubgroupEquiv (n : ℕ) (k : Type*) [CommRing k] [Nontrivial k] :
    (Equiv.Perm (Fin n) × (Fin n → kˣ)) ≃ monomialSubgroup n k :=
  (Equiv.mk (fun p ↦ (⟨p.1, p.2⟩ : MonomialElem n k)) (fun x ↦ (x.perm, x.diag))
    (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (Equiv.ofBijective (monomialToGL n k).rangeRestrict
      ⟨fun _ _ h ↦ monomialToGL_injective n k (congr_arg Subtype.val h),
        MonoidHom.rangeRestrict_surjective (monomialToGL n k)⟩)
/-- Explicit `Fintype` structure on `monomialSubgroup n k` via `monomialSubgroupEquiv`. -/
noncomputable scoped instance instFintypeMonomialSubgroup {n : ℕ} {k : Type*}
    [CommRing k] [Nontrivial k] [Fintype kˣ] : Fintype (monomialSubgroup n k) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → kˣ)) (monomialSubgroupEquiv n k)
/-- Exact group order `|M_n(k)| = n! · |kˣ|^n` and mod-`l` invertibility for `l ≥ 2(n + 1)`. -/
theorem card_monomialSubgroup_and_coprime {n l : ℕ} [Fact l.Prime] (hb : IsGhttPrimeBound n l) :
    (monomialSubgroupEquiv n (ZMod l) (1, fun _ ↦ 1)).1 = 1 ∧
      Fintype.card (monomialSubgroup n (ZMod l)) = n.factorial * Fintype.card (ZMod l)ˣ ^ n ∧
      (Fintype.card (monomialSubgroup n (ZMod l)) : ZMod l) ≠ 0 := by
  have hcard : Fintype.card (monomialSubgroup n (ZMod l)) =
      n.factorial * Fintype.card (ZMod l)ˣ ^ n := by
    rw [← Fintype.card_congr (monomialSubgroupEquiv n (ZMod l)), Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  refine ⟨Units.ext (monomialMat_one_and_mul 1 1).1, hcard, ?_⟩
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  exact mul_ne_zero (nat_factorial_cast_ne_zero (ghtt_bound_arithmetic hb).1)
    (pow_ne_zero n (card_units_zmod_cast_ne_zero l))
/-- Explicit eigenbasis matrix diagonalizing the transposition matrix `swap(i, j)` when `2 ≠ 0`. -/
def swapBasisMat {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) (c : k) :
    Matrix (Fin n) (Fin n) k := Matrix.of fun r s ↦
  if r = i then (if s = i then c else if s = j then c else 0)
  else if r = j then (if s = i then c else if s = j then -c else 0) else if r = s then 1 else 0
private theorem swapBasisMat_rows {n : ℕ} {k : Type*} [CommRing k] {i j : Fin n} (hij : i ≠ j)
    (c : k) :
    (∀ s, swapBasisMat i j c i s = if s = i then c else if s = j then c else 0) ∧
      (∀ s, swapBasisMat i j c j s = if s = i then c else if s = j then -c else 0) ∧
      (∀ {r}, r ≠ i → r ≠ j → ∀ s, swapBasisMat i j c r s = if r = s then 1 else 0) :=
  ⟨fun _ ↦ ite_true_eq _ rfl _ _,
   fun _ ↦ (ite_false_eq _ hij.symm _ _).trans (ite_true_eq _ rfl _ _),
   fun {_} hri hrj _ ↦ (ite_false_eq _ hri _ _).trans (ite_false_eq _ hrj _ _)⟩
/-- Product law `swapBasisMat i j c₁ * swapBasisMat i j c₂ = 1` whenever `2 c₁ c₂ = 1`. -/
theorem swapBasisMat_mul_eq_one {n : ℕ} {k : Type*} [CommRing k] {i j : Fin n} (hij : i ≠ j)
    {c₁ c₂ : k} (hc : (2 : k) * (c₁ * c₂) = 1) :
    swapBasisMat i j c₁ * swapBasisMat i j c₂ = 1 := by
  have h1 := swapBasisMat_rows hij c₁
  have h2 := swapBasisMat_rows hij c₂
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases eq_or_ne i r with rfl | hri
  · rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
    · rw [Finset.sum_pair hij, h1.1 i, ite_true_eq _ rfl, h1.1 j, ite_false_eq _ hij.symm,
        ite_true_eq _ rfl, h2.1 s, h2.2.1 s]
      rcases eq_or_ne i s with rfl | hsi
      · simp only [↓reduceIte]
        linear_combination hc
      · rcases eq_or_ne j s with rfl | hsj
        · simp only [hij.symm, hij, ↓reduceIte, mul_neg, add_neg_cancel]
        · simp only [Ne.symm hsi, Ne.symm hsj, hsi, ↓reduceIte, mul_zero, add_zero]
    · exact fun m _ hm ↦ by
        rw [h1.1 m, ite_false_eq _ (fun h ↦ hm (by simp [h])),
          ite_false_eq _ (fun h ↦ hm (by simp [h])), zero_mul]
  · rcases eq_or_ne j r with rfl | hrj
    · rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
      · rw [Finset.sum_pair hij, h1.2.1 i, ite_true_eq _ rfl, h1.2.1 j, ite_false_eq _ hij.symm,
          ite_true_eq _ rfl, h2.1 s, h2.2.1 s]
        rcases eq_or_ne i s with rfl | hsi
        · simp only [hij.symm, ↓reduceIte, neg_mul, add_neg_cancel]
        · rcases eq_or_ne j s with rfl | hsj
          · simp only [hij.symm, ↓reduceIte]
            linear_combination hc
          · simp only [Ne.symm hsi, Ne.symm hsj, hsj, ↓reduceIte, mul_zero, add_zero]
      · exact fun m _ hm ↦ by
          rw [h1.2.1 m, ite_false_eq _ (fun h ↦ hm (by simp [h])),
            ite_false_eq _ (fun h ↦ hm (by simp [h])), zero_mul]
    · rw [Finset.sum_eq_single r]
      · rw [h1.2.2 (Ne.symm hri) (Ne.symm hrj) r, ite_true_eq _ rfl, one_mul,
          h2.2.2 (Ne.symm hri) (Ne.symm hrj) s]
      · exact fun m _ hmr ↦ by
          rw [h1.2.2 (Ne.symm hri) (Ne.symm hrj) m, ite_false_eq _ (Ne.symm hmr), zero_mul]
      · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))
/-- Invertible eigenbasis in `GL_n(k)` diagonalizing `swap(i, j)` when `(2 : k) ≠ 0`. -/
noncomputable def swapBasisGL {n : ℕ} {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {i j : Fin n} (hij : i ≠ j) : Matrix.GeneralLinearGroup (Fin n) k :=
  ⟨swapBasisMat i j 1, swapBasisMat i j (2 : k)⁻¹,
    swapBasisMat_mul_eq_one hij (by rw [one_mul, mul_inv_cancel₀ h2]),
    swapBasisMat_mul_eq_one hij (by rw [mul_one, mul_inv_cancel₀ h2])⟩
/-- Canonical spectral decomposition `SpecDecomp` of the transposition `swap(i, j)` in `GL_n(k)`. -/
noncomputable def swapSpecDecomp {n : ℕ} {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {i j : Fin n} (hij : i ≠ j) : SpecDecomp n k :=
  ⟨(monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1, swapBasisGL h2 hij,
    fun m ↦ if m = j then -1 else 1⟩
/-- `swapSpecDecomp h2 hij` uses `swapBasisGL h2 hij` and satisfies `IsEigenDecomp`. -/
theorem isEigenDecomp_swapSpecDecomp {n : ℕ} {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    (swapSpecDecomp h2 hij).basis = swapBasisGL h2 hij ∧ IsEigenDecomp (swapSpecDecomp h2 hij) := by
  refine ⟨rfl, ?_⟩
  let P := swapBasisGL h2 hij
  have hr := swapBasisMat_rows hij (1 : k)
  have hmul : (monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1 * P.1 =
      P.1 * Matrix.diagonal (fun m ↦ if m = j then (-1 : k) else 1) := by
    ext r s
    change (∑ m : Fin n, monomialMat ⟨Equiv.swap i j, fun _ ↦ 1⟩ r m * swapBasisMat i j 1 m s) =
      ∑ m : Fin n, swapBasisMat i j 1 r m *
        Matrix.diagonal (fun q ↦ if q = j then (-1 : k) else 1) m s
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · rw [Finset.sum_eq_single s]
      · rw [monomialMat_apply, Equiv.swap_apply_self, ite_true_eq _ rfl, Units.val_one, one_mul,
          Matrix.diagonal_apply_eq]
        rcases eq_or_ne i r with rfl | hri
        · rw [Equiv.swap_apply_left, hr.2.1 s, hr.1 s]
          rcases eq_or_ne i s with rfl | hsi
          · simp only [hij, ↓reduceIte, mul_one]
          · rcases eq_or_ne j s with rfl | hsj
            · simp only [hij.symm, ↓reduceIte, one_mul]
            · simp only [Ne.symm hsi, Ne.symm hsj, ↓reduceIte, zero_mul]
        · rcases eq_or_ne j r with rfl | hrj
          · rw [Equiv.swap_apply_right, hr.1 s, hr.2.1 s]
            rcases eq_or_ne i s with rfl | hsi
            · simp only [hij, ↓reduceIte, mul_one]
            · rcases eq_or_ne j s with rfl | hsj
              · simp only [hij.symm, ↓reduceIte, neg_mul_neg, mul_one]
              · simp only [Ne.symm hsi, Ne.symm hsj, ↓reduceIte, zero_mul]
          · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hri) (Ne.symm hrj),
              hr.2.2 (Ne.symm hri) (Ne.symm hrj) s]
            rcases eq_or_ne r s with rfl | hrs
            · simp only [Ne.symm hrj, ↓reduceIte, mul_one]
            · simp only [hrs, ↓reduceIte, zero_mul]
      · exact fun m _ hms ↦ by rw [Matrix.diagonal_apply_ne _ hms, mul_zero]
      · exact fun hs ↦ False.elim (hs (Finset.mem_univ s))
    · intro m _ hm
      have hne : Equiv.swap i j m ≠ r := fun heq ↦ hm (by rw [← heq, Equiv.swap_apply_self])
      rw [monomialMat_apply, ite_false_eq _ hne, zero_mul]
    · exact fun hr_u ↦ False.elim (hr_u (Finset.mem_univ (Equiv.swap i j r)))
  change P.1 * Matrix.diagonal (fun m ↦ if m = j then (-1 : k) else 1) * (P⁻¹).1 =
    (monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1
  rw [← hmul, Matrix.mul_assoc, gl_mul_inv_val P, mul_one]
private def conjSwapElem {n : ℕ} {k : Type*} [CommRing k] (i j : Fin n) (a : kˣ) :
    MonomialElem n k :=
  (⟨1, fun m ↦ if m = i then a else 1⟩ : MonomialElem n k) * ⟨Equiv.swap i j, fun _ ↦ 1⟩ *
    (⟨1, fun m ↦ if m = i then a else 1⟩ : MonomialElem n k)⁻¹
private noncomputable def conjSwapDecomp {n : ℕ} {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (a : kˣ) : SpecDecomp n k :=
  ⟨(monomialToGL n k (conjSwapElem i j a)).1,
    monomialToGL n k ⟨1, fun m ↦ if m = i then a else 1⟩ * swapBasisGL h2 hij,
    fun m ↦ if m = j then -1 else 1⟩
private theorem isEigenDecomp_conjSwapDecomp {n : ℕ} {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (a : kˣ) : IsEigenDecomp (conjSwapDecomp h2 hij a) := by
  let dGL := monomialToGL n k ⟨1, fun m ↦ if m = i then a else 1⟩
  let P₀ := swapBasisGL h2 hij
  have hsw : P₀.1 * Matrix.diagonal (fun m ↦ if m = j then (-1 : k) else 1) * (P₀⁻¹).1 =
      (monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1 := (isEigenDecomp_swapSpecDecomp h2 hij).2
  have hval : (monomialToGL n k (conjSwapElem i j a)).1 =
      dGL.1 * (monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1 * (dGL⁻¹).1 := by
    unfold conjSwapElem
    rw [map_mul, map_mul, map_inv]
    rfl
  have hinv : ((dGL * P₀)⁻¹).1 = (P₀⁻¹).1 * (dGL⁻¹).1 := congr_arg Units.val (mul_inv_rev dGL P₀)
  change (dGL * P₀).1 * Matrix.diagonal (fun m ↦ if m = j then (-1 : k) else 1) *
    ((dGL * P₀)⁻¹).1 = (monomialToGL n k (conjSwapElem i j a)).1
  rw [hval, ← hsw]
  simp only [Units.val_mul, hinv, Matrix.mul_assoc]
private theorem conjSwap_sub_swap {n : ℕ} {k : Type*} [CommRing k]
    {i j : Fin n} (hij : i ≠ j) (a : kˣ) :
    (monomialToGL n k (conjSwapElem i j a)).1 - (monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1 =
      ((a : k) - 1) • Matrix.single i j 1 + ((↑a⁻¹ : k) - 1) • Matrix.single j i 1 := by
  have hperm : (conjSwapElem i j a).perm = Equiv.swap i j := by
    change (1 : Equiv.Perm (Fin n)) * Equiv.swap i j * (1 : Equiv.Perm (Fin n))⁻¹ = Equiv.swap i j
    simp
  have hdiag : ∀ s : Fin n, (conjSwapElem i j a).diag s =
      (if Equiv.swap i j s = i then a else 1) * (if s = i then a⁻¹ else 1) := fun s ↦ by
    change ((if Equiv.swap i j s = i then a else 1) * 1) * (if s = i then a else 1)⁻¹ = _
    rw [mul_one]
    by_cases hsi : s = i
    · rw [ite_true_eq _ hsi, ite_true_eq _ hsi]
    · rw [ite_false_eq _ hsi, ite_false_eq _ hsi, inv_one]
  ext r s
  change monomialMat (conjSwapElem i j a) r s - monomialMat ⟨Equiv.swap i j, fun _ ↦ 1⟩ r s = _
  rw [monomialMat_apply, monomialMat_apply, hperm, hdiag s, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply, smul_eq_mul, smul_eq_mul]
  dsimp only
  rcases eq_or_ne j s with rfl | hsj
  · rw [Equiv.swap_apply_right, ite_true_eq _ rfl, ite_false_eq _ hij.symm, mul_one,
      ite_false_eq _ (fun h : j = r ∧ i = j ↦ hij h.2), mul_zero, add_zero]
    rcases eq_or_ne i r with rfl | hri
    · simp only [and_self, ↓reduceIte, Units.val_one]
      ring
    · simp only [hri, and_true, ↓reduceIte, sub_zero, mul_zero]
  · rcases eq_or_ne i s with rfl | hsi
    · rw [Equiv.swap_apply_left, ite_false_eq _ hij.symm, ite_true_eq _ rfl, one_mul,
        ite_false_eq _ (fun h : i = r ∧ j = i ↦ hij.symm h.2), mul_zero, zero_add]
      rcases eq_or_ne j r with rfl | hrj
      · simp only [and_self, ↓reduceIte, Units.val_one]
        ring
      · simp only [hrj, and_true, ↓reduceIte, sub_zero, mul_zero]
    · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hsi) (Ne.symm hsj),
        ite_false_eq _ (Ne.symm hsi), ite_false_eq _ (Ne.symm hsi), one_mul, sub_self,
        ite_false_eq _ (fun h : i = r ∧ j = s ↦ hsj h.2),
        ite_false_eq _ (fun h : j = r ∧ i = s ↦ hsi h.2), mul_zero, mul_zero, add_zero]
private theorem monomial_span_contains_all {n : ℕ} {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {u : kˣ} (hu : (u : k) ^ 2 ≠ 1)
    (S : Submodule k (Matrix (Fin n) (Fin n) k))
    (hone : (1 : Matrix (Fin n) (Fin n) k) ∈ S)
    (hdiag : ∀ i : Fin n, (monomialToGL n k ⟨1, fun m ↦ if m = i then u else 1⟩).1 ∈ S)
    (hswap : ∀ i j : Fin n, i ≠ j → ∀ a : kˣ, (monomialToGL n k (conjSwapElem i j a)).1 ∈ S) :
    S = ⊤ := by
  have hu1 : (u : k) - 1 ≠ 0 := fun h ↦ hu (by rw [sub_eq_zero.mp h, one_pow])
  have hu_inv : (u : k) - (↑u⁻¹ : k) ≠ 0 := fun h ↦ hu (calc
    (u : k) ^ 2 = (u : k) * (u : k) := sq (u : k)
    _ = (u : k) * (↑u⁻¹ : k) := by rw [← sub_eq_zero.mp h]
    _ = 1 := Units.mul_inv u)
  have hdiag_single : ∀ i : Fin n, Matrix.single i i (1 : k) ∈ S := fun i ↦ by
    have hlin : Matrix.single i i (1 : k) =
        ((u : k) - 1)⁻¹ • ((monomialToGL n k ⟨1, fun m ↦ if m = i then u else 1⟩).1 - 1) := by
      rw [monomialToGL_diag_eq, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
      refine Matrix.ext fun r s ↦ ?_
      rw [Matrix.single_apply]
      rcases eq_or_ne r s with rfl | hrs
      · rw [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne i r with rfl | hri
        · rw [ite_true_eq _ ⟨rfl, rfl⟩, ite_true_eq _ rfl, inv_mul_cancel₀ hu1]
        · rw [ite_false_eq _ (fun h : i = r ∧ i = r ↦ hri h.1), ite_false_eq _ (Ne.symm hri),
            Units.val_one, sub_self, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hrs,
          ite_false_eq _ (fun h : i = r ∧ i = s ↦ hrs (h.1.symm.trans h.2))]
    exact hlin ▸ S.smul_mem _ (S.sub_mem (hdiag i) hone)
  have hoff_single : ∀ i j : Fin n, i ≠ j → Matrix.single i j (1 : k) ∈ S := fun i j hij ↦ by
    have hs1 : (monomialToGL n k ⟨Equiv.swap i j, fun _ ↦ 1⟩).1 ∈ S := by
      have hc1 : conjSwapElem i j (1 : kˣ) = ⟨Equiv.swap i j, fun _ ↦ 1⟩ := by
        have hd1 : (⟨1, fun m : Fin n ↦ if m = i then (1 : kˣ) else 1⟩ : MonomialElem n k) = 1 :=
          MonomialElem.ext rfl (funext fun _ ↦ ite_self 1)
        unfold conjSwapElem
        rw [hd1, one_mul, inv_one, mul_one]
      exact hc1 ▸ hswap i j hij 1
    have hneg1 := S.sub_mem (hswap i j hij (-1)) hs1
    rw [conjSwap_sub_swap hij (-1)] at hneg1
    have hsum_mem : Matrix.single i j (1 : k) + Matrix.single j i (1 : k) ∈ S := by
      have h2neg : (-2 : k) ≠ 0 := neg_ne_zero.mpr h2
      have hneg1_inv : ((-1 : kˣ)⁻¹ : kˣ) = -1 := Units.ext (by simp)
      have heq : (-2 : k)⁻¹ • ((((-1 : kˣ) : k) - 1) • Matrix.single i j (1 : k) +
          ((↑(-1 : kˣ)⁻¹ : k) - 1) • Matrix.single j i (1 : k)) =
            Matrix.single i j 1 + Matrix.single j i 1 := by
        rw [hneg1_inv, Units.val_neg, Units.val_one, show (-1 : k) - 1 = -2 by ring, smul_add]
        simp_rw [smul_smul, inv_mul_cancel₀ h2neg, one_smul]
      exact heq ▸ S.smul_mem _ hneg1
    have hu_mem := S.sub_mem (hswap i j hij u) hs1
    rw [conjSwap_sub_swap hij u] at hu_mem
    have hdiff := S.sub_mem hu_mem (S.smul_mem ((↑u⁻¹ : k) - 1) hsum_mem)
    have hcomb : (((u : k) - 1) • Matrix.single i j (1 : k) +
        ((↑u⁻¹ : k) - 1) • Matrix.single j i (1 : k)) -
          ((↑u⁻¹ : k) - 1) • (Matrix.single i j 1 + Matrix.single j i 1) =
            ((u : k) - (↑u⁻¹ : k)) • Matrix.single i j 1 := Matrix.ext fun r s ↦ by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb] at hdiff
    have hisol : ((u : k) - (↑u⁻¹ : k))⁻¹ • (((u : k) - (↑u⁻¹ : k)) • Matrix.single i j (1 : k)) =
        Matrix.single i j 1 := by rw [smul_smul, inv_mul_cancel₀ hu_inv, one_smul]
    exact hisol ▸ S.smul_mem _ hdiff
  refine eq_top_iff.mpr fun X _ ↦ ?_
  rw [matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ S.smul_mem _ ?_
  by_cases hij : i = j
  · exact hij ▸ hdiag_single i
  · exact hoff_single i j hij
/-- For `(2 : k) ≠ 0` and `(u : k)^2 ≠ 1`, semisimple elements of `monomialSubgroup` span `M_n`. -/
theorem semisimpleSpan_monomialSubgroup_eq_top {n : ℕ} {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {u : kˣ} (hu : (u : k) ^ 2 ≠ 1) :
    semisimpleSpan (monomialSubgroup n k) = ⊤ := by
  classical
  refine monomial_span_contains_all h2 hu (semisimpleSpan (monomialSubgroup n k))
    (aeval_and_eigenIdem_mem_semisimpleSpan (monomialSubgroup n k)).1
    (fun i ↦ ?_) (fun i j hij a ↦ Submodule.subset_span
      ⟨_, ⟨conjSwapElem i j a, rfl⟩,
        (isEigenDecomp_one_and_isDiagSim (isEigenDecomp_conjSwapDecomp h2 hij a)).2, rfl⟩)
  let d : Fin n → kˣ := fun m ↦ if m = i then u else 1
  refine Submodule.subset_span ⟨monomialToGL n k ⟨1, d⟩, ⟨⟨1, d⟩, rfl⟩, ?_, rfl⟩
  rw [monomialToGL_diag_eq]
  exact ⟨1, fun m ↦ (d m : k), by simp⟩
/-- Monomial-subgroup adequacy under `IsGhttPrimeBound n l`: `monomialSubgroup n (ZMod l)` is
adequate, irreducible, has trivial `sl_n`-invariants, and has vanishing `H¹(H, sl_n)`. -/
theorem ghtt_monomialSubgroup_isAdequate {n l : ℕ} [Fact l.Prime] (hb : IsGhttPrimeBound n l) :
    IsAdequateSubgroup (monomialSubgroup n (ZMod l)) ∧
      IsIrredSubgroup (monomialSubgroup n (ZMod l)) ∧
      slInvariants (monomialSubgroup n (ZMod l)) = ⊥ ∧
      cocycleSubmod (slAdLinRep (monomialSubgroup n (ZMod l))) ≤
        coboundarySubmod (slAdLinRep (monomialSubgroup n (ZMod l))) := by
  have harith := ghtt_bound_arithmetic hb
  have h2ne0 : (2 : ZMod l) ≠ 0 := zmod_natCast_ne_zero (a := 2) (by omega)
    (Nat.lt_of_lt_of_le (by omega : 2 < 5) harith.2.1)
  have hspan : semisimpleSpan (monomialSubgroup n (ZMod l)) = ⊤ :=
    semisimpleSpan_monomialSubgroup_eq_top h2ne0 (u := Units.mk0 2 h2ne0) harith.2.2.2
  have hcoh := coprime_order_kills_triv_and_ad_h1 (monomialSubgroup n (ZMod l))
    (card_monomialSubgroup_and_coprime hb).2.2
  have hadq : IsAdequateSubgroup (monomialSubgroup n (ZMod l)) := ⟨hb.1, hcoh.1, hcoh.2.1, hspan⟩
  have hirr := isAdequate_irred_and_invariants hadq
  exact ⟨hadq, hirr.1, hirr.2.2 harith.2.2.1, hcoh.2.2⟩
/-- Rank-`3` specialization: for every prime `l ≥ 9`, `monomialSubgroup 3 (ZMod l)` is adequate,
irreducible, and has trivial `sl_3`-invariants. -/
theorem ghtt_rank3_monomialSubgroup_isAdequate {l : ℕ} [Fact l.Prime] (hl9 : 9 ≤ l) :
    IsAdequateSubgroup (monomialSubgroup 3 (ZMod l)) ∧
      IsIrredSubgroup (monomialSubgroup 3 (ZMod l)) ∧
      slInvariants (monomialSubgroup 3 (ZMod l)) = ⊥ := by
  have hmain := ghtt_monomialSubgroup_isAdequate ((ghtt_rank3_threshold Fact.out).1.mpr hl9)
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1⟩
/-- Regular semisimplicity (`IsRegularEigenDecomp`): pairwise distinct eigenvalues. -/
def IsRegularEigenDecomp {n : ℕ} {k : Type*} [CommRing k] (D : SpecDecomp n k) : Prop :=
  Function.Injective D.eigenvals
/-- Every injective diagonal tuple `d : Fin n → k` yields a regular semisimple decomposition. -/
theorem isRegularEigenDecomp_of_injective {n : ℕ} {k : Type*} [CommRing k]
    {d : Fin n → k} (hd : Function.Injective d) :
    IsEigenDecomp ⟨Matrix.diagonal d, 1, d⟩ ∧ IsRegularEigenDecomp ⟨Matrix.diagonal d, 1, d⟩ :=
  ⟨by simp [IsEigenDecomp], hd⟩
private theorem not_injective_ite_fin3 {k : Type*} (idx : Fin 3) (a b : k) :
    ¬ Function.Injective (fun m : Fin 3 ↦ if m = idx then a else b) := fun hinj ↦ by
  fin_cases idx
  · have h : (1 : Fin 3) = 2 := hinj (by simp)
    omega
  · have h : (0 : Fin 3) = 2 := hinj (by simp)
    omega
  · have h : (0 : Fin 3) = 1 := hinj (by simp)
    omega
/-- **CHT vs GHTT Separation**: non-regular semisimple elements in `monomialSubgroup 3` span. -/
theorem cht_vs_ghtt_nonregular_spanning {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {u : kˣ} (hu : (u : k) ^ 2 ≠ 1) :
    Submodule.span k {A : Matrix (Fin 3) (Fin 3) k |
      ∃ (h : monomialSubgroup 3 k) (D : SpecDecomp 3 k),
        h.1.1 = A ∧ IsEigenDecomp D ∧ D.mat = A ∧ ¬ IsRegularEigenDecomp D} = ⊤ := by
  refine monomial_span_contains_all h2 hu _ ?_ (fun i ↦ ?_) (fun i j hij a ↦ Submodule.subset_span
    ⟨⟨_, ⟨conjSwapElem i j a, rfl⟩⟩, conjSwapDecomp h2 hij a, rfl,
      isEigenDecomp_conjSwapDecomp h2 hij a, rfl, not_injective_ite_fin3 j (-1 : k) 1⟩)
  · refine Submodule.subset_span ⟨1, 1, rfl,
      show (1 : Matrix.GeneralLinearGroup (Fin 3) k).1 * Matrix.diagonal 1 *
        ((1 : Matrix.GeneralLinearGroup (Fin 3) k)⁻¹).1 = 1 by simp, rfl, fun hinj ↦ ?_⟩
    have h01 : (0 : Fin 3) = 1 := hinj (rfl : (1 : SpecDecomp 3 k).eigenvals 0 =
      (1 : SpecDecomp 3 k).eigenvals 1)
    omega
  · let d : Fin 3 → kˣ := fun m ↦ if m = i then u else 1
    let g := monomialToGL 3 k ⟨1, d⟩
    let D : SpecDecomp 3 k := ⟨g.1, 1, fun m ↦ if m = i then (u : k) else 1⟩
    have hg_eq : g.1 = Matrix.diagonal D.eigenvals := (monomialToGL_diag_eq d).trans
      (congr_arg Matrix.diagonal (funext fun m ↦
        if hm : m = i then by simp [d, D, hm] else by simp [d, D, hm]))
    exact Submodule.subset_span ⟨⟨g, ⟨⟨1, d⟩, rfl⟩⟩, D, rfl,
      by simp [IsEigenDecomp, D, hg_eq], rfl, not_injective_ite_fin3 i (u : k) 1⟩

/-! ### 5. Closed Ground Realizations at `(n, l) = (3, 11)`, `(3, 13)`, and `(2, 7)` -/

/-- Prime `Fact` instance for `7` in closed ground realizations. -/
scoped instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- Prime `Fact` instance for `11` in closed ground realizations. -/
scoped instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
/-- Prime `Fact` instance for `13` in closed ground realizations. -/
scoped instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
/-- Closed ground `SpecDecomp` of `swap(0, 1) ∈ GL₃(𝔽₁₁)` with non-identity eigenbasis. -/
noncomputable def swapDecomp3Mod11 : SpecDecomp 3 (ZMod 11) :=
  swapSpecDecomp (n := 3) (k := ZMod 11) (zmod_natCast_ne_zero (a := 2) (by omega) (by omega))
    (i := 0) (j := 1) (by omega)
/-- Closed ground `SpecDecomp` of `swap(0, 2) ∈ GL₃(𝔽₁₃)` with non-identity eigenbasis. -/
noncomputable def swapDecomp3Mod13 : SpecDecomp 3 (ZMod 13) :=
  swapSpecDecomp (n := 3) (k := ZMod 13) (zmod_natCast_ne_zero (a := 2) (by omega) (by omega))
    (i := 0) (j := 2) (by omega)
/-- Closed ground `SpecDecomp` of `swap(0, 1) ∈ GL₂(𝔽₇)` with distinct eigenvalues `(1, -1)`. -/
noncomputable def swapDecomp2Mod7 : SpecDecomp 2 (ZMod 7) :=
  swapSpecDecomp (n := 2) (k := ZMod 7) (zmod_natCast_ne_zero (a := 2) (by omega) (by omega))
    (i := 0) (j := 1) (by omega)
/-- Closed ground `IsEigenDecomp` and `IsRegularEigenDecomp` realizations. -/
theorem ground_specDecomp_eigen_and_reg :
    IsEigenDecomp swapDecomp3Mod11 ∧ IsEigenDecomp swapDecomp3Mod13 ∧
      IsEigenDecomp swapDecomp2Mod7 ∧ IsRegularEigenDecomp swapDecomp2Mod7 := by
  have hne : (1 : ZMod 7) ≠ -1 := fun h ↦ by
    have hsum : (1 : ZMod 7) + 1 = -1 + 1 := congr_arg (· + 1) h
    norm_num at hsum
    exact zmod_natCast_ne_zero (a := 2) (by omega) (by omega) hsum
  refine ⟨(isEigenDecomp_swapSpecDecomp _ _).2, (isEigenDecomp_swapSpecDecomp _ _).2,
    (isEigenDecomp_swapSpecDecomp _ _).2, fun i j hij ↦ ?_⟩
  fin_cases i
  · fin_cases j
    · rfl
    · exact False.elim (hne hij)
  · fin_cases j
    · exact False.elim (hne hij.symm)
    · rfl
/-- Closed ground entry evaluations across `.mat`, `.basis`, and `.eigenvals` of `SpecDecomp`. -/
theorem ground_specDecomp_entries :
    swapDecomp3Mod11.mat 0 1 = 1 ∧ swapDecomp3Mod11.basis.1 1 1 = -1 ∧
      swapDecomp3Mod13.eigenvals 2 = -1 ∧ swapDecomp2Mod7.eigenvals 1 = -1 :=
  ⟨rfl, by
    change swapBasisMat (0 : Fin 3) 1 1 1 1 = -1
    simp [swapBasisMat], rfl, rfl⟩
/-- Closed ground `MonomialElem` in `GL₃(𝔽₁₁)` with transposition `(0 1)` and distinct scalings. -/
def monomialGen3Mod11 : MonomialElem 3 (ZMod 11) where
  perm := Equiv.swap 0 1
  diag := ![Units.mk0 2 (zmod_natCast_ne_zero (a := 2) (by omega) (by omega)),
    Units.mk0 3 (zmod_natCast_ne_zero (a := 3) (by omega) (by omega)),
    Units.mk0 5 (zmod_natCast_ne_zero (a := 5) (by omega) (by omega))]
/-- Closed ground `MonomialElem` in `GL₃(𝔽₁₃)` with `3`-cycle and distinct torus scalings. -/
def monomialGen3Mod13 : MonomialElem 3 (ZMod 13) where
  perm := Equiv.swap 0 2 * Equiv.swap 0 1
  diag := ![Units.mk0 2 (zmod_natCast_ne_zero (a := 2) (by omega) (by omega)),
    Units.mk0 4 (zmod_natCast_ne_zero (a := 4) (by omega) (by omega)),
    Units.mk0 7 (zmod_natCast_ne_zero (a := 7) (by omega) (by omega))]
/-- Closed ground `MonomialElem` in `GL₂(𝔽₇)` with transposition `(0 1)` and scalings `(2, 4)`. -/
def monomialGen2Mod7 : MonomialElem 2 (ZMod 7) where
  perm := Equiv.swap 0 1
  diag := ![Units.mk0 2 (zmod_natCast_ne_zero (a := 2) (by omega) (by omega)),
    Units.mk0 4 (zmod_natCast_ne_zero (a := 4) (by omega) (by omega))]
/-- Closed ground adequate subgroups at `(3, 11)`, `(3, 13)`, and `(2, 7)`. -/
theorem ground_monomial_adequacy : IsAdequateSubgroup (monomialSubgroup 3 (ZMod 11)) ∧
      IsAdequateSubgroup (monomialSubgroup 3 (ZMod 13)) ∧
      IsGhttPrimeBound 2 7 ∧ IsAdequateSubgroup (monomialSubgroup 2 (ZMod 7)) := by
  have hb7 : IsGhttPrimeBound 2 7 := ⟨by omega, by norm_num, by omega⟩
  exact ⟨(ghtt_rank3_monomialSubgroup_isAdequate (l := 11) (by omega)).1,
    (ghtt_rank3_monomialSubgroup_isAdequate (l := 13) (by omega)).1, hb7,
    (ghtt_monomialSubgroup_isAdequate hb7).1⟩
/-- Closed ground subgroup memberships and permutation action on `MonomialElem` ground terms. -/
theorem ground_monomialGen_entries :
    monomialToGL 3 (ZMod 11) monomialGen3Mod11 ∈ monomialSubgroup 3 (ZMod 11) ∧
      monomialToGL 3 (ZMod 13) monomialGen3Mod13 ∈ monomialSubgroup 3 (ZMod 13) ∧
      monomialToGL 2 (ZMod 7) monomialGen2Mod7 ∈ monomialSubgroup 2 (ZMod 7) ∧
      monomialGen3Mod13.perm 0 = 1 :=
  ⟨⟨monomialGen3Mod11, rfl⟩, ⟨monomialGen3Mod13, rfl⟩, ⟨monomialGen2Mod7, rfl⟩, by
    change Equiv.swap (0 : Fin 3) 2 (Equiv.swap (0 : Fin 3) 1 0) = 1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

/-! ### 6. Four Hypothesis-Sharpness Counterexamples -/

/-- Product law `(I₃ + a E_{0 1}) (I₃ + b E_{0 1}) = I₃ + (a + b) E_{0 1}` in `M₃(k)`. -/
theorem transvection_mul_eq (k : Type*) [CommRing k] (a b : k) :
    (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) a) * (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) b) =
        1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (a + b) := by
  have hsq : Matrix.single (0 : Fin 3) (1 : Fin 3) a *
      Matrix.single (0 : Fin 3) (1 : Fin 3) b = 0 :=
    Matrix.single_mul_single_of_ne a 0 1 0 (by omega) b
  calc
    (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) a) * (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) b)
      = 1 + (Matrix.single 0 1 a + Matrix.single 0 1 b) +
          Matrix.single 0 1 a * Matrix.single 0 1 b := by noncomm_ring
    _ = 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (a + b) := by
        rw [hsq, add_zero, Matrix.single_add]
/-- Upper-unitriangular transvection `I₃ + c E_{0 1} ∈ GL₃(k)`. -/
def transvectionGL3 (k : Type*) [CommRing k] (c : k) : Matrix.GeneralLinearGroup (Fin 3) k :=
  ⟨1 + Matrix.single (0 : Fin 3) (1 : Fin 3) c, 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (-c),
    by rw [transvection_mul_eq, add_neg_cancel, Matrix.single_zero, add_zero],
    by rw [transvection_mul_eq, neg_add_cancel, Matrix.single_zero, add_zero]⟩
/-- Unipotent transvection subgroup `{I₃ + c E_{0 1} : c ∈ k} ≤ GL₃(k)`. -/
def unipotentSubgroup3 (k : Type*) [CommRing k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) k) where
  carrier := {g | ∃ c : k, transvectionGL3 k c = g}
  one_mem' := ⟨0, Units.ext (by simp [transvectionGL3])⟩
  mul_mem' {_ _} := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
    ⟨a + b, ha ▸ hb ▸ Units.ext (transvection_mul_eq k a b).symm⟩
  inv_mem' {_} := fun ⟨c, hc⟩ ↦ ⟨-c, hc ▸ Units.ext rfl⟩
/-- **Counterexample 1**: unipotent subgroup has `Z¹(U, k) ≠ ⊥` and scalar semisimple span. -/
theorem unipotent_modular_not_adequate (k : Type*) [Field k] :
    transvectionGL3 k 1 ∈ unipotentSubgroup3 k ∧
      cocycleSubmod (trivLinRep k (unipotentSubgroup3 k)) ≠ ⊥ ∧
      semisimpleSpan (unipotentSubgroup3 k) = scalarSubmodule 3 k ∧
      ¬ IsAdequateSubgroup (unipotentSubgroup3 k) := by
  have hmem1 : transvectionGL3 k 1 ∈ unipotentSubgroup3 k := ⟨1, rfl⟩
  have hcoc : cocycleSubmod (trivLinRep k (unipotentSubgroup3 k)) ≠ ⊥ := fun hbot ↦ by
    have hφ : (fun g : unipotentSubgroup3 k ↦ g.1.1 0 1) ∈
        cocycleSubmod (trivLinRep k (unipotentSubgroup3 k)) := by
      rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩
      change (transvectionGL3 k a * transvectionGL3 k b).1 0 1 =
        (transvectionGL3 k a).1 0 1 + (transvectionGL3 k b).1 0 1
      have hmul : transvectionGL3 k (a + b) = transvectionGL3 k a * transvectionGL3 k b :=
        Units.ext (transvection_mul_eq k a b).symm
      rw [← hmul]
      simp [transvectionGL3]
    have hφ_bot : (fun g : unipotentSubgroup3 k ↦ g.1.1 0 1) ∈
        (⊥ : Submodule k (unipotentSubgroup3 k → k)) := by rwa [← hbot]
    have h1 := congr_fun ((Submodule.mem_bot k).mp hφ_bot) ⟨transvectionGL3 k 1, hmem1⟩
    simp [transvectionGL3] at h1
  have hspan : semisimpleSpan (unipotentSubgroup3 k) = scalarSubmodule 3 k := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro A ⟨_, ⟨c, rfl⟩, ⟨P, d, hd⟩, rfl⟩
      have hnilp : ((transvectionGL3 k c).1 - 1) * ((transvectionGL3 k c).1 - 1) = 0 := by
        rw [show (transvectionGL3 k c).1 - 1 = Matrix.single 0 1 c from
          add_sub_cancel_left 1 (Matrix.single 0 1 c)]
        exact Matrix.single_mul_single_of_ne c 0 1 0 (by omega) c
      have hconj_sub : (transvectionGL3 k c).1 - 1 =
          P.1 * Matrix.diagonal (fun i ↦ d i - 1) * (P⁻¹).1 := by
        have hdiag1 : P.1 * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : k)) * (P⁻¹).1 = 1 := by
          rw [Matrix.diagonal_one, mul_one, gl_mul_inv_val P]
        rw [← hd, ← hdiag1, ← sub_mul, ← mul_sub, Matrix.diagonal_sub]
      have hd1 : d = fun _ ↦ 1 := funext fun i ↦ by
        have hsq : P.1 * Matrix.diagonal (fun m ↦ (d m - 1) * (d m - 1)) * (P⁻¹).1 = 0 := by
          rw [← conj_diag_mul_conj_diag, ← hconj_sub, hnilp]
        have hdiag0 : Matrix.diagonal (fun m ↦ (d m - 1) * (d m - 1)) = 0 := calc
          Matrix.diagonal (fun m ↦ (d m - 1) * (d m - 1))
            = (P⁻¹).1 * (P.1 * Matrix.diagonal (fun m ↦ (d m - 1) * (d m - 1)) * (P⁻¹).1) *
                P.1 := by
              simp only [← Matrix.mul_assoc, gl_inv_mul_val P, one_mul]
              rw [Matrix.mul_assoc, gl_inv_mul_val P, mul_one]
          _ = 0 := by rw [hsq, mul_zero, zero_mul]
        have hi0 := congr_fun (congr_fun hdiag0 i) i
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, mul_self_eq_zero] at hi0
        exact sub_eq_zero.mp hi0
      rw [← hd, hd1, Matrix.diagonal_one, mul_one, gl_mul_inv_val P]
      exact Submodule.subset_span rfl
    · classical
      exact Submodule.span_le.mpr fun _ hA ↦
        hA ▸ (aeval_and_eigenIdem_mem_semisimpleSpan (unipotentSubgroup3 k)).1
  exact ⟨hmem1, hcoc, hspan, fun hadq ↦ hcoc hadq.2.1⟩
/-- Reducible `(2, 1)`-parabolic subgroup `{g ∈ GL₃(k) : g_{2 0} = g_{2 1} = 0}`. -/
def parabolicSubgroup3 (k : Type*) [Field k] : Subgroup (Matrix.GeneralLinearGroup (Fin 3) k) where
  carrier := {g | g.1 2 0 = 0 ∧ g.1 2 1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh := ⟨by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, hg.1, hg.2, zero_mul,
      add_zero, hh.1, mul_zero], by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, hg.1, hg.2, zero_mul,
      add_zero, hh.2, mul_zero]⟩
  inv_mem' {g} hg := by
    have hrow : ∀ s : Fin 3, g.1 2 2 * (g⁻¹).1 2 s = (1 : Matrix (Fin 3) (Fin 3) k) 2 s :=
      fun s ↦ by
        have h := congr_fun (congr_fun (gl_mul_inv_val g) 2) s
        rw [Matrix.mul_apply, Fin.sum_univ_three, hg.1, hg.2] at h
        linear_combination h
    have hg22_ne : g.1 2 2 ≠ 0 :=
      left_ne_zero_of_mul_eq_one ((hrow 2).trans (Matrix.one_apply_eq 2))
    exact ⟨(mul_eq_zero.mp ((hrow 0).trans (Matrix.one_apply_ne (by omega)))).resolve_left hg22_ne,
      (mul_eq_zero.mp ((hrow 1).trans (Matrix.one_apply_ne (by omega)))).resolve_left hg22_ne⟩
/-- Proper `2`-dimensional coordinate subspace `{v ∈ k³ : v₂ = 0}`. -/
def parabolicSubspace3 (k : Type*) [Field k] : Submodule k (Fin 3 → k) :=
  LinearMap.ker (LinearMap.proj (2 : Fin 3))
/-- Diagonal torus embedding `(kˣ)³ →* GL₃(k)`. -/
def diagTorusToGL3 (k : Type*) [Field k] : (Fin 3 → kˣ) →* Matrix.GeneralLinearGroup (Fin 3) k :=
  (monomialToGL 3 k).comp ⟨⟨fun d ↦ ⟨1, d⟩, rfl⟩, fun _ _ ↦ MonomialElem.ext (one_mul 1).symm rfl⟩
/-- Abelian diagonal torus subgroup `{diag(d) : d ∈ (kˣ)³} ≤ GL₃(k)`. -/
def diagTorusSubgroup3 (k : Type*) [Field k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) k) := (diagTorusToGL3 k).range
/-- Positive membership and diagonal identities for parabolic and diagonal torus subgroups. -/
theorem parabolic_and_torus_structure (k : Type*) [Field k] (d : Fin 3 → kˣ) :
    transvectionGL3 k 1 ∈ parabolicSubgroup3 k ∧ (![1, 0, 0] : Fin 3 → k) ∈ parabolicSubspace3 k ∧
      (diagTorusToGL3 k d).1 = Matrix.diagonal (fun i ↦ (d i : k)) ∧
      diagTorusToGL3 k d ∈ diagTorusSubgroup3 k :=
  ⟨⟨by simp [transvectionGL3], by simp [transvectionGL3]⟩, rfl, monomialToGL_diag_eq d, ⟨d, rfl⟩⟩
/-- **Counterexample 2**: reducible `(2, 1)`-parabolic subgroup fails adequacy. -/
theorem parabolic_reducible_not_adequate (k : Type*) [Field k] :
    ¬ IsIrredSubgroup (parabolicSubgroup3 k) ∧ (∀ Y ∈ semisimpleSpan (parabolicSubgroup3 k),
        tracePairing 3 k (Matrix.single 0 2 1) Y = 0) ∧
      ¬ IsAdequateSubgroup (parabolicSubgroup3 k) := by
  have hbot : parabolicSubspace3 k ≠ ⊥ := fun hb ↦ by
    have hmem : (![1, 0, 0] : Fin 3 → k) ∈ parabolicSubspace3 k := rfl
    rw [hb, Submodule.mem_bot] at hmem
    exact one_ne_zero (congr_fun hmem 0)
  have htop : parabolicSubspace3 k ≠ ⊤ := fun ht ↦
    one_ne_zero (ht.symm ▸ Submodule.mem_top : (![0, 0, 1] : Fin 3 → k) ∈ parabolicSubspace3 k)
  have hinv : ∀ h ∈ parabolicSubgroup3 k, ∀ v ∈ parabolicSubspace3 k,
      h.1.mulVec v ∈ parabolicSubspace3 k := fun h hh v hv ↦ by
    have hv0 : v 2 = 0 := hv
    change (h.1.mulVec v) 2 = 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hh.1, hh.2, hv0]
    ring
  have hnot_irr : ¬ IsIrredSubgroup (parabolicSubgroup3 k) := fun hirr ↦
    (hirr.2 (parabolicSubspace3 k) hinv).elim hbot htop
  have horth : ∀ Y ∈ semisimpleSpan (parabolicSubgroup3 k),
      tracePairing 3 k (Matrix.single 0 2 1) Y = 0 := fun Y hY ↦ by
    rw [tracePairing_apply, Matrix.trace_mul_comm, trace_mul_single]
    exact Submodule.span_induction
      (by
        rintro _ ⟨h, hh, _, rfl⟩
        exact hh.1)
      rfl (fun A B _ _ hA hB ↦ by rw [Matrix.add_apply, hA, hB, add_zero])
      (fun c A _ hA ↦ by rw [Matrix.smul_apply, smul_eq_mul, hA, mul_zero]) hY
  exact ⟨hnot_irr, horth, fun hadq ↦ hnot_irr (isAdequate_irred_and_invariants hadq).1⟩
/-- **Counterexample 3**: at `l = 3 ∣ n = 3`, `I₃ ∈ sl₃(𝔽₃)` and `(𝔽₃ I₃) ⊕ sl₃` collapses. -/
theorem char_three_dividing_dim_sl_collapse :
    ¬ IsGhttPrimeBound 3 3 ∧ (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ slSubmodule 3 (ZMod 3) ∧
      scalarSubmodule 3 (ZMod 3) ⊓ slSubmodule 3 (ZMod 3) ≠ ⊥ ∧
      scalarSubmodule 3 (ZMod 3) ⊔ slSubmodule 3 (ZMod 3) ≠ ⊤ := by
  have hone_sl : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ slSubmodule 3 (ZMod 3) := by
    rw [mem_slSubmodule_iff, Matrix.trace_one, Fintype.card_fin]
    rfl
  refine ⟨fun ⟨_, _, h⟩ ↦ by omega, hone_sl, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈
        scalarSubmodule 3 (ZMod 3) ⊓ slSubmodule 3 (ZMod 3) := ⟨Submodule.subset_span rfl, hone_sl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congr_fun (congr_fun hmem 0) 0)
  · have hle : scalarSubmodule 3 (ZMod 3) ≤ slSubmodule 3 (ZMod 3) :=
      Submodule.span_le.mpr fun _ hA ↦ hA ▸ hone_sl
    have he00 : Matrix.single (0 : Fin 3) 0 (1 : ZMod 3) ∈ slSubmodule 3 (ZMod 3) :=
      (sup_eq_right.mpr hle ▸ htop).symm ▸ Submodule.mem_top
    rw [mem_slSubmodule_iff, Matrix.trace_single_eq_same] at he00
    exact one_ne_zero he00
/-- **Counterexample 4**: abelian diagonal torus is all-semisimple yet not adequate. -/
theorem diag_torus_abelian_not_adequate (k : Type*) [Field k] :
    (∀ h ∈ diagTorusSubgroup3 k, IsDiagSim h.1) ∧ semisimpleSpan (diagTorusSubgroup3 k) ≠ ⊤ ∧
      adInvariants (diagTorusSubgroup3 k) ≠ scalarSubmodule 3 k ∧
      ¬ IsAdequateSubgroup (diagTorusSubgroup3 k) := by
  have hval : ∀ d : Fin 3 → kˣ, (diagTorusToGL3 k d).1 = Matrix.diagonal (fun i ↦ (d i : k)) :=
    monomialToGL_diag_eq
  have hall_ss : ∀ h ∈ diagTorusSubgroup3 k, IsDiagSim h.1 := by
    rintro _ ⟨d, rfl⟩
    exact hval d ▸ ⟨1, fun i ↦ (d i : k), by simp⟩
  have hspan_ne : semisimpleSpan (diagTorusSubgroup3 k) ≠ ⊤ := fun htop ↦ by
    have h01_zero : ∀ Y ∈ semisimpleSpan (diagTorusSubgroup3 k), Y 0 1 = 0 := fun Y hY ↦
      Submodule.span_induction
        (by
          rintro _ ⟨_, ⟨d, rfl⟩, _, rfl⟩
          rw [hval d, Matrix.diagonal_apply_ne _ (by omega)])
        rfl (fun A B _ _ hA hB ↦ by rw [Matrix.add_apply, hA, hB, add_zero])
        (fun c A _ hA ↦ by rw [Matrix.smul_apply, smul_eq_mul, hA, mul_zero]) hY
    have h10 := h01_zero (Matrix.single 0 1 1) (htop.symm ▸ Submodule.mem_top)
    simp at h10
  have had_ne : adInvariants (diagTorusSubgroup3 k) ≠ scalarSubmodule 3 k := fun heq ↦ by
    let D₀ : Matrix (Fin 3) (Fin 3) k := Matrix.diagonal ![1, 0, 0]
    have hmem : D₀ ∈ adInvariants (diagTorusSubgroup3 k) := by
      rintro _ ⟨d, rfl⟩
      have hinv : ((diagTorusToGL3 k d)⁻¹).1 = Matrix.diagonal (fun i ↦ ((d⁻¹ i) : k)) :=
        (congr_arg Units.val (map_inv (diagTorusToGL3 k) d)).symm.trans (hval d⁻¹)
      change (diagTorusToGL3 k d).1 * D₀ * ((diagTorusToGL3 k d)⁻¹).1 = D₀
      rw [hval d, hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
      change (d i : k) * ![1, 0, 0] i * (((d i)⁻¹ : kˣ) : k) = ![1, 0, 0] i
      rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rcases (mem_scalarSubmodule_iff D₀).mp (heq ▸ hmem) with ⟨c, hc⟩
    have h00 : c = 1 := by simpa [D₀] using congr_fun (congr_fun hc 0) 0
    have h11 : c = 0 := by simpa [D₀] using congr_fun (congr_fun hc 1) 1
    exact one_ne_zero (h00.symm.trans h11)
  exact ⟨hall_ss, hspan_ne, had_ne, fun hadq ↦ hspan_ne hadq.2.2.2⟩

end NumberTheory.GaloisDeformation.GhttAdequateCrit
