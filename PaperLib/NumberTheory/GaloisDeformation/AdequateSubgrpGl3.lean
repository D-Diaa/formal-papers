module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thorne Adequacy, Trace-Zero Adjoint Cohomology, and Monomial Subgroups of GL_3

Concrete linear-algebraic and group-cohomological formalization of adequate subgroups of
$\mathrm{GL}_3(k)$ following J. Thorne (2012, *J. Inst. Math. Jussieu* 11, 855–920, Def. 2.3,
Lem. 2.4, Thm. 2.20, and Appendix A Thm. A.9 with R. Guralnick, F. Herzig, and R. Taylor) and
R. Guralnick (1999, *J. Algebra* 220, 531–541, Thm. A): natural and trace-zero adjoint actions on
$\mathfrak{sl}_3(R)$, Chevalley coordinates, equivariant trace-zero projection, centralizer and
semisimple spanning, 1-cocycles, trace-duality vanishing of $H^0(H, \mathfrak{sl}_3(R)^*)$,
coprime Maschke–Schur–Zassenhaus averaging, alternating-monomial and order-27 Weyl–Heisenberg
adequacy for all primes $\ell \ge 7$, sharpness counterexamples, and closed ground realizations.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.AdequateSubgrpGl3

open Module
open Matrix (GeneralLinearGroup)

/-! ### 1. Natural Action, Adjoint Conjugation, and Trace-Zero Submodule $\mathfrak{sl}_3$ -/

/-- Natural $R$-linear action of $g \in \mathrm{GL}_3(R)$ on $R^3 = (\mathrm{Fin}\,3 \to R)$. -/
def natRep3 (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 3) R) :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) := Matrix.mulVecLin g.val
/-- Evaluation of `natRep3` as matrix-vector multiplication `Matrix.mulVec`. -/
@[scoped simp] theorem natRep3_apply (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 3) R)
    (v : Fin 3 → R) : natRep3 R g v = g.val.mulVec v := rfl
/-- Identity, multiplicativity, and inverse cancellation for `natRep3`. -/
theorem natRep3_one_and_mul (R : Type*) [CommRing R] :
    natRep3 R 1 = LinearMap.id ∧
      (∀ g₁ g₂ : GeneralLinearGroup (Fin 3) R,
        natRep3 R (g₁ * g₂) = (natRep3 R g₁).comp (natRep3 R g₂)) ∧
      ∀ (g : GeneralLinearGroup (Fin 3) R) (v : Fin 3 → R),
        natRep3 R g⁻¹ (natRep3 R g v) = v := by
  have h1 : natRep3 R 1 = LinearMap.id := LinearMap.ext fun v ↦ funext fun i ↦ by simp [natRep3]
  have hmul : ∀ g₁ g₂ : GeneralLinearGroup (Fin 3) R,
      natRep3 R (g₁ * g₂) = (natRep3 R g₁).comp (natRep3 R g₂) :=
    fun g₁ g₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by simp [natRep3]
  refine ⟨h1, hmul, fun g v ↦ ?_⟩
  have hcomp := LinearMap.congr_fun (hmul g⁻¹ g) v
  rw [inv_mul_cancel, h1, LinearMap.id_apply, LinearMap.comp_apply] at hcomp
  exact hcomp.symm
/-- Adjoint conjugation $R$-linear operator $X \mapsto g X g^{-1}$ on $M_3(R)$. -/
def adjConj3 (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun X := g.val * X * g.inv
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
/-- Matrix evaluation formula for `adjConj3`. -/
@[scoped simp] theorem adjConj3_apply (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 3) R)
    (X : Matrix (Fin 3) (Fin 3) R) : adjConj3 R g X = g.val * X * g.inv := rfl
/-- Action laws, scalar invariance, and trace preservation for `adjConj3`. -/
theorem adjConj3_one_mul_trace (R : Type*) [CommRing R] :
    adjConj3 R 1 = LinearMap.id ∧
      (∀ g₁ g₂ : GeneralLinearGroup (Fin 3) R,
        adjConj3 R (g₁ * g₂) = (adjConj3 R g₁).comp (adjConj3 R g₂)) ∧
      (∀ (g : GeneralLinearGroup (Fin 3) R) (c : R),
        adjConj3 R g (Matrix.scalar (Fin 3) c) = Matrix.scalar (Fin 3) c) ∧
      ∀ (g : GeneralLinearGroup (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R),
        Matrix.trace (adjConj3 R g X) = Matrix.trace X := by
  refine ⟨LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by simp [adjConj3],
    fun g₁ g₂ ↦ LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ ?_, fun g c ↦ ?_, fun g X ↦ ?_⟩
  · have hinv : (g₁ * g₂).inv = g₂.inv * g₁.inv := rfl
    simp only [LinearMap.comp_apply, adjConj3_apply, Units.val_mul, hinv, Matrix.mul_assoc]
  · have hcomm : g.val * Matrix.scalar (Fin 3) c = Matrix.scalar (Fin 3) c * g.val :=
      Matrix.ext fun i j ↦ by simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        mul_comm]
    rw [adjConj3_apply, hcomm, Matrix.mul_assoc, g.val_inv, Matrix.mul_one]
  · rw [adjConj3_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]
/-- Trace-zero $R$-submodule $\mathfrak{sl}_3(R) = \ker(\mathrm{tr})$ inside $M_3(R)$. -/
def traceZeroMat3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) R R)
/-- Membership in `traceZeroMat3 R` is equivalent to vanishing of `Matrix.trace`. -/
@[scoped simp] theorem mem_traceZeroMat3 {R : Type*} [CommRing R] {X : Matrix (Fin 3) (Fin 3) R} :
    X ∈ traceZeroMat3 R ↔ Matrix.trace X = 0 := Iff.rfl
/-- Off-diagonal elementary matrices and `adjConj3` images lie in `traceZeroMat3 R`. -/
theorem single_and_adjConj3_mem_traceZeroMat3 {R : Type*} [CommRing R] :
    (∀ {i j : Fin 3}, i ≠ j → ∀ a : R, Matrix.single i j a ∈ traceZeroMat3 R) ∧
      ∀ (g : GeneralLinearGroup (Fin 3) R) {X : Matrix (Fin 3) (Fin 3) R},
        X ∈ traceZeroMat3 R → adjConj3 R g X ∈ traceZeroMat3 R := by
  refine ⟨fun {i j} hij a ↦ ?_, fun g {X} hX ↦ ?_⟩
  · rw [mem_traceZeroMat3, Matrix.trace]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [hij.symm]
    · simp [hik]
  · rw [mem_traceZeroMat3] at hX ⊢
    rw [(adjConj3_one_mul_trace R).2.2.2 g X, hX]
/-- Restricted adjoint $\mathrm{Ad}^0(g)$ action of $\mathrm{GL}_3(R)$ on `traceZeroMat3 R`. -/
def adjZero3 (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 3) R) :
    traceZeroMat3 R →ₗ[R] traceZeroMat3 R where
  toFun X := ⟨adjConj3 R g X.1, single_and_adjConj3_mem_traceZeroMat3.2 g X.2⟩
  map_add' X Y := Subtype.ext (map_add (adjConj3 R g) X.1 Y.1)
  map_smul' c X := Subtype.ext (map_smul (adjConj3 R g) c X.1)
/-- Underlying $3 \times 3$ matrix of `adjZero3 R g X` is `g X g⁻¹`. -/
@[scoped simp] theorem coe_adjZero3_apply (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin 3) R) (X : traceZeroMat3 R) :
    (adjZero3 R g X : Matrix (Fin 3) (Fin 3) R) = g.val * X.1 * g.inv := rfl
/-- Identity and multiplicativity laws for `adjZero3`. -/
theorem adjZero3_one_and_mul (R : Type*) [CommRing R] :
    adjZero3 R 1 = LinearMap.id ∧
      ∀ g₁ g₂ : GeneralLinearGroup (Fin 3) R,
        adjZero3 R (g₁ * g₂) = (adjZero3 R g₁).comp (adjZero3 R g₂) :=
  ⟨LinearMap.ext fun X ↦ Subtype.ext (by simp [adjZero3]),
    fun g₁ g₂ ↦ LinearMap.ext fun X ↦ Subtype.ext
      (LinearMap.congr_fun ((adjConj3_one_mul_trace R).2.1 g₁ g₂) X.1)⟩
/-- Eight-parameter Chevalley coordinate isomorphism `(Fin 8 → R) ≃ₗ[R] traceZeroMat3 R`. -/
def traceZeroCoordEquiv (R : Type*) [CommRing R] : (Fin 8 → R) ≃ₗ[R] traceZeroMat3 R where
  toFun v := ⟨Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => v 0 | 0, 1 => v 2 | 0, 2 => v 3 | 1, 0 => v 4 | 1, 1 => v 1
      | 1, 2 => v 5 | 2, 0 => v 6 | 2, 1 => v 7 | 2, 2 => -v 0 - v 1, by
    rw [mem_traceZeroMat3, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.of_apply]
    ring⟩
  map_add' u v := by
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    ring
  map_smul' c v := by
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    ring
  invFun X := ![X.1 0 0, X.1 1 1, X.1 0 1, X.1 0 2, X.1 1 0, X.1 1 2, X.1 2 0, X.1 2 1]
  left_inv v := funext fun m ↦ by
    fin_cases m
    all_goals rfl
  right_inv X := by
    have hm : Matrix.trace X.1 = 0 := X.2
    rw [Matrix.trace, Fin.sum_univ_three] at hm
    have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 = 0 := by simpa [Matrix.diag_apply, add_assoc] using hm
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i
    all_goals fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change -X.1 0 0 - X.1 1 1 = X.1 2 2
      linear_combination -htr
/-- Bijectivity of `traceZeroCoordEquiv` and `finrank k (traceZeroMat3 k) = 8` over any field. -/
theorem finrank_traceZeroMat3 (k : Type*) [Field k] :
    Function.Bijective (traceZeroCoordEquiv k) ∧ finrank k (traceZeroMat3 k) = 8 :=
  ⟨(traceZeroCoordEquiv k).bijective, by
    rw [← (traceZeroCoordEquiv k).finrank_eq, Module.finrank_fin_fun]⟩
/-- The trace of the $3 \times 3$ identity matrix equals `3`. -/
@[scoped simp] theorem trace_one_mat3 (R : Type*) [CommRing R] :
    Matrix.trace (1 : Matrix (Fin 3) (Fin 3) R) = 3 := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.one_apply_eq]
  norm_num
/-- When `IsUnit (3 : R)`, `Matrix.scalar (Fin 3) c` has trace zero iff `c = 0`. -/
theorem scalar_mem_traceZeroMat3_iff {R : Type*} [CommRing R] (h3 : IsUnit (3 : R)) (c : R) :
    Matrix.scalar (Fin 3) c ∈ traceZeroMat3 R ↔ c = 0 := by
  rw [mem_traceZeroMat3, Matrix.scalar_apply, Matrix.trace_diagonal, Fin.sum_univ_three]
  have hsum : c + c + c = 3 * c := by ring
  exact hsum ▸ h3.mul_right_eq_zero
/-- Guarded $R$-linear trace-zero projector $X \mapsto X - 3^{-1}\mathrm{tr}(X) I_3$. -/
noncomputable def traceZeroProj3 (R : Type*) [CommRing R] (h3 : IsUnit (3 : R)) :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun X := X - (((h3.unit⁻¹ : Rˣ) : R) * Matrix.trace X) • (1 : Matrix (Fin 3) (Fin 3) R)
  map_add' X Y := by
    rw [Matrix.trace_add, mul_add, add_smul]
    abel
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring
/-- `traceZeroProj3 R h3` lands in `traceZeroMat3 R` and acts as the identity on it. -/
theorem traceZeroProj3_mem_and_self {R : Type*} [CommRing R] (h3 : IsUnit (3 : R)) :
    (∀ X : Matrix (Fin 3) (Fin 3) R, traceZeroProj3 R h3 X ∈ traceZeroMat3 R) ∧
      ∀ {X : Matrix (Fin 3) (Fin 3) R}, X ∈ traceZeroMat3 R → traceZeroProj3 R h3 X = X := by
  refine ⟨fun X ↦ ?_, fun {X} hX ↦ ?_⟩
  · rw [mem_traceZeroMat3, traceZeroProj3]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sub, Matrix.trace_smul,
      trace_one_mat3, smul_eq_mul]
    calc
      Matrix.trace X - ((h3.unit⁻¹ : Rˣ) : R) * Matrix.trace X * 3
        = Matrix.trace X - (((h3.unit⁻¹ : Rˣ) : R) * 3) * Matrix.trace X := by ring
      _ = 0 := by rw [h3.val_inv_mul, one_mul, sub_self]
  · rw [mem_traceZeroMat3] at hX
    simp [traceZeroProj3, hX]
/-- $\mathrm{GL}_3(R)$-equivariance and direct-sum identity for `traceZeroProj3 R h3`. -/
theorem traceZeroProj3_adjConj3 (R : Type*) [CommRing R] (h3 : IsUnit (3 : R))
    (g : GeneralLinearGroup (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R) :
    traceZeroProj3 R h3 (adjConj3 R g X) = adjConj3 R g (traceZeroProj3 R h3 X) ∧
      X = (((h3.unit⁻¹ : Rˣ) : R) * Matrix.trace X) • (1 : Matrix (Fin 3) (Fin 3) R) +
        traceZeroProj3 R h3 X := by
  have hone : adjConj3 R g 1 = 1 := by simp [adjConj3]
  refine ⟨?_, by simp [traceZeroProj3]⟩
  simp only [traceZeroProj3, LinearMap.coe_mk, AddHom.coe_mk,
    (adjConj3_one_mul_trace R).2.2.2 g X, map_sub, map_smul, hone]

/-! ### 2. Centralizer Algebra $\mathrm{End}_{R[H]}(R^3)$ and Semisimple Spanning -/

/-- Centralizer $R$-submodule $\{T \in M_3(R) \mid \forall g \in H,\, T g = g T\}$ of $H$. -/
def centralizerSubspace {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (Matrix (Fin 3) (Fin 3) R) :=
  LinearMap.ker
    (LinearMap.pi fun g : H ↦ LinearMap.mulRight R g.1.val - LinearMap.mulLeft R g.1.val)
/-- Matrix $T$ lies in `centralizerSubspace H` iff $T g = g T$ for all $g \in H$. -/
@[scoped simp] theorem mem_centralizerSubspace {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {T : Matrix (Fin 3) (Fin 3) R} :
    T ∈ centralizerSubspace H ↔ ∀ g ∈ H, T * g.val = g.val * T := by
  rw [centralizerSubspace, LinearMap.mem_ker, funext_iff]
  exact ⟨fun h g hg ↦ by simpa [sub_eq_zero] using h ⟨g, hg⟩,
    fun h ⟨g, hg⟩ ↦ by simpa [sub_eq_zero] using h g hg⟩
/-- Matrix $T$ lies in `centralizerSubspace H` iff `mulVecLin T` intertwines `natRep3 R g`. -/
theorem mem_centralizerSubspace_iff_natRep3 {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {T : Matrix (Fin 3) (Fin 3) R} :
    T ∈ centralizerSubspace H ↔
      ∀ g ∈ H, (Matrix.mulVecLin T).comp (natRep3 R g) =
        (natRep3 R g).comp (Matrix.mulVecLin T) := by
  rw [mem_centralizerSubspace]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ Matrix.ext_of_mulVec_single fun j ↦ ?_⟩
  · change (Matrix.mulVecLin T).comp (Matrix.mulVecLin g.val) =
      (Matrix.mulVecLin g.val).comp (Matrix.mulVecLin T)
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h g hg]
  · have hj := h g hg
    change (Matrix.mulVecLin T).comp (Matrix.mulVecLin g.val) =
      (Matrix.mulVecLin g.val).comp (Matrix.mulVecLin T) at hj
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul] at hj
    exact LinearMap.congr_fun hj (Pi.single j 1)
/-- Scalar-span containment and antitonicity of `centralizerSubspace` along $H_1 \le H_2$. -/
theorem span_one_le_and_centralizer_antitone {R : Type*} [CommRing R]
    (H₁ H₂ : Subgroup (GeneralLinearGroup (Fin 3) R)) :
    Submodule.span R {(1 : Matrix (Fin 3) (Fin 3) R)} ≤ centralizerSubspace H₁ ∧
      (H₁ ≤ H₂ → centralizerSubspace H₂ ≤ centralizerSubspace H₁) := by
  refine ⟨?_, fun hle T hT ↦ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_centralizerSubspace]
    exact fun g _ ↦ by rw [Matrix.one_mul, Matrix.mul_one]
  · rw [mem_centralizerSubspace] at hT ⊢
    exact fun g hg ↦ hT g (hle hg)
/-- Schur scalar-centralizer condition: $\mathrm{End}_{R[H]}(R^3) = R \cdot I_3$. -/
def HasScalarCentralizer3 {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Prop :=
  centralizerSubspace H = Submodule.span R {(1 : Matrix (Fin 3) (Fin 3) R)}
/-- Upward inheritance of `HasScalarCentralizer3` to overgroups $H_1 \le H_2$. -/
theorem hasScalarCentralizer3_of_le {R : Type*} [CommRing R]
    {H₁ H₂ : Subgroup (GeneralLinearGroup (Fin 3) R)}
    (h₁ : HasScalarCentralizer3 H₁) (hle : H₁ ≤ H₂) : HasScalarCentralizer3 H₂ :=
  le_antisymm (((span_one_le_and_centralizer_antitone H₁ H₂).2 hle).trans h₁.le)
    (span_one_le_and_centralizer_antitone H₂ H₂).1
/-- Alternating-monomial element $\mathrm{diag}(u_0, u_1, u_2) \cdot S^b \in \mathrm{GL}_3(R)$. -/
def monomialAltElem (R : Type*) [CommRing R] (p : (Fin 3 → Rˣ) × Fin 3) :
    GeneralLinearGroup (Fin 3) R where
  val := Matrix.of fun r s : Fin 3 ↦ if s = r + p.2 then (p.1 r : R) else 0
  inv := Matrix.of fun r s : Fin 3 ↦ if s = r - p.2 then (((p.1 s)⁻¹ : Rˣ) : R) else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (i + p.2) (fun x _ hx ↦ by simp [hx])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    by_cases hij : j = i
    · subst hij
      simp [add_sub_cancel_right, Units.mul_inv (p.1 j)]
    · simp [add_sub_cancel_right, hij, Ne.symm hij]
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (i - p.2) (fun x _ hx ↦ by simp [hx])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    by_cases hij : j = i
    · subst hij
      simp [sub_add_cancel, Units.inv_mul (p.1 (j - p.2))]
    · simp [sub_add_cancel, hij, Ne.symm hij]
private theorem monomialAltElem_zero_diag (R : Type*) [CommRing R] (u : Fin 3 → Rˣ) :
    (monomialAltElem R (u, 0)).val = Matrix.diagonal (fun i ↦ (u i : R)) ∧
      (monomialAltElem R (u, 0)).inv = Matrix.diagonal (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) := by
  refine ⟨Matrix.ext fun r s ↦ ?_, Matrix.ext fun r s ↦ ?_⟩
  · change (if s = r + 0 then (u r : R) else 0) = Matrix.diagonal (fun i ↦ (u i : R)) r s
    rw [add_zero, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
    · simp only [hrs, Ne.symm hrs, ↓reduceIte]
  · change (if s = r - 0 then (((u s)⁻¹ : Rˣ) : R) else 0) =
      Matrix.diagonal (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) r s
    rw [sub_zero, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
    · simp only [hrs, Ne.symm hrs, ↓reduceIte]
/-- Multiplication law for `monomialAltElem R`. -/
theorem monomialAltElem_mul (R : Type*) [CommRing R] (p q : (Fin 3 → Rˣ) × Fin 3) :
    monomialAltElem R p * monomialAltElem R q =
      monomialAltElem R (fun r ↦ p.1 r * q.1 (r + p.2), p.2 + q.2) := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  simp only [Units.val_mul, monomialAltElem, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (i + p.2) (fun x _ hx ↦ by simp [hx])
    (fun hi ↦ absurd (Finset.mem_univ _) hi)]
  by_cases hij : j = i + (p.2 + q.2)
  · simp [add_assoc, hij]
  · simp [add_assoc, hij]
/-- Cyclic $3$-shift matrix $S_{r, s} = \delta_{s, r + 1}$ in $M_3(R)$. -/
def shiftMat3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r s : Fin 3 ↦ if s = r + 1 then 1 else 0
/-- Cyclic $3$-shift generator $S \in \mathrm{GL}_3(R)$. -/
def shiftGL3 (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 3) R :=
  monomialAltElem R (fun _ ↦ 1, 1)
/-- Trace-zero membership of `shiftMat3 R` and underlying matrix identity for `shiftGL3 R`. -/
theorem shiftMat3_traceZero_and_val (R : Type*) [CommRing R] :
    shiftMat3 R ∈ traceZeroMat3 R ∧ (shiftGL3 R).val = shiftMat3 R := by
  refine ⟨?_, Matrix.ext fun r s ↦ by simp [shiftGL3, monomialAltElem, shiftMat3]⟩
  rw [mem_traceZeroMat3, shiftMat3, Matrix.trace, Fin.sum_univ_three]
  simp
/-- **Regular Torus plus Cyclic Shift Irreducibility Criterion**: if $H \le \mathrm{GL}_3(R)$
contains `shiftGL3 R` and a regular diagonal matrix, then `HasScalarCentralizer3 H` holds. -/
theorem hasScalarCentralizer3_of_diag_and_shift {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {gD : GeneralLinearGroup (Fin 3) R}
    {d : Fin 3 → R} (hgD : gD ∈ H) (hd_val : gD.val = Matrix.diagonal d)
    (hd_reg : ∀ i j : Fin 3, i ≠ j → ∀ x : R, (d j - d i) * x = 0 → x = 0)
    (hS : shiftGL3 R ∈ H) : HasScalarCentralizer3 H := by
  refine le_antisymm (fun T hT ↦ ?_) (span_one_le_and_centralizer_antitone H H).1
  rw [mem_centralizerSubspace] at hT
  have hTD := hd_val ▸ hT gD hgD
  have hTS := (shiftMat3_traceZero_and_val R).2 ▸ hT (shiftGL3 R) hS
  have hdiag_off : ∀ i j : Fin 3, i ≠ j → T i j = 0 := fun i j hij ↦ by
    have hij_eq := congrFun (congrFun hTD i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij_eq
    exact hd_reg i j hij (T i j) (by linear_combination hij_eq)
  have hdiag_eq : ∀ i : Fin 3, T (i + 1) (i + 1) = T i i := fun i ↦ by
    have hi := congrFun (congrFun hTS i) (i + 1)
    simp only [shiftMat3, Matrix.mul_apply, Matrix.of_apply] at hi
    have hne : ∀ x : Fin 3, x ≠ i → i + 1 ≠ x + 1 := fun x hxi h ↦ hxi (add_right_cancel h).symm
    rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hne x hxi])
      (fun ha ↦ absurd (Finset.mem_univ _) ha),
      Finset.sum_eq_single (i + 1) (fun x _ hxi ↦ by simp [hxi])
      (fun ha ↦ absurd (Finset.mem_univ _) ha)] at hi
    simpa using hi.symm
  rw [Submodule.mem_span_singleton]
  refine ⟨T 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp
    · simpa using (hdiag_eq 0).symm
    · simpa using ((hdiag_eq 1).trans (hdiag_eq 0)).symm
  · simp [Matrix.one_apply_ne hij, hdiag_off i j hij]
/-- Diagonalizability predicate in $M_3(R)$: $A$ is $\mathrm{GL}_3(R)$-conjugate to diagonal. -/
def IsSemisimpleMat3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∃ (P : GeneralLinearGroup (Fin 3) R) (d : Fin 3 → R), P.val * A * P.inv = Matrix.diagonal d
/-- Semisimplicity of diagonal matrices, `1`, squares, and scaled conjugates. -/
theorem isSemisimpleMat3_diag_one_conj (R : Type*) [CommRing R] :
    (∀ d : Fin 3 → R, IsSemisimpleMat3 (Matrix.diagonal d)) ∧
      IsSemisimpleMat3 (1 : Matrix (Fin 3) (Fin 3) R) ∧
      (∀ {A : Matrix (Fin 3) (Fin 3) R}, IsSemisimpleMat3 A → IsSemisimpleMat3 (A * A)) ∧
      ∀ (c : R) (g : GeneralLinearGroup (Fin 3) R) {A : Matrix (Fin 3) (Fin 3) R},
        IsSemisimpleMat3 A → IsSemisimpleMat3 (c • adjConj3 R g A) := by
  refine ⟨fun d ↦ ⟨1, d, by simp⟩, ⟨1, fun _ ↦ 1, by simp [Matrix.diagonal_one]⟩, ?_, ?_⟩
  · rintro A ⟨P, d, hPd⟩
    refine ⟨P, fun i ↦ d i * d i, ?_⟩
    calc
      P.val * (A * A) * P.inv = (P.val * A) * (P.inv * P.val) * A * P.inv := by
        rw [P.inv_val, Matrix.mul_one]
        simp [Matrix.mul_assoc]
      _ = (P.val * A * P.inv) * (P.val * A * P.inv) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ d i * d i) := by rw [hPd, Matrix.diagonal_mul_diagonal]
  · intro c g A ⟨P, d, hPd⟩
    refine ⟨P * g⁻¹, fun i ↦ c * d i, ?_⟩
    have hmul := LinearMap.congr_fun ((adjConj3_one_mul_trace R).2.1 (P * g⁻¹) g) A
    rw [inv_mul_cancel_right] at hmul
    simp only [LinearMap.comp_apply, adjConj3_apply] at hmul ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hmul, hPd]
    exact Matrix.ext fun i j ↦ by simp [Matrix.diagonal_apply, smul_eq_mul]
/-- Over any field `k`, no nonzero square-zero matrix $N^2 = 0$ satisfies `IsSemisimpleMat3`. -/
theorem not_isSemisimpleMat3_of_sq_eq_zero {k : Type*} [Field k]
    {N : Matrix (Fin 3) (Fin 3) k} (hN0 : N ≠ 0) (hN2 : N * N = 0) : ¬ IsSemisimpleMat3 N := by
  rintro ⟨P, d, hPd⟩
  have hdiag_sq : Matrix.diagonal d * Matrix.diagonal d = 0 := by
    calc
      Matrix.diagonal d * Matrix.diagonal d = P.val * N * (P.inv * P.val) * N * P.inv := by
        rw [← hPd]
        simp [Matrix.mul_assoc]
      _ = P.val * (N * N) * P.inv := by rw [P.inv_val, Matrix.mul_one, Matrix.mul_assoc P.val N N]
      _ = 0 := by rw [hN2, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.diagonal_mul_diagonal] at hdiag_sq
  have hd0 : Matrix.diagonal d = 0 := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hi := congrFun (congrFun hdiag_sq i) i
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, mul_self_eq_zero] at hi
      simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hd0] at hPd
  refine hN0 ?_
  calc
    N = (P.inv * P.val) * N * (P.inv * P.val) := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]
    _ = P.inv * (P.val * N * P.inv) * P.val := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hPd, Matrix.mul_zero, Matrix.zero_mul]
/-- $R$-linear span in $M_3(R)$ of all semisimple elements belonging to $H \le \mathrm{GL}_3(R)$. -/
def semisimpleSpan {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (Matrix (Fin 3) (Fin 3) R) :=
  Submodule.span R {A : Matrix (Fin 3) (Fin 3) R | ∃ g ∈ H, g.val = A ∧ IsSemisimpleMat3 A}
/-- Generator membership and scalar-span inclusion `span R {1} ≤ semisimpleSpan H`. -/
theorem mem_and_one_le_semisimpleSpan {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) :
    (∀ {g : GeneralLinearGroup (Fin 3) R}, g ∈ H → IsSemisimpleMat3 g.val →
      g.val ∈ semisimpleSpan H) ∧
      Submodule.span R {(1 : Matrix (Fin 3) (Fin 3) R)} ≤ semisimpleSpan H := by
  refine ⟨fun hg hss ↦ Submodule.subset_span ⟨_, hg, rfl, hss⟩, ?_⟩
  rw [Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span ⟨1, H.one_mem, rfl, (isSemisimpleMat3_diag_one_conj R).2.1⟩
/-- **Thorne Lemma 2.4 / Theorem A.9(iii) Scalar-Centralizer Semisimple Spanning**. -/
theorem centralizer_le_semisimpleSpan_of_scalar {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} (hscal : HasScalarCentralizer3 H) :
    centralizerSubspace H ≤ semisimpleSpan H :=
  hscal.symm ▸ (mem_and_one_le_semisimpleSpan H).2

/-! ### 3. Concrete 1-Cocycles, Dual Invariants, Trace Duality, and Thorne's Adequacy Axioms -/

/-- Trivial-action 1-cocycle predicate $Z^1(H, R) = \mathrm{Hom}_{\mathrm{grp}}(H, (R, +))$. -/
def IsTrivialCocycle {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (φ : H → R) : Prop :=
  ∀ g₁ g₂ : H, φ (g₁ * g₂) = φ g₁ + φ g₂
/-- Concrete $R$-submodule $Z^1(H, R) \le (H \to R)$ of additive group homomorphisms. -/
def trivialCocycleSubspace {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (H → R) :=
  LinearMap.ker (LinearMap.pi fun p : H × H ↦
    LinearMap.proj (R := R) (φ := fun _ : H ↦ R) (p.1 * p.2) -
      LinearMap.proj (R := R) (φ := fun _ : H ↦ R) p.1 -
      LinearMap.proj (R := R) (φ := fun _ : H ↦ R) p.2)
/-- Membership in `trivialCocycleSubspace H` coincides with `IsTrivialCocycle H`. -/
@[scoped simp] theorem mem_trivialCocycleSubspace {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {φ : H → R} :
    φ ∈ trivialCocycleSubspace H ↔ IsTrivialCocycle H φ := by
  rw [trivialCocycleSubspace, LinearMap.mem_ker, funext_iff]
  refine ⟨fun h g₁ g₂ ↦ ?_, fun h ⟨g₁, g₂⟩ ↦ ?_⟩
  · have hp := h (g₁, g₂)
    simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply, Pi.zero_apply] at hp
    linear_combination hp
  · simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply, Pi.zero_apply,
      h g₁ g₂]
    ring
/-- Zero cocycle, identity/inverse/power laws, and commutator vanishing for `IsTrivialCocycle`. -/
theorem trivialCocycle_zero_pow_comm {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) :
    IsTrivialCocycle H 0 ∧
      ∀ {φ : H → R}, IsTrivialCocycle H φ →
        φ 1 = 0 ∧ (∀ g : H, φ g⁻¹ = -φ g) ∧
          (∀ (g : H) (m : ℕ), φ (g ^ m) = (m : R) * φ g) ∧
          ∀ a b : H, φ (a * b * a⁻¹ * b⁻¹) = 0 := by
  refine ⟨fun _ _ ↦ by simp, fun {φ} hφ ↦ ?_⟩
  have h1 : φ 1 = 0 := by
    have h := one_mul (1 : H) ▸ hφ 1 1
    linear_combination -h
  have hinv : ∀ g : H, φ g⁻¹ = -φ g := fun g ↦ by
    have h := h1 ▸ inv_mul_cancel g ▸ hφ g⁻¹ g
    linear_combination -h
  have hpow : ∀ (g : H) (m : ℕ), φ (g ^ m) = (m : R) * φ g := fun g m ↦ by
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, h1]
    | succ n ih =>
      rw [pow_succ, hφ, ih, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨h1, hinv, hpow, fun a b ↦ ?_⟩
  rw [hφ, hφ, hφ, hinv a, hinv b]
  ring
/-- **Derived-Subgroup / Coprime Abelianization Vanishing of $H^1(H, R)$**. -/
theorem trivialCocycle_eq_zero_of_pow_comm {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {m : ℕ} (hm : IsUnit (m : R))
    (hpow : ∀ g : H, g ^ m ∈ commutator H) {φ : H → R} (hφ : IsTrivialCocycle H φ)
    (g : H) : φ g = 0 := by
  obtain ⟨h1, hinv, hpow_eq, hcomm⟩ := (trivialCocycle_zero_pow_comm H).2 hφ
  have hmem : ∀ x ∈ commutator H, φ x = 0 := fun x hx ↦ by
    rw [commutator_eq_closure] at hx
    refine Subgroup.closure_induction (fun y ⟨a, b, hy⟩ ↦ hy ▸ hcomm a b) h1
      (fun a b _ _ ha hb ↦ by rw [hφ a b, ha, hb, add_zero])
      (fun a _ ha ↦ by rw [hinv a, ha, neg_zero]) hx
  exact hm.mul_right_eq_zero.mp (hpow_eq g m ▸ hmem (g ^ m) (hpow g))
/-- Primal trace-zero $H$-invariants $H^0(H, \mathfrak{sl}_3(R)) = \mathfrak{sl}_3(R)^H$. -/
def adjZeroInvSubspace {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (traceZeroMat3 R) :=
  LinearMap.ker (LinearMap.pi fun g : H ↦ adjZero3 R g.1 - LinearMap.id)
/-- Element `X : traceZeroMat3 R` lies in `adjZeroInvSubspace H` iff `adjZero3 R g.1 X = X`. -/
@[scoped simp] theorem mem_adjZeroInvSubspace {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {X : traceZeroMat3 R} :
    X ∈ adjZeroInvSubspace H ↔ ∀ g : H, adjZero3 R g.1 X = X := by
  rw [adjZeroInvSubspace, LinearMap.mem_ker, funext_iff]
  simp [sub_eq_zero]
/-- When `IsUnit (3 : R)` and `HasScalarCentralizer3 H`, `adjZeroInvSubspace H = ⊥`. -/
theorem adjZeroInvSubspace_eq_bot_of_scalar {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} (h3 : IsUnit (3 : R))
    (hscal : HasScalarCentralizer3 H) : adjZeroInvSubspace H = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro X hX
  rw [mem_adjZeroInvSubspace] at hX
  have hcent : X.1 ∈ centralizerSubspace H := by
    rw [mem_centralizerSubspace]
    intro g hg
    have hmul := congrArg (fun M ↦ M * g.val) (congrArg Subtype.val (hX ⟨g, hg⟩))
    simpa only [coe_adjZero3_apply, Matrix.mul_assoc, g.inv_val, Matrix.mul_one] using hmul.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hscal ▸ hcent)
  have hsc : Matrix.scalar (Fin 3) c = X.1 := by
    rw [← hc]
    exact Matrix.ext fun i j ↦ by
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hc0 : c = 0 := (scalar_mem_traceZeroMat3_iff h3 c).mp (hsc.symm ▸ X.2)
  exact Subtype.ext (hsc.symm.trans (hc0.symm ▸ map_zero (Matrix.scalar (Fin 3))))
/-- Adjoint dual invariant predicate on $\mathfrak{sl}_3(R)^*$. -/
def IsAdjointDualInvariant {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (lf : traceZeroMat3 R →ₗ[R] R) : Prop :=
  ∀ (g : H) (X : traceZeroMat3 R), lf (adjZero3 R g.1 X) = lf X
/-- Submodule $H^0(H, \mathfrak{sl}_3(R)^*)$ of $H$-invariant linear forms on `traceZeroMat3 R`. -/
def adjDualInvSubspace {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (traceZeroMat3 R →ₗ[R] R) :=
  LinearMap.ker (LinearMap.pi fun g : H ↦ Module.Dual.transpose (adjZero3 R g.1) - LinearMap.id)
/-- Membership in `adjDualInvSubspace H` coincides with `IsAdjointDualInvariant H`. -/
@[scoped simp] theorem mem_adjDualInvSubspace {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {lf : traceZeroMat3 R →ₗ[R] R} :
    lf ∈ adjDualInvSubspace H ↔ IsAdjointDualInvariant H lf := by
  rw [adjDualInvSubspace, LinearMap.mem_ker, funext_iff]
  refine ⟨fun h g X ↦ LinearMap.congr_fun (sub_eq_zero.mp (h g)) X, fun h g ↦ ?_⟩
  rw [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply, Pi.zero_apply, sub_eq_zero]
  exact LinearMap.ext (h g)
private theorem single_eq_smul_one {R : Type*} [CommRing R] (i j : Fin 3) (a : R) :
    Matrix.single i j a = a • Matrix.single i j (1 : R) :=
  Matrix.ext fun r s ↦ by simp [Matrix.single_apply]
/-- **Trace-Duality Vanishing of $H^0(H, \mathfrak{sl}_3(R)^*)$**: when `IsUnit (3 : R)` and
`HasScalarCentralizer3 H`, every $H$-invariant linear form vanishes (`adjDualInvSubspace H = ⊥`). -/
theorem adjDualInvariant_eq_zero_of_scalar {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} (h3 : IsUnit (3 : R))
    (hscal : HasScalarCentralizer3 H) :
    (∀ {lf : traceZeroMat3 R →ₗ[R] R}, IsAdjointDualInvariant H lf → lf = 0) ∧
      adjDualInvSubspace H = ⊥ := by
  have hvan : ∀ {lf : traceZeroMat3 R →ₗ[R] R}, IsAdjointDualInvariant H lf → lf = 0 := by
    intro lf hlf
    let projSub : Matrix (Fin 3) (Fin 3) R →ₗ[R] traceZeroMat3 R :=
      { toFun := fun M ↦ ⟨traceZeroProj3 R h3 M, (traceZeroProj3_mem_and_self h3).1 M⟩
        map_add' := fun M N ↦ Subtype.ext (map_add (traceZeroProj3 R h3) M N)
        map_smul' := fun c M ↦ Subtype.ext (map_smul (traceZeroProj3 R h3) c M) }
    let extLf : Matrix (Fin 3) (Fin 3) R →ₗ[R] R := lf.comp projSub
    let Y : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦ extLf (Matrix.single j i 1)
    have hsingle_tr : ∀ (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3),
        Matrix.trace (A * Matrix.single j i 1) = A i j := fun A i j ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i
        (fun r _ hri ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hri.symm])
        (fun hi ↦ absurd (Finset.mem_univ _) hi),
        Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj.symm])
        (fun hj ↦ absurd (Finset.mem_univ _) hj)]
      simp
    have htr_rep : ∀ M : Matrix (Fin 3) (Fin 3) R, Matrix.trace (Y * M) = extLf M := fun M ↦ by
      conv_rhs => rw [Matrix.matrix_eq_sum_single M]
      simp only [map_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Y, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [single_eq_smul_one j i (M j i), map_smul, smul_eq_mul, mul_comm]
    have hYtr : Y ∈ traceZeroMat3 R := by
      rw [mem_traceZeroMat3, ← Matrix.mul_one Y, htr_rep 1]
      have hproj1 : projSub 1 = 0 := Subtype.ext (by simp [projSub, traceZeroProj3, h3.val_inv_mul])
      simp [extLf, hproj1]
    have hYinv : (⟨Y, hYtr⟩ : traceZeroMat3 R) ∈ adjZeroInvSubspace H := by
      rw [mem_adjZeroInvSubspace]
      refine fun g ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_
      let Eji : Matrix (Fin 3) (Fin 3) R := Matrix.single j i 1
      change (adjZero3 R g.1 ⟨Y, hYtr⟩).1 i j = Y i j
      rw [← hsingle_tr (adjZero3 R g.1 ⟨Y, hYtr⟩).1 i j, ← hsingle_tr Y i j, htr_rep]
      have hcyc : Matrix.trace ((g.1.val * Y * g.1.inv) * Eji) =
          Matrix.trace (Y * adjConj3 R g⁻¹.1 Eji) := by
        rw [adjConj3_apply, Matrix.mul_assoc (g.1.val * Y), Matrix.mul_assoc g.1.val Y,
          Matrix.trace_mul_comm g.1.val]
        simp [Matrix.mul_assoc]
      change Matrix.trace ((g.1.val * Y * g.1.inv) * Eji) = extLf Eji
      rw [hcyc, htr_rep]
      have hpeq : projSub (adjConj3 R g⁻¹.1 Eji) = adjZero3 R g⁻¹.1 (projSub Eji) :=
        Subtype.ext (traceZeroProj3_adjConj3 R h3 g⁻¹.1 Eji).1
      exact (congrArg lf hpeq).trans (hlf g⁻¹ (projSub Eji))
    rw [adjZeroInvSubspace_eq_bot_of_scalar h3 hscal, Submodule.mem_bot] at hYinv
    have hY0 : Y = 0 := congrArg Subtype.val hYinv
    refine LinearMap.ext fun X ↦ ?_
    have hXproj : projSub X.1 = X := Subtype.ext ((traceZeroProj3_mem_and_self h3).2 X.2)
    have hrepX := htr_rep X.1
    rw [hY0, Matrix.zero_mul, Matrix.trace_zero] at hrepX
    change lf X = 0
    exact hXproj ▸ hrepX.symm
  refine ⟨hvan, ?_⟩
  rw [Submodule.eq_bot_iff]
  exact fun lf hlf ↦ hvan (mem_adjDualInvSubspace.mp hlf)
/-- Inhomogeneous 1-cocycle predicate $c(g_1 g_2) = c(g_1) + \mathrm{Ad}^0(g_1) c(g_2)$. -/
def IsAdjointOneCocycle {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (c : H → traceZeroMat3 R) : Prop :=
  ∀ g₁ g₂ : H, c (g₁ * g₂) = c g₁ + adjZero3 R g₁.1 (c g₂)
/-- Concrete $R$-submodule $Z^1(H, \mathfrak{sl}_3(R)) \le (H \to \mathfrak{sl}_3(R))$. -/
def adjCocycleSubspace {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (H → traceZeroMat3 R) :=
  LinearMap.ker (LinearMap.pi fun p : H × H ↦
    LinearMap.proj (R := R) (φ := fun _ : H ↦ traceZeroMat3 R) (p.1 * p.2) -
      LinearMap.proj (R := R) (φ := fun _ : H ↦ traceZeroMat3 R) p.1 -
      (adjZero3 R p.1.1).comp (LinearMap.proj (R := R) (φ := fun _ : H ↦ traceZeroMat3 R) p.2))
/-- Membership in `adjCocycleSubspace H` coincides with `IsAdjointOneCocycle H`. -/
@[scoped simp] theorem mem_adjCocycleSubspace {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} {c : H → traceZeroMat3 R} :
    c ∈ adjCocycleSubspace H ↔ IsAdjointOneCocycle H c := by
  rw [adjCocycleSubspace, LinearMap.mem_ker, funext_iff]
  refine ⟨fun h g₁ g₂ ↦ ?_, fun h ⟨g₁, g₂⟩ ↦ ?_⟩
  · have hp := h (g₁, g₂)
    simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, Pi.zero_apply, sub_eq_zero] at hp
    rw [sub_eq_iff_eq_add, add_comm] at hp
    exact hp
  · simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, Pi.zero_apply, h g₁ g₂]
    abel
/-- Principal derivation / 1-coboundary `g ↦ Ad⁰(g) X - X` attached to `X : traceZeroMat3 R`. -/
def adjCoboundaryOf {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (X : traceZeroMat3 R) (g : H) :
    traceZeroMat3 R := adjZero3 R g.1 X - X
/-- Evaluation of `adjCoboundaryOf H X` at `g : H`. -/
@[scoped simp] theorem adjCoboundaryOf_apply {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (X : traceZeroMat3 R) (g : H) :
    adjCoboundaryOf H X g = adjZero3 R g.1 X - X := rfl
/-- Every principal derivation `adjCoboundaryOf H X` satisfies `IsAdjointOneCocycle`. -/
theorem isAdjointOneCocycle_coboundary {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (X : traceZeroMat3 R) :
    IsAdjointOneCocycle H (adjCoboundaryOf H X) ∧ adjCoboundaryOf H X 1 = 0 := by
  refine ⟨fun g₁ g₂ ↦ ?_, by simp [adjCoboundaryOf, (adjZero3_one_and_mul R).1]⟩
  simp only [adjCoboundaryOf_apply, Subgroup.coe_mul, (adjZero3_one_and_mul R).2,
    LinearMap.comp_apply, map_sub]
  abel
/-- Adjoint 1-coboundary predicate $B^1(H, \mathfrak{sl}_3(R))$: `c = adjCoboundaryOf H X`. -/
def IsAdjointOneCoboundary {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (c : H → traceZeroMat3 R) : Prop :=
  ∃ X : traceZeroMat3 R, c = adjCoboundaryOf H X
/-- Every `adjCoboundaryOf H X` and `0` satisfy `IsAdjointOneCoboundary`. -/
theorem isAdjointOneCoboundary_coboundary {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) (X : traceZeroMat3 R) :
    IsAdjointOneCoboundary H (adjCoboundaryOf H X) ∧ IsAdjointOneCoboundary H 0 :=
  ⟨⟨X, rfl⟩, ⟨0, funext fun _ ↦ by simp [adjCoboundaryOf]⟩⟩
/-- Concrete $R$-submodule $B^1(H, \mathfrak{sl}_3(R)) \le (H \to \mathfrak{sl}_3(R))$. -/
def adjCoboundarySubspace {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Submodule R (H → traceZeroMat3 R) :=
  LinearMap.range (LinearMap.pi fun g : H ↦ adjZero3 R g.1 - LinearMap.id)
/-- Membership in `adjCoboundarySubspace H` and inclusion into `adjCocycleSubspace H`. -/
theorem adjCoboundarySubspace_le_cocycle {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) :
    (∀ c : H → traceZeroMat3 R, c ∈ adjCoboundarySubspace H ↔ IsAdjointOneCoboundary H c) ∧
      adjCoboundarySubspace H ≤ adjCocycleSubspace H := by
  have hmem : ∀ c : H → traceZeroMat3 R,
      c ∈ adjCoboundarySubspace H ↔ IsAdjointOneCoboundary H c := fun c ↦ by
    rw [adjCoboundarySubspace, LinearMap.mem_range]
    exact ⟨fun ⟨X, hX⟩ ↦ ⟨X, hX.symm⟩, fun ⟨X, hX⟩ ↦ ⟨X, hX.symm⟩⟩
  refine ⟨hmem, fun c hc ↦ ?_⟩
  obtain ⟨X, rfl⟩ := (hmem c).mp hc
  exact mem_adjCocycleSubspace.mpr (isAdjointOneCocycle_coboundary H X).1
/-- **Thorne's Adequacy Axioms (`Definition 2.3`, J. Inst. Math. Jussieu 11, 2012)**. -/
def IsThorneAdequateSubgroup {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) : Prop :=
  (∀ φ : H → R, IsTrivialCocycle H φ → ∀ g : H, φ g = 0) ∧
    (∀ lf : traceZeroMat3 R →ₗ[R] R, IsAdjointDualInvariant H lf → lf = 0) ∧
    (∀ c : H → traceZeroMat3 R, IsAdjointOneCocycle H c → IsAdjointOneCoboundary H c) ∧
    centralizerSubspace H ≤ semisimpleSpan H
/-- Component projections for `IsThorneAdequateSubgroup H`. -/
theorem adequate_projections {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} (hH : IsThorneAdequateSubgroup H) :
    (∀ {φ : H → R}, IsTrivialCocycle H φ → ∀ g : H, φ g = 0) ∧
      (∀ {lf : traceZeroMat3 R →ₗ[R] R}, IsAdjointDualInvariant H lf → lf = 0) ∧
      (∀ {c : H → traceZeroMat3 R}, IsAdjointOneCocycle H c → IsAdjointOneCoboundary H c) ∧
      centralizerSubspace H ≤ semisimpleSpan H :=
  ⟨fun hφ ↦ hH.1 _ hφ, fun hlf ↦ hH.2.1 _ hlf, fun hc ↦ hH.2.2.1 _ hc, hH.2.2.2⟩

/-! ### 4. Guralnick Threshold (`l > 2d - 2 = 4`) and Coprime Maschke Averaging -/

/-- Guarded Guralnick complete-reducibility prime threshold $2d - 2$ (`1 ≤ d`). -/
def guralnickBound (d : ℕ) (hd : 1 ≤ d) : ℕ := (⟨d, hd⟩ : {n : ℕ // 1 ≤ n}).1 * 2 - 2
/-- For $d = 3$ ($\mathrm{GL}_3$), Guralnick's threshold equals `4`. -/
@[scoped simp] theorem guralnickBound_three : guralnickBound 3 (by decide) = 4 := rfl
/-- Every prime $\ell \ge 7$ exceeds Guralnick's $\mathrm{GL}_3$ bound $2 \cdot 3 - 2 = 4$. -/
theorem guralnickBound_lt_of_seven_le {l : ℕ} (hl : 7 ≤ l) : guralnickBound 3 (by decide) < l := by
  rw [guralnickBound_three]
  omega
/-- For any prime $\ell \ge 7$, `(2 : ZMod l) ≠ 0` and `(3 : ZMod l) ≠ 0`. -/
theorem two_and_three_ne_zero_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    (2 : ZMod l) ≠ 0 ∧ (3 : ZMod l) ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast h0))
    omega
  · have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 l).mp (by exact_mod_cast h0))
    omega
/-- For any prime $\ell \ge 7$, `3`, `27`, and $3|(\mathbb{Z}/\ell\mathbb{Z})^\times|^3$ are units
in `ZMod l`. -/
theorem isUnit_three_and_monomial_order_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    IsUnit (3 : ZMod l) ∧ IsUnit (27 : ZMod l) ∧
      IsUnit ((3 * (Fintype.card (ZMod l)ˣ) ^ 3 : ℕ) : ZMod l) := by
  have h3u : IsUnit (3 : ZMod l) := (two_and_three_ne_zero_zmod hl).2.isUnit
  have h27 : (27 : ZMod l) = (3 : ZMod l) ^ 3 := by norm_num
  have hcard : Fintype.card (ZMod l)ˣ = l - 1 := by
    rw [@ZMod.card_units_eq_totient l ⟨by omega⟩, Nat.totient_prime Fact.out]
  have hsub : ((l - 1 : ℕ) : ZMod l) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), ZMod.natCast_self, Nat.cast_one, zero_sub]
  refine ⟨h3u, h27 ▸ h3u.pow 3, ?_⟩
  rw [hcard]
  push_cast
  rw [hsub]
  have hneg : (3 : ZMod l) * (-1 : ZMod l) ^ 3 = -(3 : ZMod l) := by ring
  exact hneg ▸ h3u.neg
/-- **Coprime Averaging Vanishing of $H^1(H, R)$**. -/
theorem trivialCocycle_eq_zero_of_isUnit_card {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} [Fintype H]
    (hcard : IsUnit (Fintype.card H : R)) :
    (∀ φ : H → R, IsTrivialCocycle H φ → ∀ g : H, φ g = 0) ∧
      trivialCocycleSubspace H = ⊥ := by
  have hall : ∀ φ : H → R, IsTrivialCocycle H φ → ∀ g : H, φ g = 0 := fun φ hφ g ↦ by
    have hbij : (∑ h : H, φ (g * h)) = ∑ h : H, φ h :=
      Fintype.sum_equiv (Equiv.mulLeft g) (fun h ↦ φ (g * h)) (fun h ↦ φ h) (fun _ ↦ rfl)
    have hpoint : ∀ h : H, φ (g * h) = φ g + φ h := fun h ↦ hφ g h
    have hexp : (∑ h : H, φ (g * h)) = (Fintype.card H : R) * φ g + ∑ h : H, φ h := by
      simp only [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hcard.mul_right_eq_zero.mp (by linear_combination hexp.symm.trans hbij)
  refine ⟨hall, ?_⟩
  rw [Submodule.eq_bot_iff]
  exact fun φ hφ ↦ funext (hall φ (mem_trivialCocycleSubspace.mp hφ))
/-- Explicit Maschke–Schur–Zassenhaus normalized cocycle average
$X = -|H|^{-1} \sum_{h \in H} c(h) \in \mathfrak{sl}_3(R)$. -/
noncomputable def maschkeAvgTraceZero {R : Type*} [CommRing R]
    (H : Subgroup (GeneralLinearGroup (Fin 3) R)) [Fintype H]
    (hcard : IsUnit (Fintype.card H : R)) (c : H → traceZeroMat3 R) : traceZeroMat3 R :=
  -(((hcard.unit⁻¹ : Rˣ) : R) • ∑ h : H, c h)
/-- **Coprime Maschke–Schur–Zassenhaus Averaging Theorem for $Z^1(H, \mathfrak{sl}_3(R))$**. -/
theorem adjCocycle_eq_coboundary_maschkeAvg {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} [Fintype H]
    (hcard : IsUnit (Fintype.card H : R)) {c : H → traceZeroMat3 R}
    (hc : IsAdjointOneCocycle H c) (g : H) :
    adjCoboundaryOf H (maschkeAvgTraceZero H hcard c) g = c g := by
  have hbij : (∑ h : H, c (g * h)) = ∑ h : H, c h :=
    Fintype.sum_equiv (Equiv.mulLeft g) (fun h ↦ c (g * h)) (fun h ↦ c h) (fun _ ↦ rfl)
  have hnsmul : Fintype.card H • c g = (Fintype.card H : R) • c g :=
    (Nat.cast_smul_eq_nsmul R (Fintype.card H) (c g)).symm
  have hterm : ∀ h : H, adjZero3 R g.1 (c h) = c (g * h) - c g := fun h ↦ by
    rw [hc g h]
    abel
  have hact : adjZero3 R g.1 (∑ h : H, c h) = (∑ h : H, c h) - (Fintype.card H : R) • c g := by
    rw [map_sum]
    simp only [hterm, Finset.sum_sub_distrib, hbij, Finset.sum_const, Finset.card_univ, hnsmul]
  simp only [adjCoboundaryOf_apply, maschkeAvgTraceZero, map_neg, map_smul, hact, smul_sub,
    smul_smul, hcard.val_inv_mul, one_smul]
  abel
/-- Equality $Z^1(H, \mathfrak{sl}_3(R)) = B^1(H, \mathfrak{sl}_3(R))$ for invertible $|H|$. -/
theorem adjCocycle_isCoboundary_of_isUnit_card {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} [Fintype H]
    (hcard : IsUnit (Fintype.card H : R)) :
    (∀ c : H → traceZeroMat3 R, IsAdjointOneCocycle H c → IsAdjointOneCoboundary H c) ∧
      adjCocycleSubspace H = adjCoboundarySubspace H := by
  have hall : ∀ c : H → traceZeroMat3 R, IsAdjointOneCocycle H c → IsAdjointOneCoboundary H c :=
    fun c hc ↦ ⟨maschkeAvgTraceZero H hcard c,
      funext fun g ↦ (adjCocycle_eq_coboundary_maschkeAvg hcard hc g).symm⟩
  refine ⟨hall, le_antisymm (fun c hc ↦ ?_) (adjCoboundarySubspace_le_cocycle H).2⟩
  exact ((adjCoboundarySubspace_le_cocycle H).1 c).mpr (hall c (mem_adjCocycleSubspace.mp hc))
/-- **Master Coprime Schur-Irreducible Adequacy Theorem**. -/
theorem isThorneAdequate_of_scalar_and_isUnit_card {R : Type*} [CommRing R]
    {H : Subgroup (GeneralLinearGroup (Fin 3) R)} [Fintype H]
    (h3 : IsUnit (3 : R)) (hscal : HasScalarCentralizer3 H)
    (hcard : IsUnit (Fintype.card H : R)) : IsThorneAdequateSubgroup H :=
  ⟨(trivialCocycle_eq_zero_of_isUnit_card hcard).1,
    fun _ hlf ↦ (adjDualInvariant_eq_zero_of_scalar h3 hscal).1 hlf,
    (adjCocycle_isCoboundary_of_isUnit_card hcard).1,
    centralizer_le_semisimpleSpan_of_scalar hscal⟩

/-! ### 5. Alternating-Monomial and Weyl–Heisenberg Subgroups in $\mathrm{GL}_3$ -/

/-- Concrete alternating-monomial Weyl–torus subgroup $T(R) \rtimes A_3 \le \mathrm{GL}_3(R)$. -/
def monomialAltSubgroup (R : Type*) [CommRing R] : Subgroup (GeneralLinearGroup (Fin 3) R) :=
  have h1 : monomialAltElem R (fun _ ↦ 1, 0) = 1 := by
    exact Units.ext ((monomialAltElem_zero_diag R _).1.trans Matrix.diagonal_one)
  ⟨⟨⟨{g | ∃ p : (Fin 3 → Rˣ) × Fin 3, monomialAltElem R p = g}, fun {_ _} ↦ by
      rintro ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨_, (monomialAltElem_mul R p q).symm⟩⟩, ⟨(fun _ ↦ 1, 0), h1⟩⟩, fun {_} ↦ by
    rintro ⟨p, rfl⟩
    refine ⟨(fun r ↦ (p.1 (r - p.2))⁻¹, -p.2), (inv_eq_of_mul_eq_one_right ?_).symm⟩
    rw [monomialAltElem_mul R, ← h1]
    exact congrArg (monomialAltElem R) (Prod.ext (funext fun r ↦ by simp) (add_neg_cancel p.2))⟩
/-- Canonical finite enumeration of `monomialAltSubgroup R`. -/
scoped instance instFintypeMonomialAlt {R : Type*} [CommRing R] [DecidableEq R] [Fintype Rˣ] :
    Fintype (monomialAltSubgroup R) :=
  Fintype.ofSurjective
    (fun p : (Fin 3 → Rˣ) × Fin 3 ↦ (⟨monomialAltElem R p, ⟨p, rfl⟩⟩ : monomialAltSubgroup R))
    (fun ⟨_, ⟨p, hp⟩⟩ ↦ ⟨p, Subtype.ext hp⟩)
private theorem monomialAltElem_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (monomialAltElem R) := by
  intro p q hpq
  have hv := congrArg (fun u : GeneralLinearGroup (Fin 3) R ↦ u.val) hpq
  have hb : p.2 = q.2 := by
    by_contra hbq
    have h0 := congrFun (congrFun hv 0) p.2
    simp only [monomialAltElem, Matrix.of_apply, zero_add, ↓reduceIte, hbq] at h0
    exact (p.1 0).ne_zero h0
  refine Prod.ext (funext fun r ↦ Units.ext ?_) hb
  simpa [monomialAltElem, hb] using congrFun (congrFun hv r) (r + p.2)
/-- Exact cardinality $|T(R) \rtimes A_3| = 3 \cdot |R^\times|^3$ of `monomialAltSubgroup R`. -/
theorem card_monomialAltSubgroup (R : Type*) [CommRing R] [Nontrivial R] [DecidableEq R]
    [Fintype Rˣ] : Fintype.card (monomialAltSubgroup R) = 3 * (Fintype.card Rˣ) ^ 3 := by
  let f : (Fin 3 → Rˣ) × Fin 3 → monomialAltSubgroup R := fun p ↦ ⟨monomialAltElem R p, ⟨p, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun p q hpq ↦ monomialAltElem_injective R (congrArg Subtype.val hpq),
      fun ⟨_, ⟨p, rfl⟩⟩ ↦ ⟨p, rfl⟩⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring
/-- **Schur Irreducibility of `monomialAltSubgroup (ZMod l)`** for every prime $7 \le \ell$. -/
theorem hasScalarCentralizer3_monomialAlt_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    HasScalarCentralizer3 (monomialAltSubgroup (ZMod l)) := by
  obtain ⟨h20, h30⟩ := two_and_three_ne_zero_zmod hl
  let uReg : Fin 3 → (ZMod l)ˣ := ![1, Units.mk0 2 h20, Units.mk0 3 h30]
  refine hasScalarCentralizer3_of_diag_and_shift ⟨(uReg, 0), rfl⟩
    (monomialAltElem_zero_diag (ZMod l) uReg).1 (fun i j hij x hx ↦ ?_) ⟨(fun _ ↦ 1, 1), rfl⟩
  have hne : (uReg j : ZMod l) - (uReg i : ZMod l) ≠ 0 := by
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · norm_num [uReg]
      · simpa [uReg, (by norm_num : (3 : ZMod l) - 1 = 2)] using h20
    · fin_cases j
      · norm_num [uReg]
      · exact absurd rfl hij
      · norm_num [uReg]
    · fin_cases j
      · exact fun h13 : (1 : ZMod l) - 3 = 0 ↦ h20 (by linear_combination -h13)
      · norm_num [uReg]
      · exact absurd rfl hij
  exact (mul_eq_zero.mp hx).resolve_left hne
/-- **Guralnick–Herzig–Taylor–Thorne Unconditional Monomial Adequacy Theorem for $\mathrm{GL}_3$**
(J. Thorne 2012, *J. Inst. Math. Jussieu* 11, Thm. 2.20 & Appendix A Thm. A.9). -/
theorem thorne_adequacy_monomial_gl3 {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    IsThorneAdequateSubgroup (monomialAltSubgroup (ZMod l)) := by
  obtain ⟨h3u, _, hmon⟩ := isUnit_three_and_monomial_order_zmod hl
  exact isThorneAdequate_of_scalar_and_isUnit_card h3u
    (hasScalarCentralizer3_monomialAlt_zmod hl)
    ((card_monomialAltSubgroup (ZMod l)).symm ▸ hmon)
/-- Primitive cube root of unity predicate: $\omega \neq 1$ and $1 + \omega + \omega^2 = 0$. -/
def IsPrimCubeRoot {R : Type*} [CommRing R] (ω : R) : Prop := ω ≠ 1 ∧ 1 + ω + ω ^ 2 = 0
/-- Cube and cyclotomic-discriminant identities $\omega^3 = 1$ and $(1 - \omega)(2 + \omega) = 3$.
-/
theorem primCubeRoot_cube_and_disc {R : Type*} [CommRing R] {ω : R} (hω : IsPrimCubeRoot ω) :
    ω ^ 3 = 1 ∧ (1 - ω) * (2 + ω) = 3 := by
  have hfac : ω ^ 3 - 1 = (ω - 1) * (1 + ω + ω ^ 2) := by ring
  exact ⟨sub_eq_zero.mp (by rw [hfac, hω.2, mul_zero]), by linear_combination -hω.2⟩
private theorem primCubeRoot_pow_zmod3_add {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrimCubeRoot ω) (i j : ZMod 3) : ω ^ i.val * ω ^ j.val = ω ^ (i + j).val := by
  rw [← pow_add, ← Nat.div_add_mod (i.val + j.val) 3, pow_add, pow_mul,
    (primCubeRoot_cube_and_disc hω).1, one_pow, one_mul, ZMod.val_add]
private theorem primCubeRoot_pow_zmod3_neg_mul {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrimCubeRoot ω) (i : ZMod 3) : ω ^ i.val * ω ^ (-i).val = 1 := by
  rw [primCubeRoot_pow_zmod3_add hω i (-i), add_neg_cancel, ZMod.val_zero, pow_zero]
private theorem eq_zero_of_primCubeRoot_pow_sub_mul {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrimCubeRoot ω) (h3 : IsUnit (3 : R)) {i j : ZMod 3} (hij : i ≠ j) {x : R}
    (hx : (ω ^ i.val - ω ^ j.val) * x = 0) : x = 0 := by
  have hsub : (ω ^ (i - j).val - 1) * x = 0 := by
    calc
      (ω ^ (i - j).val - 1) * x
        = (ω ^ i.val * ω ^ (-j).val - ω ^ j.val * ω ^ (-j).val) * x := by
          rw [sub_eq_add_neg i j, ← primCubeRoot_pow_zmod3_add hω i (-j),
            primCubeRoot_pow_zmod3_neg_mul hω j]
      _ = ω ^ (-j).val * ((ω ^ i.val - ω ^ j.val) * x) := by ring
      _ = 0 := by rw [hx, mul_zero]
  have hk : i - j ≠ 0 := sub_ne_zero.mpr hij
  generalize i - j = k at hsub hk
  fin_cases k
  · exact absurd rfl hk
  · change (ω ^ 1 - 1) * x = 0 at hsub
    exact h3.mul_right_eq_zero.mp (by linear_combination -(2 + ω) * hsub + x * hω.2)
  · change (ω ^ 2 - 1) * x = 0 at hsub
    exact h3.mul_right_eq_zero.mp (by linear_combination (ω - 1) * hsub - (ω - 2) * x * hω.2)
private theorem fin3_add_cast_zmod3 (r b : Fin 3) :
    (((r + b).val : ℕ) : ZMod 3) = (r.val : ZMod 3) + (b.val : ZMod 3) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
private theorem sum_primCubeRoot_zmod3 {R : Type*} [CommRing R] {ω : R} (hω : IsPrimCubeRoot ω)
    (k : ZMod 3) : (∑ s : Fin 3, ω ^ (k * (s.val : ZMod 3)).val) = if k = 0 then 3 else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases k
  · change ω ^ 0 + ω ^ 0 + ω ^ 0 = if (0 : ZMod 3) = 0 then 3 else 0
    norm_num
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    change ω ^ 0 + ω ^ 1 + ω ^ 2 = if (1 : ZMod 3) = 0 then 3 else 0
    simpa [h10] using hω.2
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    change ω ^ 0 + ω ^ 2 + ω ^ 1 = if (2 : ZMod 3) = 0 then 3 else 0
    simp only [h20, ↓reduceIte, pow_zero, pow_one]
    linear_combination hω.2
/-- Regular diagonal clock matrix $\mathrm{diag}(1, \omega, \omega^2) \in M_3(R)$. -/
def clockMat3 {R : Type*} [CommRing R] (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal fun i : Fin 3 ↦ ω ^ (i.val : ZMod 3).val
/-- When `IsPrimCubeRoot ω`, `clockMat3 ω` has trace $1 + \omega + \omega^2 = 0$. -/
theorem clockMat3_mem_traceZeroMat3 {R : Type*} [CommRing R] {ω : R} (hω : IsPrimCubeRoot ω) :
    clockMat3 ω ∈ traceZeroMat3 R := by
  rw [mem_traceZeroMat3, clockMat3, Matrix.trace_diagonal, Fin.sum_univ_three]
  change ω ^ 0 + ω ^ 1 + ω ^ 2 = 0
  simpa [pow_zero, pow_one] using hω.2
/-- Invertible $3 \times 3$ discrete Fourier–Vandermonde element $F_{r, s} = \omega^{r s}$. -/
noncomputable def fourierGL3 {R : Type*} [CommRing R] (ω : R) (hω : IsPrimCubeRoot ω)
    (h3 : IsUnit (3 : R)) : GeneralLinearGroup (Fin 3) R :=
  let F := Matrix.of fun r s : Fin 3 ↦ ω ^ ((r.val : ZMod 3) * (s.val : ZMod 3)).val
  let G := ((h3.unit⁻¹ : Rˣ) : R) •
    Matrix.of fun r s : Fin 3 ↦ ω ^ (-((r.val : ZMod 3) * (s.val : ZMod 3))).val
  have hFG : F * G = 1 := Matrix.ext fun i j ↦ by
    simp only [F, G, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply]
    have hpull : (∑ s : Fin 3, ω ^ ((i.val : ZMod 3) * (s.val : ZMod 3)).val *
        (((h3.unit⁻¹ : Rˣ) : R) * ω ^ (-((s.val : ZMod 3) * (j.val : ZMod 3))).val)) =
        ((h3.unit⁻¹ : Rˣ) : R) *
          ∑ s : Fin 3, ω ^ (((i.val : ZMod 3) - (j.val : ZMod 3)) * (s.val : ZMod 3)).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, mul_comm (ω ^ ((i.val : ZMod 3) * (s.val : ZMod 3)).val), mul_assoc,
        primCubeRoot_pow_zmod3_add hω]
      congr 3
      ring
    rw [hpull, sum_primCubeRoot_zmod3 hω ((i.val : ZMod 3) - (j.val : ZMod 3))]
    by_cases hij : i = j
    · subst hij
      simp [sub_self, h3.val_inv_mul]
    · have hne : (i.val : ZMod 3) - (j.val : ZMod 3) ≠ 0 := sub_ne_zero.mpr fun heq ↦ hij (Fin.ext
        (by rw [← ZMod.val_natCast_of_lt i.isLt, ← ZMod.val_natCast_of_lt j.isLt, heq]))
      simp [hij, hne]
  have hFt : F.transpose = F := Matrix.ext fun i j ↦ by simp [F, mul_comm]
  have hGt : G.transpose = G := Matrix.ext fun i j ↦ by simp [G, mul_comm]
  ⟨F, G, hFG, by rw [← hGt, ← hFt, ← Matrix.transpose_mul, hFG, Matrix.transpose_one]⟩
/-- Discrete Fourier diagonalization `F⁻¹ S F = clockMat3 ω` and semisimplicity of `shiftMat3 R`. -/
theorem fourierGL3_conj_and_semisimple_shift {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrimCubeRoot ω) (h3 : IsUnit (3 : R)) :
    (fourierGL3 ω hω h3).inv * shiftMat3 R * (fourierGL3 ω hω h3).val = clockMat3 ω ∧
      IsSemisimpleMat3 (shiftMat3 R) ∧ IsSemisimpleMat3 (shiftMat3 R * shiftMat3 R) := by
  let F := fourierGL3 ω hω h3
  have hSF : shiftMat3 R * F.val = F.val * clockMat3 ω := Matrix.ext fun r s ↦ by
    rw [clockMat3, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [shiftMat3, F, fourierGL3, Matrix.of_apply]
    rw [Finset.sum_eq_single (r + 1) (fun x _ hxr ↦ by simp [hxr])
      (fun hr ↦ absurd (Finset.mem_univ _) hr)]
    simp only [↓reduceIte, one_mul, primCubeRoot_pow_zmod3_add hω]
    apply congrArg (fun z : ZMod 3 ↦ ω ^ z.val)
    have hr1 := fin3_add_cast_zmod3 r 1
    simp only [Fin.val_one, Nat.cast_one] at hr1
    rw [hr1]
    ring
  have hconj1 : F.inv * shiftMat3 R * F.val = clockMat3 ω := by
    rw [Matrix.mul_assoc, hSF, ← Matrix.mul_assoc, F.inv_val, Matrix.one_mul]
  have hss1 : IsSemisimpleMat3 (shiftMat3 R) :=
    ⟨F⁻¹, fun s : Fin 3 ↦ ω ^ (s.val : ZMod 3).val, hconj1⟩
  exact ⟨hconj1, hss1, (isSemisimpleMat3_diag_one_conj R).2.2.1 hss1⟩
/-- Explicit 27-element Weyl–Heisenberg parametrization $M(a, b, c) \in \mathrm{GL}_3(R)$. -/
def heisenbergElem {R : Type*} [CommRing R] (ω : R) (hω : IsPrimCubeRoot ω)
    (p : ZMod 3 × Fin 3 × ZMod 3) : GeneralLinearGroup (Fin 3) R :=
  monomialAltElem R (fun r ↦ ⟨ω ^ (p.2.2 + p.1 * (r.val : ZMod 3)).val,
    ω ^ (-(p.2.2 + p.1 * (r.val : ZMod 3))).val, by exact primCubeRoot_pow_zmod3_neg_mul hω _,
    by exact (mul_comm _ _).trans (primCubeRoot_pow_zmod3_neg_mul hω _)⟩, p.2.1)
/-- Weyl–Heisenberg multiplication law in `GeneralLinearGroup (Fin 3) R`. -/
theorem heisenbergElem_mul {R : Type*} [CommRing R] {ω : R} (hω : IsPrimCubeRoot ω)
    (p q : ZMod 3 × Fin 3 × ZMod 3) :
    heisenbergElem ω hω p * heisenbergElem ω hω q =
      heisenbergElem ω hω
        (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + q.1 * (p.2.1.val : ZMod 3)) := by
  rw [heisenbergElem, heisenbergElem, monomialAltElem_mul, heisenbergElem]
  refine congrArg (monomialAltElem R) (Prod.ext (funext fun r ↦ Units.ext ?_) rfl)
  simp only [Units.val_mul, primCubeRoot_pow_zmod3_add hω, fin3_add_cast_zmod3]
  congr 2
  ring
/-- Concrete 27-element Weyl–Heisenberg subgroup $H_\omega \le \mathrm{GL}_3(R)$. -/
def heisenbergSubgroup {R : Type*} [CommRing R] (ω : R) (hω : IsPrimCubeRoot ω) :
    Subgroup (GeneralLinearGroup (Fin 3) R) :=
  have h1 : heisenbergElem ω hω (0, 0, 0) = 1 := by
    exact Units.ext ((monomialAltElem_zero_diag R _).1.trans (by simp [Matrix.diagonal_one]))
  ⟨⟨⟨{g | ∃ p : ZMod 3 × Fin 3 × ZMod 3, heisenbergElem ω hω p = g}, fun {_ _} ↦ by
      rintro ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨_, (heisenbergElem_mul hω p q).symm⟩⟩, ⟨(0, 0, 0), h1⟩⟩, fun {_} ↦ by
    rintro ⟨p, rfl⟩
    refine ⟨(-p.1, -p.2.1, p.1 * (p.2.1.val : ZMod 3) - p.2.2),
      (inv_eq_of_mul_eq_one_right ?_).symm⟩
    rw [heisenbergElem_mul hω, ← h1]
    exact congrArg (heisenbergElem ω hω)
      (Prod.ext (add_neg_cancel p.1) (Prod.ext (add_neg_cancel p.2.1) (by ring)))⟩
/-- Canonical finite enumeration of `heisenbergSubgroup ω hω` when `DecidableEq R`. -/
scoped instance instFintypeHeisenberg {R : Type*} [CommRing R] [DecidableEq R]
    {ω : R} {hω : IsPrimCubeRoot ω} : Fintype (heisenbergSubgroup ω hω) :=
  Fintype.ofSurjective
    (fun p : ZMod 3 × Fin 3 × ZMod 3 ↦
      (⟨heisenbergElem ω hω p, ⟨p, rfl⟩⟩ : heisenbergSubgroup ω hω))
    (fun ⟨_, ⟨p, hp⟩⟩ ↦ ⟨p, Subtype.ext hp⟩)
/-- Injectivity of `heisenbergElem` and exact cardinality `27` of `heisenbergSubgroup`. -/
theorem card_heisenbergSubgroup {R : Type*} [CommRing R] [DecidableEq R]
    {ω : R} (hω : IsPrimCubeRoot ω) (h3 : IsUnit (3 : R)) :
    Function.Injective (heisenbergElem ω hω) ∧ Fintype.card (heisenbergSubgroup ω hω) = 27 := by
  have h1_ne_0 : (1 : R) ≠ 0 := fun h10 ↦ hω.1 (by rw [← mul_one ω, h10, mul_zero])
  have hnt : Nontrivial R := ⟨⟨1, 0, h1_ne_0⟩⟩
  have hpow_inj : ∀ i j : ZMod 3, ω ^ i.val = ω ^ j.val → i = j := fun i j hij_eq ↦ by
    by_contra hij
    have hsub : (ω ^ i.val - ω ^ j.val) * 1 = 0 := by rw [sub_eq_zero.mpr hij_eq, zero_mul]
    exact h1_ne_0 (eq_zero_of_primCubeRoot_pow_sub_mul hω h3 hij hsub)
  have hinj : Function.Injective (heisenbergElem ω hω) := fun p q hpq ↦ by
    have hm := @monomialAltElem_injective R _ hnt _ _ hpq
    have hu := congrFun (congrArg Prod.fst hm)
    have hc : p.2.2 = q.2.2 := hpow_inj _ _ (by
      simpa only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] using congrArg Units.val (hu 0))
    have ha : p.1 = q.1 := add_left_cancel (hpow_inj (q.2.2 + p.1) (q.2.2 + q.1) (by
      simpa only [Fin.val_one, Nat.cast_one, mul_one, hc] using congrArg Units.val (hu 1)))
    exact Prod.ext ha (Prod.ext (congrArg Prod.snd hm) hc)
  refine ⟨hinj, ?_⟩
  let f : ZMod 3 × Fin 3 × ZMod 3 → heisenbergSubgroup ω hω :=
    fun p ↦ ⟨heisenbergElem ω hω p, ⟨p, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun p q hpq ↦ hinj (congrArg Subtype.val hpq), fun ⟨_, ⟨p, rfl⟩⟩ ↦ ⟨p, rfl⟩⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_prod, ZMod.card 3,
    Fintype.card_fin]
/-- **Schur Irreducibility of `heisenbergSubgroup ω hω`** when `IsUnit (3 : R)`. -/
theorem hasScalarCentralizer3_heisenberg {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrimCubeRoot ω) (h3 : IsUnit (3 : R)) :
    HasScalarCentralizer3 (heisenbergSubgroup ω hω) := by
  have hd_val : (heisenbergElem ω hω (1, 0, 0)).val =
      Matrix.diagonal (fun i : Fin 3 ↦ ω ^ (i.val : ZMod 3).val) := by
    rw [heisenbergElem, (monomialAltElem_zero_diag R _).1]
    simp [zero_add, one_mul]
  have hS : shiftGL3 R ∈ heisenbergSubgroup ω hω := ⟨(0, 1, 0),
    Units.ext <| Matrix.ext fun i j ↦ by simp [heisenbergElem, shiftGL3, monomialAltElem]⟩
  refine hasScalarCentralizer3_of_diag_and_shift ⟨(1, 0, 0), rfl⟩ hd_val (fun i j hij x hx ↦ ?_) hS
  have hne : (j.val : ZMod 3) ≠ (i.val : ZMod 3) := fun heq ↦
    (Ne.symm hij) (Fin.ext (by
      rw [← ZMod.val_natCast_of_lt j.isLt, ← ZMod.val_natCast_of_lt i.isLt, heq]))
  exact eq_zero_of_primCubeRoot_pow_sub_mul hω h3 hne hx
/-- Every element of `heisenbergSubgroup ω hω` is semisimple when `IsUnit (3 : R)`. -/
theorem isSemisimpleMat3_heisenbergElem {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrimCubeRoot ω) (h3 : IsUnit (3 : R)) (p : ZMod 3 × Fin 3 × ZMod 3) :
    IsSemisimpleMat3 (heisenbergElem ω hω p).val := by
  obtain ⟨_, hss1, _⟩ := fourierGL3_conj_and_semisimple_shift hω h3
  have h3z : (3 : ZMod 3) = 0 := rfl
  have hb1 : ∀ a c : ZMod 3, IsSemisimpleMat3 (heisenbergElem ω hω (a, 1, c)).val := fun a c ↦ by
    let uP : Fin 3 → Rˣ := fun i ↦ ⟨ω ^ (![0, 0, 2 * a] i).val, ω ^ (-![0, 0, 2 * a] i).val,
      primCubeRoot_pow_zmod3_neg_mul hω _,
      (mul_comm _ _).trans (primCubeRoot_pow_zmod3_neg_mul hω _)⟩
    let P0 := monomialAltElem R (uP, 0)
    obtain ⟨hP0_val, hP0_inv⟩ := monomialAltElem_zero_diag R uP
    have hconj : (heisenbergElem ω hω (a, 1, c)).val =
        (ω ^ c.val) • adjConj3 R P0 (shiftMat3 R) := by
      ext r s
      rw [adjConj3_apply, hP0_val, hP0_inv]
      simp only [heisenbergElem, monomialAltElem, uP, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal, Matrix.diagonal_mul, shiftMat3, Matrix.of_apply]
      by_cases hrs : s = r + 1
      · subst hrs
        simp only [↓reduceIte, mul_one]
        change ω ^ (c + a * (r.val : ZMod 3)).val =
          ω ^ c.val * (ω ^ (![0, 0, 2 * a] r).val * ω ^ (-![0, 0, 2 * a] (r + 1)).val)
        simp only [primCubeRoot_pow_zmod3_add hω]
        apply congrArg (fun z : ZMod 3 ↦ ω ^ z.val)
        fin_cases r
        · change c + a * 0 = c + (0 + -0)
          ring
        · change c + a * 1 = c + (0 + -(2 * a))
          linear_combination a * h3z
        · change c + a * 2 = c + (2 * a + -0)
          ring
      · simp [hrs]
    exact hconj ▸ (isSemisimpleMat3_diag_one_conj R).2.2.2 (ω ^ c.val) P0 hss1
  obtain ⟨a, b, c⟩ := p
  fin_cases b
  · change IsSemisimpleMat3 (heisenbergElem ω hω (a, 0, c)).val
    rw [heisenbergElem, (monomialAltElem_zero_diag R _).1]
    exact (isSemisimpleMat3_diag_one_conj R).1 _
  · exact hb1 a c
  · change IsSemisimpleMat3 (heisenbergElem ω hω (a, 2, c)).val
    have hprod : heisenbergElem ω hω (0, 0, c - 2 * a) *
        (heisenbergElem ω hω (2 * a, 1, 0) * heisenbergElem ω hω (2 * a, 1, 0)) =
        heisenbergElem ω hω (a, 2, c) := by
      rw [heisenbergElem_mul hω (2 * a, 1, 0) (2 * a, 1, 0), heisenbergElem_mul hω]
      refine congrArg (heisenbergElem ω hω) (Prod.ext ?_ (Prod.ext rfl ?_))
      · dsimp only
        linear_combination a * h3z
      · simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
        ring
    have hsq_eq : (heisenbergElem ω hω (a, 2, c)).val =
        (ω ^ (c - 2 * a).val) • adjConj3 R 1
          ((heisenbergElem ω hω (2 * a, 1, 0)).val *
            (heisenbergElem ω hω (2 * a, 1, 0)).val) := by
      rw [(adjConj3_one_mul_trace R).1, LinearMap.id_apply, ← hprod, Units.val_mul, Units.val_mul,
        heisenbergElem, (monomialAltElem_zero_diag R _).1]
      exact Matrix.ext fun r s ↦ by simp [Matrix.diagonal_mul, zero_mul]
    rw [hsq_eq]
    exact (isSemisimpleMat3_diag_one_conj R).2.2.2 _ 1
      ((isSemisimpleMat3_diag_one_conj R).2.2.1 (hb1 (2 * a) 0))
/-- **Full 9-Dimensional Burnside Spanning & Adequacy for `heisenbergSubgroup ω hω`**. -/
theorem isThorneAdequate_and_span_heisenberg {R : Type*} [CommRing R]
    {ω : R} (hω : IsPrimCubeRoot ω) (h3 : IsUnit (3 : R)) :
    semisimpleSpan (heisenbergSubgroup ω hω) = ⊤ ∧
      IsThorneAdequateSubgroup (heisenbergSubgroup ω hω) := by
  classical
  have htop : semisimpleSpan (heisenbergSubgroup ω hω) = ⊤ := by
    rw [eq_top_iff]
    intro M _
    have hsingle_mem : ∀ i j : Fin 3,
        Matrix.single i j (1 : R) ∈ semisimpleSpan (heisenbergSubgroup ω hω) := fun i j ↦ by
      have hid : Matrix.single i j (1 : R) =
          ((h3.unit⁻¹ : Rˣ) : R) •
            ∑ a : Fin 3,
              (heisenbergElem ω hω
                ((a.val : ZMod 3), j - i, -((a.val : ZMod 3) * (i.val : ZMod 3)))).val := by
        ext r s
        simp only [Matrix.smul_apply, Matrix.sum_apply, heisenbergElem, monomialAltElem,
          Matrix.of_apply, smul_eq_mul, Matrix.single_apply]
        by_cases hs : s = r + (j - i)
        · have hexp : ∀ a : Fin 3,
              -((a.val : ZMod 3) * (i.val : ZMod 3)) + (a.val : ZMod 3) * (r.val : ZMod 3) =
                ((r.val : ZMod 3) - (i.val : ZMod 3)) * (a.val : ZMod 3) := fun _ ↦ by ring
          simp only [hs, ↓reduceIte, hexp,
            sum_primCubeRoot_zmod3 hω ((r.val : ZMod 3) - (i.val : ZMod 3))]
          by_cases hri : r = i
          · subst hri
            simp [add_sub_cancel, sub_self, h3.val_inv_mul]
          · have hne : (r.val : ZMod 3) - (i.val : ZMod 3) ≠ 0 :=
              sub_ne_zero.mpr fun heq ↦ hri (Fin.ext (by
                rw [← ZMod.val_natCast_of_lt r.isLt, ← ZMod.val_natCast_of_lt i.isLt, heq]))
            simp [Ne.symm hri, hne]
        · have hne : ¬ (i = r ∧ j = s) := fun ⟨hi, hj⟩ ↦
            hs (hi ▸ hj ▸ (add_sub_cancel i j).symm)
          simp [hs, hne]
      rw [hid]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
        (mem_and_one_le_semisimpleSpan _).1
          ⟨((a.val : ZMod 3), j - i, -((a.val : ZMod 3) * (i.val : ZMod 3))), rfl⟩
          (isSemisimpleMat3_heisenbergElem hω h3 _))
    rw [Matrix.matrix_eq_sum_single M]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      single_eq_smul_one i j (M i j) ▸ Submodule.smul_mem _ (M i j) (hsingle_mem i j)
  have h27 : ((27 : ℕ) : R) = (3 : R) ^ 3 := by norm_num
  have hcard : IsUnit (Fintype.card (heisenbergSubgroup ω hω) : R) := by
    rw [(card_heisenbergSubgroup hω h3).2, h27]
    exact h3.pow 3
  exact ⟨htop,
    isThorneAdequate_of_scalar_and_isUnit_card h3 (hasScalarCentralizer3_heisenberg hω h3) hcard⟩

/-! ### 6. Sharpness Counterexamples and Closed Ground Realizations -/

/-- **Counterexample (i) — Characteristic $\ell = 3$ Obstruction**. -/
theorem charThree_adjZeroInv_ne_bot (H : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 3))) :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ traceZeroMat3 (ZMod 3) ∧
      adjZeroInvSubspace H ≠ ⊥ := by
  have h1tr : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ traceZeroMat3 (ZMod 3) := by
    rw [mem_traceZeroMat3, trace_one_mat3]
    decide
  refine ⟨h1tr, fun hbot ↦ ?_⟩
  have hmem : (⟨1, h1tr⟩ : traceZeroMat3 (ZMod 3)) ∈ adjZeroInvSubspace H :=
    mem_adjZeroInvSubspace.mpr fun g ↦ Subtype.ext (by
      simpa only [coe_adjZero3_apply, ← adjConj3_apply, map_one] using
        (adjConj3_one_mul_trace (ZMod 3)).2.2.1 g.1 1)
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun (congrFun (congrArg Subtype.val hmem) 0) 0)
/-- Concrete reducible equal-outer upper-triangular Borel subgroup in $\mathrm{GL}_3(k)$. -/
def reducibleBorelSubgroup (k : Type*) [Field k] : Subgroup (GeneralLinearGroup (Fin 3) k) :=
  ⟨⟨⟨{g | g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0 ∧ g.val 0 0 = g.val 2 2},
    fun {g h} ↦ by
      rintro ⟨hg10, hg20, hg21, hgeq⟩ ⟨hh10, hh20, hh21, hheq⟩
      exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_three, hg10, hh10, hh20],
        by simp [Matrix.mul_apply, Fin.sum_univ_three, hg20, hg21, hh10, hh20],
        by simp [Matrix.mul_apply, Fin.sum_univ_three, hg20, hg21, hh21],
        by simp [Matrix.mul_apply, Fin.sum_univ_three, hg20, hg21, hh10, hh20, hgeq, hheq]⟩⟩,
    ⟨Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide),
      Matrix.one_apply_ne (by decide), rfl⟩⟩, fun {g} ↦ by
    rintro ⟨hg10, hg20, hg21, hgeq⟩
    let b : Matrix (Fin 3) (Fin 3) k := g.inv
    have hmul : b * g.val = 1 := g.inv_val
    have hrmul : g.val * b = 1 := g.val_inv
    have hc00 : b 0 0 * g.val 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hg10, hg20] using congrFun (congrFun hmul 0) 0
    have hg00_ne : g.val 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one hc00
    have hb10 : b 1 0 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hg10, hg20,
        Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)] using
        congrFun (congrFun hmul 1) 0)).resolve_right hg00_ne
    have hb20 : b 2 0 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hg10, hg20,
        Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] using
        congrFun (congrFun hmul 2) 0)).resolve_right hg00_ne
    have hc11 : b 1 1 * g.val 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hb10, hg21] using congrFun (congrFun hmul 1) 1
    have hb21 : b 2 1 = 0 := (mul_eq_zero.mp (by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hb20, hg21,
        Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)] using
        congrFun (congrFun hmul 2) 1)).resolve_right (right_ne_zero_of_mul_eq_one hc11)
    have hr22 : g.val 0 0 * b 2 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hg20, hg21, ← hgeq] using
        congrFun (congrFun hrmul 2) 2
    exact ⟨hb10, hb20, hb21,
      mul_right_cancel₀ hg00_ne (hc00.trans ((mul_comm (b 2 2) (g.val 0 0)).trans hr22).symm)⟩⟩
/-- Membership characterization for `reducibleBorelSubgroup k`. -/
@[scoped simp] theorem mem_reducibleBorelSubgroup {k : Type*} [Field k]
    {g : GeneralLinearGroup (Fin 3) k} :
    g ∈ reducibleBorelSubgroup k ↔
      g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0 ∧ g.val 0 0 = g.val 2 2 := Iff.rfl
/-- Bottom-left coordinate linear form $X \mapsto X_{2, 0}$ on `traceZeroMat3 k`. -/
def borelBottomLeftForm (k : Type*) [Field k] : traceZeroMat3 k →ₗ[k] k where
  toFun X := X.1 2 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- `borelBottomLeftForm k` is $H$-invariant on `reducibleBorelSubgroup k`. -/
theorem isAdjointDualInvariant_borelForm (k : Type*) [Field k] :
    IsAdjointDualInvariant (reducibleBorelSubgroup k) (borelBottomLeftForm k) ∧
      ∀ g : reducibleBorelSubgroup k,
        natRep3 k g.1 (Pi.single 0 1) = (g.1.val 0 0) • Pi.single 0 1 := by
  refine ⟨fun g X ↦ ?_, fun g ↦ ?_⟩
  · have hg : g.1 ∈ reducibleBorelSubgroup k := g.2
    have hginv : g.1⁻¹ ∈ reducibleBorelSubgroup k := (reducibleBorelSubgroup k).inv_mem g.2
    rw [mem_reducibleBorelSubgroup] at hg hginv
    obtain ⟨hg10, hg20, hg21, hgeq⟩ := hg
    obtain ⟨hi10, hi20, _, _⟩ := hginv
    have hc00 : g.1.inv 0 0 * g.1.val 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hg10, hg20] using
        congrFun (congrFun g.1.inv_val 0) 0
    change (g.1.val * X.1 * g.1.inv) 2 0 = X.1 2 0
    have hi10' : g.1.inv 1 0 = 0 := hi10
    have hi20' : g.1.inv 2 0 = 0 := hi20
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hg20, hg21, hi10', hi20', zero_mul,
      mul_zero, add_zero, zero_add, ← hgeq]
    linear_combination X.1 2 0 * hc00
  · have hg := mem_reducibleBorelSubgroup.mp g.2
    ext i
    fin_cases i
    all_goals simp [natRep3_apply, hg.1, hg.2.1]
/-- **Counterexample (ii) — Reducible Borel Obstruction**. -/
theorem borel_obstruction_not_adequate (k : Type*) [Field k] :
    borelBottomLeftForm k ≠ 0 ∧
      Matrix.single 0 2 (1 : k) ∈ centralizerSubspace (reducibleBorelSubgroup k) ∧
      ¬ IsSemisimpleMat3 (Matrix.single 0 2 (1 : k)) ∧
      ¬ IsThorneAdequateSubgroup (reducibleBorelSubgroup k) := by
  have hbf_ne : borelBottomLeftForm k ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0
      ⟨Matrix.single 2 0 1, single_and_adjConj3_mem_traceZeroMat3.1 (by decide) 1⟩
    change (Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : k)) 2 0 = 0 at hev
    simp at hev
  have hcent : Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : k) ∈
      centralizerSubspace (reducibleBorelSubgroup k) := by
    rw [mem_centralizerSubspace]
    intro g hg
    obtain ⟨hg10, hg20, hg21, hgeq⟩ := mem_reducibleBorelSubgroup.mp hg
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Matrix.single_apply, hg10, hg20, hg21, hgeq]
  have hnot_ss : ¬ IsSemisimpleMat3 (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : k)) :=
    not_isSemisimpleMat3_of_sq_eq_zero (fun h0 ↦ by simpa using congrFun (congrFun h0 0) 2)
      (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply])
  exact ⟨hbf_ne, hcent, hnot_ss, fun had ↦
    hbf_ne ((adequate_projections had).2.1 (isAdjointDualInvariant_borelForm k).1)⟩
private theorem single01_mul_single01 {R : Type*} [CommRing R] (s t : R) :
    Matrix.single (0 : Fin 3) (1 : Fin 3) s * Matrix.single (0 : Fin 3) (1 : Fin 3) t = 0 :=
  Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply]
/-- Unipotent shear element $I_3 + t E_{0, 1} \in \mathrm{GL}_3(k)$. -/
def unipotentGL3 (k : Type*) [Field k] (t : k) : GeneralLinearGroup (Fin 3) k where
  val := 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) t
  inv := 1 - Matrix.single (0 : Fin 3) (1 : Fin 3) t
  val_inv := by
    let E := Matrix.single (0 : Fin 3) (1 : Fin 3) t
    calc
      (1 + E) * (1 - E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [single01_mul_single01 t t, sub_zero]
  inv_val := by
    let E := Matrix.single (0 : Fin 3) (1 : Fin 3) t
    calc
      (1 - E) * (1 + E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [single01_mul_single01 t t, sub_zero]
/-- Additive homomorphism law `unipotentGL3 k (s + t) = unipotentGL3 k s * unipotentGL3 k t`. -/
theorem unipotentGL3_add (k : Type*) [Field k] (s t : k) :
    unipotentGL3 k (s + t) = unipotentGL3 k s * unipotentGL3 k t := by
  apply Units.ext
  change 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (s + t) =
    (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) s) * (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) t)
  rw [Matrix.single_add, ← add_zero (1 + _), ← single01_mul_single01 s t]
  noncomm_ring
/-- Concrete unipotent subgroup $\{I_3 + t E_{0, 1} \mid t \in k\} \le \mathrm{GL}_3(k)$. -/
def unipotentSubgroup (k : Type*) [Field k] : Subgroup (GeneralLinearGroup (Fin 3) k) :=
  ⟨⟨⟨{g | ∃ t : k, unipotentGL3 k t = g}, fun {_ _} ↦ by
      rintro ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, unipotentGL3_add k s t⟩⟩,
    ⟨0, Units.ext (Matrix.ext fun i j ↦ by simp [unipotentGL3])⟩⟩, fun {_} ↦ by
    rintro ⟨t, rfl⟩
    refine ⟨-t, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    by_cases h : (0 : Fin 3) = i ∧ (1 : Fin 3) = j
    · simp [unipotentGL3, h, sub_eq_add_neg]
    · simp [unipotentGL3, h, sub_eq_add_neg]⟩
/-- Explicit shear-entry additive 1-cocycle $g \mapsto g_{0, 1}$ on `unipotentSubgroup k`. -/
def unipotentCoordCocycle (k : Type*) [Field k] (g : unipotentSubgroup k) : k := g.1.val 0 1
/-- `unipotentCoordCocycle k` satisfies `IsTrivialCocycle` on `unipotentSubgroup k`. -/
theorem isTrivialCocycle_unipotentCoord (k : Type*) [Field k] :
    IsTrivialCocycle (unipotentSubgroup k) (unipotentCoordCocycle k) := by
  rintro ⟨_, ⟨s, rfl⟩⟩ ⟨_, ⟨t, rfl⟩⟩
  have hmul : (⟨unipotentGL3 k s, ⟨s, rfl⟩⟩ : unipotentSubgroup k) *
      ⟨unipotentGL3 k t, ⟨t, rfl⟩⟩ = ⟨unipotentGL3 k (s + t), ⟨s + t, rfl⟩⟩ :=
    Subtype.ext (unipotentGL3_add k s t).symm
  rw [hmul]
  simp [unipotentCoordCocycle, unipotentGL3]
/-- **Counterexample (iii) — Unipotent $p$-Subgroup Obstruction**. -/
theorem unipotent_obstruction_not_adequate (k : Type*) [Field k] :
    unipotentCoordCocycle k ≠ 0 ∧
      semisimpleSpan (unipotentSubgroup k) = Submodule.span k {(1 : Matrix (Fin 3) (Fin 3) k)} ∧
      ¬ (centralizerSubspace (unipotentSubgroup k) ≤ semisimpleSpan (unipotentSubgroup k)) ∧
      ¬ IsThorneAdequateSubgroup (unipotentSubgroup k) := by
  have hcoc_ne : unipotentCoordCocycle k ≠ 0 := fun h0 ↦ by
    simpa [unipotentCoordCocycle, unipotentGL3] using congrFun h0 ⟨unipotentGL3 k 1, ⟨1, rfl⟩⟩
  have hss_span : semisimpleSpan (unipotentSubgroup k) =
      Submodule.span k {(1 : Matrix (Fin 3) (Fin 3) k)} := by
    refine le_antisymm ?_ (mem_and_one_le_semisimpleSpan (unipotentSubgroup k)).2
    rw [semisimpleSpan, Submodule.span_le]
    rintro A ⟨_, ⟨t, rfl⟩, rfl, P, d, hPd⟩
    have ht0 : t = 0 := by
      by_contra ht
      refine not_isSemisimpleMat3_of_sq_eq_zero
        (N := Matrix.single (0 : Fin 3) (1 : Fin 3) t)
        (fun hN0 ↦ by simpa [ht] using congrFun (congrFun hN0 0) 1)
        (single01_mul_single01 t t) ⟨P, fun i ↦ d i - 1, ?_⟩
      have h1P : P.val * (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) t) * P.inv =
          1 + P.val * Matrix.single (0 : Fin 3) (1 : Fin 3) t * P.inv := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, P.val_inv]
      change P.val * (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) t) * P.inv =
        Matrix.diagonal d at hPd
      rw [h1P] at hPd
      rw [eq_sub_of_add_eq' hPd, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    subst ht0
    have hu0 : (unipotentGL3 k 0).val = 1 := Matrix.ext fun i j ↦ by simp [unipotentGL3]
    exact hu0 ▸ Submodule.subset_span rfl
  have hnot_le : ¬ (centralizerSubspace (unipotentSubgroup k) ≤
      semisimpleSpan (unipotentSubgroup k)) := fun hle ↦ by
    have hE01 : Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : k) ∈
        centralizerSubspace (unipotentSubgroup k) := by
      rw [mem_centralizerSubspace]
      rintro _ ⟨t, rfl⟩
      change Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : k) *
          (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) t) =
        (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) t) *
          Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : k)
      rw [Matrix.mul_add, Matrix.mul_one, single01_mul_single01, Matrix.add_mul, Matrix.one_mul,
        single01_mul_single01]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hss_span ▸ hle hE01)
    have hc0 : c = 0 := by simpa using congrFun (congrFun hc 0) 0
    simpa [hc0] using congrFun (congrFun hc 0) 1
  exact ⟨hcoc_ne, hss_span, hnot_le, fun had ↦ hnot_le (adequate_projections had).2.2.2⟩
/-- Primitive cube root witnesses $\omega = 2 \in \mathbb{Z}/7\mathbb{Z}$ and
$\omega = 3 \in \mathbb{Z}/13\mathbb{Z}$. -/
theorem isPrimCubeRoot_two_and_three :
    IsPrimCubeRoot (2 : ZMod 7) ∧ IsPrimCubeRoot (3 : ZMod 13) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
/-- Closed order-27 Weyl–Heisenberg subgroup of $\mathrm{GL}_3(\mathbb{Z}/7\mathbb{Z})$. -/
def heisenbergMod7 : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 7)) :=
  heisenbergSubgroup (2 : ZMod 7) isPrimCubeRoot_two_and_three.1
/-- Finite enumeration of `heisenbergMod7`. -/
scoped instance instFintypeHeisenbergMod7 : Fintype heisenbergMod7 := instFintypeHeisenberg
/-- Closed order-27 Weyl–Heisenberg subgroup of $\mathrm{GL}_3(\mathbb{Z}/13\mathbb{Z})$. -/
def heisenbergMod13 : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 13)) :=
  heisenbergSubgroup (3 : ZMod 13) isPrimCubeRoot_two_and_three.2
/-- Finite enumeration of `heisenbergMod13`. -/
scoped instance instFintypeHeisenbergMod13 : Fintype heisenbergMod13 := instFintypeHeisenberg
/-- Closed alternating-monomial subgroup of $\mathrm{GL}_3(\mathbb{Z}/7\mathbb{Z})$. -/
def monomialAltMod7 : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 7)) :=
  monomialAltSubgroup (ZMod 7)
/-- Finite enumeration of `monomialAltMod7`. -/
scoped instance instFintypeMonomialAltMod7 : Fintype monomialAltMod7 := instFintypeMonomialAlt
/-- Closed alternating-monomial subgroup of $\mathrm{GL}_3(\mathbb{Z}/11\mathbb{Z})$. -/
def monomialAltMod11 : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 11)) :=
  monomialAltSubgroup (ZMod 11)
/-- Finite enumeration of `monomialAltMod11`. -/
scoped instance instFintypeMonomialAltMod11 : Fintype monomialAltMod11 := instFintypeMonomialAlt
/-- Closed ground verification of adequacy, order `27`, scalar centralizer, and full Burnside
semisimple spanning for `heisenbergMod7`. -/
theorem ground_heisenberg_mod7_adequate :
    IsThorneAdequateSubgroup heisenbergMod7 ∧ Fintype.card heisenbergMod7 = 27 ∧
      HasScalarCentralizer3 heisenbergMod7 ∧ semisimpleSpan heisenbergMod7 = ⊤ := by
  have h3 : IsUnit (3 : ZMod 7) := ⟨⟨3, 5, by decide, by decide⟩, rfl⟩
  obtain ⟨htop, had⟩ := isThorneAdequate_and_span_heisenberg isPrimCubeRoot_two_and_three.1 h3
  exact ⟨had, (card_heisenbergSubgroup isPrimCubeRoot_two_and_three.1 h3).2,
    hasScalarCentralizer3_heisenberg isPrimCubeRoot_two_and_three.1 h3, htop⟩
/-- Closed ground verification of adequacy, order `27`, scalar centralizer, and full Burnside
semisimple spanning for `heisenbergMod13`. -/
theorem ground_heisenberg_mod13_adequate :
    IsThorneAdequateSubgroup heisenbergMod13 ∧ Fintype.card heisenbergMod13 = 27 ∧
      HasScalarCentralizer3 heisenbergMod13 ∧ semisimpleSpan heisenbergMod13 = ⊤ := by
  have h3 : IsUnit (3 : ZMod 13) := ⟨⟨3, 9, by decide, by decide⟩, rfl⟩
  obtain ⟨htop, had⟩ := isThorneAdequate_and_span_heisenberg isPrimCubeRoot_two_and_three.2 h3
  exact ⟨had, (card_heisenbergSubgroup isPrimCubeRoot_two_and_three.2 h3).2,
    hasScalarCentralizer3_heisenberg isPrimCubeRoot_two_and_three.2 h3, htop⟩
/-- Closed ground verification of `thorne_adequacy_monomial_gl3` at $\ell = 7$ (`card = 648`) and
$\ell = 11$ (`card = 3000`). -/
theorem ground_monomialAlt_mod7_and_mod11 :
    IsThorneAdequateSubgroup monomialAltMod7 ∧ Fintype.card monomialAltMod7 = 648 ∧
      IsThorneAdequateSubgroup monomialAltMod11 ∧ Fintype.card monomialAltMod11 = 3000 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc7 : Fintype.card monomialAltMod7 = 648 := by
    change Fintype.card (monomialAltSubgroup (ZMod 7)) = 648
    rw [@card_monomialAltSubgroup (ZMod 7) _ (@ZMod.nontrivial 7 ⟨by decide⟩) _ _,
      @ZMod.card_units_eq_totient 7 ⟨by decide⟩]
    decide
  have hc11 : Fintype.card monomialAltMod11 = 3000 := by
    change Fintype.card (monomialAltSubgroup (ZMod 11)) = 3000
    rw [@card_monomialAltSubgroup (ZMod 11) _ (@ZMod.nontrivial 11 ⟨by decide⟩) _ _,
      @ZMod.card_units_eq_totient 11 ⟨by decide⟩]
    decide
  exact ⟨@thorne_adequacy_monomial_gl3 7 hp7 (by decide), hc7,
    @thorne_adequacy_monomial_gl3 11 hp11 (by decide), hc11⟩

end NumberTheory.GaloisDeformation.AdequateSubgrpGl3
