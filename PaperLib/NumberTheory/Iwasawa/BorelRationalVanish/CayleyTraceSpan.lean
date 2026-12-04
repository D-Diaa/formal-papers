module

public import PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
public import PaperLib.NumberTheory.Iwasawa.BorelRegulator.WeylUnitaryTrick
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Cayley Rotations, Infinitesimal Invariance, and General Linear Trace Spans

Building on `PaperLib.NumberTheory.KTheory.BorelRegulator.SymmetricTraceForms` and
`PaperLib.NumberTheory.KTheory.WeylUnitaryTrick`, this module develops the Lie-algebraic and
multilinear machinery needed to prove exhaustive generation of $\mathrm{SO}(N)$- and
$\mathrm{SU}(N)$-invariant exterior forms on the Cartan complements $\mathfrak{p}_{\mathbb{R}}(N)$
and $\mathfrak{p}_{\mathbb{C}}(N)$ in the stable range $q < N$ (H. Weyl, *The Classical Groups*,
Princeton Univ. Press, 1939, Chs. II–V; A. Borel, *Ann. Sci. Éc. Norm. Supér.* (4) **7** (1974),
235–272, §§7–9):

1. **Hermitian Cartan complement, projections, exterior wedge, and decomposable subspaces**:
   `hermCartanSpace`, `symmCartanProj`, `hermCartanProj`, `unitaryCartanConj`,
   `unitaryInvSubmodule`, `altWedge`, `orthogDecompSubmodule`, and `unitaryDecompSubmodule`.
2. **Rational Cayley plane curves in $\mathrm{SO}(N)$ and $\mathrm{SU}(N)$ and Lie-derivative
   annihilation**: `cayleyOrthogMat`, `cayleyUnitarySymm`, `cayleyUnitaryDiag`, and polynomial
   coefficient extraction proving `lieDerivMultilin_orthog_eq_zero` without analytic
   differentiation.
3. **Complexification of $\mathrm{SU}(N)$-invariant forms and $\mathfrak{gl}_N(\mathbb{C})$
   annihilation**: `complexifyHermForm`, extending any real-valued $\mathrm{SU}(N)$-invariant
   alternating $q$-form on $\mathfrak{p}_{\mathbb{C}}(N)$ to a $\mathbb{C}$-multilinear alternating
   $q$-form on $\mathrm{Mat}_N(\mathbb{C})$ annihilated by every matrix commutator $\mathrm{ad}(M)$.

## Main declarations

* `Iwasawa.BorelRationalVanish.hermCartanSpace`, `Iwasawa.BorelRationalVanish.symmCartanProj`,
  `Iwasawa.BorelRationalVanish.hermCartanProj`, `Iwasawa.BorelRationalVanish.unitaryCartanConj`,
  `Iwasawa.BorelRationalVanish.unitaryInvSubmodule`.
* `Iwasawa.BorelRationalVanish.altWedge`, `Iwasawa.BorelRationalVanish.orthogDecompSubmodule`,
  `Iwasawa.BorelRationalVanish.unitaryDecompSubmodule`,
  `Iwasawa.BorelRationalVanish.realTraceSubspace`, `Iwasawa.BorelRationalVanish.hermTraceSubspace`.
* `Iwasawa.BorelRationalVanish.cayleyOrthogMat`, `Iwasawa.BorelRationalVanish.cayleyUnitarySymm`,
  `Iwasawa.BorelRationalVanish.cayleyUnitaryDiag`, `Iwasawa.BorelRationalVanish.lieDerivMultilin`,
  `Iwasawa.BorelRationalVanish.lieDerivMultilin_orthog_eq_zero`,
  `Iwasawa.BorelRationalVanish.complexifyHermForm`,
  `Iwasawa.BorelRationalVanish.lieDerivMultilin_complexify_eq_zero`.
-/

public section

noncomputable section

open Matrix Equiv
open PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms

namespace PaperLib.NumberTheory.Iwasawa.BorelRationalVanish

/-! ### 1. Hermitian Cartan Complement, Projections, Exterior Wedge, and Decomposables -/

section CartanAndWedge

/-- Complex Hermitian Cartan complement
$\mathfrak{p}_{\mathbb{C}}(N) = \{X \in \mathrm{Mat}_N(\mathbb{C}) \mid X^{\mathsf{H}} = X,\
\mathrm{tr}\,X = 0\}$ of $\mathfrak{su}(N)$ inside $\mathfrak{sl}_N(\mathbb{C})$, as an
$\mathbb{R}$-submodule of $\mathrm{Mat}_N(\mathbb{C})$. -/
@[expose]
def hermCartanSpace (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | X.IsHermitian ∧ X.trace = 0}
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero (Fin N) ℂ⟩
  add_mem' {X Y} hX hY := ⟨hX.1.add hY.1, by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, by rw [Matrix.trace_smul, hX.2, smul_zero]⟩
    change (c • X)ᴴ = c • X
    rw [Matrix.conjTranspose_smul, star_trivial, hX.1.eq]

/-- Membership in `hermCartanSpace N` unfolds to Hermitian symmetry and zero trace. -/
@[scoped simp]
theorem mem_hermCartanSpace_iff {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} :
    X ∈ hermCartanSpace N ↔ X.IsHermitian ∧ X.trace = 0 :=
  Iff.rfl

/-- Equivariant $\mathbb{R}$-linear projection
$\pi_{\mathfrak{p}_{\mathbb{R}}} : \mathrm{Mat}_N(\mathbb{R}) \to_{\mathbb{R}}
\mathfrak{p}_{\mathbb{R}}(N)$ onto `compactDualCartanSubmodule N`. -/
@[expose]
def symmCartanProj (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] compactDualCartanSubmodule N where
  toFun X :=
    ⟨(2⁻¹ : ℝ) • (X + Xᵀ) -
      ((N : ℝ)⁻¹ * ((2⁻¹ : ℝ) • (X + Xᵀ)).trace) • (1 : Matrix (Fin N) (Fin N) ℝ), by
      rw [mem_compactDualCartanSubmodule_iff]
      refine ⟨(((Matrix.isSymm_add_transpose_self X).smul (2⁻¹ : ℝ)).sub
        ((Matrix.isSymm_one).smul _)).eq, ?_⟩
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul]
        field_simp
        ring⟩
  map_add' X Y := Subtype.ext <| by
    change _ = ((2⁻¹ : ℝ) • (X + Xᵀ) - _) + ((2⁻¹ : ℝ) • (Y + Yᵀ) - _)
    simp only [Matrix.transpose_add, Matrix.trace_add, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' c X := Subtype.ext <| by
    change _ = c • ((2⁻¹ : ℝ) • (X + Xᵀ) - _)
    simp only [Matrix.transpose_smul, smul_add, Matrix.trace_add, Matrix.trace_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- `symmCartanProj N` restricts to the identity on `compactDualCartanSubmodule N`. -/
@[scoped simp]
theorem symmCartanProj_coe {N : ℕ} (P : compactDualCartanSubmodule N) :
    symmCartanProj N P.1 = P := by
  apply Subtype.ext
  change (2⁻¹ : ℝ) • (P.1 + P.1ᵀ) -
      ((N : ℝ)⁻¹ * ((2⁻¹ : ℝ) • (P.1 + P.1ᵀ)).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) = P.1
  rw [P.2.1, ← two_smul ℝ P.1, smul_smul]
  norm_num [P.2.2]

/-- `symmCartanProj N` is invariant under matrix transpose. -/
theorem symmCartanProj_transpose {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    symmCartanProj N Xᵀ = symmCartanProj N X := by
  apply Subtype.ext
  change (2⁻¹ : ℝ) • (Xᵀ + (Xᵀ)ᵀ) - _ = (2⁻¹ : ℝ) • (X + Xᵀ) - _
  rw [Matrix.transpose_transpose, add_comm Xᵀ X]

/-- `symmCartanProj N` annihilates scalar multiples of the identity matrix. -/
@[scoped simp]
theorem symmCartanProj_one {N : ℕ} :
    symmCartanProj N (1 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  apply Subtype.ext
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i
    exact Fin.elim0 i
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    change (2⁻¹ : ℝ) • ((1 : Matrix (Fin N) (Fin N) ℝ) + 1ᵀ) -
        ((N : ℝ)⁻¹ * ((2⁻¹ : ℝ) • ((1 : Matrix (Fin N) (Fin N) ℝ) + 1ᵀ)).trace) • 1 = 0
    rw [Matrix.transpose_one, ← two_smul ℝ (1 : Matrix (Fin N) (Fin N) ℝ), smul_smul]
    norm_num [Matrix.trace_one, hN_ne]

/-- `symmCartanProj N` is equivariant under conjugation by every orthogonal matrix
$k \in \mathrm{O}(N)$ ($k k^{\mathsf{T}} = 1$). -/
theorem symmCartanProj_conj_orthog {N : ℕ} {k : Matrix (Fin N) (Fin N) ℝ} (hk : k * kᵀ = 1)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    symmCartanProj N (k * X * kᵀ) =
      weylUnitaryConjCartanReal N k hk (symmCartanProj N X) := by
  apply Subtype.ext
  have hk_left : kᵀ * k = 1 := mul_eq_one_comm.mp hk
  have hconj : k * X * kᵀ + (k * X * kᵀ)ᵀ = k * (X + Xᵀ) * kᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc k Xᵀ kᵀ, ← add_mul, ← mul_add]
  have htr : ((2⁻¹ : ℝ) • (k * X * kᵀ + (k * X * kᵀ)ᵀ)).trace =
      ((2⁻¹ : ℝ) • (X + Xᵀ)).trace := by
    rw [hconj, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hk_left, one_mul]
  change (2⁻¹ : ℝ) • (k * X * kᵀ + (k * X * kᵀ)ᵀ) -
      ((N : ℝ)⁻¹ * ((2⁻¹ : ℝ) • (k * X * kᵀ + (k * X * kᵀ)ᵀ)).trace) • 1 =
    k * ((2⁻¹ : ℝ) • (X + Xᵀ) -
      ((N : ℝ)⁻¹ * ((2⁻¹ : ℝ) • (X + Xᵀ)).trace) • 1) * kᵀ
  rw [htr, hconj, mul_sub, sub_mul]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hk]

/-- Unitary Cartan projection
$\pi_{\mathfrak{p}_{\mathbb{C}}} : \mathrm{Mat}_N(\mathbb{C}) \to_{\mathbb{R}}
\mathfrak{p}_{\mathbb{C}}(N)$ onto `hermCartanSpace N`. -/
@[expose]
def hermCartanProj (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] hermCartanSpace N where
  toFun Z :=
    ⟨(2⁻¹ : ℝ) • (Z + Zᴴ) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • (Z + Zᴴ)).trace) • (1 : Matrix (Fin N) (Fin N) ℂ), by
      set S : Matrix (Fin N) (Fin N) ℂ := (2⁻¹ : ℝ) • (Z + Zᴴ)
      have hS : S.IsHermitian := by
        change Sᴴ = S
        simp [S, Matrix.conjTranspose_add, add_comm]
      have htr_star : star S.trace = S.trace := by
        rw [Matrix.trace, star_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hS.apply i i
      refine ⟨hS.sub ?_, ?_⟩
      · change (((N : ℂ)⁻¹ * S.trace) • (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_mul', star_inv₀,
          star_natCast, htr_star]
      · rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul]
          field_simp
          ring⟩
  map_add' Z W := Subtype.ext <| by
    change _ = ((2⁻¹ : ℝ) • (Z + Zᴴ) - _) + ((2⁻¹ : ℝ) • (W + Wᴴ) - _)
    simp only [Matrix.conjTranspose_add, Matrix.trace_add, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  map_smul' c Z := Subtype.ext <| by
    change _ = c • ((2⁻¹ : ℝ) • (Z + Zᴴ) - _)
    simp only [Matrix.conjTranspose_smul, star_trivial, smul_add, Matrix.trace_add,
      Matrix.trace_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    ring

/-- `hermCartanProj N` restricts to the identity on `hermCartanSpace N`. -/
@[scoped simp]
theorem hermCartanProj_coe {N : ℕ} (X : hermCartanSpace N) :
    hermCartanProj N X.1 = X := by
  apply Subtype.ext
  change (2⁻¹ : ℝ) • (X.1 + X.1ᴴ) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • (X.1 + X.1ᴴ)).trace) • (1 : Matrix (Fin N) (Fin N) ℂ) = X.1
  rw [X.2.1.eq, ← two_smul ℝ X.1, smul_smul]
  norm_num [X.2.2]

/-- `hermCartanProj N` annihilates the identity matrix. -/
@[scoped simp]
theorem hermCartanProj_one {N : ℕ} :
    hermCartanProj N (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  apply Subtype.ext
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i
    exact Fin.elim0 i
  · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    change (2⁻¹ : ℝ) • ((1 : Matrix (Fin N) (Fin N) ℂ) + 1ᴴ) -
        ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • ((1 : Matrix (Fin N) (Fin N) ℂ) + 1ᴴ)).trace) • 1 = 0
    rw [Matrix.conjTranspose_one, ← two_smul ℝ (1 : Matrix (Fin N) (Fin N) ℂ), smul_smul]
    norm_num [Matrix.trace_one, hN_ne]

/-- Adjoint conjugation action $X \mapsto U X U^{\mathsf{H}}$ of $U \in \mathrm{SU}(N)$ on
`hermCartanSpace N`. -/
@[expose]
def unitaryCartanConj {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    hermCartanSpace N →ₗ[ℝ] hermCartanSpace N where
  toFun X :=
    ⟨U.1 * X.1 * U.1ᴴ, by
      refine ⟨?_, ?_⟩
      · change (U.1 * X.1 * U.1ᴴ)ᴴ = U.1 * X.1 * U.1ᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          X.2.1.eq, Matrix.mul_assoc]
      · have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul, X.2.2]⟩
  map_add' X Y := Subtype.ext <| by
    change U.1 * (X.1 + Y.1) * U.1ᴴ = U.1 * X.1 * U.1ᴴ + U.1 * Y.1 * U.1ᴴ
    rw [mul_add, add_mul]
  map_smul' c X := Subtype.ext <| by
    change U.1 * (c • X.1) * U.1ᴴ = c • (U.1 * X.1 * U.1ᴴ)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Underlying matrix of `unitaryCartanConj U X`. -/
@[scoped simp]
theorem coe_unitaryCartanConj {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : hermCartanSpace N) :
    (unitaryCartanConj U X : Matrix (Fin N) (Fin N) ℂ) = U.1 * X.1 * U.1ᴴ :=
  rfl

/-- `hermCartanProj N` is equivariant under `unitaryCartanConj U` for every
$U \in \mathrm{SU}(N)$. -/
theorem hermCartanProj_conj_unitary {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    hermCartanProj N (U.1 * Z * U.1ᴴ) = unitaryCartanConj U (hermCartanProj N Z) := by
  apply Subtype.ext
  have hU_right : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2.1
  have hU_left : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  have hconj : U.1 * Z * U.1ᴴ + (U.1 * Z * U.1ᴴ)ᴴ = U.1 * (Z + Zᴴ) * U.1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc U.1 Zᴴ U.1ᴴ, ← add_mul, ← mul_add]
  have htr : ((2⁻¹ : ℝ) • (U.1 * Z * U.1ᴴ + (U.1 * Z * U.1ᴴ)ᴴ)).trace =
      ((2⁻¹ : ℝ) • (Z + Zᴴ)).trace := by
    rw [hconj, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hU_left, one_mul]
  change (2⁻¹ : ℝ) • (U.1 * Z * U.1ᴴ + (U.1 * Z * U.1ᴴ)ᴴ) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • (U.1 * Z * U.1ᴴ + (U.1 * Z * U.1ᴴ)ᴴ)).trace) • 1 =
    U.1 * ((2⁻¹ : ℝ) • (Z + Zᴴ) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • (Z + Zᴴ)).trace) • 1) * U.1ᴴ
  rw [htr, hconj, mul_sub, sub_mul]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hU_right]

/-- The $\mathbb{R}$-submodule $(\bigwedge^q \mathfrak{p}_{\mathbb{C}}(N)^*)^{\mathrm{SU}(N)}$ of
$\mathrm{SU}(N)$-conjugation-invariant alternating $q$-forms on `hermCartanSpace N`. -/
@[expose]
def unitaryInvSubmodule (N q : ℕ) : Submodule ℝ (hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := {ω | ∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
    ω.compLinearMap (unitaryCartanConj U) = ω}
  zero_mem' _ := AlternatingMap.ext fun _ ↦ rfl
  add_mem' {ω η} hω hη U := by rw [AlternatingMap.add_compLinearMap, hω U, hη U]
  smul_mem' c {ω} hω U := by
    ext v
    exact congrArg (c • ·) (AlternatingMap.congr_fun (hω U) v)

/-- Membership in `unitaryInvSubmodule N q` unfolds to $\mathrm{SU}(N)$-invariance. -/
theorem mem_unitaryInvSubmodule_iff {N q : ℕ} {ω : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ} :
    ω ∈ unitaryInvSubmodule N q ↔
      ∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ, ω.compLinearMap (unitaryCartanConj U) = ω :=
  Iff.rfl

/-- Bilinear exterior wedge product
$\wedge : \mathrm{Alt}_R^p(E, R) \to_R \mathrm{Alt}_R^q(E, R) \to_R \mathrm{Alt}_R^{p+q}(E, R)$ on
scalar alternating multilinear forms. -/
@[expose]
def altWedge {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (p q : ℕ) :
    (E [⋀^Fin p]→ₗ[R] R) →ₗ[R] (E [⋀^Fin q]→ₗ[R] R) →ₗ[R] (E [⋀^Fin (p + q)]→ₗ[R] R) :=
  LinearMap.mk₂ R
    (fun α β ↦
      ((LinearMap.mul' R R).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv)
    (fun α₁ α₂ β ↦ by
      have h : (α₁ + α₂).domCoprod β = α₁.domCoprod β + α₂.domCoprod β := by
        simp only [← AlternatingMap.domCoprod'_apply, TensorProduct.add_tmul, map_add]
      ext v; simp [h])
    (fun c α β ↦ by
      have h : (c • α).domCoprod β = c • (α.domCoprod β) := by
        simp only [← AlternatingMap.domCoprod'_apply, ← TensorProduct.smul_tmul', map_smul]
      ext v; simp [h])
    (fun α β₁ β₂ ↦ by
      have h : α.domCoprod (β₁ + β₂) = α.domCoprod β₁ + α.domCoprod β₂ := by
        simp only [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_add, map_add]
      ext v; simp [h])
    (fun c α β ↦ by
      have h : α.domCoprod (c • β) = c • (α.domCoprod β) := by
        simp only [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_smul, map_smul]
      ext v; simp [h])

/-- Definitional expansion of `altWedge`. -/
theorem altWedge_def {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] {p q : ℕ}
    (α : E [⋀^Fin p]→ₗ[R] R) (β : E [⋀^Fin q]→ₗ[R] R) :
    altWedge p q α β =
      ((LinearMap.mul' R R).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv :=
  rfl

/-- Pullback of `altWedge` along a linear map distributes over both factors. -/
theorem altWedge_compLinearMap {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] {p q : ℕ}
    (α : F [⋀^Fin p]→ₗ[R] R) (β : F [⋀^Fin q]→ₗ[R] R) (f : E →ₗ[R] F) :
    (altWedge p q α β).compLinearMap f =
      altWedge p q (α.compLinearMap f) (β.compLinearMap f) := by
  ext v
  simp only [altWedge_def, AlternatingMap.compLinearMap_apply, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  rfl

/-- Alternatization of a scalar product of two multilinear maps factors as `altWedge` of their
alternatizations. -/
theorem alternatization_mul_eq_altWedge {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {p q : ℕ} (f₁ : (Fin p → E) →ₘₗ[R] R)
    (f₂ : (Fin q → E) →ₘₗ[R] R) :
    (MultilinearMap.alternatization
      (((LinearMap.mul' R R).compMultilinearMap (f₁.domCoprod f₂)).domDomCongr finSumFinEquiv)) =
      altWedge p q (MultilinearMap.alternatization f₁) (MultilinearMap.alternatization f₂) := by
  ext v
  have h1 : MultilinearMap.alternatization
      (((LinearMap.mul' R R).compMultilinearMap (f₁.domCoprod f₂)).domDomCongr finSumFinEquiv) v =
      (LinearMap.mul' R R)
        ((MultilinearMap.alternatization (f₁.domCoprod f₂))
          (v ∘ (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)))) := by
    simp only [MultilinearMap.alternatization_def, sum_apply, smul_apply,
      MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply, map_sum,
      LinearMap.map_smul_of_tower]
    let ePerm := Equiv.permCongr (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q))
    rw [← ePerm.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    refine congrArg (fun x ↦ (Equiv.Perm.sign σ : ℤ) • LinearMap.mul' R R x) ?_
    congr 1
    ext s
    simp [ePerm, Equiv.permCongr_apply]
  rw [h1, MultilinearMap.domCoprod_alternatization, altWedge_def,
    AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply]

/-- `altWedge` preserves membership in `weylUnitaryInvRealSubmodule`. -/
theorem mem_weylUnitaryInvRealSubmodule_altWedge {N p q : ℕ}
    {α : compactDualCartanSubmodule N [⋀^Fin p]→ₗ[ℝ] ℝ}
    {β : compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ}
    (hα : α ∈ weylUnitaryInvRealSubmodule N p) (hβ : β ∈ weylUnitaryInvRealSubmodule N q) :
    altWedge p q α β ∈ weylUnitaryInvRealSubmodule N (p + q) := by
  intro k hk hdet
  rw [altWedge_compLinearMap, hα k hk hdet, hβ k hk hdet]

/-- `altWedge` preserves membership in `unitaryInvSubmodule`. -/
theorem mem_unitaryInvSubmodule_altWedge {N p q : ℕ}
    {α : hermCartanSpace N [⋀^Fin p]→ₗ[ℝ] ℝ}
    {β : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ}
    (hα : α ∈ unitaryInvSubmodule N p) (hβ : β ∈ unitaryInvSubmodule N q) :
    altWedge p q α β ∈ unitaryInvSubmodule N (p + q) := by
  intro U
  rw [altWedge_compLinearMap, hα U, hβ U]

/-- Decomposable subspace of `weylUnitaryInvRealSubmodule N d`, spanned by exterior products of
positive-degree $\mathrm{SO}(N)$-invariant forms ($p, q \ge 1$, $p + q = d$). -/
@[expose]
def orthogDecompSubmodule (N d : ℕ) :
    Submodule ℝ (compactDualCartanSubmodule N [⋀^Fin d]→ₗ[ℝ] ℝ) :=
  ⨆ (p : ℕ) (q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (hpq : p + q = d),
    Submodule.span ℝ
      {ω | ∃ α ∈ weylUnitaryInvRealSubmodule N p, ∃ β ∈ weylUnitaryInvRealSubmodule N q,
        ω = (altWedge p q α β).domDomCongr (finCongr hpq)}

/-- Definitional expansion of `orthogDecompSubmodule`. -/
theorem orthogDecompSubmodule_def (N d : ℕ) :
    orthogDecompSubmodule N d =
      ⨆ (p : ℕ) (q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (hpq : p + q = d),
        Submodule.span ℝ
          {ω | ∃ α ∈ weylUnitaryInvRealSubmodule N p, ∃ β ∈ weylUnitaryInvRealSubmodule N q,
            ω = (altWedge p q α β).domDomCongr (finCongr hpq)} := rfl

/-- Every decomposable $\mathrm{SO}(N)$-invariant form lies in `weylUnitaryInvRealSubmodule N d`. -/
theorem orthogDecompSubmodule_le (N d : ℕ) :
    orthogDecompSubmodule N d ≤ weylUnitaryInvRealSubmodule N d := by
  refine iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hpq ↦ ?_
  rw [Submodule.span_le]; rintro _ ⟨α, hα, β, hβ, rfl⟩ k hk hdet
  ext v; exact AlternatingMap.congr_fun
    (mem_weylUnitaryInvRealSubmodule_altWedge hα hβ k hk hdet) (v ∘ finCongr hpq)

/-- Decomposable subspace of `unitaryInvSubmodule N d`, spanned by exterior products of
positive-degree $\mathrm{SU}(N)$-invariant forms ($p, q \ge 1$, $p + q = d$). -/
@[expose]
def unitaryDecompSubmodule (N d : ℕ) : Submodule ℝ (hermCartanSpace N [⋀^Fin d]→ₗ[ℝ] ℝ) :=
  ⨆ (p : ℕ) (q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (hpq : p + q = d),
    Submodule.span ℝ
      {ω | ∃ α ∈ unitaryInvSubmodule N p, ∃ β ∈ unitaryInvSubmodule N q,
        ω = (altWedge p q α β).domDomCongr (finCongr hpq)}

/-- Every decomposable $\mathrm{SU}(N)$-invariant form belongs to `unitaryInvSubmodule N d`. -/
theorem unitaryDecompSubmodule_le (N d : ℕ) :
    unitaryDecompSubmodule N d ≤ unitaryInvSubmodule N d := by
  refine iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hpq ↦ ?_
  rw [Submodule.span_le]; rintro _ ⟨α, hα, β, hβ, rfl⟩ U
  ext v; exact AlternatingMap.congr_fun
    (mem_unitaryInvSubmodule_altWedge hα hβ U) (v ∘ finCongr hpq)

/-- Restriction of `alternatingTraceForm ℝ N d` to `compactDualCartanSubmodule N`. -/
@[expose]
def realTraceSubspace (N d : ℕ) : compactDualCartanSubmodule N [⋀^Fin d]→ₗ[ℝ] ℝ :=
  (alternatingTraceForm ℝ N d).compLinearMap (compactDualCartanSubmodule N).subtype

/-- Pointwise evaluation of `realTraceSubspace N d`. -/
@[scoped simp]
theorem realTraceSubspace_apply (N d : ℕ) (X : Fin d → compactDualCartanSubmodule N) :
    realTraceSubspace N d X = alternatingTraceForm ℝ N d (fun i ↦ (X i).1) := rfl

/-- `realTraceSubspace N d` belongs to `weylUnitaryInvRealSubmodule N d`. -/
theorem realTraceSubspace_mem_inv (N d : ℕ) :
    realTraceSubspace N d ∈ weylUnitaryInvRealSubmodule N d := by
  intro k hk _
  ext P
  have hk' : kᵀ * k = 1 := mul_eq_one_comm.mp hk
  let gk : GL (Fin N) ℝ := ⟨k, kᵀ, hk, hk'⟩
  simpa [realTraceSubspace, gk] using
    alternatingTraceForm_conj_units ℝ N d gk (fun i ↦ (P i).1)

/-- Restriction of `borelHermitianAlternatingMap N m` to `hermCartanSpace N` in odd degree
$2m - 1$. -/
@[expose]
def hermTraceSubspace (N m : ℕ) : hermCartanSpace N [⋀^Fin (2 * m - 1)]→ₗ[ℝ] ℝ :=
  (borelHermitianAlternatingMap N m).compLinearMap (hermCartanSpace N).subtype

/-- `hermTraceSubspace N m` belongs to `unitaryInvSubmodule N (2 * m - 1)`. -/
theorem hermTraceSubspace_mem_inv (N m : ℕ) :
    hermTraceSubspace N m ∈ unitaryInvSubmodule N (2 * m - 1) := by
  intro U
  ext X
  simp only [hermTraceSubspace, AlternatingMap.compLinearMap_apply,
    Submodule.coe_subtype, coe_unitaryCartanConj, borelHermitianAlternatingMap_apply]
  exact borelHermitianPairing_conj_specialUnitaryGroup N m U.2 (fun i ↦ (X i).1)

end CartanAndWedge

/-! ### 2. Rational Cayley Plane Curves in $\mathrm{SO}(N)$ and $\mathrm{SU}(N)$ -/

section CayleyCurves

/-- Rational cosine parameterization $c(s) = (1 - s^2) / (1 + s^2)$ on $\mathbb{R}$. -/
@[expose]
def cayleyCos (s : ℝ) : ℝ := (1 - s ^ 2) / (1 + s ^ 2)

/-- Rational sine parameterization $u(s) = 2s / (1 + s^2)$ on $\mathbb{R}$. -/
@[expose]
def cayleySin (s : ℝ) : ℝ := (2 * s) / (1 + s ^ 2)

private theorem cayley_pythag (s : ℝ) : cayleyCos s ^ 2 + cayleySin s ^ 2 = 1 := by
  have hpos : 1 + s ^ 2 ≠ 0 := by positivity
  unfold cayleyCos cayleySin
  field_simp
  ring

private theorem cayley_quad_cos (s : ℝ) : (1 + s ^ 2) * (cayleyCos s - 1) = -(2 * s ^ 2) := by
  have hpos : 1 + s ^ 2 ≠ 0 := by positivity
  unfold cayleyCos
  field_simp
  ring

private theorem cayley_quad_sin (s : ℝ) : (1 + s ^ 2) * cayleySin s = 2 * s := by
  have hpos : 1 + s ^ 2 ≠ 0 := by positivity
  unfold cayleySin
  field_simp

/-- Rational Cayley plane rotation matrix in $\mathrm{Mat}_N(\mathbb{R})$ in the $(a, b)$-plane
($a \ne b$) at parameter $s \in \mathbb{R}$. -/
@[expose]
def cayleyOrthogMat {N : ℕ} (a b : Fin N) (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + (cayleyCos s - 1) • (Matrix.single a a 1 + Matrix.single b b 1) +
    cayleySin s • (Matrix.single a b 1 - Matrix.single b a 1)

private theorem cayleyCos_neg (s : ℝ) : cayleyCos (-s) = cayleyCos s := by simp [cayleyCos]

private theorem cayleySin_neg (s : ℝ) : cayleySin (-s) = -cayleySin s := by
  simp [cayleySin, neg_div]

private theorem single_transpose_one {R : Type*} [Zero R] [One R] {N : ℕ} (a b : Fin N) :
    (Matrix.single a b (1 : R))ᵀ = Matrix.single b a 1 := by
  ext i j; simp [Matrix.single_apply, and_comm]

private theorem cayleyOrthogMat_zero {N : ℕ} (a b : Fin N) : cayleyOrthogMat a b 0 = 1 := by
  simp [cayleyOrthogMat, cayleyCos, cayleySin]

private theorem cayleyOrthogMat_transpose {N : ℕ} (a b : Fin N) (s : ℝ) :
    (cayleyOrthogMat a b s)ᵀ = cayleyOrthogMat a b (-s) := by
  simp only [cayleyOrthogMat, cayleyCos_neg, cayleySin_neg, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, single_transpose_one,
    neg_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem single_mul_ne {N : ℕ} (i : Fin N) {j k : Fin N} (l : Fin N) (h : j ≠ k) :
    (Matrix.single i j (1 : ℝ)) * Matrix.single k l 1 = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmj : m = j
  · subst hmj; simp [Matrix.single_apply, h.symm]
  · simp [Matrix.single_apply, Ne.symm hmj]

private theorem cayleyOrthogMat_mul_neg {N : ℕ} {a b : Fin N} (hab : a ≠ b) (s : ℝ) :
    cayleyOrthogMat a b s * cayleyOrthogMat a b (-s) = 1 := by
  have hba : b ≠ a := hab.symm
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.single a a 1 + Matrix.single b b 1
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.single a b 1 - Matrix.single b a 1
  have hPP : P * P = P := by
    simp only [P, add_mul, mul_add, Matrix.single_mul_single_same, one_mul,
      single_mul_ne _ _ hab, single_mul_ne _ _ hba, add_zero, zero_add]
  have hPJ : P * J = J := by
    simp only [P, J, add_mul, mul_sub, Matrix.single_mul_single_same, one_mul,
      single_mul_ne _ _ hab, single_mul_ne _ _ hba]
    abel
  have hJP : J * P = J := by
    simp only [P, J, sub_mul, mul_add, Matrix.single_mul_single_same, one_mul,
      single_mul_ne _ _ hab, single_mul_ne _ _ hba]
    abel
  have hJJ : J * J = -P := by
    simp only [P, J, sub_mul, mul_sub, Matrix.single_mul_single_same, one_mul,
      single_mul_ne _ _ hab, single_mul_ne _ _ hba, zero_sub, sub_zero]
    abel
  change (1 + (cayleyCos s - 1) • P + cayleySin s • J) *
      (1 + (cayleyCos (-s) - 1) • P + cayleySin (-s) • J) = 1
  rw [cayleyCos_neg, cayleySin_neg]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    hPP, hPJ, hJP, hJJ, smul_neg]
  have hpyth := cayley_pythag s
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination P i j * hpyth

/-- Every `cayleyOrthogMat a b s` ($a \ne b$) is orthogonal: $R(s) R(s)^{\mathsf{T}} = 1$. -/
theorem cayleyOrthogMat_mul_transpose {N : ℕ} {a b : Fin N} (hab : a ≠ b) (s : ℝ) :
    cayleyOrthogMat a b s * (cayleyOrthogMat a b s)ᵀ = 1 := by
  rw [cayleyOrthogMat_transpose]
  exact cayleyOrthogMat_mul_neg hab s

/-- Every `cayleyOrthogMat a b s` ($a \ne b$) has determinant $1$. -/
theorem cayleyOrthogMat_det {N : ℕ} {a b : Fin N} (hab : a ≠ b) (s : ℝ) :
    (cayleyOrthogMat a b s).det = 1 := by
  have hsq : ∀ t : ℝ, (cayleyOrthogMat a b t).det ^ 2 = 1 := fun t ↦ by
    have hmul := congrArg Matrix.det (cayleyOrthogMat_mul_transpose hab t)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hmul
  have hentry : ∀ i j : Fin N, Continuous (fun t : ℝ ↦ cayleyOrthogMat a b t i j) := fun i j ↦ by
    have hcos : Continuous cayleyCos :=
      (continuous_const.sub (continuous_id.pow 2)).div
        (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity
    have hsin : Continuous cayleySin :=
      (continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity
    simp only [cayleyOrthogMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hprod : ∀ (σ : Equiv.Perm (Fin N)) (u : Finset (Fin N)),
      Continuous (fun t : ℝ ↦ ∏ i ∈ u, cayleyOrthogMat a b t (σ i) i) := fun σ u ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i₀ u hi₀ ih =>
      simp only [Finset.prod_insert hi₀]; exact Continuous.mul (hentry (σ i₀) i₀) ih
  have hsum : ∀ v : Finset (Equiv.Perm (Fin N)),
      Continuous (fun t : ℝ ↦ ∑ σ ∈ v,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, cayleyOrthogMat a b t (σ i) i) := fun v ↦ by
    classical
    induction v using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert σ₀ v hσ₀ ih =>
      simp only [Finset.sum_insert hσ₀]
      exact Continuous.add (Continuous.mul continuous_const (hprod σ₀ Finset.univ)) ih
  have hcont : Continuous (fun t : ℝ ↦ (cayleyOrthogMat a b t).det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact hsum Finset.univ
  by_contra hne
  have hneg1 : (cayleyOrthogMat a b s).det = -1 := (sq_eq_one_iff.mp (hsq s)).resolve_left hne
  have h0_det : (cayleyOrthogMat a b 0).det = 1 := by rw [cayleyOrthogMat_zero, Matrix.det_one]
  have hmem : (0 : ℝ) ∈ Set.uIcc ((cayleyOrthogMat a b 0).det) ((cayleyOrthogMat a b s).det) := by
    rw [h0_det, hneg1, Set.uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  dsimp only at ht₀
  have h1 := hsq t₀
  rw [ht₀] at h1
  norm_num at h1

/-- Rational Cayley complex symmetric unitary curve
$U_{a,b}(s) = I + (c(s) - 1)(E_{aa} + E_{bb}) + i u(s)(E_{ab} + E_{ba})$ in $\mathrm{SU}(N)$. -/
@[expose]
def cayleyUnitarySymm {N : ℕ} (a b : Fin N) (s : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + ((cayleyCos s : ℂ) - 1) • (Matrix.single a a 1 + Matrix.single b b 1) +
    (Complex.I * (cayleySin s : ℂ)) • (Matrix.single a b 1 + Matrix.single b a 1)

/-- `cayleyUnitarySymm a b s` ($a \ne b$) belongs to `Matrix.specialUnitaryGroup (Fin N) ℂ`. -/
theorem cayleyUnitarySymm_mem_specialUnitary {N : ℕ} {a b : Fin N} (hab : a ≠ b) (s : ℝ) :
    cayleyUnitarySymm a b s ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hba : b ≠ a := hab.symm
  let Dpos : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k ↦ if k = a then Complex.I else 1
  let Dneg : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k ↦ if k = a then -Complex.I else 1
  have hD_mul : Dpos * Dneg = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hia : i = a <;> simp [Dpos, Dneg, hia]
    · simp [Dpos, Dneg, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hconj : cayleyUnitarySymm a b s =
      Dpos * (cayleyOrthogMat a b s).map Complex.ofRealHom * Dneg := by
    have hd_single : ∀ (x y : Fin N) (v : ℂ),
        Dpos * Matrix.single x y v * Dneg =
          ((if x = a then Complex.I else 1) * v * (if y = a then -Complex.I else 1)) •
            Matrix.single x y 1 := by
      intro x y v
      ext i j
      simp only [Dpos, Dneg, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul]
      rcases Decidable.em (i = x ∧ j = y) with ⟨rfl, rfl⟩ | hne
      · simp only [and_self, ↓reduceIte]; ring
      · have hne' : ¬ (x = i ∧ y = j) := fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h2.symm⟩
        simp only [hne', ↓reduceIte, mul_zero, zero_mul]
    have hmap : (cayleyOrthogMat a b s).map Complex.ofRealHom =
        1 + ((cayleyCos s : ℂ) - 1) • (Matrix.single a a 1 + Matrix.single b b 1) +
          (cayleySin s : ℂ) • (Matrix.single a b 1 - Matrix.single b a 1) := by
      ext i j
      simp [cayleyOrthogMat, Matrix.one_apply, Matrix.single_apply, apply_ite Complex.ofReal]
    rw [hmap]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hD_mul, smul_mul_assoc,
      mul_smul_comm, hd_single, hba, ↓reduceIte, mul_neg, Complex.I_mul_I, neg_neg]
    ext i j
    simp only [cayleyUnitarySymm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hconj]
    have hDpos_H : Dposᴴ = Dneg := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hia : i = a <;> simp [Dpos, Dneg, hia]
      · simp [Dpos, Dneg, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hDneg_H : Dnegᴴ = Dpos := by rw [← hDpos_H, Matrix.conjTranspose_conjTranspose]
    have hR_H : ((cayleyOrthogMat a b s).map Complex.ofRealHom)ᴴ =
        ((cayleyOrthogMat a b s)ᵀ).map Complex.ofRealHom := by ext i j; simp
    have hDneg_mul : Dneg * Dpos = 1 := mul_eq_one_comm.mp hD_mul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDpos_H, hDneg_H, hR_H]
    calc Dpos * (cayleyOrthogMat a b s).map Complex.ofRealHom * Dneg *
          (Dpos * (((cayleyOrthogMat a b s)ᵀ).map Complex.ofRealHom * Dneg))
        = Dpos * ((cayleyOrthogMat a b s).map Complex.ofRealHom * (Dneg * Dpos) *
            ((cayleyOrthogMat a b s)ᵀ).map Complex.ofRealHom) * Dneg := by
          simp only [Matrix.mul_assoc]
      _ = Dpos * (((cayleyOrthogMat a b s) * (cayleyOrthogMat a b s)ᵀ).map Complex.ofRealHom) *
            Dneg := by rw [hDneg_mul, mul_one, Matrix.map_mul]
      _ = 1 := by
          rw [cayleyOrthogMat_mul_transpose hab s,
            Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), mul_one, hD_mul]
  · change (cayleyUnitarySymm a b s).det = 1
    rw [hconj, Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply,
      ← Complex.ofRealHom.map_det, cayleyOrthogMat_det hab s, map_one, mul_one, ← Matrix.det_mul,
      hD_mul, Matrix.det_one]

/-- Rational Cayley diagonal unitary curve
$P_{a,b}(s) = \mathrm{diag}(1, \dots, c(s) + i u(s), \dots, c(s) - i u(s), \dots, 1)$ in
$\mathrm{SU}(N)$. -/
@[expose]
def cayleyUnitaryDiag {N : ℕ} (a b : Fin N) (s : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + ((cayleyCos s : ℂ) + Complex.I * (cayleySin s : ℂ) - 1) • Matrix.single a a 1 +
    ((cayleyCos s : ℂ) - Complex.I * (cayleySin s : ℂ) - 1) • Matrix.single b b 1

/-- `cayleyUnitaryDiag a b s` ($a \ne b$) belongs to `Matrix.specialUnitaryGroup (Fin N) ℂ`. -/
theorem cayleyUnitaryDiag_mem_specialUnitary {N : ℕ} {a b : Fin N} (hab : a ≠ b) (s : ℝ) :
    cayleyUnitaryDiag a b s ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hba : b ≠ a := hab.symm
  let zpos : ℂ := (cayleyCos s : ℂ) + Complex.I * (cayleySin s : ℂ)
  let zneg : ℂ := (cayleyCos s : ℂ) - Complex.I * (cayleySin s : ℂ)
  have hz_mul : zpos * zneg = 1 := by
    have hp : (cayleyCos s : ℂ) ^ 2 + (cayleySin s : ℂ) ^ 2 = 1 := by
      exact_mod_cast cayley_pythag s
    dsimp only [zpos, zneg]
    calc ((cayleyCos s : ℂ) + Complex.I * (cayleySin s : ℂ)) *
          ((cayleyCos s : ℂ) - Complex.I * (cayleySin s : ℂ))
        = (cayleyCos s : ℂ) ^ 2 - Complex.I ^ 2 * (cayleySin s : ℂ) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; linear_combination hp
  have hz_star_pos : star zpos = zneg := by
    simp only [zpos, zneg, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hz_star_neg : star zneg = zpos := by rw [← hz_star_pos, star_star]
  have hdiag_eq : cayleyUnitaryDiag a b s =
      Matrix.diagonal (fun k ↦ if k = a then zpos else if k = b then zneg else 1) := by
    ext i j
    simp only [cayleyUnitaryDiag, zpos, zneg, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hia : i = a
      · simp [hia, hba]
      · by_cases hib : i = b
        · subst hib; simp [hia, hab]
        · simp [hia, hib, Ne.symm hia, Ne.symm hib]
    · have hna : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      have hnb : ¬ (b = i ∧ b = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      simp only [hij, hna, hnb, ↓reduceIte, mul_zero, add_zero]
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hdiag_eq,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      by_cases hia : i = a
      · simp [hia, hz_star_pos, hz_mul]
      · by_cases hib : i = b
        · simp [hib, hba, hz_star_neg, mul_comm zneg zpos, hz_mul]
        · simp [hia, hib]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · change (cayleyUnitaryDiag a b s).det = 1
    rw [hdiag_eq, Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase a).erase b,
        (if k = a then zpos else if k = b then zneg else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      obtain ⟨hkb, hka⟩ := Finset.mem_erase.mp hk
      simp [(Finset.mem_erase.mp hka).1, hkb]
    simp [hba, hrest, hz_mul]

end CayleyCurves

/-! ### 3. Polynomial Lie-Derivative Extraction and Complexified $\mathfrak{gl}_N$-Invariance -/

section LieDerivExtraction

/-- Infinitesimal commutator Lie derivative of a $q$-multilinear matrix form $\Phi$ along $K$:
$(\mathcal{L}_K \Phi)(A) = \sum_{r=0}^{q-1} \Phi(A_0, \dots, K A_r - A_r K, \dots, A_{q-1})$. -/
@[expose]
def lieDerivMultilin {R : Type*} [CommRing R] {N q : ℕ} (K : Matrix (Fin N) (Fin N) R)
    (Φ : (Fin q → Matrix (Fin N) (Fin N) R) →ₘₗ[R] R)
    (A : Fin q → Matrix (Fin N) (Fin N) R) : R :=
  ∑ r : Fin q, Φ (Function.update A r (K * A r - A r * K))

/-- Definitional expansion of `lieDerivMultilin`. -/
theorem lieDerivMultilin_def {R : Type*} [CommRing R] {N q : ℕ} (K : Matrix (Fin N) (Fin N) R)
    (Φ : (Fin q → Matrix (Fin N) (Fin N) R) →ₘₗ[R] R)
    (A : Fin q → Matrix (Fin N) (Fin N) R) :
    lieDerivMultilin K Φ A = ∑ r : Fin q, Φ (Function.update A r (K * A r - A r * K)) := rfl

private theorem multilin_quad_expansion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {q : ℕ} (Φ : (Fin q → M) →ₘₗ[R] R)
      (u v w x z : Fin q → M),
      ∃ P : Polynomial R, ∀ t : R,
        Φ (fun r ↦ u r + t • v r + (t ^ 2) • w r + (t ^ 3) • x r + (t ^ 4) • z r) =
          Φ u + t * (∑ r : Fin q, Φ (Function.update u r (v r))) + t ^ 2 * P.eval t
  | 0, Φ, u, _, _, _, _ => by
    refine ⟨0, fun t ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Polynomial.eval_zero]
    congr 1; ext r; exact Fin.elim0 r
  | q + 1, Φ, u, v, w, x, z => by
    have hcons_upd : ∀ (m : M) (rest : Fin q → M) (r : Fin q) (y : M),
        Fin.cons m (Function.update rest r y) =
          Function.update (Fin.cons m rest : Fin (q + 1) → M) r.succ y := by
      intro m rest r y; ext k
      refine Fin.cases (by simp [Ne.symm (Fin.succ_ne_zero r)]) (fun j ↦ ?_) k
      by_cases h : j = r <;> simp [h, Fin.succ_inj.ne]
    let Φ_cur : M →ₗ[R] (Fin q → M) →ₘₗ[R] R :=
      { toFun := fun m ↦
          { toFun := fun rest ↦ Φ (Fin.cons m rest)
            map_update_add' := fun rest r a b ↦ by
              cases Subsingleton.elim ‹DecidableEq (Fin q)› (instDecidableEqFin q)
              simp only [hcons_upd]; exact Φ.map_update_add (Fin.cons m rest) r.succ a b
            map_update_smul' := fun rest r c a ↦ by
              cases Subsingleton.elim ‹DecidableEq (Fin q)› (instDecidableEqFin q)
              simp only [hcons_upd]; exact Φ.map_update_smul (Fin.cons m rest) r.succ c a }
        map_add' := fun a b ↦ MultilinearMap.ext fun rest ↦ by
          change Φ (Fin.cons (a + b) rest) = Φ (Fin.cons a rest) + Φ (Fin.cons b rest)
          simpa only [Fin.update_cons_zero] using Φ.map_update_add (Fin.cons a rest) 0 a b
        map_smul' := fun c a ↦ MultilinearMap.ext fun rest ↦ by
          dsimp only [RingHom.id_apply]
          change Φ (Fin.cons (c • a) rest) = c • Φ (Fin.cons a rest)
          simpa only [Fin.update_cons_zero, RingHom.id_apply] using
            Φ.map_update_smul (Fin.cons a rest) 0 c a }
    have hcur_apply : ∀ (m : M) (rest : Fin q → M), Φ_cur m rest = Φ (Fin.cons m rest) :=
      fun _ _ ↦ rfl
    obtain ⟨Pu, hPu⟩ := multilin_quad_expansion (Φ_cur (u 0)) (Fin.tail u) (Fin.tail v)
      (Fin.tail w) (Fin.tail x) (Fin.tail z)
    obtain ⟨Pv, hPv⟩ := multilin_quad_expansion (Φ_cur (v 0)) (Fin.tail u) (Fin.tail v)
      (Fin.tail w) (Fin.tail x) (Fin.tail z)
    obtain ⟨Pw, hPw⟩ := multilin_quad_expansion (Φ_cur (w 0)) (Fin.tail u) (Fin.tail v)
      (Fin.tail w) (Fin.tail x) (Fin.tail z)
    obtain ⟨Px, hPx⟩ := multilin_quad_expansion (Φ_cur (x 0)) (Fin.tail u) (Fin.tail v)
      (Fin.tail w) (Fin.tail x) (Fin.tail z)
    obtain ⟨Pz, hPz⟩ := multilin_quad_expansion (Φ_cur (z 0)) (Fin.tail u) (Fin.tail v)
      (Fin.tail w) (Fin.tail x) (Fin.tail z)
    let S_fn (m : M) := ∑ r : Fin q, Φ_cur m (Function.update (Fin.tail u) r (Fin.tail v r))
    let Q_fn (m : M) (Pm : Polynomial R) : Polynomial R :=
      Polynomial.C (Φ_cur m (Fin.tail u)) + Polynomial.X * Polynomial.C (S_fn m) +
        Polynomial.X ^ 2 * Pm
    let P_tot : Polynomial R :=
      Pu + Polynomial.C (S_fn (v 0)) + Polynomial.X * Pv + Q_fn (w 0) Pw +
        Polynomial.X * Q_fn (x 0) Px + Polynomial.X ^ 2 * Q_fn (z 0) Pz
    refine ⟨P_tot, fun t ↦ ?_⟩
    have hcons : (fun r : Fin (q + 1) ↦
        u r + t • v r + (t ^ 2) • w r + (t ^ 3) • x r + (t ^ 4) • z r) =
      Fin.cons (u 0 + t • v 0 + (t ^ 2) • w 0 + (t ^ 3) • x 0 + (t ^ 4) • z 0)
        (fun r : Fin q ↦ Fin.tail u r + t • Fin.tail v r + (t ^ 2) • Fin.tail w r +
          (t ^ 3) • Fin.tail x r + (t ^ 4) • Fin.tail z r) := by
      ext r; exact Fin.cases rfl (fun _ ↦ rfl) r
    rw [hcons, ← hcur_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hPu t, hPv t, hPw t, hPx t, hPz t]
    have hu_cons : Φ_cur (u 0) (Fin.tail u) = Φ u := congrArg Φ (Fin.cons_self_tail u)
    have hv_cons : Φ_cur (v 0) (Fin.tail u) = Φ (Function.update u 0 (v 0)) := by
      rw [hcur_apply]; congr 1; ext r; exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.tail]) r
    have hsum_succ : S_fn (u 0) = ∑ r : Fin q, Φ (Function.update u r.succ (v r.succ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hcur_apply, hcons_upd, Fin.cons_self_tail]; rfl
    rw [Fin.sum_univ_succ, ← hv_cons, ← hsum_succ, ← hu_cons]
    simp only [P_tot, Q_fn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring

private theorem eq_zero_of_linear_plus_sq_poly {K : Type*} [Field K] [CharZero K]
    {c : K} (P Q : Polynomial K)
    (h : ∀ n : ℕ,
      c * (n + 1 : K) + (n + 1 : K) ^ 2 * P.eval (n + 1 : K) =
        (n + 1 : K) ^ 2 * Q.eval (n + 1 : K)) :
    c = 0 := by
  classical
  let R : Polynomial K := Polynomial.C c + Polynomial.X * (P - Q)
  have hroots : ∀ n : ℕ, R.IsRoot (n + 1 : K) := by
    intro n
    let t : K := (n + 1 : K)
    have ht_ne : t ≠ 0 := Nat.cast_add_one_ne_zero n
    have heq : c * t + t ^ 2 * P.eval t = t ^ 2 * Q.eval t := h n
    have hsub : t * (c + t * (P.eval t - Q.eval t)) = 0 := by linear_combination heq
    have hval := (mul_eq_zero.mp hsub).resolve_left ht_ne
    simpa [R, t, Polynomial.IsRoot, Polynomial.eval_sub] using hval
  by_contra hc_ne
  have hR_ne : R ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
      add_zero, Polynomial.coeff_zero] at hcoeff
    exact hc_ne hcoeff
  let B := R.roots.card + 1
  have hfin : (Finset.image (fun n : ℕ ↦ (n + 1 : K)) (Finset.range B)).card = B := by
    rw [Finset.card_image_of_injective _ fun n₁ n₂ hn ↦ ?_, Finset.card_range]
    have hn' : (n₁ : K) + 1 = (n₂ : K) + 1 := hn
    exact_mod_cast add_right_cancel hn'
  have hsub : Finset.image (fun n : ℕ ↦ (n + 1 : K)) (Finset.range B) ⊆ R.roots.toFinset := by
    intro x hx; obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]; exact hroots n
  have hle := (hfin ▸ Finset.card_le_card hsub).trans (Multiset.toFinset_card_le R.roots)
  omega

private theorem pow_one_add_sq_expansion (K : Type*) [CommRing K] (m : ℕ) :
    ∃ Q : Polynomial K, ∀ t : K, (1 + t ^ 2) ^ m = 1 + t ^ 2 * Q.eval t := by
  induction m with
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨1 + Q + Polynomial.X ^ 2 * Q, fun t ↦ ?_⟩
    rw [pow_succ, hQ t]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]; ring

private theorem lieDeriv_zero_of_quad_curve {K : Type*} [Field K] [CharZero K] {N q : ℕ}
    (Φ : (Fin q → Matrix (Fin N) (Fin N) K) →ₘₗ[K] K)
    (M H : Matrix (Fin N) (Fin N) K)
    (Gpos Gneg : ℕ → Matrix (Fin N) (Fin N) K)
    (hGpos : ∀ n : ℕ, (1 + ((n + 1 : K)) ^ 2) • Gpos n =
      (1 + ((n + 1 : K)) ^ 2) • (1 : Matrix (Fin N) (Fin N) K) +
        (2 * (n + 1 : K)) • M + ((n + 1 : K) ^ 2) • H)
    (hGneg : ∀ n : ℕ, (1 + ((n + 1 : K)) ^ 2) • Gneg n =
      (1 + ((n + 1 : K)) ^ 2) • (1 : Matrix (Fin N) (Fin N) K) -
        (2 * (n + 1 : K)) • M + ((n + 1 : K) ^ 2) • H)
    (hinv : ∀ (n : ℕ) (A : Fin q → Matrix (Fin N) (Fin N) K),
      Φ (fun r ↦ Gpos n * A r * Gneg n) = Φ A)
    (A : Fin q → Matrix (Fin N) (Fin N) K) :
    lieDerivMultilin M Φ A = 0 := by
  let v : Fin q → Matrix (Fin N) (Fin N) K := fun r ↦ (2 : K) • (M * A r - A r * M)
  let w : Fin q → Matrix (Fin N) (Fin N) K := fun r ↦
    (2 : K) • A r + H * A r + A r * H - (4 : K) • (M * A r * M)
  let x : Fin q → Matrix (Fin N) (Fin N) K := fun r ↦
    (2 : K) • (M * A r * (1 + H) - (1 + H) * A r * M)
  let z : Fin q → Matrix (Fin N) (Fin N) K := fun r ↦ (1 + H) * A r * (1 + H)
  obtain ⟨P, hP⟩ := multilin_quad_expansion Φ A v w x z
  obtain ⟨Q, hQ⟩ := pow_one_add_sq_expansion K (2 * q)
  have hlin : (∑ r : Fin q, Φ (Function.update A r (v r))) = (2 : K) * lieDerivMultilin M Φ A := by
    unfold lieDerivMultilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Φ.map_update_smul A r (2 : K) (M * A r - A r * M), RingHom.id_apply, smul_eq_mul]
  suffices h2 : (2 : K) * lieDerivMultilin M Φ A = 0 by
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  refine eq_zero_of_linear_plus_sq_poly P (Polynomial.C (Φ A) * Q) fun n ↦ ?_
  let t : K := (n + 1 : K)
  have hquad_entry : ∀ r : Fin q,
      ((1 + t ^ 2) ^ 2) • (Gpos n * A r * Gneg n) =
        A r + t • v r + (t ^ 2) • w r + (t ^ 3) • x r + (t ^ 4) • z r := by
    intro r
    have hp := hGpos n
    have hn := hGneg n
    calc ((1 + t ^ 2) ^ 2) • (Gpos n * A r * Gneg n)
        = ((1 + t ^ 2) • Gpos n) * A r * ((1 + t ^ 2) • Gneg n) := by
          rw [sq, mul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = ((1 + t ^ 2) • 1 + (2 * t) • M + (t ^ 2) • H) * A r *
            ((1 + t ^ 2) • 1 - (2 * t) • M + (t ^ 2) • H) := by rw [hp, hn]
      _ = A r + t • v r + (t ^ 2) • w r + (t ^ 3) • x r + (t ^ 4) • z r := by
          dsimp only [v, w, x, z]
          simp only [add_mul, mul_add, mul_sub, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, one_mul, mul_one, Matrix.mul_assoc, smul_add, smul_sub,
            smul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  have hscale : Φ (fun r ↦ ((1 + t ^ 2) ^ 2) • (Gpos n * A r * Gneg n)) =
      (1 + t ^ 2) ^ (2 * q) * Φ A := by
    rw [Φ.map_smul_univ (fun _ : Fin q ↦ (1 + t ^ 2) ^ 2), RingHom.id_apply, hinv n A,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, smul_eq_mul]
  have hlhs : Φ (fun r ↦ ((1 + t ^ 2) ^ 2) • (Gpos n * A r * Gneg n)) =
      Φ A + t * ((2 : K) * lieDerivMultilin M Φ A) + t ^ 2 * P.eval t := by
    rw [show (fun r ↦ ((1 + t ^ 2) ^ 2) • (Gpos n * A r * Gneg n)) =
      (fun r ↦ A r + t • v r + (t ^ 2) • w r + (t ^ 3) • x r + (t ^ 4) • z r) from
      funext hquad_entry, hP t, hlin]
  rw [hlhs, hQ t] at hscale
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  linear_combination hscale

/-- **Orthogonal Infinitesimal Invariance**: if a real $q$-multilinear matrix form $\Phi$ is
invariant under conjugation by $\mathrm{SO}(N)$, then $\mathcal{L}_{E_{ab} - E_{ba}} \Phi = 0$ for
all distinct indices $a \ne b$ in `Fin N`. -/
theorem lieDerivMultilin_orthog_eq_zero {N q : ℕ}
    (Φ : (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ)
    (hinv : ∀ (k : Matrix (Fin N) (Fin N) ℝ), k * kᵀ = 1 → k.det = 1 →
      ∀ (A : Fin q → Matrix (Fin N) (Fin N) ℝ), Φ (fun r ↦ k * A r * kᵀ) = Φ A)
    {a b : Fin N} (hab : a ≠ b) (A : Fin q → Matrix (Fin N) (Fin N) ℝ) :
    lieDerivMultilin (Matrix.single a b 1 - Matrix.single b a 1) Φ A = 0 := by
  refine lieDeriv_zero_of_quad_curve Φ (Matrix.single a b 1 - Matrix.single b a 1)
    ((-2 : ℝ) • (Matrix.single a a 1 + Matrix.single b b 1))
    (fun n ↦ cayleyOrthogMat a b (n + 1 : ℝ))
    (fun n ↦ (cayleyOrthogMat a b (n + 1 : ℝ))ᵀ)
    (fun n ↦ ?_) (fun n ↦ ?_)
    (fun n B ↦ hinv (cayleyOrthogMat a b (n + 1 : ℝ))
      (cayleyOrthogMat_mul_transpose hab (n + 1 : ℝ))
      (cayleyOrthogMat_det hab (n + 1 : ℝ)) B) A
  · unfold cayleyOrthogMat
    rw [smul_add, smul_add, smul_smul, cayley_quad_cos (n + 1 : ℝ), smul_smul,
      cayley_quad_sin (n + 1 : ℝ)]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [cayleyOrthogMat_transpose]
    unfold cayleyOrthogMat
    have hcos : (1 + (n + 1 : ℝ) ^ 2) * (cayleyCos (-(n + 1 : ℝ)) - 1) =
        -(2 * (n + 1 : ℝ) ^ 2) := by
      simpa only [cayleyCos_neg] using cayley_quad_cos (n + 1 : ℝ)
    have hsin : (1 + (n + 1 : ℝ) ^ 2) * cayleySin (-(n + 1 : ℝ)) = -(2 * (n + 1 : ℝ)) := by
      rw [cayleySin_neg, mul_neg, cayley_quad_sin (n + 1 : ℝ)]
    rw [smul_add, smul_add, smul_smul, hcos, smul_smul, hsin]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Real-part or imaginary-part projection onto `hermCartanSpace N` indexed by a `Bool` flag. -/
@[expose]
def hermBoolProj (N : ℕ) (b : Bool) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] hermCartanSpace N :=
  if b then
    (hermCartanProj N).comp
      ({ toFun := fun Z ↦ (-Complex.I) • Z
         map_add' := fun X Y ↦ smul_add (-Complex.I) X Y
         map_smul' := fun c X ↦ smul_comm (-Complex.I) c X } :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)
  else hermCartanProj N

private theorem hermBoolProj_false_mul_I {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) :
    hermBoolProj N false (Complex.I • Z) = -hermBoolProj N true Z := by
  unfold hermBoolProj
  simp only [Bool.false_eq_true, ↓reduceIte]
  change hermCartanProj N (Complex.I • Z) = -hermCartanProj N ((-Complex.I) • Z)
  apply Subtype.ext
  have hsum : Complex.I • Z + (Complex.I • Z)ᴴ =
      -((-Complex.I) • Z + ((-Complex.I) • Z)ᴴ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul', map_neg, Complex.star_def, Complex.conj_I]
    ring
  rw [Submodule.coe_neg]
  change (2⁻¹ : ℝ) • (Complex.I • Z + (Complex.I • Z)ᴴ) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • (Complex.I • Z + (Complex.I • Z)ᴴ)).trace) • 1 =
    -((2⁻¹ : ℝ) • ((-Complex.I) • Z + ((-Complex.I) • Z)ᴴ) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℝ) • ((-Complex.I) • Z + ((-Complex.I) • Z)ᴴ)).trace) • 1)
  rw [hsum, smul_neg, Matrix.trace_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem hermBoolProj_true_mul_I {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) :
    hermBoolProj N true (Complex.I • Z) = hermBoolProj N false Z := by
  unfold hermBoolProj
  simp only [↓reduceIte]
  change hermCartanProj N ((-Complex.I) • (Complex.I • Z)) = hermCartanProj N Z
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem complexifyHermEval_update_add {N q : ℕ} [DecidableEq (Fin q)]
    (ω : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ)
    (Z : Fin q → Matrix (Fin N) (Fin N) ℂ) (r : Fin q)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
      (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r (X + Y) k)) : ℂ)) =
    (∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
      (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r X k)) : ℂ)) +
    (∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
      (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r Y k)) : ℂ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_add]
  congr 1
  let base : Fin q → hermCartanSpace N := fun k ↦ hermBoolProj N (b k) (Z k)
  have hupd : ∀ W, (fun k ↦ hermBoolProj N (b k) (Function.update Z r W k)) =
      Function.update base r (hermBoolProj N (b r) W) := fun W ↦ by
    ext k; by_cases hkr : k = r <;> simp [base, hkr]
  rw [hupd (X + Y), map_add, hupd X, hupd Y, ω.map_update_add, Complex.ofReal_add]

/-- Canonical $\mathbb{C}$-multilinear alternating extension of a real-valued alternating $q$-form
$\omega$ on `hermCartanSpace N` to $\mathrm{Mat}_N(\mathbb{C})$ (vanishing on scalar matrices and
restricting to $\omega$ on $\mathfrak{p}_{\mathbb{C}}(N)$). -/
@[expose]
def complexifyHermForm {N q : ℕ} (ω : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ) :
    Matrix (Fin N) (Fin N) ℂ [⋀^Fin q]→ₗ[ℂ] ℂ where
  toFun Z :=
    ∑ b : Fin q → Bool,
      Complex.I ^ (Finset.univ.filter fun r ↦ b r).card *
        (ω (fun r ↦ hermBoolProj N (b r) (Z r)) : ℂ)
  map_update_add' Z r X Y := by
    cases Subsingleton.elim ‹DecidableEq (Fin q)› (instDecidableEqFin q)
    exact complexifyHermEval_update_add ω Z r X Y
  map_update_smul' Z r c X := by
    dsimp only [RingHom.id_apply]
    cases Subsingleton.elim ‹DecidableEq (Fin q)› (instDecidableEqFin q)
    have hreal : ∀ (t : ℝ) (W : Matrix (Fin N) (Fin N) ℂ),
        (∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
          (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r (t • W) k)) : ℂ)) =
        (t : ℂ) * ∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
          (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r W k)) : ℂ) := by
      intro t W
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      let baseW : Fin q → hermCartanSpace N :=
        fun k ↦ hermBoolProj N (b k) (Function.update Z r W k)
      have hupd : (fun k ↦ hermBoolProj N (b k) (Function.update Z r (t • W) k)) =
          Function.update baseW r (t • baseW r) := by
        ext k; by_cases hkr : k = r <;> simp [baseW, hkr, map_smul]
      rw [hupd, ω.map_update_smul, Function.update_eq_self, smul_eq_mul, Complex.ofReal_mul]
      ring
    have himag : ∀ W : Matrix (Fin N) (Fin N) ℂ,
        (∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
          (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r (Complex.I • W) k)) : ℂ)) =
        Complex.I * ∑ b : Fin q → Bool, Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
          (ω (fun k ↦ hermBoolProj N (b k) (Function.update Z r W k)) : ℂ) := by
      intro W
      rw [Finset.mul_sum]
      let flipR : (Fin q → Bool) ≃ (Fin q → Bool) :=
        { toFun := fun b ↦ Function.update b r (!b r)
          invFun := fun b ↦ Function.update b r (!b r)
          left_inv := fun b ↦ by ext k; by_cases h : k = r <;> simp [h]
          right_inv := fun b ↦ by ext k; by_cases h : k = r <;> simp [h] }
      refine Fintype.sum_equiv flipR _ _ fun b ↦ ?_
      by_cases hbr : b r
      · have hcard : (Finset.univ.filter fun k ↦ flipR b k).card + 1 =
            (Finset.univ.filter fun k ↦ b k).card := by
          have hins : Finset.univ.filter (fun k ↦ b k) =
              insert r (Finset.univ.filter fun k ↦ flipR b k) := by
            ext k; by_cases hkr : k = r <;> simp [flipR, hkr, hbr]
          rw [hins, Finset.card_insert_of_notMem (by simp [flipR, hbr])]
        have hfn : (fun k ↦ hermBoolProj N (b k) (Function.update Z r (Complex.I • W) k)) =
            fun k ↦ hermBoolProj N (flipR b k) (Function.update Z r W k) := by
          ext k
          by_cases hkr : k = r
          · subst hkr; simp [flipR, hbr, hermBoolProj_true_mul_I]
          · simp [flipR, hkr]
        rw [hfn, ← hcard, pow_succ]
        ring
      · have hcard : (Finset.univ.filter fun k ↦ flipR b k).card =
            (Finset.univ.filter fun k ↦ b k).card + 1 := by
          have hins : Finset.univ.filter (fun k ↦ flipR b k) =
              insert r (Finset.univ.filter fun k ↦ b k) := by
            ext k; by_cases hkr : k = r <;> simp [flipR, hkr, hbr]
          rw [hins, Finset.card_insert_of_notMem (by simp [hbr])]
        let rhsVec : Fin q → hermCartanSpace N :=
          fun k ↦ hermBoolProj N (flipR b k) (Function.update Z r W k)
        have hfn : (fun k ↦ hermBoolProj N (b k) (Function.update Z r (Complex.I • W) k)) =
            Function.update rhsVec r (-rhsVec r) := by
          ext k
          by_cases hkr : k = r
          · subst hkr; simp [rhsVec, flipR, hbr, hermBoolProj_false_mul_I]
          · simp [rhsVec, flipR, hkr]
        rw [hfn, ω.map_update_neg, Function.update_eq_self, Complex.ofReal_neg, hcard, pow_succ]
        dsimp only [rhsVec]
        calc Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
              -(ω (fun k ↦ hermBoolProj N (flipR b k) (Function.update Z r W k)) : ℂ)
            = -(Complex.I * Complex.I) * Complex.I ^ (Finset.univ.filter fun k ↦ b k).card *
                -(ω (fun k ↦ hermBoolProj N (flipR b k) (Function.update Z r W k)) : ℂ) := by
              rw [Complex.I_mul_I]; ring
          _ = Complex.I * (Complex.I ^ (Finset.univ.filter fun k ↦ b k).card * Complex.I *
                (ω (fun k ↦ hermBoolProj N (flipR b k) (Function.update Z r W k)) : ℂ)) := by
              ring
    have hc_decomp : c • X = c.re • X + c.im • (Complex.I • X) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring
    rw [hc_decomp, complexifyHermEval_update_add ω Z r (c.re • X) (c.im • (Complex.I • X)),
      hreal c.re X, hreal c.im (Complex.I • X), himag X, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  map_eq_zero_of_eq' Z i j hZij hij := by
    let swapBool : (Fin q → Bool) ≃ (Fin q → Bool) :=
      Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)
    exact Finset.sum_involution (fun b _ ↦ swapBool b)
      (fun b _ ↦ by
        have hcard : (Finset.univ.filter fun k ↦ swapBool b k).card =
            (Finset.univ.filter fun k ↦ b k).card := by
          refine Finset.card_bij (fun k _ ↦ Equiv.swap i j k)
            (fun k hk ↦ by simpa [swapBool] using hk)
            (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
            (fun k hk ↦ ⟨Equiv.swap i j k, by simpa [swapBool] using hk, by simp⟩)
        rw [hcard, ← mul_add]
        have hvec : (fun k ↦ hermBoolProj N (swapBool b k) (Z k)) =
            (fun k ↦ hermBoolProj N (b k) (Z k)) ∘ Equiv.swap i j := by
          ext k
          simp [swapBool, Equiv.apply_swap_eq_self hZij k]
        rw [hvec, ω.map_swap _ hij, Complex.ofReal_neg, add_neg_cancel, mul_zero])
      (fun b _ hne hfix ↦ by
        have hb_eq : b i = b j := by simpa [swapBool] using congrFun hfix j
        have hv_eq : hermBoolProj N (b i) (Z i) = hermBoolProj N (b j) (Z j) := by
          rw [hb_eq, hZij]
        exact hne (by rw [ω.map_eq_zero_of_eq _ hv_eq hij, Complex.ofReal_zero, mul_zero]))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b _ ↦ by ext k; simp [swapBool])

/-- Restricting `complexifyHermForm ω` to `hermCartanSpace N` recovers `(ω X : ℂ)`. -/
@[scoped simp]
theorem complexifyHermForm_coe {N q : ℕ} (ω : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ)
    (X : Fin q → hermCartanSpace N) :
    complexifyHermForm ω (fun r ↦ (X r).1) = (ω X : ℂ) := by
  change (∑ b : Fin q → Bool, _) = (ω X : ℂ)
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · simp [hermBoolProj]
  · intro b _ hb_ne
    have hex : ∃ r : Fin q, b r = true := by
      by_contra hall
      apply hb_ne
      ext r
      cases hbr : b r
      · rfl
      · exact False.elim (hall ⟨r, hbr⟩)
    obtain ⟨r, hr⟩ := hex
    have him0 : hermBoolProj N true (X r).1 = 0 := by
      unfold hermBoolProj
      simp only [↓reduceIte]
      change hermCartanProj N ((-Complex.I) • (X r).1) = 0
      apply Subtype.ext
      have hskew : (-Complex.I) • (X r).1 + ((-Complex.I) • (X r).1)ᴴ = 0 := by
        rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
          (X r).2.1.eq, neg_smul, neg_add_cancel]
      change (2⁻¹ : ℝ) • ((-Complex.I) • (X r).1 + ((-Complex.I) • (X r).1)ᴴ) - _ = 0
      rw [hskew, smul_zero, Matrix.trace_zero, mul_zero, zero_smul, sub_zero]
    have hcoord0 : hermBoolProj N (b r) (X r).1 = 0 := by simp [hr, him0]
    rw [ω.map_coord_zero r hcoord0, Complex.ofReal_zero, mul_zero]
  · intro h_abs
    exact False.elim (h_abs (Finset.mem_univ _))

/-- If `ω ∈ unitaryInvSubmodule N q`, then `complexifyHermForm ω` is invariant under conjugation by
every $U \in \mathrm{SU}(N)$. -/
theorem complexifyHermForm_conj_unitary {N q : ℕ} {ω : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ}
    (hω : ω ∈ unitaryInvSubmodule N q) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (Z : Fin q → Matrix (Fin N) (Fin N) ℂ) :
    complexifyHermForm ω (fun r ↦ U.1 * Z r * U.1ᴴ) = complexifyHermForm ω Z := by
  change (∑ b : Fin q → Bool, _) = ∑ b : Fin q → Bool, _
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (_ * ·) (congrArg Complex.ofReal ?_)
  have him : ∀ r, hermBoolProj N true (U.1 * Z r * U.1ᴴ) =
      unitaryCartanConj U (hermBoolProj N true (Z r)) := by
    intro r
    unfold hermBoolProj
    simp only [↓reduceIte]
    change hermCartanProj N ((-Complex.I) • (U.1 * Z r * U.1ᴴ)) = _
    have hsmul : (-Complex.I) • (U.1 * Z r * U.1ᴴ) = U.1 * ((-Complex.I) • Z r) * U.1ᴴ := by
      rw [← smul_mul_assoc, ← mul_smul_comm]
    rw [hsmul, hermCartanProj_conj_unitary]
    rfl
  have hvec : (fun r ↦ hermBoolProj N (b r) (U.1 * Z r * U.1ᴴ)) =
      fun r ↦ unitaryCartanConj U (hermBoolProj N (b r) (Z r)) := by
    funext r
    cases hbr : b r
    · simpa [hermBoolProj] using hermCartanProj_conj_unitary U (Z r)
    · exact him r
  rw [hvec]
  exact AlternatingMap.congr_fun (hω U) (fun r ↦ hermBoolProj N (b r) (Z r))

/-- **Full $\mathfrak{gl}_N(\mathbb{C})$ Infinitesimal Invariance**: for every
`ω ∈ unitaryInvSubmodule N q` and every matrix $M \in \mathrm{Mat}_N(\mathbb{C})$,
`lieDerivMultilin M (complexifyHermForm ω).toMultilinearMap = 0`. -/
theorem lieDerivMultilin_complexify_eq_zero {N q : ℕ} {ω : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ}
    (hω : ω ∈ unitaryInvSubmodule N q) (M : Matrix (Fin N) (Fin N) ℂ)
    (Z : Fin q → Matrix (Fin N) (Fin N) ℂ) :
    lieDerivMultilin M (complexifyHermForm ω).toMultilinearMap Z = 0 := by
  let Φ := (complexifyHermForm ω).toMultilinearMap
  have hlin_add : ∀ M₁ M₂, lieDerivMultilin (M₁ + M₂) Φ Z =
      lieDerivMultilin M₁ Φ Z + lieDerivMultilin M₂ Φ Z := fun M₁ M₂ ↦ by
    unfold lieDerivMultilin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_mul, mul_add, add_sub_add_comm, Φ.map_update_add]
  have hlin_smul : ∀ (c : ℂ) M₁, lieDerivMultilin (c • M₁) Φ Z =
      c * lieDerivMultilin M₁ Φ Z := fun c M₁ ↦ by
    unfold lieDerivMultilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, Φ.map_update_smul,
      RingHom.id_apply, smul_eq_mul]
  have hlin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℂ),
      lieDerivMultilin (∑ x ∈ s, f x) Φ Z = ∑ x ∈ s, lieDerivMultilin (f x) Φ Z := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      unfold lieDerivMultilin
      simp only [Finset.sum_empty, zero_mul, mul_zero, sub_self]
      exact Finset.sum_eq_zero fun r _ ↦ Φ.map_coord_zero r (Function.update_self r 0 Z)
    | insert x₀ s hx₀ ih =>
      rw [Finset.sum_insert hx₀, hlin_add, ih, Finset.sum_insert hx₀]
  have hcC : ∀ n : ℕ, (1 + ((n + 1 : ℂ)) ^ 2) * ((cayleyCos (n + 1 : ℝ) : ℂ) - 1) =
      -(2 * (n + 1 : ℂ) ^ 2) := fun n ↦ by exact_mod_cast cayley_quad_cos (n + 1 : ℝ)
  have hsC : ∀ n : ℕ, (1 + ((n + 1 : ℂ)) ^ 2) * (cayleySin (n + 1 : ℝ) : ℂ) =
      2 * (n + 1 : ℂ) := fun n ↦ by exact_mod_cast cayley_quad_sin (n + 1 : ℝ)
  have hcC_neg : ∀ n : ℕ, (1 + ((n + 1 : ℂ)) ^ 2) * ((cayleyCos (-(n + 1 : ℝ)) : ℂ) - 1) =
      -(2 * (n + 1 : ℂ) ^ 2) := fun n ↦ by rw [cayleyCos_neg]; exact hcC n
  have hsC_neg : ∀ n : ℕ, (1 + ((n + 1 : ℂ)) ^ 2) * (cayleySin (-(n + 1 : ℝ)) : ℂ) =
      -(2 * (n + 1 : ℂ)) := fun n ↦ by
    rw [cayleySin_neg, Complex.ofReal_neg, mul_neg, hsC n]
  have hoff_skew : ∀ {a b : Fin N}, a ≠ b →
      lieDerivMultilin (Matrix.single a b 1 - Matrix.single b a 1) Φ Z = 0 := fun {a b} hab ↦ by
    refine lieDeriv_zero_of_quad_curve Φ (Matrix.single a b 1 - Matrix.single b a 1)
      ((-2 : ℂ) • (Matrix.single a a 1 + Matrix.single b b 1))
      (fun n ↦ (cayleyOrthogMat a b (n + 1 : ℝ)).map Complex.ofRealHom)
      (fun n ↦ ((cayleyOrthogMat a b (n + 1 : ℝ))ᵀ).map Complex.ofRealHom)
      (fun n ↦ ?_) (fun n ↦ ?_) (fun n B ↦ ?_) Z
    · ext i j
      simp only [cayleyOrthogMat, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
      push_cast
      simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination (if a = i ∧ a = j then (1 : ℂ) else 0) * hcC n +
        (if b = i ∧ b = j then (1 : ℂ) else 0) * hcC n +
        ((if a = i ∧ b = j then (1 : ℂ) else 0) - (if b = i ∧ a = j then 1 else 0)) * hsC n
    · rw [cayleyOrthogMat_transpose]
      ext i j
      simp only [cayleyOrthogMat, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
      push_cast
      simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination (if a = i ∧ a = j then (1 : ℂ) else 0) * hcC_neg n +
        (if b = i ∧ b = j then (1 : ℂ) else 0) * hcC_neg n +
        ((if a = i ∧ b = j then (1 : ℂ) else 0) - (if b = i ∧ a = j then 1 else 0)) * hsC_neg n
    · let Umat := (cayleyOrthogMat a b (n + 1 : ℝ)).map Complex.ofRealHom
      have hU_H : Umatᴴ = ((cayleyOrthogMat a b (n + 1 : ℝ))ᵀ).map Complex.ofRealHom := by
        ext i j; simp [Umat]
      have hU_mem : Umat ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
        ⟨by rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hU_H,
              ← Matrix.map_mul, cayleyOrthogMat_mul_transpose hab (n + 1 : ℝ),
              Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)],
         by change Umat.det = 1
            rw [show Umat = Complex.ofRealHom.mapMatrix (cayleyOrthogMat a b (n + 1 : ℝ)) from rfl,
              ← Complex.ofRealHom.map_det, cayleyOrthogMat_det hab (n + 1 : ℝ), map_one]⟩
      simpa [Φ, Umat, hU_H] using complexifyHermForm_conj_unitary hω ⟨Umat, hU_mem⟩ B
  have hsingle_H : ∀ x y : Fin N,
      (Matrix.single x y (1 : ℂ))ᴴ = Matrix.single y x 1 := fun x y ↦ by
    ext i j; simp [Matrix.single_apply, and_comm]
  have hoff_symm : ∀ {a b : Fin N}, a ≠ b →
      lieDerivMultilin (Complex.I • (Matrix.single a b 1 + Matrix.single b a 1)) Φ Z = 0 :=
    fun {a b} hab ↦ by
      have hH : ∀ s : ℝ, (cayleyUnitarySymm a b s)ᴴ = cayleyUnitarySymm a b (-s) := fun s ↦ by
        simp only [cayleyUnitarySymm, cayleyCos_neg, cayleySin_neg, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hsingle_H, star_sub, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one, Complex.ofReal_neg,
          mul_neg, neg_mul, add_comm (Matrix.single b a (1 : ℂ))]
      refine lieDeriv_zero_of_quad_curve Φ
        (Complex.I • (Matrix.single a b 1 + Matrix.single b a 1))
        ((-2 : ℂ) • (Matrix.single a a 1 + Matrix.single b b 1))
        (fun n ↦ cayleyUnitarySymm a b (n + 1 : ℝ))
        (fun n ↦ (cayleyUnitarySymm a b (n + 1 : ℝ))ᴴ)
        (fun n ↦ ?_) (fun n ↦ ?_)
        (fun n B ↦ complexifyHermForm_conj_unitary hω ⟨cayleyUnitarySymm a b (n + 1 : ℝ),
          cayleyUnitarySymm_mem_specialUnitary hab (n + 1 : ℝ)⟩ B) Z
      · ext i j
        simp only [cayleyUnitarySymm, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.single_apply, smul_eq_mul]
        linear_combination (if a = i ∧ a = j then (1 : ℂ) else 0) * hcC n +
          (if b = i ∧ b = j then (1 : ℂ) else 0) * hcC n +
          Complex.I * ((if a = i ∧ b = j then (1 : ℂ) else 0) +
            (if b = i ∧ a = j then 1 else 0)) * hsC n
      · rw [hH]
        ext i j
        simp only [cayleyUnitarySymm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
        linear_combination (if a = i ∧ a = j then (1 : ℂ) else 0) * hcC_neg n +
          (if b = i ∧ b = j then (1 : ℂ) else 0) * hcC_neg n +
          Complex.I * ((if a = i ∧ b = j then (1 : ℂ) else 0) +
            (if b = i ∧ a = j then 1 else 0)) * hsC_neg n
  have hoff_single : ∀ {a b : Fin N}, a ≠ b →
      lieDerivMultilin (Matrix.single a b 1) Φ Z = 0 := fun {a b} hab ↦ by
    have hcomb : (Matrix.single a b (1 : ℂ)) =
        (2⁻¹ : ℂ) • (Matrix.single a b 1 - Matrix.single b a 1) +
          (-(2⁻¹ : ℂ) * Complex.I) • (Complex.I • (Matrix.single a b 1 + Matrix.single b a 1)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_assoc (-(2⁻¹ : ℂ)) Complex.I Complex.I, Complex.I_mul_I]
      ring
    rw [hcomb, hlin_add, hlin_smul, hlin_smul, hoff_skew hab, hoff_symm hab, mul_zero, mul_zero,
      add_zero]
  have hdiag_diff : ∀ a b : Fin N,
      lieDerivMultilin (Matrix.single a a 1 - Matrix.single b b 1) Φ Z = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [sub_self]
      unfold lieDerivMultilin
      simp only [zero_mul, mul_zero, sub_self]
      exact Finset.sum_eq_zero fun r _ ↦ Φ.map_coord_zero r (Function.update_self r 0 Z)
    · have hH : ∀ s : ℝ, (cayleyUnitaryDiag a b s)ᴴ = cayleyUnitaryDiag a b (-s) := fun s ↦ by
        simp only [cayleyUnitaryDiag, cayleyCos_neg, cayleySin_neg, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hsingle_H, star_add, star_sub,
          star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one,
          Complex.ofReal_neg, mul_neg, neg_mul]
      have hI : lieDerivMultilin
          (Complex.I • (Matrix.single a a 1 - Matrix.single b b 1)) Φ Z = 0 := by
        refine lieDeriv_zero_of_quad_curve Φ
          (Complex.I • (Matrix.single a a 1 - Matrix.single b b 1))
          ((-2 : ℂ) • (Matrix.single a a 1 + Matrix.single b b 1))
          (fun n ↦ cayleyUnitaryDiag a b (n + 1 : ℝ))
          (fun n ↦ (cayleyUnitaryDiag a b (n + 1 : ℝ))ᴴ)
          (fun n ↦ ?_) (fun n ↦ ?_)
          (fun n B ↦ complexifyHermForm_conj_unitary hω ⟨cayleyUnitaryDiag a b (n + 1 : ℝ),
            cayleyUnitaryDiag_mem_specialUnitary hab (n + 1 : ℝ)⟩ B) Z
        · ext i j
          simp only [cayleyUnitaryDiag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
          linear_combination (if a = i ∧ a = j then (1 : ℂ) else 0) * (hcC n + Complex.I * hsC n) +
            (if b = i ∧ b = j then (1 : ℂ) else 0) * (hcC n - Complex.I * hsC n)
        · rw [hH]
          ext i j
          simp only [cayleyUnitaryDiag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
          linear_combination
            (if a = i ∧ a = j then (1 : ℂ) else 0) * (hcC_neg n + Complex.I * hsC_neg n) +
            (if b = i ∧ b = j then (1 : ℂ) else 0) * (hcC_neg n - Complex.I * hsC_neg n)
      rw [hlin_smul] at hI
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  have hid : lieDerivMultilin (1 : Matrix (Fin N) (Fin N) ℂ) Φ Z = 0 := by
    unfold lieDerivMultilin
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [one_mul, mul_one, sub_self]
    exact Φ.map_coord_zero r (Function.update_self r 0 Z)
  have hdiag_single : ∀ a : Fin N, lieDerivMultilin (Matrix.single a a 1) Φ Z = 0 := by
    intro a
    have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le a.1) a.2
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hdecomp : (N : ℂ) • (Matrix.single a a (1 : ℂ)) =
        (1 : Matrix (Fin N) (Fin N) ℂ) +
          ∑ b : Fin N, (Matrix.single a a (1 : ℂ) - Matrix.single b b 1) := by
      ext i j
      have h1 : (∑ b : Fin N, Matrix.single b b (1 : ℂ) i j) =
          (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
        by_cases hij : i = j
        · subst hij; simp [Matrix.single_apply]
        · simp [Matrix.single_apply, Matrix.one_apply_ne hij, hij]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, h1]
      ring
    have h0 := congrArg (fun X ↦ lieDerivMultilin X Φ Z) hdecomp
    rw [hlin_smul, hlin_add, hid, zero_add, hlin_sum] at h0
    have hsum0 : (∑ b : Fin N, lieDerivMultilin (Matrix.single a a 1 - Matrix.single b b 1) Φ Z) =
        0 := Finset.sum_eq_zero fun b _ ↦ hdiag_diff a b
    rw [hsum0] at h0
    exact (mul_eq_zero.mp h0).resolve_left hN_ne
  have hM_expand : M = ∑ p : Fin N × Fin N, M p.1 p.2 • Matrix.single p.1 p.2 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [hne]
    · intro h_abs
      exact False.elim (h_abs (Finset.mem_univ _))
  rw [hM_expand]
  change lieDerivMultilin (∑ p : Fin N × Fin N, M p.1 p.2 • Matrix.single p.1 p.2 1) Φ Z = 0
  rw [hlin_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hlin_smul]
  by_cases hp : p.1 = p.2
  · rw [hp, hdiag_single p.2, mul_zero]
  · rw [hoff_single hp, mul_zero]

end LieDerivExtraction

end PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
