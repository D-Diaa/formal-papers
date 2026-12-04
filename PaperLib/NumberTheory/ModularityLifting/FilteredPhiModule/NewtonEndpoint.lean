module

public import PaperLib.RepresentationTheory.Semilinear.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Semilinear Basis Matrices and Newton Endpoints

This module develops totalized integer extractions of additive valuations, $\sigma$-invariant and
unramified $p$-adic valuations, $\sigma$-semilinear basis matrices $A_b(\varphi)$, and canonical
basis-independent Newton endpoints $t_{N, v}(\varphi)$ on finite-dimensional vector spaces.

We establish basis independence, short exact sequence additivity, and Kronecker tensor additivity
of Newton endpoints under $\sigma$-invariant additive valuations, together with concrete
$\mathbb{Q}_p$ unramified $p$-adic valuation witnesses.

## Main declarations

* `AddValuation.intVal`, `AddValuation.IsSigmaInvariant`,
  `AddValuation.IsUnramifiedPadicValuation`: totalized integer valuation extraction and
  $\sigma$-invariant / unramified $p$-adic valuation predicates.
* `Module.Basis.semilinearToMatrix`, `Module.Basis.newtonEndpoint`,
  `Module.Basis.newtonEndpoint_eq`: $\sigma$-semilinear basis matrix $A_b(\varphi)$, basis Newton
  endpoint $v_0(\det A_b(\varphi))$, and basis independence.
* `LinearEquiv.newtonEndpoint`, `LinearEquiv.newtonEndpoint_eq_basis`,
  `LinearEquiv.newtonEndpoint_eq_add_of_exact`: canonical basis-independent Newton endpoint on
  finite-dimensional vector spaces and additivity on short exact sequences.
* `LinearEquiv.semilinearTensorCongr`, `LinearEquiv.newtonEndpoint_semilinearTensorCongr`:
  $\sigma$-semilinear tensor product equivalence $\varphi_1 \otimes \varphi_2$ and Kronecker
  tensor additivity of Newton endpoints.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Integer valuation extraction and unramified $p$-adic valuations -/

namespace AddValuation

section Ring
variable {K₀ : Type*} [Ring K₀]

/-- The totalized integer valuation $v_0 : K_0 \to \mathbb{Z}$ extracted from an additive valuation
$v : K_0 \to \mathbb{Z} \cup \{\infty\}$, sending $x$ to $v(x)$ when $v(x) \ne \top$ and to $0$
when $v(x) = \top$. -/
def intVal (v : AddValuation K₀ (WithTop ℤ)) (x : K₀) : ℤ :=
  (v x).untopD 0

/-- Unfolded definition of `AddValuation.intVal`. -/
theorem intVal_def (v : AddValuation K₀ (WithTop ℤ)) (x : K₀) :
    v.intVal x = (v x).untopD 0 := rfl

/-- The totalized integer valuation of $0$ is $0$. -/
@[simp, grind =]
theorem intVal_zero (v : AddValuation K₀ (WithTop ℤ)) :
    v.intVal 0 = 0 := by simp [intVal]

/-- The totalized integer valuation of $1$ is $0$. -/
@[simp, grind =]
theorem intVal_one (v : AddValuation K₀ (WithTop ℤ)) :
    v.intVal 1 = 0 := by simp [intVal]

/-- Negation preserves the totalized integer valuation `v.intVal`. -/
@[simp]
theorem intVal_neg (v : AddValuation K₀ (WithTop ℤ)) (x : K₀) :
    v.intVal (-x) = v.intVal x := by simp [intVal]

/-- An additive valuation $v$ on $K_0$ is $\sigma$-**invariant** along $\sigma : K_0 \to K_0$ if
$v(\sigma(x)) = v(x)$ for every $x \in K_0$. -/
def IsSigmaInvariant (σ : K₀ →+* K₀) (v : AddValuation K₀ (WithTop ℤ)) : Prop :=
  ∀ x : K₀, v (σ x) = v x

/-- Unfolded definition of `AddValuation.IsSigmaInvariant`. -/
theorem isSigmaInvariant_def (σ : K₀ →+* K₀) (v : AddValuation K₀ (WithTop ℤ)) :
    v.IsSigmaInvariant σ = ∀ x : K₀, v (σ x) = v x := rfl

/-- Equivalence characterization of `AddValuation.IsSigmaInvariant`. -/
@[simp, grind =]
theorem isSigmaInvariant_iff {σ : K₀ →+* K₀} {v : AddValuation K₀ (WithTop ℤ)} :
    v.IsSigmaInvariant σ ↔ ∀ x : K₀, v (σ x) = v x := Iff.rfl

/-- If $v$ is $\sigma$-invariant, then its totalized integer extraction $v_0$ satisfies
$v_0(\sigma(x)) = v_0(x)$ for all $x \in K_0$. -/
theorem IsSigmaInvariant.intVal_apply {σ : K₀ →+* K₀} {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ) (x : K₀) :
    v.intVal (σ x) = v.intVal x := by simp [intVal, hv x]

/-- The identity ring homomorphism leaves every additive valuation invariant. -/
theorem isSigmaInvariant_id (v : AddValuation K₀ (WithTop ℤ)) :
    v.IsSigmaInvariant (RingHom.id K₀) := fun _ ↦ rfl

/-- An additive valuation $v$ on $K_0$ is an **unramified $p$-adic valuation** for $(p, \sigma)$ if
$v(p) = 1$ and $v$ is $\sigma$-invariant. -/
def IsUnramifiedPadicValuation (p : ℕ) (σ : K₀ →+* K₀) (v : AddValuation K₀ (WithTop ℤ)) : Prop :=
  v (p : K₀) = (1 : ℤ) ∧ v.IsSigmaInvariant σ

/-- Unfolded definition of `AddValuation.IsUnramifiedPadicValuation`. -/
theorem isUnramifiedPadicValuation_def (p : ℕ) (σ : K₀ →+* K₀) (v : AddValuation K₀ (WithTop ℤ)) :
    v.IsUnramifiedPadicValuation p σ = (v (p : K₀) = (1 : ℤ) ∧ v.IsSigmaInvariant σ) := rfl

/-- Equivalence characterization of `AddValuation.IsUnramifiedPadicValuation`. -/
@[simp, grind =]
theorem isUnramifiedPadicValuation_iff {p : ℕ} {σ : K₀ →+* K₀}
    {v : AddValuation K₀ (WithTop ℤ)} :
    v.IsUnramifiedPadicValuation p σ ↔ v (p : K₀) = (1 : ℤ) ∧ v.IsSigmaInvariant σ := Iff.rfl

/-- An unramified $p$-adic valuation is $\sigma$-invariant. -/
theorem IsUnramifiedPadicValuation.isSigmaInvariant {p : ℕ} {σ : K₀ →+* K₀}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsUnramifiedPadicValuation p σ) :
    v.IsSigmaInvariant σ := hv.2

/-- An unramified $p$-adic valuation maps $p$ to $1$ under `intVal`. -/
theorem IsUnramifiedPadicValuation.intVal_natCast {p : ℕ} {σ : K₀ →+* K₀}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsUnramifiedPadicValuation p σ) :
    v.intVal (p : K₀) = 1 := by simp [intVal, hv.1]

end Ring

section DivisionRing
variable {K₀ : Type*} [DivisionRing K₀]

/-- Over a division ring $K_0$, every nonzero element $x \in K_0^\times$ has finite valuation
$v(x) \ne \top$. -/
theorem ne_top_of_ne_zero (v : AddValuation K₀ (WithTop ℤ)) {x : K₀} (hx : x ≠ 0) :
    v x ≠ ⊤ := by
  intro htop
  have h1 : v (x * x⁻¹) = v x + v x⁻¹ := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, v.map_one, htop, top_add] at h1
  exact WithTop.top_ne_zero h1.symm

/-- Over a division ring $K_0$, `v.intVal x` coerces back to `v x` in `WithTop ℤ` whenever
$x \ne 0$. -/
theorem coe_intVal_of_ne_zero (v : AddValuation K₀ (WithTop ℤ)) {x : K₀} (hx : x ≠ 0) :
    ((v.intVal x : ℤ) : WithTop ℤ) = v x := by
  have hnt := v.ne_top_of_ne_zero hx
  cases hv : v x with
  | top => exact absurd hv hnt
  | coe n => simp [intVal, hv]

/-- Over a division ring $K_0$, `v.intVal` is additive on products of nonzero elements. -/
theorem intVal_mul_of_ne_zero (v : AddValuation K₀ (WithTop ℤ)) {x y : K₀}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    v.intVal (x * y) = v.intVal x + v.intVal y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  apply WithTop.coe_injective
  rw [WithTop.coe_add, v.coe_intVal_of_ne_zero hxy, v.coe_intVal_of_ne_zero hx,
    v.coe_intVal_of_ne_zero hy, v.map_mul]

/-- Over a division ring $K_0$, `v.intVal (x⁻¹) = -v.intVal x` for every $x \in K_0$. -/
@[simp]
theorem intVal_inv (v : AddValuation K₀ (WithTop ℤ)) (x : K₀) :
    v.intVal x⁻¹ = -v.intVal x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hmul := v.intVal_mul_of_ne_zero hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, v.intVal_one] at hmul
    omega

/-- Over a division ring $K_0$, `v.intVal (x ^ n) = n * v.intVal x` for $x \ne 0$ and $n : ℕ$. -/
theorem intVal_pow_of_ne_zero (v : AddValuation K₀ (WithTop ℤ)) {x : K₀} (hx : x ≠ 0) (n : ℕ) :
    v.intVal (x ^ n) = (n : ℤ) * v.intVal x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, v.intVal_mul_of_ne_zero (pow_ne_zero k hx) hx, ih]
    push_cast; ring

end DivisionRing

section PadicValuation
variable (p : ℕ) [hp : Fact p.Prime]

/-- For any prime $p$, the canonical $p$-adic additive valuation on $\mathbb{Q}_p$ is an unramified
$p$-adic valuation for $(p, \mathrm{id}_{\mathbb{Q}_p})$. -/
theorem isUnramifiedPadicValuation_padic :
    (Padic.addValuation (p := p)).IsUnramifiedPadicValuation p
      (RingEquiv.refl ℚ_[p]).toRingHom := by
  refine ⟨?_, fun _ ↦ rfl⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Padic.addValuation.apply hp0, Padic.valuation_p]

/-- Non-vacuity witness: on $\mathbb{Q}_p$, there exists an unramified $p$-adic valuation for
$(p, \mathrm{id}_{\mathbb{Q}_p})$. -/
theorem exists_isUnramifiedPadicValuation_padic :
    ∃ v : AddValuation ℚ_[p] (WithTop ℤ),
      v.IsUnramifiedPadicValuation p (RingEquiv.refl ℚ_[p]).toRingHom :=
  ⟨Padic.addValuation, isUnramifiedPadicValuation_padic p⟩

/-- Non-tautology witness: on $\mathbb{Q}_p$, the trivial additive valuation sending nonzero
elements to $0$ is not an unramified $p$-adic valuation for $(p, \mathrm{id}_{\mathbb{Q}_p})$. -/
theorem exists_not_isUnramifiedPadicValuation_padic :
    ∃ v : AddValuation ℚ_[p] (WithTop ℤ),
      ¬ v.IsUnramifiedPadicValuation p (RingEquiv.refl ℚ_[p]).toRingHom := by
  classical
  let v₀ : AddValuation ℚ_[p] (WithTop ℤ) := AddValuation.of
    (fun x : ℚ_[p] ↦ if x = 0 then ⊤ else 0)
    (by simp)
    (by simp)
    (fun x y ↦ by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;>
        simp [hx, hy, hxy])
    (fun x y ↦ by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, mul_eq_zero])
  refine ⟨v₀, fun h ↦ ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hv : v₀ (p : ℚ_[p]) = 0 := by simp [v₀, AddValuation.of_apply, hp0]
  have h1 : (0 : WithTop ℤ) = (1 : ℤ) := hv.symm.trans h.1
  exact absurd (WithTop.coe_injective h1) zero_ne_one

/-- Non-tautology witness for `AddValuation.IsSigmaInvariant`: on the split étale algebra
$\mathbb{Q}_p \times \mathbb{Q}_p$, pulling back `Padic.addValuation` along the first projection
yields an additive valuation that is not invariant under the coordinate-swap automorphism. -/
theorem exists_not_isSigmaInvariant_prod_padic :
    ∃ (σ : (ℚ_[p] × ℚ_[p]) →+* (ℚ_[p] × ℚ_[p]))
      (v : AddValuation (ℚ_[p] × ℚ_[p]) (WithTop ℤ)),
      ¬ v.IsSigmaInvariant σ := by
  let v : AddValuation (ℚ_[p] × ℚ_[p]) (WithTop ℤ) :=
    AddValuation.of (fun x : ℚ_[p] × ℚ_[p] ↦ Padic.addValuation (p := p) x.1)
      (by simp) (by simp)
      (fun x y ↦ Padic.addValuation.map_add x.1 y.1)
      (fun x y ↦ Padic.addValuation.map_mul x.1 y.1)
  refine ⟨(RingEquiv.prodComm : ℚ_[p] × ℚ_[p] ≃+* ℚ_[p] × ℚ_[p]).toRingHom, v, fun h ↦ ?_⟩
  have h10 := h (1, 0)
  simp [v, AddValuation.of_apply] at h10

end PadicValuation

end AddValuation

/-! ### 2. Semilinear basis matrices and Newton endpoints -/

namespace Module.Basis

section SemilinearMatrix
variable {I K₀ D : Type*} [Semiring K₀] [AddCommMonoid D] [Module K₀ D] {σ : K₀ →+* K₀}

/-- The $\sigma$-semilinear matrix $A_b(\varphi) \in M_I(K_0)$ of $\varphi : D \to_\sigma D$ in a
$K_0$-basis $b = (b_j)_{j \in I}$, defined by
$(A_b(\varphi))_{i, j} = (b.\mathrm{repr}(\varphi(b_j)))_i$ so that
$\varphi(b_j) = \sum_{i \in I} A_b(\varphi)_{i, j}\,b_i$. -/
noncomputable def semilinearToMatrix (b : Module.Basis I K₀ D) (φ : D →ₛₗ[σ] D) :
    Matrix I I K₀ :=
  Matrix.of fun i j ↦ b.repr (φ (b j)) i

/-- Unfolded definition of `Module.Basis.semilinearToMatrix`. -/
theorem semilinearToMatrix_def (b : Module.Basis I K₀ D) (φ : D →ₛₗ[σ] D) :
    b.semilinearToMatrix φ = Matrix.of fun i j ↦ b.repr (φ (b j)) i := rfl

/-- Entrywise evaluation of `Module.Basis.semilinearToMatrix`. -/
@[simp, grind =]
theorem semilinearToMatrix_apply (b : Module.Basis I K₀ D) (φ : D →ₛₗ[σ] D) (i j : I) :
    b.semilinearToMatrix φ i j = b.repr (φ (b j)) i := rfl

/-- Column expansion $\varphi(b_j) = \sum_{i \in I} A_b(\varphi)_{i, j} \cdot b_i$ in a finite
basis $b$. -/
theorem apply_eq_sum_semilinearToMatrix [Fintype I] (b : Module.Basis I K₀ D) (φ : D →ₛₗ[σ] D)
    (j : I) :
    φ (b j) = ∑ i : I, b.semilinearToMatrix φ i j • b i :=
  (b.sum_repr (φ (b j))).symm

/-- Reindexing a basis by $e : I \simeq J$ conjugates `semilinearToMatrix` via `Matrix.reindex`. -/
theorem semilinearToMatrix_reindex {J : Type*} (b : Module.Basis I K₀ D) (e : I ≃ J)
    (φ : D →ₛₗ[σ] D) :
    (b.reindex e).semilinearToMatrix φ = Matrix.reindex e e (b.semilinearToMatrix φ) := by
  ext i j; simp [semilinearToMatrix_apply]

end SemilinearMatrix

section BasisNewtonEndpoint
variable {I J K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D]

/-- The **basis Newton endpoint** $t_{N, v, b}(\varphi) = v_0(\det A_b(\varphi)) \in \mathbb{Z}$ of
a $\sigma$-semilinear endomorphism $\varphi : D \to_\sigma D$ with respect to a finite $K_0$-basis
$b$ and additive valuation $v$. -/
noncomputable def newtonEndpoint [Fintype I] (v : AddValuation K₀ (WithTop ℤ))
    (b : Module.Basis I K₀ D) {σ : K₀ →+* K₀} (φ : D →ₛₗ[σ] D) : ℤ := by
  classical
  exact v.intVal (b.semilinearToMatrix φ).det

/-- Unfolded formula for `Module.Basis.newtonEndpoint` given `[DecidableEq I]`. -/
theorem newtonEndpoint_def [Fintype I] [DecidableEq I] (v : AddValuation K₀ (WithTop ℤ))
    (b : Module.Basis I K₀ D) {σ : K₀ →+* K₀} (φ : D →ₛₗ[σ] D) :
    b.newtonEndpoint v φ = v.intVal (b.semilinearToMatrix φ).det := by
  dsimp only [newtonEndpoint]
  congr!

/-- Change-of-basis formula $A_{b'}(\varphi) = P^{-1} A_b(\varphi) \sigma(P)$ for two bases $b, b'$
indexed by the same finite type $I$, where $P = b.\mathrm{toMatrix}\,b'$. -/
theorem semilinearToMatrix_change_basis [Fintype I] {σ : K₀ →+* K₀}
    (b b' : Module.Basis I K₀ D) (φ : D →ₛₗ[σ] D) :
    b'.semilinearToMatrix φ =
      b'.toMatrix b * b.semilinearToMatrix φ * (b.toMatrix b').map σ := by
  have hcol : b.semilinearToMatrix φ * (b.toMatrix b').map σ = b.toMatrix (φ ∘ b') := by
    ext i j
    rw [Matrix.mul_apply, toMatrix_apply, Function.comp_apply,
      ← b.sum_toMatrix_smul_self b' j, map_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.applyAddHom_apply, map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Matrix.map_apply, semilinearToMatrix_apply, mul_comm]
  rw [Matrix.mul_assoc, hcol, toMatrix_mul_toMatrix]
  rfl

/-- For any $\sigma$-semilinear bijection $\varphi : D \simeq_\sigma D$ over a field $K_0$, the
determinant of $A_b(\varphi)$ is nonzero. -/
theorem det_semilinearToMatrix_ne_zero [Fintype I] [DecidableEq I] {σ : K₀ ≃+* K₀}
    (b : Module.Basis I K₀ D) (φ : D ≃ₛₗ[σ.toRingHom] D) :
    (b.semilinearToMatrix φ.toLinearMap).det ≠ 0 := by
  have hEq : b.semilinearToMatrix φ.toLinearMap = b.toMatrix (b.mapₛₗ φ) := by
    ext i j
    rw [semilinearToMatrix_apply, b.toMatrix_apply, b.mapₛₗ_apply, LinearEquiv.coe_coe]
  rw [hEq]
  exact isUnit_iff_ne_zero.mp (b.isUnit_det (b.mapₛₗ φ))

/-- **Basis independence of Newton endpoints**: under a $\sigma$-invariant additive valuation $v$,
any two finite $K_0$-bases $b$ (indexed by $I$) and $b'$ (indexed by $J$) yield the same Newton
endpoint for a $\sigma$-semilinear bijection $\varphi : D \simeq_\sigma D$. -/
theorem newtonEndpoint_eq [Fintype I] [Fintype J] {σ : K₀ ≃+* K₀}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (b : Module.Basis I K₀ D) (b' : Module.Basis J K₀ D) (φ : D ≃ₛₗ[σ.toRingHom] D) :
    b'.newtonEndpoint v φ.toLinearMap = b.newtonEndpoint v φ.toLinearMap := by
  classical
  have hcard : Fintype.card I = Fintype.card J := by
    rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b']
  let e : J ≃ I := (Fintype.equivOfCardEq hcard).symm
  let b'' : Module.Basis I K₀ D := b'.reindex e
  have hre : b''.newtonEndpoint v φ.toLinearMap = b'.newtonEndpoint v φ.toLinearMap := by
    rw [newtonEndpoint_def, newtonEndpoint_def, b'.semilinearToMatrix_reindex e,
      Matrix.det_reindex_self]
  rw [← hre, newtonEndpoint_def, newtonEndpoint_def,
    semilinearToMatrix_change_basis b b'' φ.toLinearMap]
  have hdetA : (b.semilinearToMatrix φ.toLinearMap).det ≠ 0 :=
    b.det_semilinearToMatrix_ne_zero φ
  have hdetP : (b.toMatrix b'').det ≠ 0 := isUnit_iff_ne_zero.mp (b.isUnit_det b'')
  have hdetPinv : (b''.toMatrix b).det ≠ 0 := isUnit_iff_ne_zero.mp (b''.isUnit_det b)
  have hmulP : (b''.toMatrix b).det * (b.toMatrix b'').det = 1 := by
    rw [← Matrix.det_mul, b''.toMatrix_mul_toMatrix b b'', b''.toMatrix_self, Matrix.det_one]
  have hdetσP : ((b.toMatrix b'').map σ.toRingHom).det = σ.toRingHom (b.toMatrix b'').det :=
    (RingHom.map_det σ.toRingHom (b.toMatrix b'')).symm
  have hdetσP_ne : σ.toRingHom (b.toMatrix b'').det ≠ 0 :=
    (map_ne_zero σ.toRingHom).mpr hdetP
  rw [Matrix.det_mul, Matrix.det_mul, hdetσP,
    v.intVal_mul_of_ne_zero (mul_ne_zero hdetPinv hdetA) hdetσP_ne,
    v.intVal_mul_of_ne_zero hdetPinv hdetA, hv.intVal_apply]
  have hcancel : v.intVal (b''.toMatrix b).det + v.intVal (b.toMatrix b'').det = 0 := by
    rw [← v.intVal_mul_of_ne_zero hdetPinv hdetP, hmulP, v.intVal_one]
  omega

end BasisNewtonEndpoint

end Module.Basis

namespace LinearEquiv

section CanonicalNewtonEndpoint
variable {K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D] {σ : K₀ ≃+* K₀}

/-- The canonical **Newton endpoint** $t_{N, v}(\varphi) \in \mathbb{Z}$ of a $\sigma$-semilinear
bijection $\varphi : D \simeq_\sigma D$ on a finite-dimensional $K_0$-vector space $D$, evaluated in
`Module.finBasis K₀ D`. -/
noncomputable def newtonEndpoint [FiniteDimensional K₀ D] (v : AddValuation K₀ (WithTop ℤ))
    (φ : D ≃ₛₗ[σ.toRingHom] D) : ℤ :=
  (Module.finBasis K₀ D).newtonEndpoint v φ.toLinearMap

/-- Unfolded definition of `LinearEquiv.newtonEndpoint`. -/
theorem newtonEndpoint_def [FiniteDimensional K₀ D] (v : AddValuation K₀ (WithTop ℤ))
    (φ : D ≃ₛₗ[σ.toRingHom] D) :
    φ.newtonEndpoint v = (Module.finBasis K₀ D).newtonEndpoint v φ.toLinearMap := rfl

/-- When $v$ is $\sigma$-invariant, `φ.newtonEndpoint v` agrees with `b.newtonEndpoint v φ` for
every finite $K_0$-basis $b$ of $D$. -/
theorem newtonEndpoint_eq_basis [FiniteDimensional K₀ D] {I : Type*} [Fintype I]
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (b : Module.Basis I K₀ D) (φ : D ≃ₛₗ[σ.toRingHom] D) :
    φ.newtonEndpoint v = b.newtonEndpoint v φ.toLinearMap :=
  Module.Basis.newtonEndpoint_eq hv b (Module.finBasis K₀ D) φ

end CanonicalNewtonEndpoint

section ExactAdditivity
variable {K₀ D₁ D D₂ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
  [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
  [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]

/-- **Additivity of Newton endpoints on short exact sequences**: if
$0 \to D_1 \xrightarrow{\iota} D \xrightarrow{\pi} D_2 \to 0$ is a short exact sequence of
finite-dimensional $K_0$-vector spaces intertwining $\sigma$-semilinear bijections
$(\varphi_1, \varphi, \varphi_2)$ and $v$ is $\sigma$-invariant, then
$t_{N, v}(\varphi) = t_{N, v}(\varphi_1) + t_{N, v}(\varphi_2)$. -/
theorem newtonEndpoint_eq_add_of_exact {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    {φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁} {φ : D ≃ₛₗ[σ.toRingHom] D} {φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂}
    (hιφ : ∀ x, φ (ι x) = ι (φ₁ x)) (hπφ : ∀ x, π (φ x) = φ₂ (π x)) :
    φ.newtonEndpoint v = φ₁.newtonEndpoint v + φ₂.newtonEndpoint v := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr hπ)
  have hπs : ∀ y, π (s y) = y := fun y ↦ LinearMap.congr_fun hs y
  let e : (D₁ × D₂) ≃ₗ[K₀] D := LinearEquiv.ofBijective (ι.coprod s)
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x₁, x₂⟩ hx
      simp only [LinearMap.mem_ker, LinearMap.coprod_apply] at hx
      have hπ0 : π (ι x₁ + s x₂) = 0 := by rw [hx, map_zero]
      rw [map_add, (hex (ι x₁)).mpr ⟨x₁, rfl⟩, zero_add, hπs x₂] at hπ0
      subst hπ0
      rw [map_zero, add_zero] at hx
      exact Prod.ext (hι (by simpa using hx)) rfl,
     fun x ↦ by
      obtain ⟨x₁, hx₁⟩ := (hex (x - s (π x))).mp (by rw [map_sub, hπs, sub_self])
      exact ⟨(x₁, π x), by simp [LinearMap.coprod_apply, hx₁]⟩⟩
  have he_apply : ∀ p : D₁ × D₂, e p = ι p.1 + s p.2 := fun _ ↦ rfl
  let b₁ := Module.finBasis K₀ D₁
  let b₂ := Module.finBasis K₀ D₂
  let b := (b₁.prod b₂).map e
  have hb_inl : ∀ i, b (Sum.inl i) = ι (b₁ i) := fun i ↦ by
    simp [b, he_apply, Module.Basis.prod_apply]
  have hb_inr : ∀ j, b (Sum.inr j) = s (b₂ j) := fun j ↦ by
    simp [b, he_apply, Module.Basis.prod_apply]
  have hsymm_ι : ∀ x₁ : D₁, e.symm (ι x₁) = (x₁, 0) := fun x₁ ↦
    e.symm_apply_eq.mpr (by simp [he_apply])
  have hsymm_s : ∀ x₂ : D₂, e.symm (s x₂) = (0, x₂) := fun x₂ ↦
    e.symm_apply_eq.mpr (by simp [he_apply])
  have hdiff : ∀ j, ∃ u : D₁, φ (s (b₂ j)) = ι u + s (φ₂ (b₂ j)) := fun j ↦ by
    obtain ⟨u, hu⟩ := (hex (φ (s (b₂ j)) - s (φ₂ (b₂ j)))).mp
      (by rw [map_sub, hπφ, hπs, hπs, sub_self])
    exact ⟨u, eq_add_of_sub_eq hu.symm⟩
  choose u hu using hdiff
  have hmat : b.semilinearToMatrix φ.toLinearMap =
      Matrix.fromBlocks (b₁.semilinearToMatrix φ₁.toLinearMap)
        (Matrix.of fun i j ↦ b₁.repr (u j) i) 0 (b₂.semilinearToMatrix φ₂.toLinearMap) := by
    ext (i | i) (j | j)
    · rw [Module.Basis.semilinearToMatrix_apply, Matrix.fromBlocks_apply₁₁,
        Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hb_inl, hιφ]
      simp [b, hsymm_ι]
    · rw [Module.Basis.semilinearToMatrix_apply, Matrix.fromBlocks_apply₁₂,
        LinearEquiv.coe_coe, hb_inr, hu j, map_add]
      simp [b, hsymm_ι, hsymm_s]
    · rw [Module.Basis.semilinearToMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        LinearEquiv.coe_coe, hb_inl, hιφ]
      simp [b, hsymm_ι]
    · rw [Module.Basis.semilinearToMatrix_apply, Matrix.fromBlocks_apply₂₂,
        Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hb_inr, hu j, map_add]
      simp [b, hsymm_ι, hsymm_s]
  rw [φ.newtonEndpoint_eq_basis hv b, φ₁.newtonEndpoint_eq_basis hv b₁,
    φ₂.newtonEndpoint_eq_basis hv b₂, Module.Basis.newtonEndpoint_def,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def, hmat,
    Matrix.det_fromBlocks_zero₂₁,
    v.intVal_mul_of_ne_zero (b₁.det_semilinearToMatrix_ne_zero φ₁)
      (b₂.det_semilinearToMatrix_ne_zero φ₂)]

end ExactAdditivity

section KroneckerAdditivity
variable {K₀ D₁ D₂ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]

/-- The $\sigma$-semilinear tensor product bijection
$\varphi_1 \otimes \varphi_2 : D_1 \otimes_{K_0} D_2 \simeq_\sigma D_1 \otimes_{K_0} D_2$ of two
$\sigma$-semilinear bijections $\varphi_1$ and $\varphi_2$. -/
noncomputable def semilinearTensorCongr (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁)
    (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂) : (D₁ ⊗[K₀] D₂) ≃ₛₗ[σ.toRingHom] (D₁ ⊗[K₀] D₂) :=
  TensorProduct.congr φ₁ φ₂

/-- Unfolded definition of `LinearEquiv.semilinearTensorCongr`. -/
theorem semilinearTensorCongr_def (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁) (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂) :
    semilinearTensorCongr φ₁ φ₂ = TensorProduct.congr φ₁ φ₂ := rfl

/-- Action of `LinearEquiv.semilinearTensorCongr` on pure tensors. -/
@[simp, grind =]
theorem semilinearTensorCongr_tmul (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁) (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂)
    (x : D₁) (y : D₂) :
    semilinearTensorCongr φ₁ φ₂ (x ⊗ₜ[K₀] y) = φ₁ x ⊗ₜ[K₀] φ₂ y := rfl

/-- Underlying $\sigma$-semilinear map of `LinearEquiv.semilinearTensorCongr`. -/
@[simp]
theorem semilinearTensorCongr_toLinearMap (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁)
    (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂) :
    (semilinearTensorCongr φ₁ φ₂).toLinearMap =
      TensorProduct.map φ₁.toLinearMap φ₂.toLinearMap :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- **Kronecker tensor additivity of Newton endpoints**: for finite-dimensional $K_0$-vector spaces
$D_1, D_2$, $\sigma$-semilinear bijections $\varphi_1, \varphi_2$, and a $\sigma$-invariant
additive valuation $v$,
$t_{N, v}(\varphi_1 \otimes \varphi_2) =
(\dim_{K_0} D_2)\,t_{N, v}(\varphi_1) + (\dim_{K_0} D_1)\,t_{N, v}(\varphi_2)$. -/
theorem newtonEndpoint_semilinearTensorCongr [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁) (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂) :
    (semilinearTensorCongr φ₁ φ₂).newtonEndpoint v =
      (Module.finrank K₀ D₂ : ℤ) * φ₁.newtonEndpoint v +
        (Module.finrank K₀ D₁ : ℤ) * φ₂.newtonEndpoint v := by
  let b₁ := Module.finBasis K₀ D₁
  let b₂ := Module.finBasis K₀ D₂
  have hkron : (b₁.tensorProduct b₂).semilinearToMatrix
      (semilinearTensorCongr φ₁ φ₂).toLinearMap =
      Matrix.kroneckerMap (· * ·) (b₁.semilinearToMatrix φ₁.toLinearMap)
        (b₂.semilinearToMatrix φ₂.toLinearMap) := by
    rw [semilinearTensorCongr_toLinearMap]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Module.Basis.semilinearToMatrix_apply, Module.Basis.tensorProduct_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  have hd₁ : (b₁.semilinearToMatrix φ₁.toLinearMap).det ≠ 0 :=
    b₁.det_semilinearToMatrix_ne_zero φ₁
  have hd₂ : (b₂.semilinearToMatrix φ₂.toLinearMap).det ≠ 0 :=
    b₂.det_semilinearToMatrix_ne_zero φ₂
  rw [(semilinearTensorCongr φ₁ φ₂).newtonEndpoint_eq_basis hv (b₁.tensorProduct b₂),
    φ₁.newtonEndpoint_eq_basis hv b₁, φ₂.newtonEndpoint_eq_basis hv b₂,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
    Module.Basis.newtonEndpoint_def, hkron, Matrix.det_kronecker,
    v.intVal_mul_of_ne_zero (pow_ne_zero _ hd₁) (pow_ne_zero _ hd₂),
    v.intVal_pow_of_ne_zero hd₁, v.intVal_pow_of_ne_zero hd₂, Fintype.card_fin, Fintype.card_fin]

end KroneckerAdditivity

end LinearEquiv
