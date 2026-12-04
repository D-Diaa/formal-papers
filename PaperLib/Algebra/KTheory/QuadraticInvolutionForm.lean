module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.Algebra.KTheory.WhiteheadGroup.Basic
public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.AlgebraicKLInvariants
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent

/-!
# Rings with Anti-Involution, Split $\varepsilon$-Quadratic Forms, Whitehead Torsion, and
Idempotent Projective Presentations

Following C. T. C. Wall (*Surgery on Compact Manifolds*, Academic Press, 1970; 2nd ed., AMS, 1999,
Chapters 5–6) and A. A. Ranicki (*The algebraic theory of surgery. I. Foundations*, *Proc. London
Math. Soc. (3)* 40 (1980), no. 1, 87–192, §§1–4), this module constructs:

1. **Associative rings with anti-involution and central sign unit**: `RingWithInvolution R`,
   involution-conjugate transpose `invConj`, $\varepsilon$-duality operator `epsDual`
   ($T_\varepsilon$ with $T_\varepsilon^2 = \mathrm{id}$), symmetrization `epsSymm`, the
   $\varepsilon$-quadratic group `QuadraticFormGroup`, the $\varepsilon$-Hermitian group
   `HermitianFormGroup`, and the canonical isomorphism `quadraticEquivHermitianOfIsUnitTwo` when
   $2 \in R^\times$.
2. **Surgery decorations, free and simple $\varepsilon$-quadratic spaces, and idempotent projective
   presentations**: `Decoration` (`.s | .h | .p`), `QuadraticFormSpace`, `quadraticHyperbolic`,
   diagonal cancellation `orthSum_neg_iso_hyperbolic`, `WallWhiteheadGroup`,
   `subsingleton_wallWhiteheadGroup_int`, `SimpleQuadraticSpace` with simple diagonal cancellation,
   and `ProjModule R` with its exact correspondence to `TauCeti.ReducedProjectiveK0 R`.
Projection API: `ext_zero`, `quadraticHyperbolic_psi`, `free_proj`, `directSum_proj`, `dual_proj`,
`reducedK0Class_def`, `splitK0_freeUnitObj_eq`.
-/

@[expose] public section

noncomputable section

open Matrix CategoryTheory CategoryTheory.Limits

namespace SurgeryLGroup

universe u

/-! ### 1. Rings with Anti-Involution, $Q_\varepsilon$, $Q^\varepsilon$, and $2 \in R^\times$ -/

/-- An associative unital ring `R` equipped with a ring anti-involution `antiInv : R →+* Rᵐᵒᵖ`
(`σ(a * b) = σ(b) * σ(a)`, `σ(σ(a)) = a`) and a central unit `eps : Rˣ` satisfying
`eps * σ(eps) = 1` (Wall, *Surgery on Compact Manifolds*, 1970, Chapter 5; Ranicki, *Proc. LMS* 40
(1980), §1). -/
structure RingWithInvolution (R : Type u) [Ring R] : Type u where
  /-- Underlying ring anti-homomorphism `R →+* Rᵐᵒᵖ`. -/
  antiInv : R →+* Rᵐᵒᵖ
  /-- Involutivity `σ(σ(r)) = r`. -/
  antiInv_involutive : PaperLib.AlgebraicKLInvariants.IsRingInvolution antiInv
  /-- Symmetry unit `ε ∈ Z(R)ˣ`. -/
  eps : Rˣ
  /-- Centrality `ε * r = r * ε` for all `r : R`. -/
  eps_central : ∀ r : R, (eps : R) * r = r * (eps : R)
  /-- Norm identity `ε * σ(ε) = 1`. -/
  eps_norm : (eps : R) * MulOpposite.unop (antiInv (eps : R)) = 1

namespace RingWithInvolution

variable {R : Type u} [Ring R]

/-- Underlying ring anti-involution map `σ : R → R`. -/
@[reducible] def sigma (I : RingWithInvolution R) (r : R) : R := MulOpposite.unop (I.antiInv r)
@[simp] theorem sigma_zero (I : RingWithInvolution R) : I.sigma 0 = 0 := by simp [sigma]
@[simp] theorem sigma_one (I : RingWithInvolution R) : I.sigma 1 = 1 := by simp [sigma]
@[simp] theorem sigma_add (I : RingWithInvolution R) (a b : R) :
    I.sigma (a + b) = I.sigma a + I.sigma b := by simp [sigma]
@[simp] theorem sigma_neg (I : RingWithInvolution R) (a : R) :
    I.sigma (-a) = -I.sigma a := by simp [sigma]
@[simp] theorem sigma_sub (I : RingWithInvolution R) (a b : R) :
    I.sigma (a - b) = I.sigma a - I.sigma b := by simp [sigma]
@[simp] theorem sigma_mul (I : RingWithInvolution R) (a b : R) :
    I.sigma (a * b) = I.sigma b * I.sigma a := by dsimp [sigma]; rw [map_mul, MulOpposite.unop_mul]
@[simp] theorem sigma_sigma (I : RingWithInvolution R) (r : R) :
    I.sigma (I.sigma r) = r :=
  (PaperLib.AlgebraicKLInvariants.isRingInvolution_iff _).mp I.antiInv_involutive r

theorem sigma_sum (I : RingWithInvolution R) {ι : Type*} (s : Finset ι) (f : ι → R) :
    I.sigma (∑ i ∈ s, f i) = ∑ i ∈ s, I.sigma (f i) := by
  classical
  exact Finset.induction_on s I.sigma_zero fun _ _ ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, I.sigma_add, ih]

theorem eps_mul_sigma_eps (I : RingWithInvolution R) :
    (I.eps : R) * I.sigma (I.eps : R) = 1 := I.eps_norm
theorem sigma_eps_mul_eps (I : RingWithInvolution R) :
    I.sigma (I.eps : R) * (I.eps : R) = 1 := by
  rw [← I.eps_central (I.sigma (I.eps : R)), I.eps_norm]
theorem sigma_eps_central (I : RingWithInvolution R) (r : R) :
    I.sigma (I.eps : R) * r = r * I.sigma (I.eps : R) := by
  simpa [sigma_mul, sigma_sigma] using (congrArg I.sigma (I.eps_central (I.sigma r))).symm
theorem coe_eps_inv (I : RingWithInvolution R) :
    ((I.eps⁻¹ : Rˣ) : R) = I.sigma (I.eps : R) := by
  calc ((I.eps⁻¹ : Rˣ) : R)
    _ = ((I.eps⁻¹ : Rˣ) : R) * ((I.eps : R) * I.sigma (I.eps : R)) := by
        rw [I.eps_mul_sigma_eps, mul_one]
    _ = (((I.eps⁻¹ : Rˣ) : R) * (I.eps : R)) * I.sigma (I.eps : R) := (mul_assoc _ _ _).symm
    _ = I.sigma (I.eps : R) := by rw [Units.inv_mul, one_mul]

/-- Opposite-sign involution structure `(R, σ, -ε)` used for degree-$2$ surgery periodicity. -/
abbrev negEps (I : RingWithInvolution R) : RingWithInvolution R where
  antiInv := I.antiInv
  antiInv_involutive := I.antiInv_involutive
  eps := -I.eps
  eps_central r := by simp [neg_mul, mul_neg, I.eps_central r]
  eps_norm := by
    change (-(I.eps : R)) * I.sigma (-(I.eps : R)) = 1
    rw [I.sigma_neg, neg_mul_neg, I.eps_mul_sigma_eps]
@[simp] theorem negEps_negEps (I : RingWithInvolution R) : I.negEps.negEps = I := by
  cases I; simp [negEps]

/-- Trivial involution with `ε = +1` on a commutative ring `S`. -/
abbrev commPlus (S : Type u) [CommRing S] : RingWithInvolution S where
  antiInv := (RingHom.id S).toOpposite fun _ _ ↦ Commute.all _ _
  antiInv_involutive := (PaperLib.AlgebraicKLInvariants.isRingInvolution_iff _).mpr fun _ ↦ rfl
  eps := 1
  eps_central _ := by simp
  eps_norm := by simp

/-- Trivial involution with `ε = -1` on a commutative ring `S`. -/
abbrev commMinus (S : Type u) [CommRing S] : RingWithInvolution S :=
  (commPlus S).negEps

/-- Orientation-twisted group-ring involution `σ(∑ r_g g) = ∑ r_g w(g) g⁻¹` on `MonoidAlgebra S G`
for an orientation character `w : G →* Sˣ` (`w(g)² = 1`) and sign `ε ∈ Sˣ` (`ε² = 1`). -/
def groupRing (G : Type u) [Group G] (S : Type u) [CommRing S]
    (w : G →* Sˣ) (hw : ∀ g : G, (w g : S) * (w g : S) = 1)
    (ε : Sˣ) (hε : (ε : S) * (ε : S) = 1) :
    RingWithInvolution (MonoidAlgebra S G) where
  antiInv := MonoidAlgebra.liftNCRingHom
    ((MonoidAlgebra.singleOneRingHom (R := S) (M := G)).op.comp
      ((RingHom.id S).toOpposite fun _ _ ↦ Commute.all _ _))
    { toFun := fun g ↦ MulOpposite.op (MonoidAlgebra.single g⁻¹ (w g : S))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h ↦ by
        rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, _root_.mul_inv_rev, map_mul,
          Units.val_mul, mul_comm (w g : S) (w h : S)] }
    fun r g ↦ by
      rw [Commute, SemiconjBy]
      change MulOpposite.op (MonoidAlgebra.single (1 : G) r) *
          MulOpposite.op (MonoidAlgebra.single g⁻¹ (w g : S)) =
        MulOpposite.op (MonoidAlgebra.single g⁻¹ (w g : S)) *
          MulOpposite.op (MonoidAlgebra.single (1 : G) r)
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one, mul_comm r (w g : S)]
  antiInv_involutive := (PaperLib.AlgebraicKLInvariants.isRingInvolution_iff _).mpr fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hb]
    | single g r =>
      rw [MonoidAlgebra.liftNCRingHom_single]
      change MulOpposite.unop ((MonoidAlgebra.liftNCRingHom _ _ _)
        (MulOpposite.unop (MulOpposite.op (MonoidAlgebra.single (1 : G) r) *
          MulOpposite.op (MonoidAlgebra.single g⁻¹ (w g : S))))) = MonoidAlgebra.single g r
      rw [← MulOpposite.op_mul, MulOpposite.unop_op, MonoidAlgebra.single_mul_single, mul_one,
        MonoidAlgebra.liftNCRingHom_single]
      change MulOpposite.unop (MulOpposite.op (MonoidAlgebra.single (1 : G) ((w g : S) * r)) *
        MulOpposite.op (MonoidAlgebra.single g⁻¹⁻¹ (w g⁻¹ : S))) = MonoidAlgebra.single g r
      have hwg : w g⁻¹ = w g := by
        apply Units.ext
        calc (w g⁻¹ : S) = (w g⁻¹ : S) * ((w g : S) * (w g : S)) := by rw [hw g, mul_one]
          _ = ((w g⁻¹ : S) * (w g : S)) * (w g : S) := (mul_assoc _ _ _).symm
          _ = (w (g⁻¹ * g) : S) * (w g : S) := by rw [← Units.val_mul, ← map_mul]
          _ = (w g : S) := by simp
      rw [← MulOpposite.op_mul, MulOpposite.unop_op, MonoidAlgebra.single_mul_single,
        inv_inv, mul_one, hwg, ← mul_assoc, hw g, one_mul]
  eps := Units.map MonoidAlgebra.singleOneRingHom.toMonoidHom ε
  eps_central x := by
    change MonoidAlgebra.single (1 : G) (ε : S) * x = x * MonoidAlgebra.single (1 : G) (ε : S)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
    | single g r =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one, mul_comm (ε : S) r]
  eps_norm := by
    change MonoidAlgebra.single (1 : G) (ε : S) *
      MulOpposite.unop ((MonoidAlgebra.liftNCRingHom _ _ _)
        (MonoidAlgebra.single (1 : G) (ε : S))) = 1
    rw [MonoidAlgebra.liftNCRingHom_single]
    change MonoidAlgebra.single (1 : G) (ε : S) *
      MulOpposite.unop (MulOpposite.op (MonoidAlgebra.single (1 : G) (ε : S)) *
        MulOpposite.op (MonoidAlgebra.single (1 : G)⁻¹ (w 1 : S))) = 1
    rw [map_one, inv_one, Units.val_one, ← MulOpposite.op_mul, MulOpposite.unop_op,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul, one_mul, one_mul, hε, MonoidAlgebra.one_def]

theorem half_comm_and_sigma_eq (I : RingWithInvolution R) (h2 : IsUnit (2 : R)) :
    let half : R := ↑h2.unit⁻¹
    (∀ r : R, half * r = r * half) ∧ I.sigma half = half := by
  intro half
  have h2h : (2 : R) * half = 1 := h2.mul_val_inv
  have hh2 : half * (2 : R) = 1 := h2.val_inv_mul
  refine ⟨fun r ↦ ?_, ?_⟩
  · calc half * r = half * r * ((2 : R) * half) := by rw [h2h, mul_one]
      _ = half * (r * 2) * half := by simp only [mul_assoc]
      _ = half * (2 * r) * half := by congr 2; simp [two_mul, mul_two]
      _ = (half * 2) * r * half := by simp only [mul_assoc]
      _ = r * half := by rw [hh2, one_mul]
  · have hs : I.sigma half * (2 : R) = 1 := by
      have h := congrArg I.sigma h2h
      rwa [I.sigma_mul, one_add_one_eq_two.symm, I.sigma_add, I.sigma_one,
        one_add_one_eq_two] at h
    calc I.sigma half = I.sigma half * ((2 : R) * half) := by rw [h2h, mul_one]
      _ = (I.sigma half * 2) * half := (mul_assoc _ _ _).symm
      _ = half := by rw [hs, one_mul]

end RingWithInvolution

/-- Involution-conjugate transpose `(A^*)_{i, j} = σ(A_{j, i})`. -/
def invConj {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (A : Matrix m n R) : Matrix n m R :=
  Matrix.of fun i j ↦ I.sigma (A j i)
@[simp] theorem invConj_apply {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (A : Matrix m n R) (i : n) (j : m) : invConj I A i j = I.sigma (A j i) := rfl
@[simp] theorem invConj_zero {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*} :
    invConj I (0 : Matrix m n R) = 0 := by ext; simp
@[simp] theorem invConj_one {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    [DecidableEq n] : invConj I (1 : Matrix n n R) = 1 := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]
@[simp] theorem invConj_add {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (A B : Matrix m n R) : invConj I (A + B) = invConj I A + invConj I B := by ext; simp
@[simp] theorem invConj_neg {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (A : Matrix m n R) : invConj I (-A) = -invConj I A := by ext; simp
@[simp] theorem invConj_sub {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (A B : Matrix m n R) : invConj I (A - B) = invConj I A - invConj I B := by ext; simp
@[simp] theorem invConj_invConj {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (A : Matrix m n R) : invConj I (invConj I A) = A := by ext; simp
theorem invConj_mul {R : Type u} [Ring R] (I : RingWithInvolution R) {l m n : Type*} [Fintype m]
    (A : Matrix l m R) (B : Matrix m n R) : invConj I (A * B) = invConj I B * invConj I A := by
  ext i j; simp [Matrix.mul_apply, I.sigma_sum, I.sigma_mul]
theorem invConj_reindex {R : Type u} [Ring R] (I : RingWithInvolution R) {m₁ n₁ m₂ n₂ : Type*}
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₁ n₁ R) :
    invConj I (Matrix.reindex e₁ e₂ A) = Matrix.reindex e₂ e₁ (invConj I A) := by ext; rfl
theorem invConj_fromBlocks {R : Type u} [Ring R] (I : RingWithInvolution R) {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ R) (B : Matrix m₁ n₂ R) (C : Matrix m₂ n₁ R) (D : Matrix m₂ n₂ R) :
    invConj I (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (invConj I A) (invConj I C) (invConj I B) (invConj I D) := by
  ext (i | i) (j | j) <;> simp

theorem eps_smul_mul {R : Type u} [Ring R] (I : RingWithInvolution R) {l m n : Type*} [Fintype m]
    (A : Matrix l m R) (B : Matrix m n R) : ((I.eps : R) • A) * B = (I.eps : R) • (A * B) :=
  Matrix.smul_mul _ _ _

theorem mul_eps_smul {R : Type u} [Ring R] (I : RingWithInvolution R) {l m n : Type*} [Fintype m]
    (A : Matrix l m R) (B : Matrix m n R) :
    A * ((I.eps : R) • B) = (I.eps : R) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_assoc, ← I.eps_central (A i k), mul_assoc]

/-- The $\varepsilon$-duality involution $T_\varepsilon(A) = \varepsilon A^*$ on square matrices. -/
def epsDual {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A : Matrix n n R) : Matrix n n R :=
  (I.eps : R) • invConj I A
theorem epsDual_def {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A : Matrix n n R) : epsDual I A = (I.eps : R) • invConj I A := rfl
@[simp] theorem epsDual_apply {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A : Matrix n n R) (i j : n) : epsDual I A i j = (I.eps : R) * I.sigma (A j i) := rfl
@[simp] theorem epsDual_zero {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*} :
    epsDual I (0 : Matrix n n R) = 0 := by ext; simp
@[simp] theorem epsDual_add {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A B : Matrix n n R) : epsDual I (A + B) = epsDual I A + epsDual I B := by
  rw [epsDual_def, epsDual_def, epsDual_def, invConj_add, smul_add]
@[simp] theorem epsDual_neg {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A : Matrix n n R) : epsDual I (-A) = -epsDual I A := by
  rw [epsDual_def, epsDual_def, invConj_neg, smul_neg]
@[simp] theorem epsDual_sub {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A B : Matrix n n R) : epsDual I (A - B) = epsDual I A - epsDual I B := by
  rw [epsDual_def, epsDual_def, epsDual_def, invConj_sub, smul_sub]
@[simp] theorem epsDual_epsDual {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A : Matrix n n R) : epsDual I (epsDual I A) = A := by
  ext i j
  simp only [epsDual_apply]
  rw [I.sigma_mul, I.sigma_sigma, ← mul_assoc, I.eps_central (A i j), mul_assoc,
    I.eps_mul_sigma_eps, mul_one]
theorem epsDual_reindex {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (e : m ≃ n) (A : Matrix m m R) :
    epsDual I (Matrix.reindex e e A) = Matrix.reindex e e (epsDual I A) := by
  ext; rfl
theorem epsDual_conj {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    [Fintype m] (U : Matrix m n R) (A : Matrix m m R) :
    epsDual I (invConj I U * A * U) = invConj I U * epsDual I A * U := by
  rw [epsDual_def, epsDual_def, invConj_mul, invConj_mul, invConj_invConj,
    mul_eps_smul, eps_smul_mul, Matrix.mul_assoc]

/-- Symmetrization operator $(1 + T_\varepsilon)(\psi) = \psi + \varepsilon \psi^*$. -/
def epsSymm {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (ψ : Matrix n n R) : Matrix n n R :=
  ψ + epsDual I ψ
theorem epsSymm_def {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (ψ : Matrix n n R) : epsSymm I ψ = ψ + epsDual I ψ := rfl

@[simp] theorem epsDual_epsSymm {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (ψ : Matrix n n R) : epsDual I (epsSymm I ψ) = epsSymm I ψ := by
  rw [epsSymm_def, epsDual_add, epsDual_epsDual, add_comm]

theorem epsSymm_epsSkew_zero {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    (A : Matrix n n R) : epsSymm I (A - epsDual I A) = 0 := by
  rw [epsSymm_def, epsDual_sub, epsDual_epsDual]; abel

theorem epsSymm_reindex {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    (e : m ≃ n) (A : Matrix m m R) :
    epsSymm I (Matrix.reindex e e A) = Matrix.reindex e e (epsSymm I A) := by
  ext; rfl

theorem epsSymm_conj {R : Type u} [Ring R] (I : RingWithInvolution R) {m n : Type*}
    [Fintype m] (U : Matrix m n R) (ψ : Matrix m m R) :
    epsSymm I (invConj I U * ψ * U) = invConj I U * epsSymm I ψ * U := by
  rw [epsSymm_def, epsSymm_def, epsDual_conj, Matrix.mul_add, Matrix.add_mul]

/-- Additive endomorphism $1 - T_\varepsilon$ on `Matrix (Fin n) (Fin n) R`. -/
def epsSkewEndo {R : Type u} [Ring R] (I : RingWithInvolution R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) R where
  toFun A := A - epsDual I A
  map_zero' := by simp
  map_add' A B := by rw [epsDual_add]; abel

/-- The $\varepsilon$-quadratic group $Q_\varepsilon(R^n) = \mathrm{coker}(1 - T_\varepsilon)$. -/
abbrev QuadraticFormGroup {R : Type u} [Ring R] (I : RingWithInvolution R) (n : ℕ) : Type u :=
  Matrix (Fin n) (Fin n) R ⧸ (epsSkewEndo I n).range

/-- The $\varepsilon$-Hermitian group $Q^\varepsilon(R^n) = \ker(1 - T_\varepsilon)$. -/
abbrev HermitianFormGroup {R : Type u} [Ring R] (I : RingWithInvolution R) (n : ℕ) : Type u :=
  (epsSkewEndo I n).ker

/-- Symmetrization homomorphism $1 + T_\varepsilon : Q_\varepsilon(R^n) \to
Q^\varepsilon(R^n)$. -/
def symmetrizationHom {R : Type u} [Ring R] (I : RingWithInvolution R) (n : ℕ) :
    QuadraticFormGroup I n →+ HermitianFormGroup I n :=
  QuotientAddGroup.lift (epsSkewEndo I n).range
    { toFun := fun ψ ↦ ⟨epsSymm I ψ, by
        change epsSymm I ψ - epsDual I (epsSymm I ψ) = 0
        rw [epsDual_epsSymm, sub_self]⟩
      map_zero' := Subtype.ext (by simp [epsSymm_def])
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (by
        change epsSymm I (ψ₁ + ψ₂) = epsSymm I ψ₁ + epsSymm I ψ₂
        rw [epsSymm_def, epsSymm_def, epsSymm_def, epsDual_add]; abel) }
    fun _ ⟨A, hA⟩ ↦ Subtype.ext (by
      change epsSymm I _ = 0
      rw [← hA]; exact epsSymm_epsSkew_zero I A)

/-- **Quadratic–Hermitian Group Isomorphism when $2 \in R^\times$**: symmetrization
$1 + T_\varepsilon : Q_\varepsilon(R^n) \xrightarrow{\sim} Q^\varepsilon(R^n)$ is an isomorphism
with inverse $\varphi \mapsto [\frac{1}{2}\varphi]$ (Ranicki, *Proc. LMS* 40 (1980), Prop. 1.3). -/
def quadraticEquivHermitianOfIsUnitTwo {R : Type u} [Ring R] (I : RingWithInvolution R)
    (h2 : IsUnit (2 : R)) (n : ℕ) :
    QuadraticFormGroup I n ≃+ HermitianFormGroup I n := by
  let half : R := ↑h2.unit⁻¹
  obtain ⟨hhalf_comm, hsigma_half⟩ := I.half_comm_and_sigma_eq h2
  have hepsDual_half (M : Matrix (Fin n) (Fin n) R) :
      epsDual I (half • M) = half • epsDual I M := by
    ext i j
    simp only [epsDual_apply, Matrix.smul_apply, smul_eq_mul]
    rw [I.sigma_mul, hsigma_half, ← mul_assoc, ← hhalf_comm _, ← mul_assoc, hhalf_comm (I.eps : R),
      mul_assoc]
  let invMap : HermitianFormGroup I n →+ QuadraticFormGroup I n :=
    { toFun := fun φ ↦ QuotientAddGroup.mk' (epsSkewEndo I n).range (half • φ.1)
      map_zero' := by simp
      map_add' := fun φ₁ φ₂ ↦ by rw [AddSubgroup.coe_add, smul_add, map_add] }
  refine AddMonoidHom.toAddEquiv (symmetrizationHom I n) invMap ?_ ?_
  · refine DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun ψ ↦ ?_
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply, invMap,
      symmetrizationHom, QuotientAddGroup.lift_mk, QuotientAddGroup.mk'_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    symm; rw [QuotientAddGroup.eq]
    refine ⟨-(half • ψ), ?_⟩
    change -(half • ψ) - epsDual I (-(half • ψ)) = -ψ + half • epsSymm I ψ
    rw [epsSymm_def, epsDual_neg, hepsDual_half]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc -(half * ψ i j) - -(half * epsDual I ψ i j)
      _ = -(half * ψ i j + half * ψ i j) + half * ψ i j + half * epsDual I ψ i j := by abel
      _ = -ψ i j + half * (ψ i j + epsDual I ψ i j) := by
          rw [← two_mul, ← mul_assoc, h2.mul_val_inv, one_mul, mul_add, add_assoc]
  · refine DFunLike.ext _ _ fun ⟨φ, hφ⟩ ↦ Subtype.ext ?_
    have hφ_eq : epsDual I φ = φ := (sub_eq_zero.mp hφ).symm
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply, invMap,
      symmetrizationHom, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [epsSymm_def, hepsDual_half, hφ_eq, ← add_smul, ← two_mul, h2.mul_val_inv, one_smul]

theorem quadraticEquivHermitian_of_isUnit_two {R : Type u} [Ring R] (I : RingWithInvolution R)
    (h2 : IsUnit (2 : R)) (n : ℕ) :
    Nonempty (QuadraticFormGroup I n ≃+ HermitianFormGroup I n) :=
  ⟨quadraticEquivHermitianOfIsUnitTwo I h2 n⟩

/-! ### 2. Decorations, Free and Simple $\varepsilon$-Quadratic Spaces, and Projective Modules -/

/-- Wall surgery decorations: `s` (simple / Whitehead-torsion controlled), `h` (finitely generated
free modules), and `p` (finitely generated projective modules). -/
inductive Decoration : Type
  /-- Simple surgery decoration (trivial Whitehead torsion in `WallWhiteheadGroup`). -/
  | s : Decoration
  /-- Free-module surgery decoration. -/
  | h : Decoration
  /-- Projective-module surgery decoration. -/
  | p : Decoration
  deriving DecidableEq, Repr

/-- Nonsingular split $\varepsilon$-quadratic space `(R^n, [ψ])` on a finitely generated free left
`R`-module (Wall, *Surgery on Compact Manifolds*, Chapter 5). -/
structure QuadraticFormSpace {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u where
  /-- Rank `n` of the underlying free left `R`-module `R^n`. -/
  rank : ℕ
  /-- Representative `n × n` matrix `ψ` of `[ψ] ∈ Q_ε(R^n)`. -/
  psi : Matrix (Fin rank) (Fin rank) R
  /-- Nonsingularity: the symmetrization `λ_ψ = ψ + ε ψ^*` is invertible in `M_n(R)`. -/
  nonsingular : IsUnit (epsSymm I psi)

namespace QuadraticFormSpace

variable {R : Type u} [Ring R] {I : RingWithInvolution R}

/-- Quadratic isometry `U : (R^m, [ψ₁]) ≅ (R^n, [ψ₂])` (`U^* ψ₁ U = ψ₂ + (A - T_ε A)`). -/
structure Isometry (P Q : QuadraticFormSpace I) : Type u where
  /-- Forward module isomorphism matrix `hom : R^{Q.rank} → R^{P.rank}`. -/
  hom : Matrix (Fin P.rank) (Fin Q.rank) R
  /-- Inverse module isomorphism matrix `inv : R^{P.rank} → R^{Q.rank}`. -/
  inv : Matrix (Fin Q.rank) (Fin P.rank) R
  /-- Skew-shift matrix `skew` witnessing equality in `Q_ε(R^{Q.rank})`. -/
  skew : Matrix (Fin Q.rank) (Fin Q.rank) R
  hom_mul_inv : hom * inv = 1
  inv_mul_hom : inv * hom = 1
  preserve_psi : invConj I hom * P.psi * hom = Q.psi + (skew - epsDual I skew)

/-- Identity quadratic isometry on `P`. -/
def Isometry.refl (P : QuadraticFormSpace I) : Isometry P P :=
  ⟨1, 1, 0, Matrix.mul_one 1, Matrix.mul_one 1, by simp⟩

/-- Inverse quadratic isometry `Q ≅ P` of `e : Isometry P Q`. -/
def Isometry.symm {P Q : QuadraticFormSpace I} (e : Isometry P Q) : Isometry Q P :=
  ⟨e.inv, e.hom, -(invConj I e.inv * e.skew * e.inv), e.inv_mul_hom, e.hom_mul_inv, by
    have h1 := congrArg (fun M ↦ invConj I e.inv * M * e.inv) e.preserve_psi
    have hL : invConj I e.inv * (invConj I e.hom * P.psi * e.hom) * e.inv = P.psi := by
      calc invConj I e.inv * (invConj I e.hom * P.psi * e.hom) * e.inv
        _ = (invConj I (e.hom * e.inv)) * P.psi * (e.hom * e.inv) := by
            rw [invConj_mul]; simp only [Matrix.mul_assoc]
        _ = P.psi := by rw [e.hom_mul_inv, invConj_one, Matrix.one_mul, Matrix.mul_one]
    change invConj I e.inv * (invConj I e.hom * P.psi * e.hom) * e.inv =
      invConj I e.inv * (Q.psi + (e.skew - epsDual I e.skew)) * e.inv at h1
    rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← epsDual_conj I e.inv e.skew] at h1
    rw [h1, epsDual_neg]; abel⟩

/-- Composite quadratic isometry `P ≅ S` of `e₁ : Isometry P Q` and `e₂ : Isometry Q S`. -/
def Isometry.trans {P Q S : QuadraticFormSpace I} (e₁ : Isometry P Q) (e₂ : Isometry Q S) :
    Isometry P S :=
  ⟨e₁.hom * e₂.hom, e₂.inv * e₁.inv, invConj I e₂.hom * e₁.skew * e₂.hom + e₂.skew,
    by calc e₁.hom * e₂.hom * (e₂.inv * e₁.inv)
         _ = e₁.hom * (e₂.hom * e₂.inv) * e₁.inv := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [e₂.hom_mul_inv, Matrix.mul_one, e₁.hom_mul_inv],
    by calc e₂.inv * e₁.inv * (e₁.hom * e₂.hom)
         _ = e₂.inv * (e₁.inv * e₁.hom) * e₂.hom := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [e₁.inv_mul_hom, Matrix.mul_one, e₂.inv_mul_hom],
    by calc invConj I (e₁.hom * e₂.hom) * P.psi * (e₁.hom * e₂.hom)
         _ = invConj I e₂.hom * (invConj I e₁.hom * P.psi * e₁.hom) * e₂.hom := by
             rw [invConj_mul]; simp only [Matrix.mul_assoc]
         _ = invConj I e₂.hom * (Q.psi + (e₁.skew - epsDual I e₁.skew)) * e₂.hom := by
             rw [e₁.preserve_psi]
         _ = S.psi + ((invConj I e₂.hom * e₁.skew * e₂.hom + e₂.skew) -
               epsDual I (invConj I e₂.hom * e₁.skew * e₂.hom + e₂.skew)) := by
             rw [Matrix.mul_add, Matrix.add_mul, e₂.preserve_psi, Matrix.mul_sub, Matrix.sub_mul,
               epsDual_add, epsDual_conj]; abel⟩

/-- Zero quadratic space `(0, 0)`. -/
abbrev zero (I : RingWithInvolution R) : QuadraticFormSpace I where
  rank := 0
  psi := 0
  nonsingular := ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

theorem ext_zero {I : RingWithInvolution R} (F : QuadraticFormSpace I) (h : F.rank = 0) :
    F = zero I := by
  rcases F with ⟨r, psi, hns⟩; dsimp at h; subst h; congr 1; ext i; exact i.elim0

/-- Negated quadratic space `(R^n, [-ψ])`. -/
abbrev neg (P : QuadraticFormSpace I) : QuadraticFormSpace I where
  rank := P.rank
  psi := -P.psi
  nonsingular := by
    have h : epsSymm I (-P.psi) = -epsSymm I P.psi := by
      rw [epsSymm_def, epsSymm_def, epsDual_neg]; abel
    rw [h]; exact P.nonsingular.neg

/-- Orthogonal direct sum `P ⊥ Q` on `Fin (P.rank + Q.rank)`. -/
abbrev orthSum (P Q : QuadraticFormSpace I) : QuadraticFormSpace I where
  rank := P.rank + Q.rank
  psi := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.psi 0 0 Q.psi)
  nonsingular := by
    obtain ⟨uP, huP⟩ := P.nonsingular
    obtain ⟨uQ, huQ⟩ := Q.nonsingular
    have hsym : epsSymm I
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.psi 0 0 Q.psi)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (epsSymm I P.psi) 0 0 (epsSymm I Q.psi)) := by
      rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks, invConj_zero]
      congr 1; ext (i | i) (j | j) <;> simp [epsSymm_def]
    rw [hsym]
    let invBlk : Matrix (Fin P.rank ⊕ Fin Q.rank) (Fin P.rank ⊕ Fin Q.rank) R :=
      Matrix.fromBlocks (↑uP⁻¹) 0 0 (↑uQ⁻¹)
    have h1 : Matrix.fromBlocks (epsSymm I P.psi) 0 0 (epsSymm I Q.psi) * invBlk = 1 := by
      dsimp [invBlk]; rw [Matrix.fromBlocks_multiply]; simp [← huP, ← huQ, Matrix.fromBlocks_one]
    have h2 : invBlk * Matrix.fromBlocks (epsSymm I P.psi) 0 0 (epsSymm I Q.psi) = 1 := by
      dsimp [invBlk]; rw [Matrix.fromBlocks_multiply]; simp [← huP, ← huQ, Matrix.fromBlocks_one]
    exact IsUnit.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom
      ⟨⟨_, invBlk, h1, h2⟩, rfl⟩

end QuadraticFormSpace

theorem quadraticHyperbolic_symm_aux {R : Type u} [Ring R] (I : RingWithInvolution R) (k : ℕ) :
    epsSymm I (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R)
        (1 : Matrix (Fin k) (Fin k) R) 0 0)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
          ((I.eps : R) • (1 : Matrix (Fin k) (Fin k) R)) 0) := by
  rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks, invConj_zero, invConj_one]
  congr 1; ext (i | i) (j | j) <;> simp

/-- Standard $\varepsilon$-quadratic hyperbolic space $H_\varepsilon(R^k) = \bigl(R^{2k},
\bigl[\begin{smallmatrix} 0 & I_k \\ 0 & 0 \end{smallmatrix}\bigr]\bigr)$. -/
abbrev quadraticHyperbolic {R : Type u} [Ring R] (I : RingWithInvolution R) (k : ℕ) :
    QuadraticFormSpace I where
  rank := k + k
  psi := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R) 0 0)
  nonsingular := by
    rw [quadraticHyperbolic_symm_aux]
    let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
      Matrix.fromBlocks 0 1 ((I.eps : R) • 1) 0
    let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
      Matrix.fromBlocks 0 (I.sigma (I.eps : R) • 1) 1 0
    have hMN : M * N = 1 := by
      dsimp [M, N]; rw [Matrix.fromBlocks_multiply]
      simp [smul_smul, I.eps_mul_sigma_eps, Matrix.fromBlocks_one]
    have hNM : N * M = 1 := by
      dsimp [M, N]; rw [Matrix.fromBlocks_multiply]
      simp [smul_smul, I.sigma_eps_mul_eps, Matrix.fromBlocks_one]
    exact IsUnit.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom
      ⟨⟨M, N, hMN, hNM⟩, rfl⟩

theorem quadraticHyperbolic_psi {R : Type u} [Ring R] (I : RingWithInvolution R)
    (k : ℕ) : (quadraticHyperbolic I k).psi = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R) 0 0) := rfl

/-- Explicit diagonal cancellation isometry `(R^n, [ψ]) ⊥ (R^n, [-ψ]) ≅ H_ε(R^n)` with upper-block
shear matrix `fromBlocks 1 (Y + μ) 1 Y` (Ranicki, *Proc. LMS* 40 (1980), Prop. 2.3). -/
def quadraticOrthSumNegIso {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : QuadraticFormSpace I) :
    (P.orthSum P.neg).Isometry (quadraticHyperbolic I P.rank) := by
  let uL : GL (Fin P.rank) R := P.nonsingular.unit
  let lam : Matrix (Fin P.rank) (Fin P.rank) R := epsSymm I P.psi
  let mu : Matrix (Fin P.rank) (Fin P.rank) R := ↑uL⁻¹
  have hlam_mu : lam * mu = 1 := by
    dsimp [lam, mu]; rw [← P.nonsingular.unit_spec]; exact uL.mul_inv
  have hmu_lam : mu * lam = 1 := by
    dsimp [lam, mu]; rw [← P.nonsingular.unit_spec]; exact uL.inv_mul
  let Y : Matrix (Fin P.rank) (Fin P.rank) R := -(invConj I mu * invConj I P.psi * mu)
  have hYstar : invConj I Y = -(invConj I mu * P.psi * mu) := by
    dsimp [Y]; rw [invConj_neg, invConj_mul, invConj_mul, invConj_invConj, invConj_invConj,
      Matrix.mul_assoc]
  let U0 : Matrix (Fin P.rank ⊕ Fin P.rank) (Fin P.rank ⊕ Fin P.rank) R :=
    Matrix.fromBlocks 1 (Y + mu) 1 Y
  let V0 : Matrix (Fin P.rank ⊕ Fin P.rank) (Fin P.rank ⊕ Fin P.rank) R :=
    Matrix.fromBlocks (-(Y * lam)) (1 + Y * lam) lam (-lam)
  let A0 : Matrix (Fin P.rank ⊕ Fin P.rank) (Fin P.rank ⊕ Fin P.rank) R :=
    Matrix.fromBlocks 0 0 (invConj I mu * P.psi) (invConj I mu * P.psi * Y)
  have hUV0 : U0 * V0 = 1 := by
    dsimp [U0, V0]; rw [Matrix.fromBlocks_multiply]
    have h11 : -(Y * lam) + (Y + mu) * lam = 1 := by rw [Matrix.add_mul, hmu_lam]; abel
    have h12 : 1 + Y * lam + -((Y + mu) * lam) = 0 := by rw [Matrix.add_mul, hmu_lam]; abel
    simp [h11, h12, Matrix.fromBlocks_one]
  have hVU0 : V0 * U0 = 1 := by
    dsimp [U0, V0]; rw [Matrix.fromBlocks_multiply]
    have h12 : -(Y * lam * (Y + mu)) + (1 + Y * lam) * Y = 0 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc Y lam mu, hlam_mu,
        Matrix.mul_one]; abel
    have h22 : lam * (Y + mu) + -(lam * Y) = 1 := by rw [Matrix.mul_add, hlam_mu]; abel
    simp [h12, h22, Matrix.fromBlocks_one]
  have hpres0 : invConj I U0 * Matrix.fromBlocks P.psi 0 0 (-P.psi) * U0 =
      Matrix.fromBlocks 0 1 0 0 + (A0 - epsDual I A0) := by
    dsimp [U0, A0]; rw [invConj_fromBlocks, invConj_one, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    have hepsA : epsDual I (Matrix.fromBlocks 0 0 (invConj I mu * P.psi)
        (invConj I mu * P.psi * Y)) =
        Matrix.fromBlocks 0 (epsDual I P.psi * mu) 0 (invConj I Y * epsDual I P.psi * mu) := by
      rw [epsDual_def, invConj_fromBlocks, invConj_zero, invConj_mul, invConj_mul, invConj_mul,
        invConj_invConj]
      ext (i | i) (j | j)
      · simp
      · change ((I.eps : R) • (invConj I P.psi * mu)) i j = (epsDual I P.psi * mu) i j
        rw [← eps_smul_mul, ← epsDual_def]
      · simp
      · change ((I.eps : R) • (invConj I Y * (invConj I P.psi * mu))) i j =
          (invConj I Y * epsDual I P.psi * mu) i j
        rw [← mul_eps_smul, ← eps_smul_mul, ← epsDual_def, Matrix.mul_assoc]
    rw [hepsA]
    have hpm : P.psi * mu = 1 - epsDual I P.psi * mu :=
      eq_sub_of_add_eq (by simpa [lam, epsSymm_def, Matrix.add_mul] using hlam_mu)
    have hb12 : P.psi * (Y + mu) + -(P.psi * Y) = 1 + -(epsDual I P.psi * mu) := by
      rw [Matrix.mul_add, hpm]; abel
    have hb21 : (invConj I Y + invConj I mu) * P.psi + -(invConj I Y * P.psi) =
        invConj I mu * P.psi := by
      rw [Matrix.add_mul]; abel
    have hb22 : (invConj I Y + invConj I mu) * P.psi * (Y + mu) + -(invConj I Y * P.psi * Y) =
        invConj I mu * P.psi * Y + -(invConj I Y * epsDual I P.psi * mu) := by
      have hY0 : invConj I Y + invConj I mu * P.psi * mu = 0 := by rw [hYstar]; abel
      calc (invConj I Y + invConj I mu) * P.psi * (Y + mu) + -(invConj I Y * P.psi * Y)
        _ = invConj I mu * P.psi * Y + invConj I Y * (P.psi * mu) + invConj I mu * P.psi * mu := by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
              Matrix.mul_assoc (invConj I Y) P.psi mu]; abel
        _ = invConj I mu * P.psi * Y + -(invConj I Y * epsDual I P.psi * mu) +
              (invConj I Y + invConj I mu * P.psi * mu) := by
            rw [hpm, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (invConj I Y)]; abel
        _ = _ := by rw [hY0, add_zero]
    ext (i | i) (j | j)
    · simp
    · simpa [Matrix.mul_neg] using congrArg (fun M ↦ M i j) hb12
    · simpa [invConj_add, Matrix.mul_neg] using congrArg (fun M ↦ M i j) hb21
    · simpa [invConj_add, Matrix.mul_neg, sub_eq_add_neg] using congrArg (fun M ↦ M i j) hb22
  let eEqv := @finSumFinEquiv P.rank P.rank
  refine
    { hom := Matrix.reindex eEqv eEqv U0
      inv := Matrix.reindex eEqv eEqv V0
      skew := Matrix.reindex eEqv eEqv A0
      hom_mul_inv := by
        dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, hUV0]
        ext; simp [Matrix.one_apply, eEqv.symm.injective.eq_iff]
      inv_mul_hom := by
        dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, hVU0]
        ext; simp [Matrix.one_apply, eEqv.symm.injective.eq_iff]
      preserve_psi := ?_ }
  have hconj : invConj I (Matrix.reindex eEqv eEqv U0) *
      (P.orthSum P.neg).psi * Matrix.reindex eEqv eEqv U0 =
      Matrix.reindex eEqv eEqv
        (invConj I U0 * Matrix.fromBlocks P.psi 0 0 (-P.psi) * U0) := by
    have hU : invConj I (Matrix.reindex eEqv eEqv U0) =
        Matrix.reindex eEqv eEqv (invConj I U0) := by ext; rfl
    rw [hU]; dsimp [QuadraticFormSpace.orthSum, QuadraticFormSpace.neg, Matrix.reindex, eEqv]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hAdual : epsDual I (Matrix.reindex eEqv eEqv A0) =
      Matrix.reindex eEqv eEqv (epsDual I A0) := by ext; rfl
  rw [hconj, hpres0, hAdual]; dsimp [quadraticHyperbolic, eEqv]; ext i j; simp

/-- **Diagonal Hyperbolic Cancellation**: $(R^n, [\psi]) \perp (R^n, [-\psi]) \cong
H_\varepsilon(R^n)$ for every nonsingular $\varepsilon$-quadratic space over any ring with
involution `(R, σ, ε)` (Ranicki, *Proc. LMS* 40 (1980), Prop. 2.3). -/
theorem orthSum_neg_iso_hyperbolic {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : QuadraticFormSpace I) :
    Nonempty ((P.orthSum P.neg).Isometry (quadraticHyperbolic I P.rank)) :=
  ⟨quadraticOrthSumNegIso P⟩

/-- Trivial Whitehead torsion subgroup $\langle [-1], [\varepsilon], [\lambda_{H_\varepsilon(R)}]
\rangle \le K_1(R)$ for simple Wall $L$-groups $L_*^s(R, \sigma, \varepsilon)$. -/
def wallTrivialTorsion {R : Type u} [Ring R] (I : RingWithInvolution R) :
    Subgroup (TauCeti.AlgebraicK1 R) :=
  Subgroup.closure
    {TauCeti.AlgebraicK1.ofUnits R (-1), TauCeti.AlgebraicK1.ofUnits R I.eps,
     TauCeti.AlgebraicK1.mk R 2 (quadraticHyperbolic I 1).nonsingular.unit}

/-- Quotient Whitehead group `K₁(R) / wallTrivialTorsion I` controlling decoration `.s`. -/
abbrev WallWhiteheadGroup {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  TauCeti.AlgebraicK1 R ⧸ wallTrivialTorsion I

/-- Torsion class in `WallWhiteheadGroup I` of an invertible `n × n` matrix (`IsUnit M`). -/
def matrixTorsion {R : Type u} [Ring R] (I : RingWithInvolution R) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M) : WallWhiteheadGroup I :=
  QuotientGroup.mk' (wallTrivialTorsion I) (TauCeti.AlgebraicK1.mk R n hM.unit)

theorem matrixTorsion_def {R : Type u} [Ring R] (I : RingWithInvolution R) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M) :
    matrixTorsion I hM =
      QuotientGroup.mk' (wallTrivialTorsion I) (TauCeti.AlgebraicK1.mk R n hM.unit) := rfl

/-- Over any Euclidean domain `S` whose only units are `±1` (such as `ℤ`), `WallWhiteheadGroup I`
is `Subsingleton`. -/
theorem subsingleton_wallWhiteheadGroup_int (I : RingWithInvolution ℤ) :
    Subsingleton (WallWhiteheadGroup I) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ x : WallWhiteheadGroup I, x = 1 by rw [this a, this b]
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply (QuotientGroup.eq_one_iff y).mpr
  let u : ℤˣ := TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℤ y
  have hy : y = TauCeti.AlgebraicK1.ofUnits ℤ u := by
    apply (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℤ).injective
    change u = PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ (TauCeti.AlgebraicK1.ofUnits ℤ u)
    exact (PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits ℤ u).symm
  rw [hy]
  rcases Int.units_eq_one_or u with hu1 | hu1
  · rw [hu1, map_one]; exact Subgroup.one_mem _
  · rw [hu1]; exact Subgroup.subset_closure (Or.inl rfl)

/-- Reindexing a general linear matrix along `e : Fin n ≃ Fin n` preserves its class in
`TauCeti.AlgebraicK1 R`. -/
theorem algebraicK1_mk_reindexGL_self {R : Type u} [Ring R] {n : ℕ} (e : Fin n ≃ Fin n)
    (g : GL (Fin n) R) :
    TauCeti.AlgebraicK1.mk R n (e.reindexGL R g) = TauCeti.AlgebraicK1.mk R n g := by
  let P : GL (Fin n) R :=
    ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix e.symm id,
     (1 : Matrix (Fin n) (Fin n) R).submatrix id e.symm,
     by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff],
     by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]⟩
  have hconj : e.reindexGL R g = P * g * P⁻¹ := by
    ext i j; simp [P, Equiv.coe_reindexGL, Matrix.mul_apply, Matrix.one_apply]
  rw [hconj, map_mul, map_mul, map_inv, mul_comm (TauCeti.AlgebraicK1.mk R n P),
    mul_assoc, mul_inv_cancel, mul_one]

/-- Reindexing along any equivalence `e : Fin m ≃ Fin n` preserves the class in `AlgebraicK1 R`. -/
theorem algebraicK1_mk_reindexGL {R : Type u} [Ring R] {m n : ℕ} (e : Fin m ≃ Fin n)
    (g : GL (Fin m) R) :
    TauCeti.AlgebraicK1.mk R n (e.reindexGL R g) = TauCeti.AlgebraicK1.mk R m g := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn; exact algebraicK1_mk_reindexGL_self e g

/-- Block-diagonal sum of invertible matrices multiplies classes in `TauCeti.AlgebraicK1 R`. -/
theorem algebraicK1_mk_fromBlocksGL {R : Type u} [Ring R] {m n : ℕ}
    (u : GL (Fin m) R) (v : GL (Fin n) R) :
    TauCeti.AlgebraicK1.mk R (m + n) (finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (u, v))) =
      TauCeti.AlgebraicK1.mk R m u * TauCeti.AlgebraicK1.mk R n v := by
  have hprod : (u, v) = (u, (1 : GL (Fin n) R)) * ((1 : GL (Fin m) R), v) := by ext <;> simp
  rw [hprod, map_mul, map_mul, map_mul]
  have h1 : TauCeti.AlgebraicK1.mk R (m + n)
      (finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (u, (1 : GL (Fin n) R)))) =
      TauCeti.AlgebraicK1.mk R m u := by
    rw [← TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL, TauCeti.AlgebraicK1.mk_stabilizeGL]
  let eSwap : Fin (n + m) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have heq : finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL ((1 : GL (Fin m) R), v)) =
      eSwap.reindexGL R
        (finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (v, (1 : GL (Fin m) R)))) := by
    ext i j
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
    rcases a with a | a <;> rcases b with b | b <;>
      simp [eSwap, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL, Matrix.one_apply]
  have h2 : TauCeti.AlgebraicK1.mk R (m + n)
      (finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL ((1 : GL (Fin m) R), v))) =
      TauCeti.AlgebraicK1.mk R n v := by
    rw [heq, algebraicK1_mk_reindexGL eSwap,
      ← TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL, TauCeti.AlgebraicK1.mk_stabilizeGL]
  rw [h1, h2]

/-- Any elementary matrix in `GL (Fin n ⊕ Fin n) R` reindexes to `1` in `AlgebraicK1 R`. -/
theorem algebraicK1_mk_reindex_elementary {R : Type u} [Ring R] {n : ℕ}
    {g : GL (Fin n ⊕ Fin n) R} (hg : g ∈ TauCeti.elementarySubgroup (Fin n ⊕ Fin n) R) :
    TauCeti.AlgebraicK1.mk R (n + n) (finSumFinEquiv.reindexGL R g) = 1 := by
  refine TauCeti.AlgebraicK1.mk_eq_one_iff.mpr ⟨n + n, le_refl _, ?_⟩
  rw [TauCeti.stabilizeGL_refl, MonoidHom.id_apply,
    ← finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)]
  exact ⟨g, hg, rfl⟩

/-- Diagonal `(-I_n)` has trivial torsion in `WallWhiteheadGroup I` for all `n`. -/
theorem wallWhitehead_negOne_eq_one {R : Type u} [Ring R] (I : RingWithInvolution R) (n : ℕ) :
    QuotientGroup.mk' (wallTrivialTorsion I)
      (TauCeti.AlgebraicK1.mk R n ⟨(-1 : Matrix (Fin n) (Fin n) R), -1, by simp, by simp⟩) = 1 := by
  induction n with
  | zero =>
    have h0 : (⟨(-1 : Matrix (Fin 0) (Fin 0) R), -1, by simp, by simp⟩ : GL (Fin 0) R) = 1 :=
      Units.ext (by ext i; exact i.elim0)
    rw [h0, map_one, map_one]
  | succ m ihm =>
    let dm : GL (Fin m) R := ⟨-1, -1, by simp, by simp⟩
    let d1 : GL (Fin 1) R := PaperLib.Algebra.KTheory.glOfUnits R (-1)
    have hblk : (⟨(-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R), -1, by simp, by simp⟩ :
        GL (Fin (m + 1)) R) = finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL (dm, d1)) := by
      apply Units.ext
      rw [Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]
      ext i j
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.neg_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b
      · simp [dm, Matrix.one_apply]
      · simp
      · simp
      · fin_cases a; fin_cases b; simp [d1]
    have hd1 : QuotientGroup.mk' (wallTrivialTorsion I) (TauCeti.AlgebraicK1.mk R 1 d1) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (by
        dsimp only [d1]
        rw [← MonoidHom.comp_apply, ← PaperLib.Algebra.KTheory.AlgebraicK1.ofUnits_def]
        exact Subgroup.subset_closure (Or.inl rfl))
    rw [hblk, algebraicK1_mk_fromBlocksGL, map_mul, ihm, hd1, mul_one]

/-- Simple (based) nonsingular $\varepsilon$-quadratic space for decoration `.s`. -/
structure SimpleQuadraticSpace {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u
    extends QuadraticFormSpace I where
  /-- Vanishing Whitehead torsion of the symmetrization matrix `epsSymm I psi`. -/
  simple_symm : matrixTorsion I nonsingular = 1

namespace SimpleQuadraticSpace

variable {R : Type u} [Ring R]

/-- Invertible matrix in `GL (Fin P.rank) R` of an equal-rank quadratic isometry. -/
def isometryUnit {I : RingWithInvolution R} {P Q : SimpleQuadraticSpace I}
    (f : P.toQuadraticFormSpace.Isometry Q.toQuadraticFormSpace) (hr : P.rank = Q.rank) :
    GL (Fin P.rank) R :=
  let e := finCongr hr
  ⟨f.hom.submatrix id e, f.inv.submatrix e id,
    by rw [Matrix.submatrix_mul_equiv, f.hom_mul_inv]; rfl,
    by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun f.inv_mul_hom (e i)) (e j)⟩

/-- Isometry `P ≅ Q` of simple quadratic spaces with trivial Whitehead torsion in
`WallWhiteheadGroup I`. -/
structure Isometry {I : RingWithInvolution R} (P Q : SimpleQuadraticSpace I) : Type u
    extends P.toQuadraticFormSpace.Isometry Q.toQuadraticFormSpace where
  /-- Rank equality `P.rank = Q.rank`. -/
  rank_eq : P.rank = Q.rank
  /-- Triviality of the Whitehead torsion of the underlying module isomorphism. -/
  simple_hom :
    QuotientGroup.mk' (wallTrivialTorsion I)
      (TauCeti.AlgebraicK1.mk R P.rank (isometryUnit toIsometry rank_eq)) = 1

/-- Identity simple isometry on `P`. -/
def Isometry.refl {I : RingWithInvolution R} (P : SimpleQuadraticSpace I) :
    SimpleQuadraticSpace.Isometry P P where
  toIsometry := QuadraticFormSpace.Isometry.refl P.toQuadraticFormSpace
  rank_eq := rfl
  simple_hom := by
    have h1 : isometryUnit (QuadraticFormSpace.Isometry.refl P.toQuadraticFormSpace) rfl = 1 :=
      Units.ext (by ext; simp [isometryUnit, QuadraticFormSpace.Isometry.refl])
    rw [h1, map_one, map_one]

/-- Inverse simple isometry `Q ≅ P` of `f : Isometry P Q`. -/
def Isometry.symm {I : RingWithInvolution R} {P Q : SimpleQuadraticSpace I}
    (f : SimpleQuadraticSpace.Isometry P Q) : SimpleQuadraticSpace.Isometry Q P where
  toIsometry := f.toIsometry.symm
  rank_eq := f.rank_eq.symm
  simple_hom := by
    let e := finCongr f.rank_eq
    have hrel : e.reindexGL R (isometryUnit f.toIsometry f.rank_eq)⁻¹ =
        isometryUnit f.toIsometry.symm f.rank_eq.symm := by
      ext; simp [isometryUnit, QuadraticFormSpace.Isometry.symm, Equiv.coe_reindexGL, e]
    rw [← hrel, algebraicK1_mk_reindexGL e, map_inv, map_inv, f.simple_hom, inv_one]

/-- Composition of simple quadratic isometries. -/
def Isometry.trans {I : RingWithInvolution R} {P Q S : SimpleQuadraticSpace I}
    (f : SimpleQuadraticSpace.Isometry P Q) (g : SimpleQuadraticSpace.Isometry Q S) :
    SimpleQuadraticSpace.Isometry P S where
  toIsometry := f.toIsometry.trans g.toIsometry
  rank_eq := f.rank_eq.trans g.rank_eq
  simple_hom := by
    let e₁ := finCongr f.rank_eq
    have hmul : isometryUnit (f.toIsometry.trans g.toIsometry) (f.rank_eq.trans g.rank_eq) =
        isometryUnit f.toIsometry f.rank_eq *
          e₁.symm.reindexGL R (isometryUnit g.toIsometry g.rank_eq) := by
      apply Units.ext; ext i j
      have hfc : finCongr (f.rank_eq.trans g.rank_eq) j = finCongr g.rank_eq (e₁ j) := Fin.ext rfl
      simp only [isometryUnit, QuadraticFormSpace.Isometry.trans, Units.val_mul,
        Equiv.coe_reindexGL, Matrix.submatrix_apply, id_eq,
        Matrix.mul_apply, Equiv.symm_symm, hfc]
      exact (e₁.sum_comp (fun k ↦ f.hom i k * g.hom k (finCongr g.rank_eq (e₁ j)))).symm
    rw [hmul, map_mul, map_mul, algebraicK1_mk_reindexGL e₁.symm,
      f.simple_hom, g.simple_hom, mul_one]

/-- Extensionality of simple quadratic spaces via underlying free quadratic space. -/
@[ext] theorem ext {I : RingWithInvolution R} {P Q : SimpleQuadraticSpace I}
    (h : P.toQuadraticFormSpace = Q.toQuadraticFormSpace) : P = Q := by
  cases P; cases Q; cases h; rfl

/-- Zero simple quadratic space. -/
abbrev zero (I : RingWithInvolution R) : SimpleQuadraticSpace I :=
  { toQuadraticFormSpace := QuadraticFormSpace.zero I
    simple_symm := by
      rw [matrixTorsion_def]
      have h1 : (QuadraticFormSpace.zero I).nonsingular.unit = 1 :=
        Units.ext (by ext i; exact i.elim0)
      rw [h1, map_one, map_one] }

/-- Negated simple quadratic space `(R^n, [-ψ])`. -/
abbrev neg {I : RingWithInvolution R} (P : SimpleQuadraticSpace I) :
    SimpleQuadraticSpace I :=
  { toQuadraticFormSpace := P.toQuadraticFormSpace.neg
    simple_symm := by
      rw [matrixTorsion_def]
      let n := P.rank
      let negOneGL : GL (Fin n) R := ⟨-1, -1, by simp, by simp⟩
      have hu : P.toQuadraticFormSpace.neg.nonsingular.unit = negOneGL * P.nonsingular.unit :=
        Units.ext (by
          rw [IsUnit.unit_spec, Units.val_mul, IsUnit.unit_spec]
          change epsSymm I (-P.psi) = (-1 : Matrix (Fin n) (Fin n) R) * epsSymm I P.psi
          rw [epsSymm_def, epsSymm_def, epsDual_neg, Matrix.neg_mul, Matrix.one_mul]; abel)
      rw [hu, map_mul, map_mul, wallWhitehead_negOne_eq_one I n, one_mul]
      exact P.simple_symm }

/-- Orthogonal direct sum `P ⊥ Q` of simple quadratic spaces. -/
abbrev orthSum {I : RingWithInvolution R} (P Q : SimpleQuadraticSpace I) :
    SimpleQuadraticSpace I :=
  { toQuadraticFormSpace := P.toQuadraticFormSpace.orthSum Q.toQuadraticFormSpace
    simple_symm := by
      rw [matrixTorsion_def]
      have hu : (P.toQuadraticFormSpace.orthSum Q.toQuadraticFormSpace).nonsingular.unit =
          finSumFinEquiv.reindexGL R
            (TauCeti.fromBlocksGL (P.nonsingular.unit, Q.nonsingular.unit)) := by
        apply Units.ext
        rw [IsUnit.unit_spec, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL,
          P.nonsingular.unit_spec, Q.nonsingular.unit_spec]
        change epsSymm I (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks P.psi 0 0 Q.psi)) = _
        rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks, invConj_zero]
        ext i j
        obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
        obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rcases a with a | a <;> rcases b with b | b <;> simp [epsSymm_def]
      rw [hu, algebraicK1_mk_fromBlocksGL, map_mul]
      have hP := P.simple_symm; rw [matrixTorsion_def] at hP
      have hQ := Q.simple_symm; rw [matrixTorsion_def] at hQ
      rw [hP, hQ, mul_one] }

/-- Standard simple hyperbolic space $H_\varepsilon(R^k)$. -/
abbrev simpleHyperbolic (I : RingWithInvolution R) (k : ℕ) : SimpleQuadraticSpace I :=
  { toQuadraticFormSpace := quadraticHyperbolic I k
    simple_symm := by
      have hsym_unit (t : ℕ) : ((quadraticHyperbolic I t).nonsingular.unit : Matrix _ _ R) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (0 : Matrix (Fin t) (Fin t) R) (1 : Matrix (Fin t) (Fin t) R)
              ((I.eps : R) • (1 : Matrix (Fin t) (Fin t) R)) 0) := by
        rw [(quadraticHyperbolic I t).nonsingular.unit_spec]
        exact quadraticHyperbolic_symm_aux I t
      rw [matrixTorsion_def]
      induction k with
      | zero =>
        have h0 : (quadraticHyperbolic I 0).nonsingular.unit = 1 :=
          Units.ext (by ext i; exact i.elim0)
        rw [h0, map_one, map_one]
      | succ m ihm =>
        let eSrc : (Fin m ⊕ Fin m) ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin ((m + m) + 2) :=
          (Equiv.sumCongr finSumFinEquiv (finSumFinEquiv (m := 1) (n := 1))).trans finSumFinEquiv
        let eDst : (Fin m ⊕ Fin 1) ⊕ (Fin m ⊕ Fin 1) ≃ Fin ((m + 1) + (m + 1)) :=
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
        let eTot : Fin ((m + m) + 2) ≃ Fin ((m + 1) + (m + 1)) :=
          eSrc.symm.trans ((Equiv.sumSumSumComm (Fin m) (Fin m) (Fin 1) (Fin 1)).trans eDst)
        have heL (x) : eTot (eSrc x) = eDst (Equiv.sumSumSumComm _ _ _ _ x) := by simp [eTot]
        have hu : (quadraticHyperbolic I (m + 1)).nonsingular.unit =
            eTot.reindexGL R (finSumFinEquiv.reindexGL R (TauCeti.fromBlocksGL
              ((quadraticHyperbolic I m).nonsingular.unit,
               (quadraticHyperbolic I 1).nonsingular.unit))) := by
          apply Units.ext
          rw [Equiv.coe_reindexGL, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL,
            hsym_unit (m + 1), hsym_unit m, hsym_unit 1]
          ext i j
          obtain ⟨p, rfl⟩ := (eSrc.trans eTot).surjective i
          obtain ⟨q, rfl⟩ := (eSrc.trans eTot).surjective j
          simp only [Equiv.trans_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          simp only [heL]
          simp only [eSrc, eDst, Equiv.trans_apply, Equiv.symm_apply_apply]
          rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
              Equiv.sumSumSumComm, Matrix.one_apply]
        have h1 : QuotientGroup.mk' (wallTrivialTorsion I)
            (TauCeti.AlgebraicK1.mk R 2 (quadraticHyperbolic I 1).nonsingular.unit) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Or.inr (Or.inr rfl)))
        rw [hu, algebraicK1_mk_reindexGL eTot, algebraicK1_mk_fromBlocksGL, map_mul,
          ihm, h1, mul_one] }

/-- Diagonal hyperbolic cancellation `P ⊥ (-P) ≅ H_ε(R^n)` in `SimpleQuadraticSpace I`. -/
theorem orthSum_neg_iso_simpleHyperbolic {I : RingWithInvolution R} (P : SimpleQuadraticSpace I) :
    Nonempty ((SimpleQuadraticSpace.orthSum P P.neg).Isometry (simpleHyperbolic I P.rank)) := by
  let n := P.rank
  let uL : GL (Fin n) R := P.nonsingular.unit
  let lam : Matrix (Fin n) (Fin n) R := ↑uL
  let mu : Matrix (Fin n) (Fin n) R := ↑uL⁻¹
  let Y : Matrix (Fin n) (Fin n) R := -(invConj I mu * invConj I P.psi * mu)
  let U0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 1 (Y + mu) 1 Y
  let V0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (-(Y * lam)) (1 + Y * lam) lam (-lam)
  have hUV0 : U0 * V0 = 1 := by
    dsimp [U0, V0]; rw [Matrix.fromBlocks_multiply]
    have h11 : -(Y * lam) + (Y + mu) * lam = 1 := by rw [Matrix.add_mul, uL.inv_mul]; abel
    have h12 : 1 + Y * lam + -((Y + mu) * lam) = 0 := by rw [Matrix.add_mul, uL.inv_mul]; abel
    simp [h11, h12, Matrix.fromBlocks_one]
  have hVU0 : V0 * U0 = 1 := by
    dsimp [U0, V0]; rw [Matrix.fromBlocks_multiply]
    have h12 : -(Y * lam * (Y + mu)) + (1 + Y * lam) * Y = 0 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc Y lam mu, uL.mul_inv,
        Matrix.mul_one]; abel
    have h22 : lam * (Y + mu) + -(lam * Y) = 1 := by rw [Matrix.mul_add, uL.mul_inv]; abel
    simp [h12, h22, Matrix.fromBlocks_one]
  refine ⟨{
    toIsometry := quadraticOrthSumNegIso P.toQuadraticFormSpace
    rank_eq := rfl
    simple_hom := ?_ }⟩
  let eEqv := @finSumFinEquiv n n
  let uU0 : GL (Fin n ⊕ Fin n) R := ⟨U0, V0, hUV0, hVU0⟩
  let negOneGL : GL (Fin n) R := ⟨-1, -1, by simp, by simp⟩
  let negMuGL : GL (Fin n) R := negOneGL * uL⁻¹
  have hfac : Matrix.lowerBlockGL (-1 : Matrix (Fin n) (Fin n) R) * uU0 =
      TauCeti.fromBlocksGL (1, negMuGL) * Matrix.upperBlockGL (Y + mu) :=
    Units.ext (by
      dsimp [uU0, U0, negMuGL, negOneGL, mu]
      rw [Matrix.coe_lowerBlockGL, TauCeti.coe_fromBlocksGL, Matrix.coe_upperBlockGL,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp)
  have hunit_eq : isometryUnit (P := SimpleQuadraticSpace.orthSum P P.neg)
      (Q := simpleHyperbolic I n) (quadraticOrthSumNegIso P.toQuadraticFormSpace) rfl =
      eEqv.reindexGL R uU0 :=
    Units.ext (by
      rw [Equiv.coe_reindexGL]
      dsimp [isometryUnit, quadraticOrthSumNegIso, uU0, U0, Y, mu, uL, eEqv, Matrix.reindex]
      ext; rfl)
  have hlow : TauCeti.AlgebraicK1.mk R (n + n)
      (eEqv.reindexGL R (Matrix.lowerBlockGL (-1))) = 1 :=
    algebraicK1_mk_reindex_elementary (Matrix.lowerBlockGL_mem_elementarySubgroup _)
  have hupp : TauCeti.AlgebraicK1.mk R (n + n)
      (eEqv.reindexGL R (Matrix.upperBlockGL (Y + mu))) = 1 :=
    algebraicK1_mk_reindex_elementary (Matrix.upperBlockGL_mem_elementarySubgroup _)
  have hmk_uU0 : TauCeti.AlgebraicK1.mk R (n + n) (eEqv.reindexGL R uU0) =
      TauCeti.AlgebraicK1.mk R n negMuGL := by
    have hcongr := congrArg (fun g ↦ TauCeti.AlgebraicK1.mk R (n + n) (eEqv.reindexGL R g)) hfac
    rw [map_mul, map_mul, hlow, one_mul, map_mul, map_mul, hupp, mul_one,
      algebraicK1_mk_fromBlocksGL, map_one, one_mul] at hcongr
    exact hcongr
  rw [hunit_eq]
  change QuotientGroup.mk' (wallTrivialTorsion I)
    (TauCeti.AlgebraicK1.mk R (n + n) (eEqv.reindexGL R uU0)) = 1
  rw [hmk_uU0]
  change QuotientGroup.mk' (wallTrivialTorsion I)
    (TauCeti.AlgebraicK1.mk R n (negOneGL * uL⁻¹)) = 1
  rw [map_mul, map_inv, map_mul, map_inv, wallWhitehead_negOne_eq_one I n, one_mul]
  have hP := P.simple_symm; rw [matrixTorsion_def] at hP
  rw [hP, inv_one]

end SimpleQuadraticSpace

/-! ### 3. Projective Module Presentations and Reduced $K_0$ -/

/-- Idempotent matrix presentation `(n, π, π² = π)` of a finitely generated projective left
`R`-module `im(x ↦ x ᵥ* π) ≤ R^n`. -/
structure ProjModule (R : Type u) [Ring R] : Type u where
  /-- Ambient free rank `n`. -/
  n : ℕ
  /-- Idempotent projector matrix `proj : M_n(R)`. -/
  proj : Matrix (Fin n) (Fin n) R
  /-- Idempotence `proj * proj = proj`. -/
  isIdem : proj * proj = proj

namespace ProjModule

variable {R : Type u} [Ring R]

/-- Isomorphism `Q₁ ≅ Q₂` of idempotent projective module presentations (`x ↦ x ᵥ* hom`). -/
structure Iso (Q₁ Q₂ : ProjModule R) : Type u where
  /-- Forward matrix `hom : M_{Q₁.n × Q₂.n}(R)`. -/
  hom : Matrix (Fin Q₁.n) (Fin Q₂.n) R
  /-- Inverse matrix `inv : M_{Q₂.n × Q₁.n}(R)`. -/
  inv : Matrix (Fin Q₂.n) (Fin Q₁.n) R
  proj_mul_hom : Q₁.proj * hom = hom
  hom_mul_proj : hom * Q₂.proj = hom
  proj_mul_inv : Q₂.proj * inv = inv
  inv_mul_proj : inv * Q₁.proj = inv
  hom_mul_inv : hom * inv = Q₁.proj
  inv_mul_hom : inv * hom = Q₂.proj

/-- Identity isomorphism on `Q : ProjModule R`. -/
def Iso.refl (Q : ProjModule R) : Iso Q Q :=
  ⟨Q.proj, Q.proj, Q.isIdem, Q.isIdem, Q.isIdem, Q.isIdem, Q.isIdem, Q.isIdem⟩
@[simp] theorem Iso.refl_hom (Q : ProjModule R) : (Iso.refl Q).hom = Q.proj := rfl
@[simp] theorem Iso.refl_inv (Q : ProjModule R) : (Iso.refl Q).inv = Q.proj := rfl

/-- Inverse isomorphism `Q₂ ≅ Q₁` of `e : Iso Q₁ Q₂`. -/
def Iso.symm {Q₁ Q₂ : ProjModule R} (e : Iso Q₁ Q₂) : Iso Q₂ Q₁ :=
  ⟨e.inv, e.hom, e.proj_mul_inv, e.inv_mul_proj, e.proj_mul_hom, e.hom_mul_proj,
    e.inv_mul_hom, e.hom_mul_inv⟩
@[simp] theorem Iso.symm_hom {Q₁ Q₂ : ProjModule R} (e : Iso Q₁ Q₂) : e.symm.hom = e.inv := rfl
@[simp] theorem Iso.symm_inv {Q₁ Q₂ : ProjModule R} (e : Iso Q₁ Q₂) : e.symm.inv = e.hom := rfl

/-- Composite isomorphism `Q₁ ≅ Q₃` of `e₁ : Iso Q₁ Q₂` and `e₂ : Iso Q₂ Q₃`. -/
def Iso.trans {Q₁ Q₂ Q₃ : ProjModule R} (e₁ : Iso Q₁ Q₂) (e₂ : Iso Q₂ Q₃) : Iso Q₁ Q₃ :=
  ⟨e₁.hom * e₂.hom, e₂.inv * e₁.inv,
    by rw [← Matrix.mul_assoc, e₁.proj_mul_hom],
    by rw [Matrix.mul_assoc, e₂.hom_mul_proj],
    by rw [← Matrix.mul_assoc, e₂.proj_mul_inv],
    by rw [Matrix.mul_assoc, e₁.inv_mul_proj],
    by calc e₁.hom * e₂.hom * (e₂.inv * e₁.inv)
         _ = e₁.hom * (e₂.hom * e₂.inv) * e₁.inv := by simp only [Matrix.mul_assoc]
         _ = (e₁.hom * Q₂.proj) * e₁.inv := by rw [e₂.hom_mul_inv]
         _ = Q₁.proj := by rw [e₁.hom_mul_proj, e₁.hom_mul_inv],
    by calc e₂.inv * e₁.inv * (e₁.hom * e₂.hom)
         _ = e₂.inv * (e₁.inv * e₁.hom) * e₂.hom := by simp only [Matrix.mul_assoc]
         _ = (e₂.inv * Q₂.proj) * e₂.hom := by rw [e₁.inv_mul_hom]
         _ = Q₃.proj := by rw [e₂.inv_mul_proj, e₂.inv_mul_hom]⟩
@[simp] theorem Iso.trans_hom {Q₁ Q₂ Q₃ : ProjModule R} (e₁ : Iso Q₁ Q₂) (e₂ : Iso Q₂ Q₃) :
    (e₁.trans e₂).hom = e₁.hom * e₂.hom := rfl
@[simp] theorem Iso.trans_inv {Q₁ Q₂ Q₃ : ProjModule R} (e₁ : Iso Q₁ Q₂) (e₂ : Iso Q₂ Q₃) :
    (e₁.trans e₂).inv = e₂.inv * e₁.inv := rfl

/-- Free module `S^k` presented by `(k, I_k)`. -/
abbrev free (S : Type u) [Ring S] (k : ℕ) : ProjModule S := ⟨k, 1, Matrix.mul_one 1⟩
theorem free_proj (S : Type u) [Ring S] (k : ℕ) : (free S k).proj = 1 := rfl
/-- Zero projective module `(0, 0)`. -/
abbrev zero (S : Type u) [Ring S] : ProjModule S := free S 0

/-- Direct sum `Q₁ ⊕ Q₂` on `Fin (Q₁.n + Q₂.n)`. -/
abbrev directSum (Q₁ Q₂ : ProjModule R) : ProjModule R where
  n := Q₁.n + Q₂.n
  proj := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q₁.proj 0 0 Q₂.proj)
  isIdem := by
    dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Q₁.isIdem, Q₂.isIdem]
theorem directSum_proj (Q₁ Q₂ : ProjModule R) : (Q₁.directSum Q₂).proj =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q₁.proj 0 0 Q₂.proj) := rfl
@[simp] theorem free_zero_directSum_free_zero :
    (free R 0).directSum (free R 0) = free R 0 := by
  dsimp only [directSum, free]; congr 1; ext i; exact i.elim0

/-- Involution-twisted dual projective module `Q* = (Q.n, invConj I Q.proj)`. -/
abbrev dual (I : RingWithInvolution R) (Q : ProjModule R) : ProjModule R where
  n := Q.n
  proj := invConj I Q.proj
  isIdem := by rw [← invConj_mul, Q.isIdem]
theorem dual_proj (I : RingWithInvolution R) (Q : ProjModule R) :
    (Q.dual I).proj = invConj I Q.proj := rfl
@[simp] theorem dual_free (I : RingWithInvolution R) (k : ℕ) :
    (free R k).dual I = free R k := by dsimp only [dual, free]; congr 1; simp
@[simp] theorem dual_directSum (I : RingWithInvolution R) (Q₁ Q₂ : ProjModule R) :
    (Q₁.directSum Q₂).dual I = (Q₁.dual I).directSum (Q₂.dual I) := by
  dsimp only [dual, directSum]; congr 1
  rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero]

@[simp] theorem dual_dual (I : RingWithInvolution R) (Q : ProjModule R) :
    (Q.dual I).dual I = Q := by
  cases Q; simp [dual]

/-- Dual isomorphism `Q₂* ≅ Q₁*` induced by `e : Q₁.Iso Q₂`. -/
def Iso.dual (I : RingWithInvolution R) {Q₁ Q₂ : ProjModule R} (e : Q₁.Iso Q₂) :
    (Q₂.dual I).Iso (Q₁.dual I) :=
  ⟨invConj I e.hom, invConj I e.inv,
    by dsimp [ProjModule.dual]; rw [← invConj_mul, e.hom_mul_proj],
    by dsimp [ProjModule.dual]; rw [← invConj_mul, e.proj_mul_hom],
    by dsimp [ProjModule.dual]; rw [← invConj_mul, e.inv_mul_proj],
    by dsimp [ProjModule.dual]; rw [← invConj_mul, e.proj_mul_inv],
    by dsimp [ProjModule.dual]; rw [← invConj_mul, e.inv_mul_hom],
    by dsimp [ProjModule.dual]; rw [← invConj_mul, e.hom_mul_inv]⟩

/-- Left `R`-linear idempotent endomorphism `x ↦ x ᵥ* Q.proj` on `Fin Q.n → R`. -/
def rowLin (Q : ProjModule R) : (Fin Q.n → R) →ₗ[R] (Fin Q.n → R) where
  toFun x := x ᵥ* Q.proj
  map_add' x y := Matrix.add_vecMul Q.proj x y
  map_smul' r x := Matrix.smul_vecMul r x Q.proj

@[simp] theorem rowLin_apply (Q : ProjModule R) (x : Fin Q.n → R) :
    Q.rowLin x = x ᵥ* Q.proj := rfl

/-- Underlying finitely generated projective left `R`-module `im(Q.rowLin) ≤ (Fin Q.n → R)`. -/
def carrier (Q : ProjModule R) : Submodule R (Fin Q.n → R) :=
  LinearMap.range Q.rowLin

theorem mem_carrier_iff (Q : ProjModule R) {x : Fin Q.n → R} :
    x ∈ Q.carrier ↔ x ᵥ* Q.proj = x :=
  ⟨fun ⟨u, hu⟩ ↦ by
    rw [← hu, rowLin_apply, Matrix.vecMul_vecMul, Q.isIdem],
   fun hx ↦ ⟨x, hx⟩⟩

/-- Canonical retraction `(Fin Q.n → R) →ₗ[R] Q.carrier` splitting `Q.carrier.subtype`. -/
def retLin (Q : ProjModule R) : (Fin Q.n → R) →ₗ[R] Q.carrier :=
  Q.rowLin.rangeRestrict

@[simp] theorem coe_retLin_apply (Q : ProjModule R) (x : Fin Q.n → R) :
    (Q.retLin x : Fin Q.n → R) = x ᵥ* Q.proj := rfl

theorem retLin_comp_subtype (Q : ProjModule R) :
    Q.retLin.comp Q.carrier.subtype = LinearMap.id :=
  LinearMap.ext fun v ↦ Subtype.ext (by simp [Q.mem_carrier_iff.mp v.2])

instance instModuleFiniteCarrier (Q : ProjModule R) : Module.Finite R Q.carrier :=
  Module.Finite.of_surjective Q.retLin fun v ↦
    ⟨v.1, Subtype.ext (by simp [Q.mem_carrier_iff.mp v.2])⟩

instance instModuleProjectiveCarrier (Q : ProjModule R) : Module.Projective R Q.carrier :=
  Module.Projective.of_split Q.carrier.subtype Q.retLin Q.retLin_comp_subtype

/-- Object in `(TauCeti.finiteProjectiveModules R).FullSubcategory` attached to `Q`. -/
def projObj (Q : ProjModule R) : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R Q.carrier, TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

@[simp] theorem projObj_obj (Q : ProjModule R) :
    Q.projObj.obj = ModuleCat.of R Q.carrier := rfl

/-- Reduced projective class `[Q] ∈ K̃₀(R)` (`TauCeti.ReducedProjectiveK0 R`). -/
def reducedK0Class (Q : ProjModule R) : TauCeti.ReducedProjectiveK0 R :=
  TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Q.projObj)
theorem reducedK0Class_def (Q : ProjModule R) :
    Q.reducedK0Class = TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Q.projObj) := rfl

/-- Linear equivalence `Q₁.carrier ≃ₗ[R] Q₂.carrier` induced by `e : Q₁.Iso Q₂`. -/
def Iso.toLinearEquiv {Q₁ Q₂ : ProjModule R} (e : Q₁.Iso Q₂) : Q₁.carrier ≃ₗ[R] Q₂.carrier where
  toFun v := ⟨v.1 ᵥ* e.hom, Q₂.mem_carrier_iff.mpr (by rw [Matrix.vecMul_vecMul, e.hom_mul_proj])⟩
  map_add' u v := Subtype.ext (Matrix.add_vecMul e.hom u.1 v.1)
  map_smul' r v := Subtype.ext (Matrix.smul_vecMul r v.1 e.hom)
  invFun w := ⟨w.1 ᵥ* e.inv, Q₁.mem_carrier_iff.mpr (by rw [Matrix.vecMul_vecMul, e.inv_mul_proj])⟩
  left_inv v := Subtype.ext <| by
    dsimp; rw [Matrix.vecMul_vecMul, e.hom_mul_inv, Q₁.mem_carrier_iff.mp v.2]
  right_inv w := Subtype.ext <| by
    dsimp; rw [Matrix.vecMul_vecMul, e.inv_mul_hom, Q₂.mem_carrier_iff.mp w.2]

/-- Matrix `ProjModule.Iso` constructed from an `R`-linear equivalence
`Q₁.carrier ≃ₗ[R] Q₂.carrier`. -/
def Iso.ofLinearEquiv {Q₁ Q₂ : ProjModule R} (e : Q₁.carrier ≃ₗ[R] Q₂.carrier) : Q₁.Iso Q₂ := by
  let H : Matrix (Fin Q₁.n) (Fin Q₂.n) R := fun i j ↦ (e (Q₁.retLin (Pi.single i 1))).1 j
  let G : Matrix (Fin Q₂.n) (Fin Q₁.n) R := fun i j ↦ (e.symm (Q₂.retLin (Pi.single i 1))).1 j
  have hH (x : Fin Q₁.n → R) : x ᵥ* H = (e (Q₁.retLin x)).1 := by
    have hx : x = ∑ i, x i • Pi.single i 1 := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum, map_sum]
    rw [Submodule.coe_sum]; ext j
    simp [H, Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hG (y : Fin Q₂.n → R) : y ᵥ* G = (e.symm (Q₂.retLin y)).1 := by
    have hy : y = ∑ i, y i • Pi.single i 1 := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum, map_sum]
    rw [Submodule.coe_sum]; ext j
    simp [G, Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hrow {a b : ℕ} {M N : Matrix (Fin a) (Fin b) R}
      (h : ∀ x : Fin a → R, x ᵥ* M = x ᵥ* N) : M = N := by
    ext i j; simpa [Matrix.vecMul, single_dotProduct] using congrFun (h (Pi.single i 1)) j
  refine ⟨H, G, hrow fun x ↦ ?_, hrow fun x ↦ ?_, hrow fun y ↦ ?_, hrow fun y ↦ ?_,
    hrow fun x ↦ ?_, hrow fun y ↦ ?_⟩
  · rw [← Matrix.vecMul_vecMul, hH, hH]
    congr 1; congr 1; apply Subtype.ext
    rw [coe_retLin_apply, coe_retLin_apply, Matrix.vecMul_vecMul, Q₁.isIdem]
  · rw [← Matrix.vecMul_vecMul, hH, Q₂.mem_carrier_iff.mp (e (Q₁.retLin x)).2]
  · rw [← Matrix.vecMul_vecMul, hG, hG]
    congr 1; congr 1; apply Subtype.ext
    rw [coe_retLin_apply, coe_retLin_apply, Matrix.vecMul_vecMul, Q₂.isIdem]
  · rw [← Matrix.vecMul_vecMul, hG, Q₁.mem_carrier_iff.mp (e.symm (Q₂.retLin y)).2]
  · rw [← Matrix.vecMul_vecMul, hH, hG]
    have hret : Q₂.retLin (e (Q₁.retLin x)).1 = e (Q₁.retLin x) :=
      Subtype.ext (by simp [Q₂.mem_carrier_iff.mp (e (Q₁.retLin x)).2])
    rw [hret, e.symm_apply_apply, coe_retLin_apply]
  · rw [← Matrix.vecMul_vecMul, hG, hH]
    have hret : Q₁.retLin (e.symm (Q₂.retLin y)).1 = e.symm (Q₂.retLin y) :=
      Subtype.ext (by simp [Q₁.mem_carrier_iff.mp (e.symm (Q₂.retLin y)).2])
    rw [hret, e.apply_symm_apply, coe_retLin_apply]

/-- Canonical linear equivalence `(ProjModule.free S k).carrier ≃ₗ[S] (Fin k → S)`. -/
def freeCarrierEquiv (S : Type u) [Ring S] (k : ℕ) :
    (ProjModule.free S k).carrier ≃ₗ[S] (Fin k → S) where
  toFun v := v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x, (ProjModule.free S k).mem_carrier_iff.mpr (Matrix.vecMul_one x)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Canonical linear equivalence `(Q₁.directSum Q₂).carrier ≃ₗ[R] Q₁.carrier × Q₂.carrier`. -/
def directSumCarrierEquiv (Q₁ Q₂ : ProjModule R) :
    (Q₁.directSum Q₂).carrier ≃ₗ[R] Q₁.carrier × Q₂.carrier := by
  let e := @finSumFinEquiv Q₁.n Q₂.n
  have hvec (x : Fin (Q₁.n + Q₂.n) → R) :
      (∀ i, ((x ∘ e ∘ Sum.inl) ᵥ* Q₁.proj) i = x (e (Sum.inl i))) ∧
        (∀ j, ((x ∘ e ∘ Sum.inr) ᵥ* Q₂.proj) j = x (e (Sum.inr j))) ↔
        ∀ k, (x ᵥ* (Q₁.directSum Q₂).proj) k = x k := by
    have hL (i : Fin Q₁.n) :
        (x ᵥ* (Q₁.directSum Q₂).proj) (e (Sum.inl i)) = ((x ∘ e ∘ Sum.inl) ᵥ* Q₁.proj) i := by
      dsimp [directSum, Matrix.vecMul, dotProduct]
      rw [← e.sum_comp]
      simp [Fintype.sum_sum_type, e]
    have hR (j : Fin Q₂.n) :
        (x ᵥ* (Q₁.directSum Q₂).proj) (e (Sum.inr j)) = ((x ∘ e ∘ Sum.inr) ᵥ* Q₂.proj) j := by
      dsimp [directSum, Matrix.vecMul, dotProduct]
      rw [← e.sum_comp]
      simp [Fintype.sum_sum_type, e]
    constructor
    · rintro ⟨h1, h2⟩ k
      obtain ⟨a, rfl⟩ := e.surjective k
      rcases a with i | j
      · rw [hL i, h1 i]
      · rw [hR j, h2 j]
    · intro h
      exact ⟨fun i ↦ by rw [← hL i, h], fun j ↦ by rw [← hR j, h]⟩
  have hmem_pair (x : Fin (Q₁.n + Q₂.n) → R) :
      x ∈ (Q₁.directSum Q₂).carrier ↔
        (x ∘ e ∘ Sum.inl) ∈ Q₁.carrier ∧ (x ∘ e ∘ Sum.inr) ∈ Q₂.carrier := by
    rw [mem_carrier_iff, mem_carrier_iff, mem_carrier_iff, funext_iff, funext_iff, funext_iff]
    exact (hvec x).symm
  refine
    { toFun := fun v ↦
        (⟨v.1 ∘ e ∘ Sum.inl, ((hmem_pair v.1).mp v.2).1⟩,
         ⟨v.1 ∘ e ∘ Sum.inr, ((hmem_pair v.1).mp v.2).2⟩)
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      invFun := fun p ↦
        ⟨Sum.elim p.1.1 p.2.1 ∘ e.symm, (hmem_pair _).mpr ⟨by
          have h1 : ((Sum.elim p.1.1 p.2.1 ∘ e.symm) ∘ e ∘ Sum.inl) = p.1.1 := by ext; simp
          rw [h1]; exact p.1.2, by
          have h2 : ((Sum.elim p.1.1 p.2.1 ∘ e.symm) ∘ e ∘ Sum.inr) = p.2.1 := by ext; simp
          rw [h2]; exact p.2.2⟩⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext k; obtain ⟨a, rfl⟩ := e.surjective k
        rcases a with i | j <;> simp
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (Subtype.ext (by ext; simp))
        (Subtype.ext (by ext; simp)) }

/-- Explicit idempotent matrix presentation of any finitely generated projective module object. -/
def ofFinProjObj (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    Σ Q : ProjModule R, Q.carrier ≃ₗ[R] P.obj := by
  have hFP := TauCeti.finiteProjectiveModules_iff.mp P.property
  have := hFP.1; have := hFP.2
  let hEx := Module.Finite.exists_comp_eq_id_of_projective R P.obj
  let n : ℕ := hEx.choose
  let f : (Fin n → R) →ₗ[R] P.obj := hEx.choose_spec.choose
  let g : P.obj →ₗ[R] (Fin n → R) := hEx.choose_spec.choose_spec.choose
  have hfg : f.comp g = LinearMap.id := hEx.choose_spec.choose_spec.choose_spec.2.2
  let M : Matrix (Fin n) (Fin n) R := fun i j ↦ g (f (Pi.single i 1)) j
  have hvec (x : Fin n → R) : x ᵥ* M = g (f x) := by
    have hx : x = ∑ i, x i • Pi.single i 1 := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum, map_sum]
    ext j; simp [M, Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hgf (p : P.obj) : f (g p) = p := by simpa using LinearMap.congr_fun hfg p
  have hidem : M * M = M := by
    ext i j
    have h1 := congrFun (hvec (Pi.single i 1 ᵥ* M)) j
    rw [Matrix.vecMul_vecMul] at h1
    simpa [Matrix.vecMul, single_dotProduct, hvec (Pi.single i 1), hgf] using h1
  let Q : ProjModule R := ⟨n, M, hidem⟩
  refine ⟨Q, {
    toFun := fun v ↦ f v.1
    map_add' := fun u v ↦ map_add f u.1 v.1
    map_smul' := fun r v ↦ map_smul f r v.1
    invFun := fun p ↦ ⟨g p, Q.mem_carrier_iff.mpr (by rw [hvec, hgf])⟩
    left_inv := fun v ↦ Subtype.ext (by dsimp; rw [← hvec, Q.mem_carrier_iff.mp v.2])
    right_inv := fun p ↦ hgf p }⟩

theorem reducedK0Class_congr {Q₁ Q₂ : ProjModule R} (e : Q₁.Iso Q₂) :
    Q₁.reducedK0Class = Q₂.reducedK0Class := by
  dsimp [reducedK0Class]
  rw [TauCeti.ExactK0.of_congr
    (ObjectProperty.isoMk _ (X := Q₁.projObj) (Y := Q₂.projObj) e.toLinearEquiv.toModuleIso)]

/-- Linear equivalence `(TauCeti.freeUnitObj S).obj ≃ₗ[S] S`. -/
def freeUnitLinearEquiv (S : Type u) [Ring S] : (TauCeti.freeUnitObj S).obj ≃ₗ[S] S :=
  (eqToIso (TauCeti.freeUnitObj_obj S)).toLinearEquiv

theorem splitK0_freeUnitObj_eq (S : Type u) [Ring S] :
    TauCeti.SplitK0.of.{u} (TauCeti.freeUnitObj S) =
      TauCeti.SplitK0.of.{u}
        ⟨ModuleCat.of S S,
          TauCeti.finiteProjectiveModules_iff.mpr ⟨Module.Finite.self S, inferInstance⟩⟩ :=
  TauCeti.SplitK0.of_congr (ObjectProperty.isoMk _ (eqToIso (TauCeti.freeUnitObj_obj S)))

@[simp] theorem reducedK0Class_free (S : Type u) [Ring S] (k : ℕ) :
    (ProjModule.free S k).reducedK0Class = 0 := by
  have hsp : TauCeti.SplitK0.of.{u} (ProjModule.free S k).projObj =
      k • TauCeti.SplitK0.of.{u} (TauCeti.freeUnitObj S) :=
    TauCeti.SplitK0.of_eq_nsmul_of_linearEquiv_fin (freeCarrierEquiv S k) (freeUnitLinearEquiv S)
  have hex := congrArg (TauCeti.finiteProjectiveModulesFromSplitEquiv S) hsp
  rw [TauCeti.finiteProjectiveModulesFromSplitEquiv_of, map_nsmul,
    TauCeti.finiteProjectiveModulesFromSplitEquiv_of] at hex
  dsimp [reducedK0Class]
  rw [hex, map_nsmul, TauCeti.ReducedProjectiveK0.mk_freeUnitObj, smul_zero]

@[simp] theorem reducedK0Class_directSum (Q₁ Q₂ : ProjModule R) :
    (Q₁.directSum Q₂).reducedK0Class = Q₁.reducedK0Class + Q₂.reducedK0Class := by
  have hsp : TauCeti.SplitK0.of.{u} (Q₁.directSum Q₂).projObj =
      TauCeti.SplitK0.of.{u} Q₁.projObj + TauCeti.SplitK0.of.{u} Q₂.projObj :=
    TauCeti.SplitK0.of_eq_add_of_linearEquiv_prod (directSumCarrierEquiv Q₁ Q₂)
  have hex := congrArg (TauCeti.finiteProjectiveModulesFromSplitEquiv R) hsp
  rw [TauCeti.finiteProjectiveModulesFromSplitEquiv_of, map_add,
    TauCeti.finiteProjectiveModulesFromSplitEquiv_of,
    TauCeti.finiteProjectiveModulesFromSplitEquiv_of] at hex
  dsimp [reducedK0Class]; rw [hex, map_add]

/-- Every element of `TauCeti.ReducedProjectiveK0 R` is represented by a single `ProjModule R`. -/
theorem exists_reducedK0Class_eq (x : TauCeti.ReducedProjectiveK0 R) :
    ∃ Q : ProjModule R, Q.reducedK0Class = x := by
  obtain ⟨y, rfl⟩ := TauCeti.ReducedProjectiveK0.mk_surjective R x
  obtain ⟨X, Y, hsub⟩ := TauCeti.SplitK0.exists_eq_sub
    ((TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm y)
  have hY := TauCeti.finiteProjectiveModules_iff.mp Y.property
  have := hY.1; have := hY.2
  obtain ⟨N, _, _, _, _, m, ⟨eYN⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin R Y.obj
  let Nobj : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R N, TauCeti.finiteProjectiveModules_iff.mpr ⟨‹_›, ‹_›⟩⟩
  let Fobj : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R (Fin m → R),
      TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  have hYN : TauCeti.SplitK0.of.{u} Y + TauCeti.SplitK0.of.{u} Nobj =
      m • TauCeti.SplitK0.of.{u} (TauCeti.freeUnitObj R) := by
    rw [← TauCeti.SplitK0.of_eq_add_of_linearEquiv_prod (X := Fobj) eYN.symm]
    exact TauCeti.SplitK0.of_eq_nsmul_of_linearEquiv_fin
      (X := Fobj) (R' := TauCeti.freeUnitObj R) (LinearEquiv.refl R _) (freeUnitLinearEquiv R)
  obtain ⟨QX, eQX⟩ := ofFinProjObj X
  obtain ⟨QN, eQN⟩ := ofFinProjObj Nobj
  refine ⟨QX.directSum QN, ?_⟩
  rw [reducedK0Class_directSum]
  have hy : y = TauCeti.finiteProjectiveModulesFromSplitEquiv R
      (TauCeti.SplitK0.of.{u} X - TauCeti.SplitK0.of.{u} Y) := by
    rw [← hsub, AddEquiv.apply_symm_apply]
  have hQX : QX.reducedK0Class = TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of X) := by
    dsimp [reducedK0Class]
    rw [TauCeti.ExactK0.of_congr
      (ObjectProperty.isoMk _ (X := QX.projObj) (Y := X) eQX.toModuleIso)]
  have hQN : QN.reducedK0Class = TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Nobj) := by
    dsimp [reducedK0Class]
    rw [TauCeti.ExactK0.of_congr
      (ObjectProperty.isoMk _ (X := QN.projObj) (Y := Nobj) eQN.toModuleIso)]
  have hYN_ex := congrArg (fun z ↦ TauCeti.ReducedProjectiveK0.mk R
      (TauCeti.finiteProjectiveModulesFromSplitEquiv R z)) hYN
  simp only [map_add, map_nsmul, TauCeti.finiteProjectiveModulesFromSplitEquiv_of,
    TauCeti.ReducedProjectiveK0.mk_freeUnitObj, smul_zero] at hYN_ex
  rw [hQX, hQN, hy, map_sub, map_sub, TauCeti.finiteProjectiveModulesFromSplitEquiv_of,
    TauCeti.finiteProjectiveModulesFromSplitEquiv_of]
  refine eq_sub_of_add_eq ?_
  have hsum : TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of X) +
      TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Nobj) +
      TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Y) =
      TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of X) +
      (TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Y) +
        TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of Nobj)) := by abel
  rw [hsum, hYN_ex, add_zero]

/-- Characterization of stable freeness `[Q] = 0 ∈ K̃₀(R)` for idempotent presentations. -/
theorem reducedK0Class_eq_zero_iff (Q : ProjModule R) :
    Q.reducedK0Class = 0 ↔
      ∃ k m : ℕ, Nonempty ((ProjModule.free R m).Iso (Q.directSum (ProjModule.free R k))) := by
  constructor
  · intro h0
    obtain ⟨r, hr⟩ := (TauCeti.ReducedProjectiveK0.mk_eq_zero_iff _).mp h0
    have hsp := congrArg (TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm hr.symm
    simp only [TauCeti.finiteProjectiveModulesFromSplitEquiv_symm_of,
      TauCeti.freeClassHom_apply, map_zsmul] at hsp
    rcases le_or_gt (0 : ℤ) r with hr_nonneg | hr_neg
    · lift r to ℕ using hr_nonneg
      have hc0 : TauCeti.FiniteProjectiveModules.classOf R Q.carrier r = 0 := by
        rw [TauCeti.FiniteProjectiveModules.classOf_def, sub_eq_zero, ← splitK0_freeUnitObj_eq R]
        dsimp [projObj] at hsp
        simpa [natCast_zsmul] using hsp
      obtain ⟨k, ⟨e⟩⟩ := (TauCeti.FiniteProjectiveModules.classOf_eq_zero_iff r).mp hc0
      refine ⟨k, r + k, ⟨Iso.ofLinearEquiv ?_⟩⟩
      exact (freeCarrierEquiv R (r + k)).trans
        (e.symm.trans ((LinearEquiv.refl R Q.carrier).prodCongr (freeCarrierEquiv R k).symm |>.trans
          (directSumCarrierEquiv Q (ProjModule.free R k)).symm))
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = -(t : ℤ) := ⟨(-r).toNat, by omega⟩
      let Qt : ProjModule R := Q.directSum (ProjModule.free R t)
      have := instModuleFiniteCarrier Qt
      have := instModuleProjectiveCarrier Qt
      have hQt_sp : TauCeti.SplitK0.of.{u} Qt.projObj = 0 := by
        rw [TauCeti.SplitK0.of_eq_add_of_linearEquiv_prod
            (X := Qt.projObj) (P := Q.projObj) (Q := (ProjModule.free R t).projObj)
            (directSumCarrierEquiv Q (ProjModule.free R t)),
          hsp,
          TauCeti.SplitK0.of_eq_nsmul_of_linearEquiv_fin
            (X := (ProjModule.free R t).projObj) (R' := TauCeti.freeUnitObj R)
            (freeCarrierEquiv R t) (freeUnitLinearEquiv R),
          neg_zsmul, natCast_zsmul]
        abel
      have hc0 : TauCeti.FiniteProjectiveModules.classOf R Qt.carrier 0 = 0 := by
        rw [TauCeti.FiniteProjectiveModules.classOf_def, zero_smul, sub_zero]
        dsimp [projObj] at hQt_sp
        exact hQt_sp
      obtain ⟨k, ⟨e⟩⟩ := (TauCeti.FiniteProjectiveModules.classOf_eq_zero_iff 0).mp hc0
      rw [zero_add] at e
      let eSplit : (Fin (t + k) → R) ≃ₗ[R] ((Fin t → R) × (Fin k → R)) :=
        { toFun := fun f ↦ (f ∘ finSumFinEquiv ∘ Sum.inl, f ∘ finSumFinEquiv ∘ Sum.inr)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun p ↦ Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
          left_inv := fun f ↦ by
            ext x; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
            rcases a with i | j <;> simp
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext; simp) (by ext; simp) }
      have eMid : ((Fin t → R) × (Fin k → R)) ≃ₗ[R]
          ((ProjModule.free R t).carrier × (Fin k → R)) :=
        (freeCarrierEquiv R t).symm.prodCongr (LinearEquiv.refl R (Fin k → R))
      have eRhs : ((Q.carrier × (ProjModule.free R t).carrier) × (Fin k → R)) ≃ₗ[R] (Fin k → R) :=
        (((directSumCarrierEquiv Q (ProjModule.free R t)).symm).prodCongr
          (LinearEquiv.refl R (Fin k → R))).trans e
      have eSum : (Q.directSum (ProjModule.free R (t + k))).carrier ≃ₗ[R] (Fin k → R) :=
        (directSumCarrierEquiv Q (ProjModule.free R (t + k))).trans <|
          ((LinearEquiv.refl R Q.carrier).prodCongr
            ((freeCarrierEquiv R (t + k)).trans (eSplit.trans eMid))).trans <|
          (LinearEquiv.prodAssoc R Q.carrier (ProjModule.free R t).carrier _).symm.trans eRhs
      exact ⟨t + k, k, ⟨Iso.ofLinearEquiv ((freeCarrierEquiv R k).trans eSum.symm)⟩⟩
  · rintro ⟨k, m, ⟨e⟩⟩
    have heq := reducedK0Class_congr e
    rw [reducedK0Class_free, reducedK0Class_directSum, reducedK0Class_free, add_zero] at heq
    exact heq.symm

end ProjModule

end SurgeryLGroup
