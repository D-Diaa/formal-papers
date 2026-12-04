module

public import PaperLib.Dynamics.Torus.CompactCocycle.LieExponential
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Algebra.Quaternion.Unitary
import TauCeti.Topology.Homotopy.AddCircle

/-!
# Smooth Periodic `SO(3)` Cocycles, Zero Degree, and Loop Homotopy Parity

Foundational theory for smooth periodic cocycles taking values in `SO(3)` and `SU(2)`:
- `Dynamics.IsSmoothPeriodicSO3` and `Dynamics.IsSmoothPeriodicSU2`: $C^\infty$ $p$-periodic maps
  into `SO(3)` and `SU(2)` with algebraic closure and `TauCeti.SU2.toSO3` transfer.
- `Dynamics.toAddCircleMap`, `Dynamics.cocycleIterate`, and `Dynamics.conjugateCocycle`: circle
  quotient lifts, two-sided quasiperiodic cocycle iterates, and cocycle conjugation.
- `Dynamics.IsSmoothAlmostReduciblePer`, `Dynamics.IsSmoothAlmostReducible`, and
  `Dynamics.HasZeroDegreeSO3`: $C^\infty$ almost reducibility (with sequential equivalence),
  uniform derivative `BddAbove` regularity for smooth periodic cocycles, conjugation invariance of
  zero degree, and the implication from almost reducibility to zero degree.
- `Dynamics.simplyConnectedSpace_su2`, `Dynamics.HasTrivialSU2Lift`,
  `Dynamics.HasAntiperiodicSU2Lift`, `Dynamics.exists_su2_lift_of_periodic`,
  `Dynamics.su2LoopLiftParity`, and `Dynamics.homotopic_const_iff_su2LoopLiftParity_eq_one`:
  homotopy classification of loops in `SO(3)` via the `SU(2) → SO(3)` double cover.
-/

public section

namespace Dynamics

open scoped Matrix
open Topology Filter

/-! ### Section 1: Smooth Periodic Maps, Circle Quotients, and Cocycle Iterates -/

section SmoothPeriodic

open scoped Matrix.Norms.L2Operator

private lemma norm_coe_so3 (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
  have hmul : (U : Matrix (Fin 3) (Fin 3) ℝ)ᴴ * (U : Matrix (Fin 3) (Fin 3) ℝ) = 1 := U.2.1.1
  have hsq : ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ * ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul,
      show (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply],
      Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  nlinarith [norm_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ)]

private lemma coe_inv_so3 (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((U⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
  rfl

private lemma coe_inv_su2 (U : TauCeti.SU2) :
    ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  rfl

private noncomputable def transposeCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Mᵀ, map_add' := fun _ _ ↦ Matrix.transpose_add _ _,
      map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ } 1
    fun M ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_conjTranspose M).le

private noncomputable def conjTransposeCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Mᴴ, map_add' := fun _ _ ↦ Matrix.conjTranspose_add _ _,
      map_smul' := fun _ _ ↦ by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] } 1
    fun M ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_conjTranspose M).le

/-- A map `A : ℝ → SO(3)` is smooth `p`-periodic if its matrix coercion is `C^∞` and
`A (x + p) = A x` for all `x : ℝ`. -/
def IsSmoothPeriodicSO3 (p : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 3) (Fin 3) ℝ)) ∧ Function.Periodic A p

/-- Definitional formula for `Dynamics.IsSmoothPeriodicSO3`. -/
theorem isSmoothPeriodicSO3_def (p : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothPeriodicSO3 p A ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 3) (Fin 3) ℝ)) ∧ Function.Periodic A p :=
  Iff.rfl

@[simp, grind =]
theorem isSmoothPeriodicSO3_iff (p : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothPeriodicSO3 p A ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 3) (Fin 3) ℝ)) ∧ Function.Periodic A p :=
  Iff.rfl

theorem IsSmoothPeriodicSO3.contDiff {p : ℝ} {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : IsSmoothPeriodicSO3 p A) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 3) (Fin 3) ℝ)) := h.1

theorem IsSmoothPeriodicSO3.periodic {p : ℝ} {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : IsSmoothPeriodicSO3 p A) : Function.Periodic A p := h.2

theorem IsSmoothPeriodicSO3.continuous {p : ℝ} {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : IsSmoothPeriodicSO3 p A) : Continuous A :=
  h.1.continuous.subtype_mk _

theorem IsSmoothPeriodicSO3.differentiable {p : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (h : IsSmoothPeriodicSO3 p A) :
    Differentiable ℝ (fun x ↦ (A x : Matrix (Fin 3) (Fin 3) ℝ)) :=
  h.1.differentiable (by simp)

/-- Constant `SO(3)` maps are smooth and `p`-periodic for every `p : ℝ`. -/
theorem isSmoothPeriodicSO3_const (p : ℝ) (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothPeriodicSO3 p (fun _ ↦ C) :=
  ⟨contDiff_const, fun _ ↦ rfl⟩

theorem isSmoothPeriodicSO3_one (p : ℝ) :
    IsSmoothPeriodicSO3 p (fun _ ↦ (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  isSmoothPeriodicSO3_const p 1

theorem IsSmoothPeriodicSO3.mul {p : ℝ} {A B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : IsSmoothPeriodicSO3 p A) (hB : IsSmoothPeriodicSO3 p B) :
    IsSmoothPeriodicSO3 p (fun x ↦ A x * B x) :=
  ⟨by simpa only [Submonoid.coe_mul] using hA.1.mul hB.1, hA.2.mul hB.2⟩

theorem IsSmoothPeriodicSO3.inv {p : ℝ} {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : IsSmoothPeriodicSO3 p A) : IsSmoothPeriodicSO3 p (fun x ↦ (A x)⁻¹) := by
  have hfun : (fun x ↦ (((A x)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) = transposeCLM ∘ fun x ↦ (A x : Matrix (Fin 3) (Fin 3) ℝ) :=
    funext fun x ↦ coe_inv_so3 (A x)
  exact ⟨by rw [hfun]; exact transposeCLM.contDiff.comp hA.1, fun x ↦ by simp [hA.2 x]⟩

theorem IsSmoothPeriodicSO3.comp_add {p : ℝ} {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : IsSmoothPeriodicSO3 p A) (c : ℝ) : IsSmoothPeriodicSO3 p (fun x ↦ A (x + c)) :=
  ⟨hA.1.comp (contDiff_id.add contDiff_const), fun x ↦ by
    simpa [add_right_comm] using hA.2 (x + c)⟩

theorem IsSmoothPeriodicSO3.nsmul_period {p : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A) (k : ℕ) :
    IsSmoothPeriodicSO3 ((k : ℝ) * p) A :=
  ⟨hA.1, by simpa [nsmul_eq_mul] using hA.2.nsmul k⟩

theorem IsSmoothPeriodicSO3.two_of_one {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : IsSmoothPeriodicSO3 1 A) : IsSmoothPeriodicSO3 2 A := by
  simpa using hA.nsmul_period 2

/-- The axial rotation `Dynamics.so3RotZ` is smooth and `1`-periodic. -/
theorem isSmoothPeriodicSO3_so3RotZ : IsSmoothPeriodicSO3 1 so3RotZ :=
  ⟨contDiff_coe_so3RotZ, periodic_so3RotZ⟩

/-- A map `A : ℝ → SU(2)` is smooth `p`-periodic if its matrix coercion is `C^∞` and
`A (x + p) = A x` for all `x : ℝ`. -/
def IsSmoothPeriodicSU2 (p : ℝ) (A : ℝ → TauCeti.SU2) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 2) (Fin 2) ℂ)) ∧ Function.Periodic A p

/-- Definitional formula for `Dynamics.IsSmoothPeriodicSU2`. -/
theorem isSmoothPeriodicSU2_def (p : ℝ) (A : ℝ → TauCeti.SU2) :
    IsSmoothPeriodicSU2 p A ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 2) (Fin 2) ℂ)) ∧ Function.Periodic A p :=
  Iff.rfl

@[simp, grind =]
theorem isSmoothPeriodicSU2_iff (p : ℝ) (A : ℝ → TauCeti.SU2) :
    IsSmoothPeriodicSU2 p A ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 2) (Fin 2) ℂ)) ∧ Function.Periodic A p :=
  Iff.rfl

theorem IsSmoothPeriodicSU2.contDiff {p : ℝ} {A : ℝ → TauCeti.SU2}
    (h : IsSmoothPeriodicSU2 p A) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (A x : Matrix (Fin 2) (Fin 2) ℂ)) := h.1

theorem IsSmoothPeriodicSU2.periodic {p : ℝ} {A : ℝ → TauCeti.SU2}
    (h : IsSmoothPeriodicSU2 p A) : Function.Periodic A p := h.2

theorem IsSmoothPeriodicSU2.continuous {p : ℝ} {A : ℝ → TauCeti.SU2}
    (h : IsSmoothPeriodicSU2 p A) : Continuous A :=
  h.1.continuous.subtype_mk _

/-- Constant `SU(2)` maps are smooth and `p`-periodic for every `p : ℝ`. -/
theorem isSmoothPeriodicSU2_const (p : ℝ) (C : TauCeti.SU2) :
    IsSmoothPeriodicSU2 p (fun _ ↦ C) :=
  ⟨contDiff_const, fun _ ↦ rfl⟩

theorem isSmoothPeriodicSU2_one (p : ℝ) :
    IsSmoothPeriodicSU2 p (fun _ ↦ (1 : TauCeti.SU2)) :=
  isSmoothPeriodicSU2_const p 1

theorem IsSmoothPeriodicSU2.mul {p : ℝ} {A B : ℝ → TauCeti.SU2}
    (hA : IsSmoothPeriodicSU2 p A) (hB : IsSmoothPeriodicSU2 p B) :
    IsSmoothPeriodicSU2 p (fun x ↦ A x * B x) := by
  let _instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
  exact ⟨by simpa only [Submonoid.coe_mul] using hA.1.mul hB.1, hA.2.mul hB.2⟩

theorem IsSmoothPeriodicSU2.inv {p : ℝ} {A : ℝ → TauCeti.SU2}
    (hA : IsSmoothPeriodicSU2 p A) : IsSmoothPeriodicSU2 p (fun x ↦ (A x)⁻¹) := by
  have hfun : (fun x ↦ (((A x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) =
      conjTransposeCLM ∘ fun x ↦ (A x : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun x ↦ coe_inv_su2 (A x)
  exact ⟨by rw [hfun]; exact conjTransposeCLM.contDiff.comp hA.1, fun x ↦ by simp [hA.2 x]⟩

theorem IsSmoothPeriodicSU2.comp_add {p : ℝ} {A : ℝ → TauCeti.SU2}
    (hA : IsSmoothPeriodicSU2 p A) (c : ℝ) : IsSmoothPeriodicSU2 p (fun x ↦ A (x + c)) :=
  ⟨hA.1.comp (contDiff_id.add contDiff_const), fun x ↦ by
    simpa [add_right_comm] using hA.2 (x + c)⟩

theorem IsSmoothPeriodicSU2.nsmul_period {p : ℝ} {A : ℝ → TauCeti.SU2}
    (hA : IsSmoothPeriodicSU2 p A) (k : ℕ) : IsSmoothPeriodicSU2 ((k : ℝ) * p) A :=
  ⟨hA.1, by simpa [nsmul_eq_mul] using hA.2.nsmul k⟩

theorem IsSmoothPeriodicSU2.two_of_one {A : ℝ → TauCeti.SU2}
    (hA : IsSmoothPeriodicSU2 1 A) : IsSmoothPeriodicSU2 2 A := by
  simpa using hA.nsmul_period 2

/-- Projecting a smooth `p`-periodic `SU(2)` map via `TauCeti.SU2.toSO3` yields a smooth
`p`-periodic `SO(3)` map. -/
theorem IsSmoothPeriodicSU2.toSO3 {p : ℝ} {A : ℝ → TauCeti.SU2}
    (hA : IsSmoothPeriodicSU2 p A) : IsSmoothPeriodicSO3 p (TauCeti.SU2.toSO3 ∘ A) := by
  refine ⟨?_, fun x ↦ by simp [hA.2 x]⟩
  let _instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
  let pauliCoordL : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj i).comp TauCeti.pauliCoord).toContinuousLinearMap
  have hentry (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (TauCeti.SU2.toSO3 (A x) : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    have hfun : (fun x ↦ (TauCeti.SU2.toSO3 (A x) : Matrix (Fin 3) (Fin 3) ℝ) i j) =
        fun x ↦ pauliCoordL i ((A x : Matrix (Fin 2) (Fin 2) ℂ) *
          TauCeti.pauli (Pi.single j 1) * (A x : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
      ext x
      rw [TauCeti.SU2.coe_toSO3]
      have hv := congrFun ((Matrix.mulVec_single_one _ j).symm.trans
        (TauCeti.pauliRotation_mulVec
          (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (A x))
          (Pi.single j 1))) i
      simpa [pauliCoordL, Matrix.star_eq_conjTranspose] using hv
    rw [hfun]
    exact (pauliCoordL i).contDiff.comp
      ((hA.1.mul contDiff_const).mul (conjTransposeCLM.contDiff.comp hA.1))
  have hsum : (fun x ↦ ((TauCeti.SU2.toSO3 ∘ A) x : Matrix (Fin 3) (Fin 3) ℝ)) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        ((TauCeti.SU2.toSO3 (A x) : Matrix (Fin 3) (Fin 3) ℝ) i j) •
          Matrix.single i j (1 : ℝ) := by
    ext x a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  rw [hsum]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hentry i j).smul contDiff_const

/-- Descend a continuous `p`-periodic map `A : ℝ → G` to a continuous map on `AddCircle p`. -/
def toAddCircleMap {p : ℝ} {G : Type*} [TopologicalSpace G] (A : ℝ → G)
    (hper : Function.Periodic A p) (hcont : Continuous A) : C(AddCircle p, G) :=
  ⟨hper.lift, hcont.quotient_liftOn' _⟩

/-- Definitional formula for `Dynamics.toAddCircleMap`. -/
theorem toAddCircleMap_def {p : ℝ} {G : Type*} [TopologicalSpace G] (A : ℝ → G)
    (hper : Function.Periodic A p) (hcont : Continuous A) :
    toAddCircleMap A hper hcont = ⟨hper.lift, hcont.quotient_liftOn' _⟩ := by
  rfl

@[simp, grind =]
theorem toAddCircleMap_coe {p : ℝ} {G : Type*} [TopologicalSpace G] (A : ℝ → G)
    (hper : Function.Periodic A p) (hcont : Continuous A) (x : ℝ) :
    toAddCircleMap A hper hcont (x : AddCircle p) = A x := by
  rfl

theorem toAddCircleMap_const {p : ℝ} {G : Type*} [TopologicalSpace G] (c : G) :
    toAddCircleMap (fun _ : ℝ ↦ c) (fun _ ↦ rfl) continuous_const =
      ContinuousMap.const (AddCircle p) c := by
  ext θ
  obtain ⟨x, rfl⟩ := Quotient.exists_rep θ
  rfl

private def natCocycleIterate {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) : ℕ → ℝ → G
  | 0, _ => 1
  | n + 1, x => A (x + (n : ℝ) * α) * natCocycleIterate α A n x

private lemma natCocycleIterate_add {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (m n : ℕ)
    (x : ℝ) :
    natCocycleIterate α A (m + n) x =
      natCocycleIterate α A m (x + (n : ℝ) * α) * natCocycleIterate α A n x := by
  induction m with
  | zero => simp [natCocycleIterate]
  | succ m ih =>
    rw [Nat.succ_add, natCocycleIterate, natCocycleIterate, ih, ← mul_assoc]
    congr 2; push_cast; ring

/-- Two-sided quasiperiodic cocycle iterate $A_m(\alpha, x)$ for $m \in \mathbb{Z}$. -/
def cocycleIterate {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) : ℤ → ℝ → G
  | Int.ofNat n, x => natCocycleIterate α A n x
  | Int.negSucc n, x => (natCocycleIterate α A (n + 1) (x - ((n + 1 : ℕ) : ℝ) * α))⁻¹

/-- Definitional recursion for `Dynamics.cocycleIterate`. -/
theorem cocycleIterate_def {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (m : ℤ) (x : ℝ) :
    cocycleIterate α A m x = match m with
      | Int.ofNat 0 => 1
      | Int.ofNat (n + 1) => A (x + (n : ℝ) * α) * cocycleIterate α A (n : ℤ) x
      | Int.negSucc n =>
          (cocycleIterate α A ((n + 1 : ℕ) : ℤ) (x - ((n + 1 : ℕ) : ℝ) * α))⁻¹ := by
  cases m with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

@[simp, grind =]
theorem cocycleIterate_zero {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (x : ℝ) :
    cocycleIterate α A 0 x = 1 := by
  rfl

@[simp, grind =]
theorem cocycleIterate_one {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (x : ℝ) :
    cocycleIterate α A 1 x = A x := by
  rw [cocycleIterate_def]; simp

theorem cocycleIterate_succ_natCast {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (n : ℕ)
    (x : ℝ) :
    cocycleIterate α A ((n + 1 : ℕ) : ℤ) x =
      A (x + (n : ℝ) * α) * cocycleIterate α A (n : ℤ) x := by
  rfl

theorem cocycleIterate_neg_natCast {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (n : ℕ) (x : ℝ) :
    cocycleIterate α A (-(n : ℤ)) x = (cocycleIterate α A (n : ℤ) (x - (n : ℝ) * α))⁻¹ := by
  cases n with | zero => simp | succ _ => rfl

theorem cocycleIterate_add_one {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (m : ℤ) (x : ℝ) :
    cocycleIterate α A (m + 1) x = A (x + (m : ℝ) * α) * cocycleIterate α A m x := by
  cases m with
  | ofNat n => exact cocycleIterate_succ_natCast α A n x
  | negSucc n =>
    cases n with
    | zero =>
      rw [show (Int.negSucc 0 + 1 : ℤ) = 0 by rfl, cocycleIterate_zero, cocycleIterate_def,
        show x + (Int.negSucc 0 : ℝ) * α = x - ((1 : ℕ) : ℝ) * α by push_cast; ring]
      simp
    | succ k =>
      change (natCocycleIterate α A (k + 1) (x - ((k + 1 : ℕ) : ℝ) * α))⁻¹ =
        A (x + (Int.negSucc (k + 1) : ℝ) * α) *
          (natCocycleIterate α A (k + 2) (x - ((k + 2 : ℕ) : ℝ) * α))⁻¹
      have h := natCocycleIterate_add α A (k + 1) 1 (x - ((k + 2 : ℕ) : ℝ) * α)
      rw [show natCocycleIterate α A 1 (x - ((k + 2 : ℕ) : ℝ) * α) =
        A (x + (Int.negSucc (k + 1) : ℝ) * α) by
          simp only [natCocycleIterate, Nat.cast_zero, zero_mul, add_zero, mul_one]
          congr 1; push_cast; ring,
        show x - ((k + 2 : ℕ) : ℝ) * α + ((1 : ℕ) : ℝ) * α = x - ((k + 1 : ℕ) : ℝ) * α by
          push_cast; ring] at h
      rw [h, mul_inv_rev, mul_inv_cancel_left]

/-- Two-sided cocycle identity
$A_{m+n}(\alpha, x) = A_m(\alpha, x + n\alpha)\,A_n(\alpha, x)$. -/
theorem cocycleIterate_add {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (m n : ℤ) (x : ℝ) :
    cocycleIterate α A (m + n) x =
      cocycleIterate α A m (x + (n : ℝ) * α) * cocycleIterate α A n x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + n = ((k : ℤ) + n) + 1 by omega, cocycleIterate_add_one, ih,
      cocycleIterate_add_one, show x + (((k : ℤ) + n : ℤ) : ℝ) * α =
        (x + (n : ℝ) * α) + ((k : ℤ) : ℝ) * α by push_cast; ring, mul_assoc]
  | pred k ih =>
    set j : ℤ := -(k : ℤ)
    have hstep1 : cocycleIterate α A (j - 1 + 1 + n) x =
        A (x + ((j - 1 + n : ℤ) : ℝ) * α) * cocycleIterate α A (j - 1 + n) x := by
      rw [show j - 1 + 1 + n = (j - 1 + n) + 1 by omega, cocycleIterate_add_one]
    have hstep2 := cocycleIterate_add_one α A (j - 1) (x + (n : ℝ) * α)
    have harg : x + ((j - 1 + n : ℤ) : ℝ) * α = (x + (n : ℝ) * α) + ((j - 1 : ℤ) : ℝ) * α := by
      push_cast; ring
    refine mul_left_cancel (a := A (x + ((j - 1 + n : ℤ) : ℝ) * α)) ?_
    calc A (x + ((j - 1 + n : ℤ) : ℝ) * α) * cocycleIterate α A (j - 1 + n) x
        = cocycleIterate α A (j + n) x := by rw [← hstep1, sub_add_cancel]
      _ = cocycleIterate α A (j - 1 + 1) (x + (n : ℝ) * α) * cocycleIterate α A n x := by
          rw [sub_add_cancel, ih]
      _ = A (x + ((j - 1 + n : ℤ) : ℝ) * α) *
            (cocycleIterate α A (j - 1) (x + (n : ℝ) * α) * cocycleIterate α A n x) := by
          rw [hstep2, ← harg, mul_assoc]

theorem cocycleIterate_map {G H : Type*} [Group G] [Group H] (φ : G →* H) (α : ℝ)
    (A : ℝ → G) (m : ℤ) (x : ℝ) :
    φ (cocycleIterate α A m x) = cocycleIterate α (φ ∘ A) m x := by
  have hnat (n : ℕ) (y : ℝ) :
      φ (cocycleIterate α A (n : ℤ) y) = cocycleIterate α (φ ∘ A) (n : ℤ) y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, cocycleIterate_add_one, cocycleIterate_add_one, map_mul, ih]
      rfl
  cases m with
  | ofNat n => exact hnat n x
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, cocycleIterate_neg_natCast,
      cocycleIterate_neg_natCast, map_inv, hnat]

/-- Commutation of `Dynamics.cocycleIterate` with the double-cover homomorphism
`TauCeti.SU2.toSO3`. -/
theorem cocycleIterate_mul_toSO3 (α : ℝ) (A : ℝ → TauCeti.SU2) (m : ℤ) (x : ℝ) :
    TauCeti.SU2.toSO3 (cocycleIterate α A m x) =
      cocycleIterate α (TauCeti.SU2.toSO3 ∘ A) m x :=
  cocycleIterate_map TauCeti.SU2.toSO3 α A m x

theorem cocycleIterate_const {G : Type*} [Group G] (α : ℝ) (C : G) (m : ℤ) (x : ℝ) :
    cocycleIterate α (fun _ ↦ C) m x = C ^ m := by
  have hnat (n : ℕ) (y : ℝ) : cocycleIterate α (fun _ ↦ C) (n : ℤ) y = C ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [cocycleIterate_succ_natCast, ih, pow_succ']
  cases m with
  | ofNat n => simpa using hnat n x
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, cocycleIterate_neg_natCast, hnat,
      zpow_neg, zpow_natCast]

theorem cocycleIterate_periodic {G : Type*} [Group G] {p : ℝ} (α : ℝ) {A : ℝ → G}
    (hA : Function.Periodic A p) (m : ℤ) : Function.Periodic (cocycleIterate α A m) p := by
  have hnat (n : ℕ) : ∀ x, cocycleIterate α A (n : ℤ) (x + p) = cocycleIterate α A (n : ℤ) x := by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      simp only [cocycleIterate_succ_natCast]
      rw [show x + p + (n : ℝ) * α = (x + (n : ℝ) * α) + p by ring, hA _, ih x]
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    intro x
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, cocycleIterate_neg_natCast,
      cocycleIterate_neg_natCast,
      show x + p - ((n + 1 : ℕ) : ℝ) * α = (x - ((n + 1 : ℕ) : ℝ) * α) + p by ring, hnat]

theorem IsSmoothPeriodicSO3.cocycleIterate {p : ℝ} (α : ℝ)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A) (m : ℤ) :
    IsSmoothPeriodicSO3 p (Dynamics.cocycleIterate α A m) := by
  refine ⟨?_, cocycleIterate_periodic α hA.2 m⟩
  have hnat (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (↑(Dynamics.cocycleIterate α A (n : ℤ) x) : Matrix (Fin 3) (Fin 3) ℝ)) := by
    induction n with
    | zero => simpa using contDiff_const
    | succ n ih =>
      simp only [cocycleIterate_succ_natCast, Submonoid.coe_mul]
      exact (hA.1.comp (contDiff_id.add contDiff_const)).mul ih
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hfun : (fun x ↦ (↑(Dynamics.cocycleIterate α A (Int.negSucc n) x) :
        Matrix (Fin 3) (Fin 3) ℝ)) =
        transposeCLM ∘ fun x ↦ (↑(Dynamics.cocycleIterate α A ((n + 1 : ℕ) : ℤ)
          (x - ((n + 1 : ℕ) : ℝ) * α)) : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext x i j; rfl
    rw [hfun]
    exact transposeCLM.contDiff.comp ((hnat (n + 1)).comp (contDiff_id.sub contDiff_const))

/-- Cocycle conjugation $(B \cdot A)(x) = B(x + \alpha)\,A(x)\,B(x)^{-1}$. -/
def conjugateCocycle {G : Type*} [Group G] (α : ℝ) (B A : ℝ → G) (x : ℝ) : G :=
  B (x + α) * A x * (B x)⁻¹

/-- Definitional formula for `Dynamics.conjugateCocycle`. -/
theorem conjugateCocycle_def {G : Type*} [Group G] (α : ℝ) (B A : ℝ → G) :
    conjugateCocycle α B A = fun x ↦ B (x + α) * A x * (B x)⁻¹ := by
  rfl

@[simp, grind =]
theorem conjugateCocycle_apply {G : Type*} [Group G] (α : ℝ) (B A : ℝ → G) (x : ℝ) :
    conjugateCocycle α B A x = B (x + α) * A x * (B x)⁻¹ := by
  rfl

@[simp, grind =]
theorem conjugateCocycle_one {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) :
    conjugateCocycle α (fun _ ↦ 1) A = A := by
  ext x; simp

theorem conjugateCocycle_comp {G : Type*} [Group G] (α : ℝ) (B₁ B₂ A : ℝ → G) :
    conjugateCocycle α B₁ (conjugateCocycle α B₂ A) =
      conjugateCocycle α (fun x ↦ B₁ x * B₂ x) A := by
  ext x; simp [mul_assoc, mul_inv_rev]

theorem conjugateCocycle_inv_self {G : Type*} [Group G] (α : ℝ) (B A : ℝ → G) :
    conjugateCocycle α (fun x ↦ (B x)⁻¹) (conjugateCocycle α B A) = A := by
  ext x; simp [mul_assoc]

/-- Conjugation commutes with cocycle iteration:
$(B \cdot A)_m(\alpha, x) = B(x + m\alpha)\,A_m(\alpha, x)\,B(x)^{-1}$. -/
theorem cocycleIterate_conjugate {G : Type*} [Group G] (α : ℝ) (B A : ℝ → G) (m : ℤ) (x : ℝ) :
    cocycleIterate α (conjugateCocycle α B A) m x =
      B (x + (m : ℝ) * α) * cocycleIterate α A m x * (B x)⁻¹ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [cocycleIterate_add_one, ih, cocycleIterate_add_one, conjugateCocycle_apply,
      show x + (k : ℤ) * α + α = x + ((k : ℤ) + 1 : ℤ) * α by push_cast; ring]
    group
  | pred k ih =>
    set j : ℤ := -(k : ℤ)
    have hA := cocycleIterate_add_one α A (j - 1) x
    rw [sub_add_cancel] at hA
    have h := cocycleIterate_add_one α (conjugateCocycle α B A) (j - 1) x
    rw [sub_add_cancel, ih, hA] at h
    have hstep : conjugateCocycle α B A (x + ((j - 1 : ℤ) : ℝ) * α) =
        B (x + (j : ℝ) * α) * A (x + ((j - 1 : ℤ) : ℝ) * α) *
          (B (x + ((j - 1 : ℤ) : ℝ) * α))⁻¹ := by
      rw [conjugateCocycle_apply]; congr 2; push_cast; ring
    rw [hstep] at h
    refine mul_left_cancel (a := B (x + (j : ℝ) * α) *
      A (x + ((j - 1 : ℤ) : ℝ) * α) * (B (x + ((j - 1 : ℤ) : ℝ) * α))⁻¹) ?_
    rw [← h]; group

theorem IsSmoothPeriodicSO3.conjugateCocycle {p : ℝ} (α : ℝ)
    {B A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hB : IsSmoothPeriodicSO3 p B)
    (hA : IsSmoothPeriodicSO3 p A) : IsSmoothPeriodicSO3 p (conjugateCocycle α B A) :=
  ((hB.comp_add α).mul hA).mul hB.inv

end SmoothPeriodic

/-! ### Section 2: `C^∞` Almost Reducibility and Zero Degree -/

section AlmostReducibleAndDegree

open scoped Matrix.Norms.L2Operator

/-- A smooth `p`-periodic `SO(3)` cocycle `A` is `C^∞` almost reducible over period `p` if
`0 < p`, `A` is smooth `p`-periodic, and for every `r : ℕ` and `ε > 0` there exist a smooth
`p`-periodic `B` and a constant `C : SO(3)` such that `(B · A) - C` has `C^r` norm `< ε`. -/
def IsSmoothAlmostReduciblePer (p α : ℝ)
    (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  0 < p ∧ IsSmoothPeriodicSO3 p A ∧ ∀ (r : ℕ) (ε : ℝ), 0 < ε →
    ∃ (B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      IsSmoothPeriodicSO3 p B ∧
      ∀ j ≤ r, ∀ x : ℝ, ‖iteratedFDeriv ℝ j
        (fun y ↦ (↑(conjugateCocycle α B A y) : Matrix (Fin 3) (Fin 3) ℝ) -
          (C : Matrix (Fin 3) (Fin 3) ℝ)) x‖ < ε

/-- Definitional formula for `Dynamics.IsSmoothAlmostReduciblePer`. -/
theorem isSmoothAlmostReduciblePer_def (p α : ℝ)
    (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothAlmostReduciblePer p α A ↔
      0 < p ∧ IsSmoothPeriodicSO3 p A ∧ ∀ (r : ℕ) (ε : ℝ), 0 < ε →
        ∃ (B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
          (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
          IsSmoothPeriodicSO3 p B ∧
          ∀ j ≤ r, ∀ x : ℝ, ‖iteratedFDeriv ℝ j
            (fun y ↦ (↑(conjugateCocycle α B A y) : Matrix (Fin 3) (Fin 3) ℝ) -
              (C : Matrix (Fin 3) (Fin 3) ℝ)) x‖ < ε :=
  Iff.rfl

/-- Sequential characterization of `C^∞` almost reducibility: a single sequence `(B_m, C_m)`
converges in `C^r` for every `r : ℕ`. -/
theorem isSmoothAlmostReduciblePer_iff_seq (p α : ℝ)
    (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothAlmostReduciblePer p α A ↔
      0 < p ∧ IsSmoothPeriodicSO3 p A ∧
      ∃ (B : ℕ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (C : ℕ → Matrix.specialOrthogonalGroup (Fin 3) ℝ),
        (∀ m, IsSmoothPeriodicSO3 p (B m)) ∧
        ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ j ≤ r, ∀ x : ℝ,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ (↑(conjugateCocycle α (B m) A y) : Matrix (Fin 3) (Fin 3) ℝ) -
              (C m : Matrix (Fin 3) (Fin 3) ℝ)) x‖ < ε := by
  constructor
  · rintro ⟨hp, hA, h⟩
    have hdiag : ∀ m : ℕ, ∃ (B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
        IsSmoothPeriodicSO3 p B ∧ ∀ j ≤ m, ∀ x : ℝ,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ (↑(conjugateCocycle α B A y) : Matrix (Fin 3) (Fin 3) ℝ) -
              (C : Matrix (Fin 3) (Fin 3) ℝ)) x‖ < (1 : ℝ) / ((m : ℝ) + 1) :=
      fun m ↦ h m (1 / ((m : ℝ) + 1)) (by positivity)
    choose B C hB hbound using hdiag
    refine ⟨hp, hA, B, C, hB, fun r ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max r N, fun m hm j hj x ↦ ?_⟩
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr; exact_mod_cast le_trans (le_max_right r N) hm
    exact (hbound m j (hj.trans (le_trans (le_max_left r N) hm)) x).trans (h1.trans_lt hN)
  · rintro ⟨hp, hA, B, C, hB, hseq⟩
    refine ⟨hp, hA, fun r ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := hseq r ε hε
    exact ⟨B M, C M, hB M, hM M le_rfl⟩

/-- `C^∞` almost reducibility over period `1`. -/
def IsSmoothAlmostReducible (α : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  IsSmoothAlmostReduciblePer 1 α A

theorem isSmoothAlmostReducible_def (α : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothAlmostReducible α A ↔ IsSmoothAlmostReduciblePer 1 α A := Iff.rfl

/-- Constant cocycles are `C^∞` almost reducible over every positive period `p`. -/
theorem isSmoothAlmostReduciblePer_const {p : ℝ} (hp : 0 < p) (α : ℝ)
    (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsSmoothAlmostReduciblePer p α (fun _ ↦ C) := by
  refine ⟨hp, isSmoothPeriodicSO3_const p C, fun r ε hε ↦
    ⟨fun _ ↦ 1, C, isSmoothPeriodicSO3_one p, fun j _ x ↦ ?_⟩⟩
  simpa [conjugateCocycle_one] using hε

/-- Almost reducibility is preserved under `C^∞` `p`-periodic conjugation. -/
theorem IsSmoothAlmostReduciblePer.mono_conjugate {p : ℝ} (α : ℝ)
    {B₀ A' : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hB₀ : IsSmoothPeriodicSO3 p B₀) (hA' : IsSmoothAlmostReduciblePer p α A') :
    IsSmoothAlmostReduciblePer p α (conjugateCocycle α B₀ A') := by
  refine ⟨hA'.1, hB₀.conjugateCocycle α hA'.2.1, fun r ε hε ↦ ?_⟩
  obtain ⟨B, C, hB, hbound⟩ := hA'.2.2 r ε hε
  refine ⟨fun x ↦ B x * (B₀ x)⁻¹, C, hB.mul hB₀.inv, fun j hj x ↦ ?_⟩
  have hconj : conjugateCocycle α (fun y ↦ B y * (B₀ y)⁻¹) (conjugateCocycle α B₀ A') =
      conjugateCocycle α B A' := by
    rw [conjugateCocycle_comp]; ext y; simp
  simpa only [hconj] using hbound j hj x

/-- A `C^∞` `1`-periodic almost reducible cocycle is almost reducible over period `2`. -/
theorem IsSmoothAlmostReducible.two_periodic {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothAlmostReducible α A) :
    IsSmoothAlmostReduciblePer 2 α A := by
  refine ⟨by norm_num, hA.2.1.two_of_one, fun r ε hε ↦ ?_⟩
  obtain ⟨B, C, hB, hbound⟩ := hA.2.2 r ε hε
  exact ⟨B, C, hB.two_of_one, hbound⟩

/-- A `SO(3)` cocycle `A` has zero degree at frequency `α` if the uniform `C^1` norm of its
`n`-th iterate grows sublinearly in `n`. -/
def HasZeroDegreeSO3 (α : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦
      (⨆ x : ℝ,
        ‖deriv (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖) /
        (n : ℝ))
    Filter.atTop (𝓝 0)

/-- Definitional formula for `Dynamics.HasZeroDegreeSO3`. -/
theorem hasZeroDegreeSO3_def (α : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HasZeroDegreeSO3 α A ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          (⨆ x : ℝ,
            ‖deriv (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖) /
            (n : ℝ))
        Filter.atTop (𝓝 0) :=
  Iff.rfl

private lemma bddAbove_range_of_continuous_periodic {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g p) : BddAbove (Set.range g) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hg_cont).bddAbove
  refine ⟨M, fun y hy ↦ ?_⟩
  rcases hy with ⟨x, rfl⟩
  let t : ℝ := Int.fract (x / p) * p
  have ht_mem : t ∈ Set.Icc 0 p :=
    ⟨mul_nonneg (Int.fract_nonneg _) hp.le, mul_le_of_le_one_left hp.le (Int.fract_lt_one _).le⟩
  have hgx : g x = g t := by
    rw [show x = t + (⌊x / p⌋ : ℤ) * p by
      dsimp only [t]; rw [Int.fract, sub_mul, div_mul_cancel₀ _ hp.ne']; ring]
    simpa [zsmul_eq_mul] using hg_per.zsmul ⌊x / p⌋ t
  rw [hgx]; exact hM ⟨t, ht_mem, rfl⟩

private lemma bddAbove_norm_deriv_of_isSmoothPeriodic {p : ℝ} (hp : 0 < p)
    {B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hB : IsSmoothPeriodicSO3 p B) :
    BddAbove (Set.range (fun x : ℝ ↦ ‖deriv (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)) := by
  have hcont : Continuous (fun x : ℝ ↦ ‖deriv (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ)) x‖) :=
    (hB.1.continuous_deriv (by simp)).norm
  have hper : Function.Periodic
      (fun x : ℝ ↦ ‖deriv (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ)) x‖) p := by
    intro x; dsimp only
    have hfun : (fun y ↦ (B (y + p) : Matrix (Fin 3) (Fin 3) ℝ)) =
        fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ) := funext fun y ↦ congrArg Subtype.val (hB.2 y)
    rw [← deriv_comp_add_const (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ)) p x, hfun]
  exact bddAbove_range_of_continuous_periodic hp hcont hper

/-- For any smooth `p`-periodic `SO(3)` cocycle with `0 < p`, the pointwise derivative norm of its
`n`-th iterate is bounded above on `ℝ` (making the supremum in `HasZeroDegreeSO3` non-vacuous). -/
theorem bddAbove_norm_deriv_cocycleIterate {p : ℝ} (hp : 0 < p) (α : ℝ)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A) (n : ℤ) :
    BddAbove (Set.range (fun x : ℝ ↦
      ‖deriv (fun y ↦ (↑(cocycleIterate α A n y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖)) :=
  bddAbove_norm_deriv_of_isSmoothPeriodic hp (hA.cocycleIterate α n)

/-- Constant `SO(3)` cocycles have zero degree. -/
theorem hasZeroDegreeSO3_const (α : ℝ) (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HasZeroDegreeSO3 α (fun _ ↦ C) := by
  have hzero : ∀ n : ℕ, (⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α (fun _ ↦ C) (n : ℤ) y) :
      Matrix (Fin 3) (Fin 3) ℝ)) x‖) / (n : ℝ) = 0 := fun n ↦ by simp [cocycleIterate_const]
  simp [HasZeroDegreeSO3, hzero]

private lemma norm_deriv_eq_norm_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (x : ℝ) : ‖deriv f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv]

private lemma differentiable_coe_inv {B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hB : Differentiable ℝ (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ))) :
    Differentiable ℝ (fun y ↦ (((B y)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) := fun y ↦ by
  have hfun : (fun z ↦ (((B z)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) = transposeCLM ∘ fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ) :=
    funext fun z ↦ coe_inv_so3 (B z)
  rw [hfun]; exact transposeCLM.differentiableAt.comp y (hB y)

private lemma norm_deriv_coe_inv_le {B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hB : Differentiable ℝ (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ))) {K : ℝ}
    (hBK : ∀ y : ℝ, ‖deriv (fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ)) y‖ ≤ K) (y : ℝ) :
    ‖deriv (fun z ↦ (((B z)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) y‖ ≤ K := by
  have hfun : (fun z ↦ (((B z)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) = transposeCLM ∘ fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ) :=
    funext fun z ↦ coe_inv_so3 (B z)
  rw [hfun, (transposeCLM.hasFDerivAt.comp_hasDerivAt y (hB y).hasDerivAt).deriv]
  change ‖(deriv (fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ)) y)ᵀ‖ ≤ K
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact hBK y

private lemma norm_deriv_cocycle_conjugate_le (α : ℝ)
    {B A' : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hB_diff : Differentiable ℝ (fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ)))
    (hA'_diff : Differentiable ℝ (fun y ↦ (A' y : Matrix (Fin 3) (Fin 3) ℝ)))
    {K : ℝ} (hBK : ∀ y : ℝ, ‖deriv (fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ)) y‖ ≤ K)
    (n : ℕ) (x : ℝ) :
    ‖deriv (fun y ↦ (↑(cocycleIterate α (conjugateCocycle α B A') (n : ℤ) y) :
      Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤
      2 * K + ‖deriv (fun y ↦ (↑(cocycleIterate α A' (n : ℤ) y) :
        Matrix (Fin 3) (Fin 3) ℝ)) x‖ := by
  let fB : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ (B y : Matrix (Fin 3) (Fin 3) ℝ)
  let fBinv : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ (((B y)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  let fA' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ (↑(cocycleIterate α A' (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)
  have hfA'_diff : Differentiable ℝ fA' := by
    induction n with
    | zero => simp [fA']
    | succ k ih =>
      intro y; simp only [fA', cocycleIterate_succ_natCast, Submonoid.coe_mul]
      exact ((hA'_diff (y + (k : ℝ) * α)).comp y (differentiableAt_id.add_const _)).mul (ih y)
  have hfun : (fun y ↦ (↑(cocycleIterate α (conjugateCocycle α B A') (n : ℤ) y) :
      Matrix (Fin 3) (Fin 3) ℝ)) = fun y ↦ fB (y + (n : ℝ) * α) * fA' y * fBinv y := by
    ext y; simp only [cocycleIterate_conjugate, Submonoid.coe_mul, Int.cast_natCast, fB, fA', fBinv]
  have hd_shift : HasDerivAt (fun y ↦ fB (y + (n : ℝ) * α))
      (deriv fB (x + (n : ℝ) * α)) x := by
    rw [← deriv_comp_add_const fB ((n : ℝ) * α) x]
    exact ((hB_diff _).comp x (differentiableAt_id.add_const _)).hasDerivAt
  have hprod : HasDerivAt (fun y ↦ fB (y + (n : ℝ) * α) * fA' y * fBinv y)
      ((deriv fB (x + (n : ℝ) * α) * fA' x + fB (x + (n : ℝ) * α) * deriv fA' x) * fBinv x +
        fB (x + (n : ℝ) * α) * fA' x * deriv fBinv x) x :=
    (hd_shift.mul (hfA'_diff x).hasDerivAt).mul (differentiable_coe_inv hB_diff x).hasDerivAt
  rw [hfun, hprod.deriv]
  have h1 : ‖deriv fB (x + (n : ℝ) * α) * fA' x * fBinv x‖ ≤ K := by
    calc _ ≤ ‖deriv fB (x + (n : ℝ) * α)‖ * ‖fA' x‖ * ‖fBinv x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖deriv fB (x + (n : ℝ) * α)‖ := by simp only [fA', fBinv, norm_coe_so3, mul_one]
      _ ≤ K := hBK _
  have h2 : ‖fB (x + (n : ℝ) * α) * deriv fA' x * fBinv x‖ ≤ ‖deriv fA' x‖ := by
    calc _ ≤ ‖fB (x + (n : ℝ) * α)‖ * ‖deriv fA' x‖ * ‖fBinv x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖deriv fA' x‖ := by simp only [fB, fBinv, norm_coe_so3, one_mul, mul_one]
  have h3 : ‖fB (x + (n : ℝ) * α) * fA' x * deriv fBinv x‖ ≤ K := by
    calc _ ≤ ‖fB (x + (n : ℝ) * α)‖ * ‖fA' x‖ * ‖deriv fBinv x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖deriv fBinv x‖ := by simp only [fB, fA', norm_coe_so3, one_mul]
      _ ≤ K := norm_deriv_coe_inv_le hB_diff hBK x
  calc _ ≤ ‖deriv fB (x + (n : ℝ) * α) * fA' x * fBinv x‖ +
          ‖fB (x + (n : ℝ) * α) * deriv fA' x * fBinv x‖ +
          ‖fB (x + (n : ℝ) * α) * fA' x * deriv fBinv x‖ := by
        rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ K + ‖deriv fA' x‖ + K := add_le_add (add_le_add h1 h2) h3
    _ = 2 * K + ‖deriv fA' x‖ := by ring

/-- Zero degree is invariant under smooth `p`-periodic conjugation (`0 < p`). -/
theorem HasZeroDegreeSO3.of_conjugate {p : ℝ} (hp : 0 < p) (α : ℝ)
    {B A' : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hB : IsSmoothPeriodicSO3 p B)
    (hA'_diff : Differentiable ℝ (fun x ↦ (A' x : Matrix (Fin 3) (Fin 3) ℝ)))
    (hdeg : HasZeroDegreeSO3 α A') :
    HasZeroDegreeSO3 α (conjugateCocycle α B A') := by
  obtain ⟨K, hBK⟩ := bddAbove_norm_deriv_of_isSmoothPeriodic hp hB
  have hBK' : ∀ y : ℝ, ‖deriv (fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ)) y‖ ≤ K :=
    fun y ↦ hBK ⟨y, rfl⟩
  have hK_nonneg : 0 ≤ K := (norm_nonneg _).trans (hBK' 0)
  have hA_diff : Differentiable ℝ
      (fun x ↦ (↑(conjugateCocycle α B A' x) : Matrix (Fin 3) (Fin 3) ℝ)) := fun x ↦ by
    simp only [conjugateCocycle_apply, Submonoid.coe_mul]
    exact (((hB.differentiable _).comp x (differentiableAt_id.add_const α)).mul
      (hA'_diff x)).mul (differentiable_coe_inv hB.differentiable x)
  have hbound : ∀ n : ℕ, 0 < n →
      (⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α (conjugateCocycle α B A') (n : ℤ) y) :
        Matrix (Fin 3) (Fin 3) ℝ)) x‖) / (n : ℝ) ≤
      (2 * K) / (n : ℝ) +
        (⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α A' (n : ℤ) y) :
          Matrix (Fin 3) (Fin 3) ℝ)) x‖) / (n : ℝ) := by
    intro n hn
    have hsup : ⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α (conjugateCocycle α B A') (n : ℤ) y) :
        Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤
        2 * K + ⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α A' (n : ℤ) y) :
          Matrix (Fin 3) (Fin 3) ℝ)) x‖ := by
      by_cases hbdd : BddAbove (Set.range (fun x : ℝ ↦
          ‖deriv (fun y ↦ (↑(cocycleIterate α A' (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖))
      · exact ciSup_le fun x ↦ (norm_deriv_cocycle_conjugate_le α hB.differentiable hA'_diff
          hBK' n x).trans (add_le_add le_rfl (le_ciSup hbdd x))
      · have hnbdd : ¬ BddAbove (Set.range (fun x : ℝ ↦
            ‖deriv (fun y ↦ (↑(cocycleIterate α (conjugateCocycle α B A') (n : ℤ) y) :
              Matrix (Fin 3) (Fin 3) ℝ)) x‖)) := by
          rintro ⟨M, hM⟩; apply hbdd; refine ⟨2 * K + M, ?_⟩; rintro _ ⟨x, rfl⟩
          have hle := norm_deriv_cocycle_conjugate_le α (B := fun y ↦ (B y)⁻¹)
            (A' := conjugateCocycle α B A')
            (differentiable_coe_inv hB.differentiable) hA_diff
            (norm_deriv_coe_inv_le hB.differentiable hBK') n x
          rw [conjugateCocycle_inv_self] at hle
          exact hle.trans (add_le_add le_rfl (hM ⟨x, rfl⟩))
        rw [Real.iSup_of_not_bddAbove hnbdd, Real.iSup_of_not_bddAbove hbdd, add_zero]
        exact mul_nonneg (by norm_num) hK_nonneg
    calc _ ≤ (2 * K + ⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α A' (n : ℤ) y) :
            Matrix (Fin 3) (Fin 3) ℝ)) x‖) / (n : ℝ) := by gcongr
      _ = _ := add_div _ _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using
      ((tendsto_const_nhds (x := 2 * K)).div_atTop tendsto_natCast_atTop_atTop).add hdeg)
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Nat.cast_nonneg n)) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn; exact hbound n hn

/-- Every `C^∞` almost reducible `SO(3)` cocycle has zero degree. -/
theorem IsSmoothAlmostReduciblePer.hasZeroDegreeSO3 {p α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothAlmostReduciblePer p α A) :
    HasZeroDegreeSO3 α A := by
  rw [HasZeroDegreeSO3, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, C, hB, hbound⟩ := hA.2.2 1 (ε / 2) (half_pos hε)
  let M : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := conjugateCocycle α B A
  have hM_smooth : IsSmoothPeriodicSO3 p M := hB.conjugateCocycle α hA.2.1
  have hM_deriv : ∀ x : ℝ, ‖deriv (fun y ↦ (M y : Matrix (Fin 3) (Fin 3) ℝ)) x‖ < ε / 2 := by
    intro x
    have hder : deriv (fun y ↦ (M y : Matrix (Fin 3) (Fin 3) ℝ) -
        (C : Matrix (Fin 3) (Fin 3) ℝ)) x =
        deriv (fun y ↦ (M y : Matrix (Fin 3) (Fin 3) ℝ)) x := deriv_sub_const _
    rw [← hder, norm_deriv_eq_norm_iteratedFDeriv_one]
    exact hbound 1 le_rfl x
  have hM_iter : ∀ n : ℕ, ∀ x : ℝ,
      ‖deriv (fun y ↦ (↑(cocycleIterate α M (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤
        (n : ℝ) * (ε / 2) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hshift : HasDerivAt (fun y ↦ (M (y + (k : ℝ) * α) : Matrix (Fin 3) (Fin 3) ℝ))
          (deriv (fun y ↦ (M y : Matrix (Fin 3) (Fin 3) ℝ)) (x + (k : ℝ) * α)) x := by
        rw [← deriv_comp_add_const _ ((k : ℝ) * α) x]
        exact ((hM_smooth.differentiable _).comp x (differentiableAt_id.add_const _)).hasDerivAt
      have hfun : (fun y ↦ (↑(cocycleIterate α M ((k + 1 : ℕ) : ℤ) y) :
          Matrix (Fin 3) (Fin 3) ℝ)) = fun y ↦ (M (y + (k : ℝ) * α) : Matrix (Fin 3) (Fin 3) ℝ) *
            (↑(cocycleIterate α M (k : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ) :=
        funext fun y ↦ by rw [cocycleIterate_succ_natCast, Submonoid.coe_mul]
      have hprod : HasDerivAt (fun y ↦ (M (y + (k : ℝ) * α) : Matrix (Fin 3) (Fin 3) ℝ) *
            (↑(cocycleIterate α M (k : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ))
          (deriv (fun y ↦ (M y : Matrix (Fin 3) (Fin 3) ℝ)) (x + (k : ℝ) * α) *
              (↑(cocycleIterate α M (k : ℤ) x) : Matrix (Fin 3) (Fin 3) ℝ) +
            (M (x + (k : ℝ) * α) : Matrix (Fin 3) (Fin 3) ℝ) *
              deriv (fun y ↦ (↑(cocycleIterate α M (k : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x) x :=
        hshift.mul ((hM_smooth.cocycleIterate α k).differentiable x).hasDerivAt
      rw [hfun, hprod.deriv]
      calc _ ≤ ‖deriv (fun y ↦ (M y : Matrix (Fin 3) (Fin 3) ℝ)) (x + (k : ℝ) * α)‖ *
              ‖(↑(cocycleIterate α M (k : ℤ) x) : Matrix (Fin 3) (Fin 3) ℝ)‖ +
              ‖(M (x + (k : ℝ) * α) : Matrix (Fin 3) (Fin 3) ℝ)‖ *
              ‖deriv (fun y ↦ (↑(cocycleIterate α M (k : ℤ) y) :
                Matrix (Fin 3) (Fin 3) ℝ)) x‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (ε / 2) * 1 + 1 * ((k : ℝ) * (ε / 2)) := by
            rw [norm_coe_so3, norm_coe_so3]
            exact add_le_add (mul_le_mul_of_nonneg_right (hM_deriv _).le zero_le_one)
              (mul_le_mul_of_nonneg_left (ih x) zero_le_one)
        _ = ((k + 1 : ℕ) : ℝ) * (ε / 2) := by push_cast; ring
  obtain ⟨K, hBK⟩ := bddAbove_norm_deriv_of_isSmoothPeriodic hA.1 hB
  have hBK' : ∀ y : ℝ, ‖deriv (fun z ↦ (B z : Matrix (Fin 3) (Fin 3) ℝ)) y‖ ≤ K :=
    fun y ↦ hBK ⟨y, rfl⟩
  have hK_nonneg : 0 ≤ K := (norm_nonneg _).trans (hBK' 0)
  have hA_iter : ∀ n : ℕ, ∀ x : ℝ,
      ‖deriv (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤
        2 * K + (n : ℝ) * (ε / 2) := by
    intro n x
    have hle := norm_deriv_cocycle_conjugate_le α (B := fun y ↦ (B y)⁻¹) (A' := M)
      (differentiable_coe_inv hB.differentiable) hM_smooth.differentiable
      (norm_deriv_coe_inv_le hB.differentiable hBK') n x
    rw [show conjugateCocycle α (fun y ↦ (B y)⁻¹) M = A from conjugateCocycle_inv_self α B A] at hle
    exact hle.trans (add_le_add le_rfl (hM_iter n x))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (2 * K + 1)) by positivity)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsup : ⨆ x : ℝ, ‖deriv (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) :
      Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤ 2 * K + (n : ℝ) * (ε / 2) := ciSup_le (hA_iter n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) hn_pos.le)]
  have hK_lt : (2 * K) / (n : ℝ) < ε / 2 := by
    have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) := by gcongr; exact_mod_cast hn
    calc (2 * K) / (n : ℝ) = (2 * K) * (1 / (n : ℝ)) := div_eq_mul_one_div _ _
      _ ≤ (2 * K + 1) * (1 / ((N : ℝ) + 1)) := by
          exact (mul_le_mul_of_nonneg_left h1n (by positivity)).trans (by gcongr; linarith)
      _ < (2 * K + 1) * (ε / (2 * (2 * K + 1))) := mul_lt_mul_of_pos_left hN (by positivity)
      _ = ε / 2 := by field_simp
  calc _ ≤ (2 * K + (n : ℝ) * (ε / 2)) / (n : ℝ) := by gcongr
    _ = (2 * K) / (n : ℝ) + ε / 2 := by field_simp [hn_pos.ne']
    _ < ε / 2 + ε / 2 := by gcongr
    _ = ε := add_halves ε

end AlmostReducibleAndDegree

/-! ### Section 3: Homotopy Classification `π₁(SO(3)) ≅ ℤ/2ℤ` via Double Cover -/

section HomotopyParity

open scoped unitInterval

/-- The special unitary group `TauCeti.SU2` is simply connected. -/
theorem simplyConnectedSpace_su2 : SimplyConnectedSpace TauCeti.SU2 := inferInstance

/-- A `1`-periodic map `A : ℝ → SO(3)` has a trivial (periodic) `SU(2)` lift if there exists a
continuous `1`-periodic lift `At : ℝ → SU(2)` with `toSO3 ∘ At = A`. -/
def HasTrivialSU2Lift (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  ∃ At : ℝ → TauCeti.SU2,
    Continuous At ∧ (∀ x, TauCeti.SU2.toSO3 (At x) = A x) ∧ Function.Periodic At 1

theorem hasTrivialSU2Lift_def (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HasTrivialSU2Lift A ↔ ∃ At : ℝ → TauCeti.SU2,
      Continuous At ∧ (∀ x, TauCeti.SU2.toSO3 (At x) = A x) ∧ Function.Periodic At 1 :=
  Iff.rfl

/-- A `1`-periodic map `A : ℝ → SO(3)` has an antiperiodic `SU(2)` lift if there exists a
continuous lift `At : ℝ → SU(2)` with `toSO3 ∘ At = A` and `At (x + 1) = -At x`. -/
def HasAntiperiodicSU2Lift (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  ∃ At : ℝ → TauCeti.SU2,
    Continuous At ∧ (∀ x, TauCeti.SU2.toSO3 (At x) = A x) ∧
      Function.Antiperiodic (fun x ↦ (At x : Matrix (Fin 2) (Fin 2) ℂ)) 1

theorem hasAntiperiodicSU2Lift_def (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HasAntiperiodicSU2Lift A ↔ ∃ At : ℝ → TauCeti.SU2,
      Continuous At ∧ (∀ x, TauCeti.SU2.toSO3 (At x) = A x) ∧
        Function.Antiperiodic (fun x ↦ (At x : Matrix (Fin 2) (Fin 2) ℂ)) 1 :=
  Iff.rfl

private lemma su2_lift_unique_sign {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {At₁ At₂ : ℝ → TauCeti.SU2} (hc₁ : Continuous At₁) (hc₂ : Continuous At₂)
    (hl₁ : ∀ x, TauCeti.SU2.toSO3 (At₁ x) = A x)
    (hl₂ : ∀ x, TauCeti.SU2.toSO3 (At₂ x) = A x) :
    (∀ x, At₁ x = At₂ x) ∨
      (∀ x, (At₁ x : Matrix (Fin 2) (Fin 2) ℂ) = -(At₂ x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let q : ℝ → TauCeti.SU2 := fun x ↦ At₁ x * (At₂ x)⁻¹
  have hq_ker : ∀ x, (q x : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
      (q x : Matrix (Fin 2) (Fin 2) ℂ) = -1 := fun x ↦
    (TauCeti.SU2.toSO3_eq_one_iff (q x)).mp (by simp [q, hl₁ x, hl₂ x])
  let f : ℝ → ℝ := fun x ↦ ((q x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  have hq_cont : Continuous (fun x ↦ (q x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_induced_dom.comp (hc₁.mul hc₂.inv)
  have hf_cont : Continuous f := by
    change Continuous (fun x ↦ (((q x : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → Fin 2 → ℂ) 0 0).re)
    exact Complex.continuous_re.comp <| (continuous_apply 0).comp <|
      (continuous_apply 0).comp hq_cont
  have hf_pm : ∀ x, f x = 1 ∨ f x = -1 := fun x ↦ by
    rcases hq_ker x with h | h <;> simp [f, h]
  have hf_const : ∀ x, f x = f 0 := fun x ↦ by
    rcases hf_pm 0 with h0 | h0 <;> rcases hf_pm x with hx | hx
    · rw [h0, hx]
    · obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hf_cont
        (show (0 : ℝ) ∈ Set.Icc (f x) (f 0) by rw [h0, hx]; norm_num)
      rcases hf_pm y with h | h <;> linarith
    · obtain ⟨y, hy⟩ := intermediate_value_univ 0 x hf_cont
        (show (0 : ℝ) ∈ Set.Icc (f 0) (f x) by rw [h0, hx]; norm_num)
      rcases hf_pm y with h | h <;> linarith
    · rw [h0, hx]
  rcases hf_pm 0 with h0 | h0
  · refine Or.inl fun x ↦ ?_
    have hfx : f x = 1 := (hf_const x).trans h0
    rcases hq_ker x with h | h
    · exact eq_of_mul_inv_eq_one (Subtype.ext (by simpa [q] using h))
    · exfalso; simp [f, h] at hfx; linarith
  · refine Or.inr fun x ↦ ?_
    have hfx : f x = -1 := (hf_const x).trans h0
    rcases hq_ker x with h | h
    · exfalso; simp [f, h] at hfx; linarith
    · have hmul := congrArg (· * (At₂ x : Matrix (Fin 2) (Fin 2) ℂ))
        (by simpa [q, Submonoid.coe_mul] using h)
      have hinv : (((At₂ x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
          (At₂ x : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        congrArg Subtype.val (inv_mul_cancel (At₂ x))
      simpa [mul_assoc, hinv] using hmul

/-- A `1`-periodic map `A : ℝ → SO(3)` cannot have both a `1`-periodic and a `1`-antiperiodic
`SU(2)` lift. -/
theorem not_hasTrivialSU2Lift_and_hasAntiperiodicSU2Lift
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} :
    ¬ (HasTrivialSU2Lift A ∧ HasAntiperiodicSU2Lift A) := by
  rintro ⟨⟨At₁, hc₁, hl₁, hp₁⟩, ⟨At₂, hc₂, hl₂, ha₂⟩⟩
  have hne : (At₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) ≠ -(At₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro h
    have h2 : (2 : ℂ) • (At₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    have h0 : (At₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp (At₂ 0).2).2
    rw [h0, Matrix.det_zero] at hdet; norm_num at hdet
  have ha0 : (At₂ (0 + 1) : Matrix (Fin 2) (Fin 2) ℂ) = -(At₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ha₂ 0
  rcases su2_lift_unique_sign hc₁ hc₂ hl₁ hl₂ with h | h
  · have heq : (At₂ (0 + 1) : Matrix (Fin 2) (Fin 2) ℂ) = (At₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← h (0 + 1), congrArg Subtype.val (hp₁ 0), h 0]
    rw [ha0] at heq; exact hne heq.symm
  · have h1 : (At₁ (0 + 1) : Matrix (Fin 2) (Fin 2) ℂ) = (At₁ 0 : Matrix (Fin 2) (Fin 2) ℂ) :=
      congrArg Subtype.val (hp₁ 0)
    rw [h (0 + 1), h 0, ha0, neg_neg] at h1
    exact hne h1

private lemma periodic_su2_lift_of_I_lift (F : C(I, TauCeti.SU2)) (hF : F 0 = F 1) :
    ∃ At : ℝ → TauCeti.SU2, Continuous At ∧ Function.Periodic At 1 ∧
      ∀ x : ℝ, At x = F ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ := by
  let f₀ : ℝ → TauCeti.SU2 := fun t ↦ F (Set.projIcc 0 1 zero_le_one t)
  have hf₀_per : f₀ 0 = f₀ (0 + 1) := by simp [f₀, hF]
  have hf₀_cont : Continuous f₀ := F.continuous.comp continuous_projIcc
  let f : C(UnitAddCircle, TauCeti.SU2) :=
    ⟨AddCircle.liftIco 1 0 f₀, AddCircle.liftIco_continuous hf₀_per hf₀_cont.continuousOn⟩
  refine ⟨fun x ↦ f (x : UnitAddCircle), f.continuous.comp (AddCircle.continuous_mk' 1),
    fun x ↦ by simp, fun x ↦ ?_⟩
  let y : ℝ := Int.fract x
  have hy : y ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    simpa [zero_add] using ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : (x : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [show x = y + (⌊x⌋ : ℤ) • (1 : ℝ) by
      dsimp only [y]; rw [Int.fract, zsmul_eq_mul, mul_one]; ring,
      AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  dsimp only; rw [congrArg f hcoe]
  change AddCircle.liftIco 1 0 f₀ (y : UnitAddCircle) =
    F ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [AddCircle.liftIco_coe_apply hy]
  dsimp only [f₀, y]
  congr 1
  exact Set.projIcc_of_mem zero_le_one ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma continuous_su2Geodesic (r : ℝ) : Continuous (su2Geodesic r) := by
  have hfun : su2Geodesic r = fun x ↦ TauCeti.SU2.torusExp (2 * Real.pi * r * x) :=
    funext fun x ↦ su2Geodesic_def r x
  rw [hfun]
  exact TauCeti.SU2.continuous_torusExp.comp (continuous_const.mul continuous_id)

private lemma coe_su2Geodesic_neg_half_add_one (x : ℝ) :
    (su2Geodesic (-1 / 2) (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(su2Geodesic (-1 / 2) x : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2Geodesic_add, Submonoid.coe_mul, coe_su2Geodesic (-1 / 2) 1,
    show ((2 * Real.pi * (-1 / 2) * 1 : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by
      push_cast; ring,
    show Matrix.diagonal ![Complex.exp (-(Real.pi * Complex.I)),
      Complex.exp (-(-(Real.pi * Complex.I)))] = -(1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg], mul_neg_one]

/-- Every continuous `1`-periodic loop in `SO(3)` lifts continuously to `SU(2)` with either
periodic (`s = 1`) or antiperiodic (`s = -1`) monodromy. -/
theorem exists_su2_lift_of_periodic {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    ∃ (At : ℝ → TauCeti.SU2) (s : ℤ), (s = 1 ∨ s = -1) ∧ Continuous At ∧
      (∀ x, TauCeti.SU2.toSO3 (At x) = A x) ∧
      ∀ x, (At (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) =
        (if s = 1 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1) *
          (At x : Matrix (Fin 2) (Fin 2) ℂ) := by
  let γ : C(I, Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    ⟨fun t ↦ A (t : ℝ), hcont.comp continuous_subtype_val⟩
  obtain ⟨e₀, he₀⟩ := TauCeti.SU2.toSO3_surjective (A 0)
  let Γ : C(I, TauCeti.SU2) := TauCeti.SU2.isCoveringMap_toSO3.liftPath γ e₀ he₀.symm
  have hΓ_lifts : ∀ t : I, TauCeti.SU2.toSO3 (Γ t) = A (t : ℝ) := fun t ↦
    congrFun (TauCeti.SU2.isCoveringMap_toSO3.liftPath_lifts γ e₀ he₀.symm) t
  have hker : Γ 1 * (Γ 0)⁻¹ ∈ TauCeti.SU2.toSO3.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hΓ_lifts 1, hΓ_lifts 0]
    simp [show A 1 = A 0 from by simpa using hper 0]
  rcases (TauCeti.SU2.toSO3_eq_one_iff (Γ 1 * (Γ 0)⁻¹)).mp hker with h1 | hm1
  · obtain ⟨At, hAt_cont, hAt_per, hAt_eq⟩ :=
      periodic_su2_lift_of_I_lift Γ (eq_of_mul_inv_eq_one (Subtype.ext (by simpa using h1))).symm
    refine ⟨At, 1, Or.inl rfl, hAt_cont, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hAt_eq x, hΓ_lifts, show x = Int.fract x + (⌊x⌋ : ℤ) • (1 : ℝ) by
        rw [Int.fract, zsmul_eq_mul, mul_one]; ring]
      simpa using (hper.zsmul ⌊x⌋ (Int.fract x)).symm
    · simp [hAt_per x]
  · let U : ℝ → TauCeti.SU2 := su2Geodesic (1 / 2)
    have hU_cont : Continuous U := continuous_su2Geodesic (1 / 2)
    have hU_inv_one : (((U 1)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      have hmul : (U 1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (((U 1)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        congrArg Subtype.val (mul_inv_cancel (U 1))
      rw [show (U 1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 by
        simpa [U] using su2Geodesic_add_one_half 0, neg_one_mul, neg_eq_iff_eq_neg] at hmul
      exact hmul
    let F : C(I, TauCeti.SU2) :=
      ⟨fun t ↦ (U (t : ℝ))⁻¹ * Γ t, (hU_cont.comp continuous_subtype_val).inv.mul Γ.continuous⟩
    have hF_per : F 0 = F 1 := by
      apply Subtype.ext
      have hΓ10 : (Γ 1 : Matrix (Fin 2) (Fin 2) ℂ) = -(Γ 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have hmul := congrArg (· * (Γ 0 : Matrix (Fin 2) (Fin 2) ℂ))
          (by simpa [Submonoid.coe_mul] using hm1)
        have hinv : (((Γ 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            (Γ 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
          congrArg Subtype.val (inv_mul_cancel (Γ 0))
        simpa [mul_assoc, hinv] using hmul
      have hU0 : U 0 = 1 := su2Geodesic_zero (1 / 2)
      simp only [F, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, Submonoid.coe_mul,
        hU0, inv_one, one_mul, hU_inv_one, hΓ10, neg_mul, neg_neg]
    obtain ⟨P, hP_cont, hP_per, hP_eq⟩ := periodic_su2_lift_of_I_lift F hF_per
    refine ⟨fun x ↦ U x * P x, -1, Or.inr rfl, hU_cont.mul hP_cont, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hx : x = Int.fract x + (⌊x⌋ : ℤ) • (1 : ℝ) := by
        rw [Int.fract, zsmul_eq_mul, mul_one]; ring
      have hUx : TauCeti.SU2.toSO3 (U x) = TauCeti.SU2.toSO3 (U (Int.fract x)) := by
        have hUx' : U x = U (Int.fract x) * U ((⌊x⌋ : ℤ) : ℝ) := by
          dsimp only [U]; rw [← su2Geodesic_add]; congr 1
          conv_lhs => rw [hx, zsmul_eq_mul, mul_one]
        have hUfl : TauCeti.SU2.toSO3 (U ((⌊x⌋ : ℤ) : ℝ)) = 1 := by
          dsimp only [U]; rw [su2Geodesic_def, TauCeti.SU2.toSO3_torusExp_eq_one_iff]
          exact ⟨⌊x⌋, by ring⟩
        rw [hUx', map_mul, hUfl, mul_one]
      rw [map_mul, hUx, hP_eq x]
      simp only [F, ContinuousMap.coe_mk, map_mul, map_inv, ← mul_assoc, mul_inv_cancel, one_mul,
        hΓ_lifts]
      conv_rhs => rw [hx]
      exact (hper.zsmul ⌊x⌋ (Int.fract x)).symm
    · simp only [Submonoid.coe_mul, hP_per x,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num : (-1 : ℤ) ≠ 1))]
      rw [show U (x + 1) = su2Geodesic (1 / 2) (x + 1) from rfl, su2Geodesic_add_one_half,
        neg_mul, neg_one_mul]

/-- Every continuous `1`-periodic `SO(3)` loop has either a periodic or an antiperiodic `SU(2)`
lift. -/
theorem hasTrivialSU2Lift_or_hasAntiperiodicSU2Lift
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    HasTrivialSU2Lift A ∨ HasAntiperiodicSU2Lift A := by
  obtain ⟨At, s, hs, hAt_cont, hAt_lift, hAt_step⟩ := exists_su2_lift_of_periodic hcont hper
  rcases hs with rfl | rfl
  · exact Or.inl ⟨At, hAt_cont, hAt_lift, fun x ↦ Subtype.ext (by simpa using hAt_step x)⟩
  · exact Or.inr ⟨At, hAt_cont, hAt_lift, fun x ↦ by simpa using hAt_step x⟩

/-- Well-defined `ℤ/2ℤ` lift parity invariant (`1` or `-1`) of a continuous `1`-periodic `SO(3)`
loop. -/
noncomputable def su2LoopLiftParity {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (_hcont : Continuous A) (_hper : Function.Periodic A 1) : ℤ := by
  classical
  exact if HasTrivialSU2Lift A then 1 else -1

theorem su2LoopLiftParity_eq_one_or_neg_one {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    su2LoopLiftParity hcont hper = 1 ∨ su2LoopLiftParity hcont hper = -1 := by
  classical
  change (if HasTrivialSU2Lift A then (1 : ℤ) else -1) = 1 ∨
    (if HasTrivialSU2Lift A then (1 : ℤ) else -1) = -1
  split_ifs <;> simp

theorem su2LoopLiftParity_eq_one_iff {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    su2LoopLiftParity hcont hper = 1 ↔ HasTrivialSU2Lift A := by
  classical
  change (if HasTrivialSU2Lift A then (1 : ℤ) else -1) = 1 ↔ _
  split_ifs with h <;> simp [h]

theorem su2LoopLiftParity_eq_neg_one_iff {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    su2LoopLiftParity hcont hper = -1 ↔ HasAntiperiodicSU2Lift A := by
  classical
  have hdisj := not_hasTrivialSU2Lift_and_hasAntiperiodicSU2Lift (A := A)
  have hor := hasTrivialSU2Lift_or_hasAntiperiodicSU2Lift hcont hper
  change (if HasTrivialSU2Lift A then (1 : ℤ) else -1) = -1 ↔ _
  split_ifs with h
  · simp [show ¬ HasAntiperiodicSU2Lift A from fun ha ↦ hdisj ⟨h, ha⟩]
  · simp [hor.resolve_left h]

theorem hasTrivialSU2Lift_const (c : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HasTrivialSU2Lift (fun _ ↦ c) := by
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective c
  exact ⟨fun _ ↦ g, continuous_const, fun _ ↦ hg, fun _ ↦ rfl⟩

/-- Constant `SO(3)` loops have trivial lift parity `1`. -/
@[simp]
theorem su2LoopLiftParity_const (c : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    su2LoopLiftParity (A := fun _ ↦ c) continuous_const (fun _ ↦ rfl) = 1 :=
  (su2LoopLiftParity_eq_one_iff _ _).mpr (hasTrivialSU2Lift_const c)

theorem hasAntiperiodicSU2Lift_so3RotZ : HasAntiperiodicSU2Lift so3RotZ :=
  ⟨su2Geodesic (-1 / 2), continuous_su2Geodesic (-1 / 2),
    toSO3_su2Geodesic_neg_half, coe_su2Geodesic_neg_half_add_one⟩

/-- The full rotation loop `so3RotZ` has antiperiodic lift parity `-1`. -/
@[simp]
theorem su2LoopLiftParity_so3RotZ :
    su2LoopLiftParity (A := so3RotZ) isSmoothPeriodicSO3_so3RotZ.continuous periodic_so3RotZ = -1 :=
  (su2LoopLiftParity_eq_neg_one_iff _ _).mpr hasAntiperiodicSU2Lift_so3RotZ

theorem hasTrivialSU2Lift_mul_iff {A B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcA : Continuous A) (hpA : Function.Periodic A 1)
    (hcB : Continuous B) (hpB : Function.Periodic B 1) :
    HasTrivialSU2Lift (fun x ↦ A x * B x) ↔
      (HasTrivialSU2Lift A ↔ HasTrivialSU2Lift B) := by
  have hanti : ∀ {C : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ},
      HasAntiperiodicSU2Lift C → ¬ HasTrivialSU2Lift C :=
    fun ha ht ↦ not_hasTrivialSU2Lift_and_hasAntiperiodicSU2Lift ⟨ht, ha⟩
  rcases hasTrivialSU2Lift_or_hasAntiperiodicSU2Lift hcA hpA with
    ⟨At, hcAt, hlAt, hpAt⟩ | ⟨At, hcAt, hlAt, haAt⟩ <;>
  rcases hasTrivialSU2Lift_or_hasAntiperiodicSU2Lift hcB hpB with
    ⟨Bt, hcBt, hlBt, hpBt⟩ | ⟨Bt, hcBt, hlBt, haBt⟩
  · have hAB : HasTrivialSU2Lift (fun x ↦ A x * B x) :=
      ⟨fun x ↦ At x * Bt x, hcAt.mul hcBt, fun x ↦ by simp [hlAt x, hlBt x], hpAt.mul hpBt⟩
    simp [hAB, show HasTrivialSU2Lift A from ⟨At, hcAt, hlAt, hpAt⟩,
      show HasTrivialSU2Lift B from ⟨Bt, hcBt, hlBt, hpBt⟩]
  · have hAB : ¬ HasTrivialSU2Lift (fun x ↦ A x * B x) := hanti
      ⟨fun x ↦ At x * Bt x, hcAt.mul hcBt, fun x ↦ by simp [hlAt x, hlBt x],
        fun x ↦ by simp [Submonoid.coe_mul, hpAt x, haBt x]⟩
    simp [hAB, show HasTrivialSU2Lift A from ⟨At, hcAt, hlAt, hpAt⟩,
      hanti ⟨Bt, hcBt, hlBt, haBt⟩]
  · have hAB : ¬ HasTrivialSU2Lift (fun x ↦ A x * B x) := hanti
      ⟨fun x ↦ At x * Bt x, hcAt.mul hcBt, fun x ↦ by simp [hlAt x, hlBt x],
        fun x ↦ by simp [Submonoid.coe_mul, haAt x, hpBt x]⟩
    simp [hAB, hanti ⟨At, hcAt, hlAt, haAt⟩,
      show HasTrivialSU2Lift B from ⟨Bt, hcBt, hlBt, hpBt⟩]
  · have hAB : HasTrivialSU2Lift (fun x ↦ A x * B x) :=
      ⟨fun x ↦ At x * Bt x, hcAt.mul hcBt, fun x ↦ by simp [hlAt x, hlBt x],
        fun x ↦ Subtype.ext (by simp [Submonoid.coe_mul, haAt x, haBt x])⟩
    simp [hAB, hanti ⟨At, hcAt, hlAt, haAt⟩, hanti ⟨Bt, hcBt, hlBt, haBt⟩]

/-- Multiplicativity of the `SU(2)` lift parity invariant under pointwise `SO(3)` products. -/
theorem su2LoopLiftParity_mul {A B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcA : Continuous A) (hpA : Function.Periodic A 1)
    (hcB : Continuous B) (hpB : Function.Periodic B 1) :
    su2LoopLiftParity (hcA.mul hcB) (hpA.mul hpB) =
      su2LoopLiftParity hcA hpA * su2LoopLiftParity hcB hpB := by
  classical
  have hmul := hasTrivialSU2Lift_mul_iff hcA hpA hcB hpB
  change (if HasTrivialSU2Lift (fun x ↦ A x * B x) then (1 : ℤ) else -1) =
    (if HasTrivialSU2Lift A then (1 : ℤ) else -1) * (if HasTrivialSU2Lift B then (1 : ℤ) else -1)
  by_cases hA : HasTrivialSU2Lift A <;> by_cases hB : HasTrivialSU2Lift B <;>
    simp [hmul, hA, hB]

theorem hasTrivialSU2Lift_iff_homotopic_const
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    HasTrivialSU2Lift A ↔
      ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ContinuousMap.Homotopic (toAddCircleMap A hper hcont)
          (ContinuousMap.const UnitAddCircle c) := by
  constructor
  · rintro ⟨At, hcAt, hlAt, hpAt⟩
    let ftilde : C(UnitAddCircle, TauCeti.SU2) := toAddCircleMap At hpAt hcAt
    have hnull : ftilde.Nullhomotopic := by
      have := simplyConnectedSpace_su2
      exact ContinuousMap.nullhomotopic_addCircle_of_simplyConnectedSpace ftilde
    obtain ⟨e, ⟨H⟩⟩ := hnull.comp_right ⟨TauCeti.SU2.toSO3, TauCeti.SU2.continuous_toSO3⟩
    have hcomp : ContinuousMap.comp ⟨TauCeti.SU2.toSO3, TauCeti.SU2.continuous_toSO3⟩ ftilde =
        toAddCircleMap A hper hcont :=
      ContinuousMap.ext fun θ ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep θ; exact hlAt x
    rw [hcomp] at H; exact ⟨e, ⟨H⟩⟩
  · rintro ⟨c, ⟨H⟩⟩
    obtain ⟨e, he⟩ := TauCeti.SU2.toSO3_surjective c
    let g₀ : C(UnitAddCircle, TauCeti.SU2) := ContinuousMap.const UnitAddCircle e
    let Hsymm : C(I × UnitAddCircle, Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
      H.symm.toContinuousMap
    have H_0 : ∀ θ : UnitAddCircle, Hsymm (0, θ) = TauCeti.SU2.toSO3 (g₀ θ) := fun θ ↦ by
      simp [Hsymm, g₀, he]
    let Hlift := TauCeti.SU2.isCoveringMap_toSO3.liftHomotopy Hsymm g₀ H_0
    let ftilde : C(UnitAddCircle, TauCeti.SU2) :=
      ⟨fun θ ↦ Hlift (1, θ), Hlift.continuous.comp (continuous_const.prodMk continuous_id)⟩
    refine ⟨fun x ↦ ftilde (x : UnitAddCircle),
      ftilde.continuous.comp (AddCircle.continuous_mk' 1), fun x ↦ ?_, fun x ↦ ?_⟩
    · simpa [ftilde, Hlift, Hsymm] using
        congrFun (TauCeti.SU2.isCoveringMap_toSO3.liftHomotopy_lifts Hsymm g₀ H_0)
          (1, (x : UnitAddCircle))
    · simp

/-- A continuous `1`-periodic `SO(3)` loop is null-homotopic on the circle if and only if its
`SU(2)` lift parity equals `1`. -/
theorem homotopic_const_iff_su2LoopLiftParity_eq_one
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1) :
    (∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ContinuousMap.Homotopic (toAddCircleMap A hper hcont)
          (ContinuousMap.const UnitAddCircle c)) ↔
      su2LoopLiftParity hcont hper = 1 :=
  (hasTrivialSU2Lift_iff_homotopic_const hcont hper).symm.trans
    (su2LoopLiftParity_eq_one_iff hcont hper).symm

/-- The rotation loop `so3RotZ` is not homotopic to any constant loop in `SO(3)`. -/
theorem not_homotopic_const_so3RotZ :
    ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic
        (toAddCircleMap so3RotZ periodic_so3RotZ isSmoothPeriodicSO3_so3RotZ.continuous)
        (ContinuousMap.const UnitAddCircle c) := by
  rw [homotopic_const_iff_su2LoopLiftParity_eq_one, su2LoopLiftParity_so3RotZ]; norm_num

/-- Left-translating `so3RotZ` by any `C₀ : SO(3)` remains non-homotopic to constants. -/
theorem not_homotopic_const_mul_so3RotZ (C₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic
        (toAddCircleMap (fun x ↦ C₀ * so3RotZ x)
          (Function.Periodic.mul (fun _ ↦ rfl) periodic_so3RotZ)
          (continuous_const.mul isSmoothPeriodicSO3_so3RotZ.continuous))
        (ContinuousMap.const UnitAddCircle c) := by
  rw [homotopic_const_iff_su2LoopLiftParity_eq_one,
    su2LoopLiftParity_mul continuous_const (fun _ ↦ rfl)
      isSmoothPeriodicSO3_so3RotZ.continuous periodic_so3RotZ,
    su2LoopLiftParity_const, su2LoopLiftParity_so3RotZ]
  norm_num

end HomotopyParity

end Dynamics

end
