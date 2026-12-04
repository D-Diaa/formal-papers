module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Bracket
public import PaperLib.Algebra.Homology.LinearContraction
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Semiclassical Lagrangian Critical-Point Elimination and Effective BV Actions

Formalizes semiclassical Lagrangian saddle-point elimination for a special linear contraction
`c : LinearSpecialContraction dM dN`:

1. **Lagrangian subspaces and critical-point uniqueness** (`DifferentialGraded.lagrangianSubspace`,
   `DifferentialGraded.dualLagrangianSubspace`, `DifferentialGraded.bvQuadCriticalAux`,
   `DifferentialGraded.existsUnique_bvQuadCritical`, `DifferentialGraded.bvQuadCriticalDualAux`,
   `DifferentialGraded.existsUnique_bvQuadCriticalDual`): characterizes
   `range c.homotopy = ker c.proj ⊓ ker c.homotopy` and solves the Euler--Lagrange equation for
   any nilpotent perturbation `(c.homotopy ∘ₗ A)^k = 0`.
2. **Saddle-point effective action** (`DifferentialGraded.bvQuadAction_at_critical`,
   `DifferentialGraded.bvContractionLTensor`, `DifferentialGraded.bvInducedEffectiveAction`,
   `DifferentialGraded.bvInducedEffectiveAction_eq`): evaluates the quadratic action at the unique
   critical point and lifts to `BVAlgebra R ν₀ ν₁ ⊗[R] M`, producing `⟨w_Z^*, d_N w_Z⟩` and the
   alternating tree expansion `(-1)^j ⟨w_Z^*, p ∘ T_{a₀} ∘ h ∘ ⋯ ∘ h ∘ T_{aⱼ} ∘ i (w_Z)⟩`.
3. **Homotopy-transferred module identities** (`DifferentialGraded.bvEffectiveT1`,
   `DifferentialGraded.bvEffectiveT2`, `DifferentialGraded.bvEffectiveT1_comm_dN`,
   `DifferentialGraded.dN_comp_bvEffectiveT2_add_comp_dN`): verifies the induced arity-1 chain map
   and arity-2 homotopy equations when `T_a` commutes with `d_M`.

## Main declarations

- `DifferentialGraded.lagrangianSubspace`, `DifferentialGraded.lagrangianSubspace_eq_ker_inf_ker`,
  `DifferentialGraded.dualLagrangianSubspace`.
- `DifferentialGraded.bvQuadCriticalAux`, `DifferentialGraded.existsUnique_bvQuadCritical`,
  `DifferentialGraded.bvQuadCriticalDualAux`,
  `DifferentialGraded.existsUnique_bvQuadCriticalDual`,
  `DifferentialGraded.bvQuadAction_at_critical`.
- `DifferentialGraded.bvContractionLTensor`, `DifferentialGraded.bvTreeOp`,
  `DifferentialGraded.bvInducedEffectiveAction`, `DifferentialGraded.bvInducedEffectiveAction_eq`,
  `DifferentialGraded.bvEffectiveT1`, `DifferentialGraded.bvEffectiveT2`,
  `DifferentialGraded.bvEffectiveT1_comm_dN`,
  `DifferentialGraded.dN_comp_bvEffectiveT2_add_comp_dN`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

namespace DifferentialGraded

open TauCeti Superalgebra

section LagrangianElimination

section RingCase

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- Gauge-fixing Lagrangian subspace `im h ⊆ M` of a special contraction `c`. -/
def lagrangianSubspace (c : LinearSpecialContraction dM dN) : Submodule R M :=
  LinearMap.range c.homotopy

theorem lagrangianSubspace_def (c : LinearSpecialContraction dM dN) :
    lagrangianSubspace c = LinearMap.range c.homotopy := rfl

/-- For a special contraction, `range c.homotopy = ker c.proj ⊓ ker c.homotopy`. -/
theorem lagrangianSubspace_eq_ker_inf_ker (c : LinearSpecialContraction dM dN) :
    lagrangianSubspace c = LinearMap.ker c.proj ⊓ LinearMap.ker c.homotopy := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨c.proj_homotopy_apply y, c.homotopy_homotopy_apply y⟩
  · rintro x ⟨hp, hh⟩
    refine ⟨dM x, ?_⟩
    have hip := c.incl_proj_apply x
    rw [hp, map_zero, hh, map_zero, sub_zero] at hip
    exact (sub_eq_zero.mp hip.symm).symm

@[simp, grind =]
theorem mem_lagrangianSubspace_iff (c : LinearSpecialContraction dM dN) {x : M} :
    x ∈ lagrangianSubspace c ↔ c.proj x = 0 ∧ c.homotopy x = 0 := by
  rw [lagrangianSubspace_eq_ker_inf_ker, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]

theorem homotopy_mem_lagrangianSubspace (c : LinearSpecialContraction dM dN) (x : M) :
    c.homotopy x ∈ lagrangianSubspace c :=
  ⟨x, rfl⟩

/-- Explicit geometric-series critical-point candidate
`w_A = - ∑_{j < k} (- h ∘ A)^j (h (A (i w_Z)))` in `lagrangianSubspace c`. -/
def bvQuadCriticalAux (c : LinearSpecialContraction dM dN) (A : Module.End R M) (k : ℕ)
    (wZ : N) : M :=
  - ∑ j ∈ Finset.range k, ((-(c.homotopy ∘ₗ A)) ^ j) (c.homotopy (A (c.incl wZ)))

theorem bvQuadCriticalAux_def (c : LinearSpecialContraction dM dN) (A : Module.End R M) (k : ℕ)
    (wZ : N) :
    bvQuadCriticalAux c A k wZ =
      - ∑ j ∈ Finset.range k, ((-(c.homotopy ∘ₗ A)) ^ j) (c.homotopy (A (c.incl wZ))) := rfl

@[simp, grind =]
theorem bvQuadCriticalAux_zero_pert (c : LinearSpecialContraction dM dN) (k : ℕ) (wZ : N) :
    bvQuadCriticalAux c 0 k wZ = 0 := by
  simp [bvQuadCriticalAux_def]

private lemma neg_homotopy_comp_pow_mem (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    (j : ℕ) {v : M} (hv : v ∈ lagrangianSubspace c) :
    ((-(c.homotopy ∘ₗ A)) ^ j) v ∈ lagrangianSubspace c := by
  induction j with
  | zero => simpa using hv
  | succ j _ =>
    rw [pow_succ']
    change -(c.homotopy (A (((-(c.homotopy ∘ₗ A)) ^ j) v))) ∈ lagrangianSubspace c
    exact neg_mem (homotopy_mem_lagrangianSubspace c _)

theorem bvQuadCriticalAux_mem (c : LinearSpecialContraction dM dN) (A : Module.End R M) (k : ℕ)
    (wZ : N) : bvQuadCriticalAux c A k wZ ∈ lagrangianSubspace c :=
  neg_mem (Submodule.sum_mem _ fun j _ ↦
    neg_homotopy_comp_pow_mem c A j (homotopy_mem_lagrangianSubspace c _))

private lemma neg_comp_pow_eq_zero {V : Type*} [AddCommGroup V] [Module R V]
    {T : Module.End R V} {k : ℕ} (hT : T ^ k = 0) : (-T) ^ k = 0 := by
  rw [neg_pow, hT, mul_zero]

private lemma sum_neg_pow_cancel {V : Type*} [AddCommGroup V] [Module R V]
    (T : Module.End R V) (k : ℕ) (x : V) :
    ∑ j ∈ Finset.range k, ((-T) ^ j) (((1 : Module.End R V) + T) x) = x - ((-T) ^ k) x := by
  have hstep : ∀ j : ℕ,
      ((-T) ^ j) (((1 : Module.End R V) + T) x) = ((-T) ^ j) x - ((-T) ^ (j + 1)) x :=
    fun j ↦ by
      rw [LinearMap.add_apply, one_apply_eq_self, map_add, pow_succ]
      change ((-T) ^ j) x + ((-T) ^ j) (T x) = ((-T) ^ j) x - ((-T) ^ j) (-T x)
      rw [map_neg, sub_neg_eq_add]
  simp_rw [hstep, Finset.sum_range_sub' (fun j ↦ ((-T) ^ j) x) k]
  simp

private lemma neg_pow_add_comm {V : Type*} [AddCommGroup V] [Module R V]
    (T : Module.End R V) (j : ℕ) (x : V) :
    ((1 : Module.End R V) + T) (((-T) ^ j) x) = ((-T) ^ j) (((1 : Module.End R V) + T) x) := by
  have hcomm : T (((-T) ^ j) x) = ((-T) ^ j) (T x) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      change T (-(T (((-T) ^ j) x))) = -(T (((-T) ^ j) (T x)))
      rw [map_neg, ih]
  simp only [LinearMap.add_apply, one_apply_eq_self, map_add, hcomm]

private lemma homotopy_add_comp_incl_eq (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    (wZ : N) {wA : M} (hwA : wA ∈ lagrangianSubspace c) :
    c.homotopy ((dM + A) (c.incl wZ + wA)) =
      ((1 : Module.End R M) + c.homotopy ∘ₗ A) wA + c.homotopy (A (c.incl wZ)) := by
  obtain ⟨y, rfl⟩ := hwA
  simp only [LinearMap.add_apply, map_add, one_apply_eq_self, LinearMap.comp_apply,
    c.dM_incl_apply, c.homotopy_incl_apply, zero_add, c.homotopy_dM_homotopy_apply]
  abel

/-- `bvQuadCriticalAux` solves the gauge-projected Euler--Lagrange equation
`h ((dM + A) (i wZ + wA)) = 0` when `(h ∘ A)^k = 0`. -/
theorem bvQuadCriticalAux_homotopy_eq (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    {k : ℕ} (hA : (c.homotopy ∘ₗ A) ^ k = 0) (wZ : N) :
    c.homotopy ((dM + A) (c.incl wZ + bvQuadCriticalAux c A k wZ)) = 0 := by
  rw [homotopy_add_comp_incl_eq c A wZ (bvQuadCriticalAux_mem c A k wZ), bvQuadCriticalAux_def,
    map_neg, map_sum]
  simp_rw [neg_pow_add_comm]
  rw [sum_neg_pow_cancel, neg_comp_pow_eq_zero hA, LinearMap.zero_apply, sub_zero, neg_add_cancel]

/-- Any `wA ∈ lagrangianSubspace c` solving `h ((dM + A) (i wZ + wA)) = 0` equals
`bvQuadCriticalAux c A k wZ` when `(h ∘ A)^k = 0`. -/
theorem bvQuadCritical_unique (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    {k : ℕ} (hA : (c.homotopy ∘ₗ A) ^ k = 0) (wZ : N) {wA : M}
    (hwA : wA ∈ lagrangianSubspace c)
    (heq : c.homotopy ((dM + A) (c.incl wZ + wA)) = 0) :
    wA = bvQuadCriticalAux c A k wZ := by
  rw [homotopy_add_comp_incl_eq c A wZ hwA, add_eq_zero_iff_eq_neg] at heq
  have hsum := congrArg (fun u ↦ ∑ j ∈ Finset.range k, ((-(c.homotopy ∘ₗ A)) ^ j) u) heq
  rw [sum_neg_pow_cancel, neg_comp_pow_eq_zero hA, LinearMap.zero_apply, sub_zero] at hsum
  simp_rw [map_neg, Finset.sum_neg_distrib] at hsum
  exact hsum

end RingCase

section CommRingCase

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- Dual gauge-fixing Lagrangian subspace `im h^* ⊆ Module.Dual R M`. -/
def dualLagrangianSubspace (c : LinearSpecialContraction dM dN) :
    Submodule R (Module.Dual R M) :=
  lagrangianSubspace c.dual

theorem dualLagrangianSubspace_def (c : LinearSpecialContraction dM dN) :
    dualLagrangianSubspace c = lagrangianSubspace c.dual := rfl

@[simp, grind =]
theorem mem_dualLagrangianSubspace_iff (c : LinearSpecialContraction dM dN)
    {φ : Module.Dual R M} :
    φ ∈ dualLagrangianSubspace c ↔ c.dual.proj φ = 0 ∧ c.dual.homotopy φ = 0 :=
  mem_lagrangianSubspace_iff c.dual

/-- **Unique critical-point solution in `M_A`** for the quadratic BV Euler--Lagrange equation over
any free `R`-module `M` when `(h ∘ A)^k = 0`. -/
theorem existsUnique_bvQuadCritical [Module.Free R M] (c : LinearSpecialContraction dM dN)
    (A : Module.End R M) {k : ℕ} (hA : (c.homotopy ∘ₗ A) ^ k = 0) (wZ : N) :
    ∃! wA : ↥(lagrangianSubspace c),
      ∀ φ ∈ dualLagrangianSubspace c, φ ((dM + A) (c.incl wZ + wA.1)) = 0 := by
  refine ⟨⟨bvQuadCriticalAux c A k wZ, bvQuadCriticalAux_mem c A k wZ⟩, fun φ hφ ↦ ?_, ?_⟩
  · obtain ⟨ψ, rfl⟩ := hφ
    rw [LinearSpecialContraction.dual_homotopy, LinearMap.dualMap_apply,
      bvQuadCriticalAux_homotopy_eq c A hA wZ, map_zero]
  · rintro ⟨wA, hwA⟩ hstat
    refine Subtype.ext (bvQuadCritical_unique c A hA wZ hwA ?_)
    let b := Module.Free.chooseBasis R M
    refine b.repr.injective <| Finsupp.ext fun i ↦ ?_
    have hcoord := hstat (c.dual.homotopy (b.coord i)) ⟨b.coord i, rfl⟩
    rw [LinearSpecialContraction.dual_homotopy, LinearMap.dualMap_apply] at hcoord
    simpa [Module.Basis.coord_apply] using hcoord

/-- Dual critical-point candidate `w_A^*` in `dualLagrangianSubspace c`. -/
def bvQuadCriticalDualAux (c : LinearSpecialContraction dM dN) (A : Module.End R M) (k : ℕ)
    (wZStar : Module.Dual R N) : Module.Dual R M :=
  bvQuadCriticalAux c.dual A.dualMap (k + 1) wZStar

theorem bvQuadCriticalDualAux_def (c : LinearSpecialContraction dM dN) (A : Module.End R M) (k : ℕ)
    (wZStar : Module.Dual R N) :
    bvQuadCriticalDualAux c A k wZStar = bvQuadCriticalAux c.dual A.dualMap (k + 1) wZStar := rfl

theorem bvQuadCriticalDualAux_mem (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    (k : ℕ) (wZStar : Module.Dual R N) :
    bvQuadCriticalDualAux c A k wZStar ∈ dualLagrangianSubspace c :=
  bvQuadCriticalAux_mem c.dual A.dualMap (k + 1) wZStar

private lemma dual_homotopy_comp_dual_pow_succ (c : LinearSpecialContraction dM dN)
    (A : Module.End R M) {k : ℕ} (hA : (c.homotopy ∘ₗ A) ^ k = 0) :
    (c.dual.homotopy ∘ₗ A.dualMap) ^ (k + 1) = 0 := by
  have hshift : ∀ n : ℕ,
      (A ∘ₗ c.homotopy) ^ (n + 1) = A ∘ₗ ((c.homotopy ∘ₗ A) ^ n) ∘ₗ c.homotopy := fun n ↦ by
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n ih =>
      rw [pow_succ', ih, pow_succ']
      rfl
  have hdualPow : ∀ (T : Module.End R M) (n : ℕ), (T ^ n).dualMap = T.dualMap ^ n := fun T n ↦ by
    induction n with
    | zero => ext φ x; simp
    | succ n ih =>
      rw [pow_succ', pow_succ, show (T * T ^ n).dualMap = (T ^ n).dualMap ∘ₗ T.dualMap from
        (LinearMap.dualMap_comp_dualMap (T ^ n) T).symm, ih]
      rfl
  have h0 : (A ∘ₗ c.homotopy) ^ (k + 1) = 0 := by rw [hshift k, hA]; simp
  have hd : ((A ∘ₗ c.homotopy) ^ (k + 1)).dualMap = 0 := by
    rw [h0]
    ext φ x
    simp
  rw [hdualPow, ← LinearMap.dualMap_comp_dualMap, ← LinearSpecialContraction.dual_homotopy] at hd
  exact hd

/-- **Unique dual critical-point solution in `dualLagrangianSubspace c`** when
`(h ∘ A)^k = 0`. -/
theorem existsUnique_bvQuadCriticalDual (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    {k : ℕ} (hA : (c.homotopy ∘ₗ A) ^ k = 0) (wZStar : Module.Dual R N) :
    ∃! wAStar : ↥(dualLagrangianSubspace c),
      ∀ v ∈ lagrangianSubspace c, (c.proj.dualMap wZStar + wAStar.1) ((dM + A) v) = 0 := by
  have hAd := dual_homotopy_comp_dual_pow_succ c A hA
  refine ⟨⟨bvQuadCriticalDualAux c A k wZStar, bvQuadCriticalDualAux_mem c A k wZStar⟩,
    fun v hv ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hv
    have h0 := bvQuadCriticalAux_homotopy_eq c.dual A.dualMap hAd wZStar
    have h0y := LinearMap.congr_fun h0 y
    simp only [LinearSpecialContraction.dual_homotopy, LinearSpecialContraction.dual_incl,
      LinearMap.dualMap_apply, LinearMap.add_apply, map_add, LinearMap.zero_apply] at h0y ⊢
    rw [← bvQuadCriticalDualAux_def] at h0y
    linear_combination h0y
  · rintro ⟨wAStar, hwAStar⟩ hstat
    refine Subtype.ext (bvQuadCritical_unique c.dual A.dualMap hAd wZStar hwAStar ?_)
    refine LinearMap.ext fun y ↦ ?_
    have hy := hstat (c.homotopy y) ⟨y, rfl⟩
    simp only [LinearSpecialContraction.dual_homotopy, LinearSpecialContraction.dual_incl,
      LinearMap.dualMap_apply, LinearMap.add_apply, map_add, LinearMap.zero_apply] at hy ⊢
    linear_combination hy

private lemma neg_pow_apply {V : Type*} [AddCommGroup V] [Module R V]
    (T : Module.End R V) (j : ℕ) (x : V) : ((-T) ^ j) x = (-1 : ℤ) ^ j • (T ^ j) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    change ((-T) ^ j) (-T x) = ((-1 : ℤ) ^ j * -1) • (T ^ j) (T x)
    rw [map_neg, ih, ← neg_zsmul, mul_neg_one]

/-- **Saddle-point evaluation of the quadratic action** at `wA = bvQuadCriticalAux c A k wZ` and
any `wAStar ∈ dualLagrangianSubspace c` (in particular the dual critical point):
`⟨w_Z^* ∘ p + w_A^*, (d_M + A)(i w_Z + w_A)⟩ =`
`⟨w_Z^*, d_N w_Z + ∑_{j ≤ k} (-1)^j p A (h A)^j i w_Z⟩`. -/
theorem bvQuadAction_at_critical (c : LinearSpecialContraction dM dN) (A : Module.End R M)
    {k : ℕ} (hA : (c.homotopy ∘ₗ A) ^ k = 0) (wZStar : Module.Dual R N)
    {wAStar : Module.Dual R M} (hwAStar : wAStar ∈ dualLagrangianSubspace c) (wZ : N) :
    (c.proj.dualMap wZStar + wAStar) ((dM + A) (c.incl wZ + bvQuadCriticalAux c A k wZ)) =
      wZStar (dN wZ + ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j • c.proj ((A ∘ₗ (c.homotopy ∘ₗ A) ^ j) (c.incl wZ))) := by
  have hvan : wAStar ((dM + A) (c.incl wZ + bvQuadCriticalAux c A k wZ)) = 0 := by
    obtain ⟨ξ, rfl⟩ := hwAStar
    rw [LinearSpecialContraction.dual_homotopy, LinearMap.dualMap_apply,
      bvQuadCriticalAux_homotopy_eq c A hA wZ, map_zero]
  rw [LinearMap.add_apply, hvan, add_zero, LinearMap.dualMap_apply]
  have hdM : c.proj (dM (c.incl wZ + bvQuadCriticalAux c A k wZ)) = dN wZ := by
    have hp0 : c.proj (bvQuadCriticalAux c A k wZ) = 0 :=
      (mem_lagrangianSubspace_iff c).mp (bvQuadCriticalAux_mem c A k wZ) |>.1
    rw [map_add, map_add, c.proj_dM_apply, c.proj_dM_apply, c.proj_incl_apply, hp0, map_zero,
      add_zero]
  have hAeq : c.proj (A (c.incl wZ + bvQuadCriticalAux c A k wZ)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j • c.proj ((A ∘ₗ (c.homotopy ∘ₗ A) ^ j) (c.incl wZ)) := by
    rw [map_add, map_add, bvQuadCriticalAux_def, map_neg, map_neg, map_sum, map_sum,
      ← Finset.sum_neg_distrib]
    conv_rhs =>
      rw [Finset.sum_range_succ', pow_zero, one_zsmul, pow_zero, Module.End.one_eq_id,
        LinearMap.comp_id]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow_apply, map_zsmul, map_zsmul, ← neg_zsmul, pow_succ (-1 : ℤ) j, mul_neg_one,
      pow_succ]
    rfl
  rw [LinearMap.add_apply, map_add, hdM, hAeq]

end CommRingCase

end LagrangianElimination

/-! ### 2. Tensor lift to `BVAlgebra R ν₀ ν₁` and induced effective action -/

section BVInducedEffective

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- Left tensor lift `LinearSpecialContraction (dM.lTensor B) (dN.lTensor B)` of a special
contraction `c` to `B ⊗[R] M` and `B ⊗[R] N`. -/
def bvContractionLTensor (c : LinearSpecialContraction dM dN)
    (B : Type*) [AddCommGroup B] [Module R B] :
    LinearSpecialContraction (dM.lTensor B) (dN.lTensor B) where
  incl := c.incl.lTensor B
  proj := c.proj.lTensor B
  homotopy := c.homotopy.lTensor B
  dM_comp_incl := by rw [← LinearMap.lTensor_comp, c.dM_comp_incl, LinearMap.lTensor_comp]
  proj_comp_dM := by rw [← LinearMap.lTensor_comp, c.proj_comp_dM, LinearMap.lTensor_comp]
  proj_comp_incl := by rw [← LinearMap.lTensor_comp, c.proj_comp_incl, LinearMap.lTensor_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_add,
      c.dM_comp_homotopy_add_homotopy_comp_dM, LinearMap.lTensor_sub, LinearMap.lTensor_id,
      LinearMap.lTensor_comp]
  homotopy_comp_incl := by
    rw [← LinearMap.lTensor_comp, c.homotopy_comp_incl, LinearMap.lTensor_zero]
  proj_comp_homotopy := by
    rw [← LinearMap.lTensor_comp, c.proj_comp_homotopy, LinearMap.lTensor_zero]
  homotopy_comp_homotopy := by
    rw [← LinearMap.lTensor_comp, c.homotopy_comp_homotopy, LinearMap.lTensor_zero]

/-- Product `c^{a₀} ⋯ c^{a_{m-1}}` of odd coordinates in `BVAlgebra R ν₀ ν₁`. -/
noncomputable def bvOddMonomial {ν₀ ν₁ : Type*} {m : ℕ} (a : Fin m → ν₁) : BVAlgebra R ν₀ ν₁ :=
  (List.ofFn fun k ↦ bvOddField (a k)).prod

theorem bvOddMonomial_def {ν₀ ν₁ : Type*} {m : ℕ} (a : Fin m → ν₁) :
    bvOddMonomial (R := R) (ν₀ := ν₀) a = (List.ofFn fun k ↦ bvOddField (a k)).prod := rfl

@[simp, grind =]
theorem bvOddMonomial_zero {ν₀ ν₁ : Type*} (a : Fin 0 → ν₁) :
    bvOddMonomial (R := R) (ν₀ := ν₀) a = 1 := by
  simp [bvOddMonomial_def]

@[simp, grind =]
theorem bvOddMonomial_succ {ν₀ ν₁ : Type*} {m : ℕ} (a : Fin (m + 1) → ν₁) :
    bvOddMonomial (R := R) (ν₀ := ν₀) a =
      bvOddField (a 0) * bvOddMonomial (Fin.tail a) := by
  rw [bvOddMonomial_def, List.ofFn_succ, List.prod_cons, bvOddMonomial_def]; rfl

private lemma list_prod_bvOddField_eq_mul_of_mem {ν₀ ν₁ : Type*} (x : ν₁) :
    ∀ l : List ν₁, x ∈ l → ∃ r : BVAlgebra R ν₀ ν₁,
      (l.map fun a ↦ bvOddField (R := R) (ι₀ := ν₀) a).prod = bvOddField x * r
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨(ys.map fun a ↦ bvOddField a).prod, rfl⟩
    · obtain ⟨r, hr⟩ := list_prod_bvOddField_eq_mul_of_mem x ys hmem
      refine ⟨-(bvOddField y * r), ?_⟩
      rw [List.map_cons, List.prod_cons, hr, ← mul_assoc,
        odd_mul_odd_comm (bvOddField_mem_one (R := R) (ι₀ := ν₀) y)
          (bvOddField_mem_one (R := R) (ι₀ := ν₀) x),
        neg_mul, mul_neg, mul_assoc]

private lemma list_prod_bvOddField_eq_zero_of_not_nodup {ν₀ ν₁ : Type*} :
    ∀ l : List ν₁, ¬ l.Nodup → (l.map fun a ↦ bvOddField (R := R) (ι₀ := ν₀) a).prod = 0
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    push Not at h
    rcases by_cases (p := x ∈ xs) Or.inl Or.inr with hx | hx
    · obtain ⟨r, hr⟩ := list_prod_bvOddField_eq_mul_of_mem (R := R) (ν₀ := ν₀) x xs hx
      rw [List.map_cons, List.prod_cons, hr, ← mul_assoc, ← sq, bvOddField_sq, zero_mul]
    · rw [List.map_cons, List.prod_cons,
        list_prod_bvOddField_eq_zero_of_not_nodup xs (h hx), mul_zero]

theorem bvOddMonomial_eq_zero_of_card_lt {ν₀ ν₁ : Type*} [Fintype ν₁] {m : ℕ}
    (hm : Fintype.card ν₁ < m) (a : Fin m → ν₁) :
    bvOddMonomial (R := R) (ν₀ := ν₀) a = 0 := by
  have hnot : ¬ (List.ofFn a).Nodup := by
    intro hnod
    have hinj : Function.Injective a := (List.nodup_ofFn).mp hnod
    have hle := Fintype.card_le_of_injective a hinj
    simp only [Fintype.card_fin] at hle
    exact (Nat.not_le_of_gt hm) hle
  rw [bvOddMonomial_def, show (List.ofFn fun k ↦ bvOddField (R := R) (ι₀ := ν₀) (a k)) =
    (List.ofFn a).map (fun x ↦ bvOddField (R := R) (ι₀ := ν₀) x) from by
      rw [List.map_ofFn]; rfl]
  exact list_prod_bvOddField_eq_zero_of_not_nodup (List.ofFn a) hnot

/-- Left-multiplication perturbation `∑_a c^a ⊗ T_a` on `BVAlgebra R ν₀ ν₁ ⊗[R] M`. -/
noncomputable def bvLiftPerturbation (ν₀ : Type*) {ν₁ : Type*} [Fintype ν₁]
    (T : ν₁ → Module.End R M) : Module.End R (BVAlgebra R ν₀ ν₁ ⊗[R] M) :=
  ∑ a : ν₁, (LinearMap.mulLeft R (bvOddField (R := R) (ι₀ := ν₀) a)).rTensor M ∘ₗ
    (T a).lTensor (BVAlgebra R ν₀ ν₁)

theorem bvLiftPerturbation_tmul (ν₀ : Type*) {ν₁ : Type*} [Fintype ν₁]
    (T : ν₁ → Module.End R M) (b : BVAlgebra R ν₀ ν₁) (m : M) :
    bvLiftPerturbation (R := R) ν₀ T (b ⊗ₜ[R] m) =
      ∑ a : ν₁, (bvOddField a * b) ⊗ₜ[R] T a m := by
  simp [bvLiftPerturbation, LinearMap.sum_apply]

/-- Unalternatized tree operator `T_{a₀} ∘ h ∘ T_{a₁} ∘ ⋯ ∘ h ∘ T_{a_j}` on `M`. -/
def bvTreeOp (c : LinearSpecialContraction dM dN) {ν₁ : Type*} (T : ν₁ → Module.End R M) :
    ∀ j : ℕ, (Fin (j + 1) → ν₁) → Module.End R M
  | 0, a => T (a 0)
  | j + 1, a => T (a 0) ∘ₗ c.homotopy ∘ₗ bvTreeOp c T j (Fin.tail a)

@[simp, grind =]
theorem bvTreeOp_zero (c : LinearSpecialContraction dM dN) {ν₁ : Type*} (T : ν₁ → Module.End R M)
    (a : Fin 1 → ν₁) : bvTreeOp c T 0 a = T (a 0) := rfl

@[simp, grind =]
theorem bvTreeOp_succ (c : LinearSpecialContraction dM dN) {ν₁ : Type*} (T : ν₁ → Module.End R M)
    (j : ℕ) (a : Fin (j + 2) → ν₁) :
    bvTreeOp c T (j + 1) a = T (a 0) ∘ₗ c.homotopy ∘ₗ bvTreeOp c T j (Fin.tail a) := rfl

private lemma finSuccEquiv_sum {ν₁ V : Type*} [AddCommMonoid V] [Fintype ν₁] (j : ℕ)
    (g : (Fin (j + 2) → ν₁) → V) :
    (∑ a' : Fin (j + 1) → ν₁, ∑ a₀ : ν₁, g (Fin.cons a₀ a')) = ∑ a : Fin (j + 2) → ν₁, g a := by
  let e : (ν₁ × (Fin (j + 1) → ν₁)) ≃ (Fin (j + 2) → ν₁) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun a ↦ (a 0, Fin.tail a)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun a ↦ Fin.cons_self_tail a }
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma bvLiftPerturbation_comp_pow_tmul (ν₀ : Type*) {ν₁ : Type*} [Fintype ν₁]
    (c : LinearSpecialContraction dM dN) (T : ν₁ → Module.End R M) (j : ℕ)
    (b : BVAlgebra R ν₀ ν₁) (m : M) :
    (bvLiftPerturbation (R := R) ν₀ T ∘ₗ
        ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy ∘ₗ
          bvLiftPerturbation ν₀ T) ^ j)
        (b ⊗ₜ[R] m) =
      ∑ a : Fin (j + 1) → ν₁, (bvOddMonomial a * b) ⊗ₜ[R] bvTreeOp c T j a m := by
  induction j generalizing b m with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, bvLiftPerturbation_tmul]
    let e : ν₁ ≃ (Fin 1 → ν₁) :=
      { toFun := fun a₀ _ ↦ a₀
        invFun := fun a ↦ a 0
        left_inv := fun _ ↦ rfl
        right_inv := fun a ↦ funext fun k ↦ by fin_cases k; rfl }
    refine Fintype.sum_equiv e _ _ fun a₀ ↦ ?_
    simp [e, bvOddMonomial_succ]
  | succ j ih =>
    rw [pow_succ']
    change (bvLiftPerturbation (R := R) ν₀ T ∘ₗ
        (bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy)
      ((bvLiftPerturbation (R := R) ν₀ T ∘ₗ
        ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy ∘ₗ
          bvLiftPerturbation ν₀ T) ^ j)
        (b ⊗ₜ[R] m)) = _
    rw [ih b m, map_sum]
    have hstep : ∀ a' : Fin (j + 1) → ν₁,
        (bvLiftPerturbation (R := R) ν₀ T ∘ₗ
            (bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy)
          ((bvOddMonomial a' * b) ⊗ₜ[R] bvTreeOp c T j a' m) =
        ∑ a₀ : ν₁, (bvOddMonomial (Fin.cons a₀ a') * b) ⊗ₜ[R]
          bvTreeOp c T (j + 1) (Fin.cons a₀ a') m := fun a' ↦ by
      change bvLiftPerturbation (R := R) ν₀ T
        ((bvOddMonomial a' * b) ⊗ₜ[R] c.homotopy (bvTreeOp c T j a' m)) = _
      rw [bvLiftPerturbation_tmul]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      simp [bvOddMonomial_succ, mul_assoc]
    simp_rw [hstep]
    exact finSuccEquiv_sum (ν₁ := ν₁) (V := BVAlgebra R ν₀ ν₁ ⊗[R] M) j
      (fun a ↦ (bvOddMonomial (R := R) (ν₀ := ν₀) a * b) ⊗ₜ[R] bvTreeOp c T (j + 1) a m)

/-- The lifted perturbation `h ∘ A` on `BVAlgebra R ν₀ ν₁ ⊗[R] M` is nilpotent of index at most
`Fintype.card ν₁ + 1`. -/
theorem lifted_homotopy_comp_pert_pow_eq_zero (ν₀ : Type*) {ν₁ : Type*} [Fintype ν₁]
    (c : LinearSpecialContraction dM dN) (T : ν₁ → Module.End R M) :
    ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy ∘ₗ
        bvLiftPerturbation (R := R) ν₀ T) ^
        (Fintype.card ν₁ + 1) = 0 := by
  refine TensorProduct.ext' fun b m ↦ ?_
  rw [pow_succ']
  change (bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy
    ((bvLiftPerturbation (R := R) ν₀ T ∘ₗ
      ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy ∘ₗ
        bvLiftPerturbation ν₀ T) ^
        Fintype.card ν₁) (b ⊗ₜ[R] m)) = 0
  rw [bvLiftPerturbation_comp_pow_tmul ν₀ (ν₁ := ν₁) c T (Fintype.card ν₁) b m, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [bvOddMonomial_eq_zero_of_card_lt (Nat.lt_succ_self _), zero_mul, TensorProduct.zero_tmul,
    map_zero]

/-- **Induced semiclassical effective action** in `BVAlgebra R ν₀ ν₁` obtained by evaluating the
lifted quadratic BV action at its unique critical point `bvQuadCriticalAux`. -/
noncomputable def bvInducedEffectiveAction {ν₀ ν₁ : Type*} [Fintype ν₁]
    (c : LinearSpecialContraction dM dN) (T : ν₁ → Module.End R M)
    (wZStar : Module.Dual R N) (wZ : N) : BVAlgebra R ν₀ ν₁ :=
  ((TensorProduct.rid R (BVAlgebra R ν₀ ν₁)).toLinearMap ∘ₗ
      wZStar.lTensor (BVAlgebra R ν₀ ν₁))
    ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).proj
      ((dM.lTensor (BVAlgebra R ν₀ ν₁) + bvLiftPerturbation ν₀ T)
        (1 ⊗ₜ[R] c.incl wZ + bvQuadCriticalAux (bvContractionLTensor c (BVAlgebra R ν₀ ν₁))
          (bvLiftPerturbation ν₀ T) (Fintype.card ν₁ + 1) (1 ⊗ₜ[R] wZ))))

/-- Exact alternating tree expansion of `bvInducedEffectiveAction`:
`⟨w_Z^*, d_N w_Z⟩ + ∑_{j < |ν₁|} (-1)^j ∑_{a₀,…,aⱼ} ⟨w_Z^*, p T_{a₀} h ⋯ h T_{aⱼ} i w_Z⟩`
`c^{a₀}⋯c^{aⱼ}`. -/
theorem bvInducedEffectiveAction_eq {ν₀ ν₁ : Type*} [Fintype ν₁]
    (c : LinearSpecialContraction dM dN) (T : ν₁ → Module.End R M)
    (wZStar : Module.Dual R N) (wZ : N) :
    bvInducedEffectiveAction (ν₀ := ν₀) c T wZStar wZ =
      wZStar (dN wZ) • (1 : BVAlgebra R ν₀ ν₁) +
        ∑ j ∈ Finset.range (Fintype.card ν₁ + 1), (-1 : ℤ) ^ j •
          ∑ a : Fin (j + 1) → ν₁,
            wZStar (c.proj (bvTreeOp c T j a (c.incl wZ))) • bvOddMonomial a := by
  let B := BVAlgebra R ν₀ ν₁
  let cB := bvContractionLTensor c B
  let A := bvLiftPerturbation (R := R) ν₀ T
  have hcomp : ∀ j : ℕ, cB.proj ((A ∘ₗ (cB.homotopy ∘ₗ A) ^ j) (cB.incl (1 ⊗ₜ[R] wZ))) =
      ∑ a : Fin (j + 1) → ν₁, bvOddMonomial a ⊗ₜ[R] c.proj (bvTreeOp c T j a (c.incl wZ)) :=
    fun j ↦ by
      have h1 := bvLiftPerturbation_comp_pow_tmul ν₀ (ν₁ := ν₁) c T j (1 : B) (c.incl wZ)
      simp only [mul_one] at h1
      change cB.proj ((A ∘ₗ (cB.homotopy ∘ₗ A) ^ j) (1 ⊗ₜ[R] c.incl wZ)) = _
      rw [h1, map_sum]
      rfl
  let eval : B ⊗[R] N →ₗ[R] B :=
    (TensorProduct.rid R B).toLinearMap ∘ₗ wZStar.lTensor B
  have heval_tmul : ∀ (b : B) (n : N), eval (b ⊗ₜ[R] n) = wZStar n • b := fun b n ↦ by
    simp [eval, Algebra.smul_def]
  change eval (cB.proj ((dM.lTensor B + A) (1 ⊗ₜ[R] c.incl wZ + bvQuadCriticalAux cB A _ _))) = _
  have hp0 : cB.proj (bvQuadCriticalAux cB A (Fintype.card ν₁ + 1) (1 ⊗ₜ[R] wZ)) = 0 :=
    (mem_lagrangianSubspace_iff cB).mp (bvQuadCriticalAux_mem cB A _ _) |>.1
  have hdM : cB.proj (dM.lTensor B (1 ⊗ₜ[R] c.incl wZ +
      bvQuadCriticalAux cB A (Fintype.card ν₁ + 1) (1 ⊗ₜ[R] wZ))) = 1 ⊗ₜ[R] dN wZ := by
    rw [map_add, map_add, cB.proj_dM_apply, cB.proj_dM_apply, hp0, map_zero, add_zero]
    change (dN.lTensor B) (cB.proj (cB.incl (1 ⊗ₜ[R] wZ))) = _
    rw [cB.proj_incl_apply]
    rfl
  have hAeq : cB.proj (A (1 ⊗ₜ[R] c.incl wZ +
      bvQuadCriticalAux cB A (Fintype.card ν₁ + 1) (1 ⊗ₜ[R] wZ))) =
      ∑ j ∈ Finset.range (Fintype.card ν₁ + 1 + 1),
        (-1 : ℤ) ^ j • cB.proj ((A ∘ₗ (cB.homotopy ∘ₗ A) ^ j) (cB.incl (1 ⊗ₜ[R] wZ))) := by
    rw [map_add, map_add, bvQuadCriticalAux_def, map_neg, map_neg, map_sum, map_sum,
      ← Finset.sum_neg_distrib]
    conv_rhs =>
      rw [Finset.sum_range_succ', pow_zero, one_zsmul, pow_zero, Module.End.one_eq_id,
        LinearMap.comp_id]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow_apply, map_zsmul, map_zsmul, ← neg_zsmul, pow_succ (-1 : ℤ) j, mul_neg_one,
      pow_succ]
    rfl
  rw [LinearMap.add_apply, map_add, hdM, hAeq, map_add, map_sum, heval_tmul]
  simp_rw [map_zsmul, hcomp, map_sum, heval_tmul]
  rw [Finset.sum_range_succ]
  have hvan : ∑ a : Fin (Fintype.card ν₁ + 1 + 1) → ν₁,
      wZStar (c.proj (bvTreeOp c T (Fintype.card ν₁ + 1) a (c.incl wZ))) •
        bvOddMonomial (R := R) (ν₀ := ν₀) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [bvOddMonomial_eq_zero_of_card_lt (by omega) a, smul_zero]
  rw [hvan, zsmul_zero, add_zero]

end BVInducedEffective

/-! ### 3. Homotopy-transferred effective Lie-module relations -/

section HomotopyTransferCoeffs

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- Induced arity-1 effective operator `p ∘ T_a ∘ i` on `N`. -/
def bvEffectiveT1 (c : LinearSpecialContraction dM dN) {ν₁ : Type*} (T : ν₁ → Module.End R M)
    (a : ν₁) : Module.End R N :=
  c.proj ∘ₗ T a ∘ₗ c.incl

/-- Induced arity-2 antisymmetrized tree operator `p ∘ T_a ∘ h ∘ T_b ∘ i - (a ↔ b)` on `N`. -/
def bvEffectiveT2 (c : LinearSpecialContraction dM dN) {ν₁ : Type*} (T : ν₁ → Module.End R M)
    (a b : ν₁) : Module.End R N :=
  c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl -
    c.proj ∘ₗ T b ∘ₗ c.homotopy ∘ₗ T a ∘ₗ c.incl

theorem bvEffectiveT1_comm_dN (c : LinearSpecialContraction dM dN) {ν₁ : Type*}
    (T : ν₁ → Module.End R M) {a : ν₁} (hT : dM ∘ₗ T a = T a ∘ₗ dM) :
    dN ∘ₗ bvEffectiveT1 c T a = bvEffectiveT1 c T a ∘ₗ dN := by
  ext n
  simp only [bvEffectiveT1, LinearMap.comp_apply]
  rw [← c.proj_dM_apply, ← c.dM_incl_apply]
  exact congrArg c.proj (LinearMap.congr_fun hT (c.incl n))

private lemma dN_comp_tree2 (c : LinearSpecialContraction dM dN) {ν₁ : Type*}
    (T : ν₁ → Module.End R M) {a b : ν₁} (ha : dM ∘ₗ T a = T a ∘ₗ dM)
    (hb : dM ∘ₗ T b = T b ∘ₗ dM) :
    dN ∘ₗ (c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl) +
        (c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl) ∘ₗ dN =
      c.proj ∘ₗ T a ∘ₗ T b ∘ₗ c.incl - bvEffectiveT1 c T a ∘ₗ bvEffectiveT1 c T b := by
  ext n
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, bvEffectiveT1]
  rw [← c.proj_dM_apply, ← c.dM_incl_apply]
  have h1 := LinearMap.congr_fun ha (c.homotopy (T b (c.incl n)))
  have h2 := LinearMap.congr_fun hb (c.incl n)
  have hc := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM (T b (c.incl n))
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at h1 h2 hc
  rw [h1, ← h2, ← map_add c.proj, ← map_add (T a), hc, map_sub (T a), map_sub c.proj]

/-- **Transferred arity-2 homotopy identity**: when `T_a` commutes with `d_M`
and represents a Lie bracket `[T_a, T_b] = ∑_d f_{ab}^d T_d`, the induced operators satisfy
`d_N T_{2,\mathrm{eff}}(a,b) + T_{2,\mathrm{eff}}(a,b) d_N =
∑_d f_{ab}^d T_{1,\mathrm{eff}}(d) - [T_{1,\mathrm{eff}}(a), T_{1,\mathrm{eff}}(b)]`. -/
theorem dN_comp_bvEffectiveT2_add_comp_dN (c : LinearSpecialContraction dM dN) {ν₁ : Type*}
    [Fintype ν₁] (f : ν₁ → ν₁ → ν₁ → R) (T : ν₁ → Module.End R M)
    (hcomm : ∀ a, dM ∘ₗ T a = T a ∘ₗ dM)
    (hrep : ∀ a b, T a ∘ₗ T b - T b ∘ₗ T a = ∑ d : ν₁, f a b d • T d) (a b : ν₁) :
    dN ∘ₗ bvEffectiveT2 c T a b + bvEffectiveT2 c T a b ∘ₗ dN =
      (∑ d : ν₁, f a b d • bvEffectiveT1 c T d) -
        (bvEffectiveT1 c T a ∘ₗ bvEffectiveT1 c T b -
          bvEffectiveT1 c T b ∘ₗ bvEffectiveT1 c T a) := by
  have h1 := dN_comp_tree2 c T (hcomm a) (hcomm b)
  have h2 := dN_comp_tree2 c T (hcomm b) (hcomm a)
  rw [bvEffectiveT2, LinearMap.comp_sub, LinearMap.sub_comp]
  have hlin : dN ∘ₗ (c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl) -
      dN ∘ₗ (c.proj ∘ₗ T b ∘ₗ c.homotopy ∘ₗ T a ∘ₗ c.incl) +
      ((c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl) ∘ₗ dN -
      (c.proj ∘ₗ T b ∘ₗ c.homotopy ∘ₗ T a ∘ₗ c.incl) ∘ₗ dN) =
      (dN ∘ₗ (c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl) +
        (c.proj ∘ₗ T a ∘ₗ c.homotopy ∘ₗ T b ∘ₗ c.incl) ∘ₗ dN) -
      (dN ∘ₗ (c.proj ∘ₗ T b ∘ₗ c.homotopy ∘ₗ T a ∘ₗ c.incl) +
        (c.proj ∘ₗ T b ∘ₗ c.homotopy ∘ₗ T a ∘ₗ c.incl) ∘ₗ dN) := by abel
  rw [hlin, h1, h2]
  have hsub : c.proj ∘ₗ T a ∘ₗ T b ∘ₗ c.incl - c.proj ∘ₗ T b ∘ₗ T a ∘ₗ c.incl =
      ∑ d : ν₁, f a b d • bvEffectiveT1 c T d := by
    ext n
    have hr := LinearMap.congr_fun (hrep a b) (c.incl n)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, bvEffectiveT1] at hr ⊢
    rw [← map_sub, hr, map_sum]
    simp only [map_smul]
  rw [← hsub]
  abel

end HomotopyTransferCoeffs

end DifferentialGraded
