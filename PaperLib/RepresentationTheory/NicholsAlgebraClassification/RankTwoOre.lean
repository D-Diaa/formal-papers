module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoTwist

/-!
# Ore-Type Endomorphism Model for Rank-Two Weyl Groupoid Reflections

This module constructs the twisted derivation operators on `kerRightSubalgebra`, the nilpotent
shift operator `reflShiftT`, and the faithful endomorphism subalgebra `reflEndSubalgebra` realizing
the reflected rank-two Nichols algebra model.

## Main declarations

- `NicholsAlgebra.reflRow`, `NicholsAlgebra.reflQ'`, `NicholsAlgebra.reflQ''`.
- `NicholsAlgebra.reflAlpha`, `NicholsAlgebra.reflDelta`, `NicholsAlgebra.reflCapDelta0`,
  `NicholsAlgebra.reflD1A`.
- `NicholsAlgebra.reflEndSubalgebra`, `NicholsAlgebra.reflToE`, `NicholsAlgebra.reflEmbA`,
  `NicholsAlgebra.reflX0`, `NicholsAlgebra.reflEndSubalgebra_eq_top`.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Operators on `kerRightSubalgebra` and the reflection endomorphism algebra -/

private theorem iterate_linearMap_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_linearMap_add {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) (x y : M) : f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem iterate_linearMap_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) (r : R) (x : M) : f^[n] (r • x) = r • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

section ReflectionOre

variable {K : Type*} [Field K]

/-- The `0`-th Cartan row `(2, -m)` used for Weyl groupoid reflection at vertex `0`. -/
noncomputable def reflRow (q : Matrix (Fin 2) (Fin 2) Kˣ) : Fin 2 → ℤ :=
  fun i ↦ if i = 0 then 2 else -(rootStringLen (valMatrix q) 0 1 : ℤ)

@[simp] theorem reflRow_zero (q : Matrix (Fin 2) (Fin 2) Kˣ) : reflRow q 0 = 2 := rfl

@[simp] theorem reflRow_one (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflRow q 1 = -(rootStringLen (valMatrix q) 0 1 : ℤ) := rfl

/-- The unit-valued braiding matrix obtained by reflecting `q` at vertex `0`. -/
noncomputable def reflQ' (q : Matrix (Fin 2) (Fin 2) Kˣ) : Matrix (Fin 2) (Fin 2) Kˣ :=
  reflectBraiding 0 (reflRow q) q

theorem reflQ'_def (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflQ' q = reflectBraiding 0 (reflRow q) q := rfl

/-- The transposed scalar braiding matrix of the reflection `reflQ' q`. -/
noncomputable def reflQ'' (q : Matrix (Fin 2) (Fin 2) Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  (valMatrix (reflQ' q))ᵀ

theorem reflQ''_def (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflQ'' q = (valMatrix (reflQ' q))ᵀ := rfl

theorem reflQ''_00 (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflQ'' q 0 0 = valMatrix q 0 0 := by
  change ((reflectBraiding 0 (reflRow q) q 0 0 : Kˣ) : K) = (q 0 0 : K)
  rw [reflectBraiding_self_self (rfl : reflRow q 0 = 2)]

theorem reflQ''_01 (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflQ'' q 0 1 =
      ((q 0 0 ^ (-(rootStringLen (valMatrix q) 0 1 : ℤ)) * (q 1 0)⁻¹ : Kˣ) : K) := by
  change ((reflectBraiding 0 (reflRow q) q 1 0 : Kˣ) : K) = _
  rw [reflectBraiding_self_right (rfl : reflRow q 0 = 2)]
  rfl

theorem reflQ''_10 (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflQ'' q 1 0 =
      ((q 0 0 ^ (-(rootStringLen (valMatrix q) 0 1 : ℤ)) * (q 0 1)⁻¹ : Kˣ) : K) := by
  change ((reflectBraiding 0 (reflRow q) q 0 1 : Kˣ) : K) = _
  rw [reflectBraiding_self_left (rfl : reflRow q 0 = 2)]
  rfl

theorem reflQ''_11 (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    let m := rootStringLen (valMatrix q) 0 1
    reflQ'' q 1 1 = ((q 1 1 * q 0 0 ^ (m * m) * (q 0 1 * q 1 0) ^ m : Kˣ) : K) := by
  intro m
  change ((reflectBraiding 0 (reflRow q) q 1 1 : Kˣ) : K) = _
  have hc1 : reflRow q 1 = -(m : ℤ) := rfl
  rw [reflectBraiding_diag, hc1, neg_sq, neg_neg, mutualBraiding_def, sq, ← zpow_natCast,
    ← zpow_natCast, Nat.cast_mul]

/-- The diagonal twist automorphism `α` of `kerRightSubalgebra` in the reflected Ore extension. -/
noncomputable def reflAlpha (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q) :=
  kerRightDiagTwist (valMatrix q) fun i ↦ (q i 0)⁻¹

/-- The `0`-th braided twist automorphism `τ₀` on `kerRightSubalgebra` for `reflQ'' q`. -/
noncomputable def reflTau0A (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q) :=
  kerRightDiagTwist (valMatrix q) fun i ↦ (q 0 i)⁻¹

/-- The `1`-st braided twist automorphism `τ₁` on `kerRightSubalgebra` for `reflQ'' q`. -/
noncomputable def reflTau1A (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    kerRightSubalgebra (valMatrix q) ≃ₐ[K] kerRightSubalgebra (valMatrix q) :=
  kerRightDiagTwist (valMatrix q) fun i ↦ q 0 i ^ rootStringLen (valMatrix q) 0 1 * q 1 i

/-- The twisted skew-derivation `δ = α ∘ ∂₀` on `kerRightSubalgebra` for the Ore extension. -/
noncomputable def reflDelta (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    kerRightSubalgebra (valMatrix q) →ₗ[K] kerRightSubalgebra (valMatrix q) where
  toFun a := reflAlpha q ⟨nicholsSkewDeriv (valMatrix q) 0 a.1, by
    rw [mem_kerRightSubalgebra_iff, ← nicholsSkewDeriv_nicholsRightSkewDeriv_comm, a.2, map_zero]⟩
  map_add' x y := by ext; simp [reflAlpha, map_add]
  map_smul' r x := by ext; simp [reflAlpha, map_smul]

/-- The twisted braided adjoint operator `Δ₀ = τ₀ ∘ ad₀` on `kerRightSubalgebra`. -/
noncomputable def reflCapDelta0 (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    kerRightSubalgebra (valMatrix q) →ₗ[K] kerRightSubalgebra (valMatrix q) where
  toFun a := reflTau0A q ⟨nicholsBraidedAdjoint (valMatrix q) 0 a.1,
    nicholsBraidedAdjoint_zero_mem_kerRightSubalgebra (valMatrix q) a.2⟩
  map_add' x y := by ext; simp [reflTau0A, map_add]
  map_smul' r x := by ext; simp [reflTau0A, map_smul]

/-- The nonzero normalization scalar `μ = ∏_{s < m} serreFactor q 0 1 s` for `reflD1A`. -/
noncomputable def reflMu (q : Matrix (Fin 2) (Fin 2) Kˣ) : K :=
  ∏ s ∈ Finset.range (rootStringLen (valMatrix q) 0 1), serreFactor (valMatrix q) 0 1 s

theorem reflMu_ne_zero (q : Matrix (Fin 2) (Fin 2) Kˣ) : reflMu q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hs ↦
    serreFactor_ne_zero_of_lt_rootStringLen (Finset.mem_range.mp hs)

/-- The reflected `1`-st skew-derivation `D₁` on `kerRightSubalgebra`. -/
noncomputable def reflD1A (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) :
    kerRightSubalgebra (valMatrix q) →ₗ[K] kerRightSubalgebra (valMatrix q) where
  toFun a := ⟨(reflMu q)⁻¹ •
    (nicholsRightSkewDeriv (valMatrix q) 0)^[rootStringLen (valMatrix q) 0 1]
      (nicholsRightSkewDeriv (valMatrix q) 1 a.1), by
      rw [mem_kerRightSubalgebra_iff, map_smul,
        ← Function.iterate_succ_apply' (nicholsRightSkewDeriv (valMatrix q) 0),
        iterate_nicholsRightSkewDeriv_zero_succ_one_eq_zero (valMatrix q) hN₀ hadm a, smul_zero]⟩
  map_add' x y := by
    ext
    change (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
        (nicholsRightSkewDeriv (valMatrix q) 1 (x.1 + y.1)) =
      (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
          (nicholsRightSkewDeriv (valMatrix q) 1 x.1) +
        (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
          (nicholsRightSkewDeriv (valMatrix q) 1 y.1)
    rw [map_add, iterate_linearMap_add, smul_add]
  map_smul' r x := by
    ext
    change (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
        (nicholsRightSkewDeriv (valMatrix q) 1 (r • x.1)) =
      r • ((reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
        (nicholsRightSkewDeriv (valMatrix q) 1 x.1))
    rw [map_smul, iterate_linearMap_smul, smul_comm]

/-- The top root vector `z_m = (ad₀)^m(x₁)` viewed inside `kerRightSubalgebra`. -/
noncomputable def reflZm (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    kerRightSubalgebra (valMatrix q) :=
  ⟨nicholsRootVector (valMatrix q) 0 1 (rootStringLen (valMatrix q) 0 1),
    nicholsRightSkewDeriv_nicholsRootVector_eq_zero (valMatrix q) (by decide : (0 : Fin 2) ≠ 1) _⟩

private theorem unit_mul_inv_val (u : Kˣ) : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem reflDelta_one (q : Matrix (Fin 2) (Fin 2) Kˣ) : reflDelta q 1 = 0 := by
  ext
  change nicholsDiagTwist _ _ (nicholsSkewDeriv (valMatrix q) 0 1) = 0
  rw [← map_one (algebraMap K (NicholsAlgebra (valMatrix q))), nicholsSkewDeriv_algebraMap,
    map_zero]

theorem reflDelta_mul (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (b a : kerRightSubalgebra (valMatrix q)) :
    reflDelta q (b * a) = reflDelta q b * reflAlpha q a + b * reflDelta q a := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsSkewDeriv (valMatrix q) 0 (b.1 * a.1)) =
    (reflDelta q b).1 * (reflAlpha q a).1 + b.1 * (reflDelta q a).1
  rw [nicholsSkewDeriv_mul, map_add, map_mul, map_mul]
  congr 1
  rw [nicholsColTwist_eq_nicholsDiagTwist, nicholsDiagTwist_comp]
  have h1 : (fun i ↦ (q i 0)⁻¹ * q i 0) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel (q i 0)
  rw [h1, nicholsDiagTwist_one]; rfl

theorem reflAlpha_reflDelta (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflAlpha q (reflDelta q a) = valMatrix q 0 0 • reflDelta q (reflAlpha q a) := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
        (nicholsSkewDeriv (valMatrix q) 0 a.1)) =
    valMatrix q 0 0 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsSkewDeriv (valMatrix q) 0
        (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) a.1))
  rw [nicholsSkewDeriv_nicholsDiagTwist, map_smul, smul_smul, valMatrix_apply,
    unit_mul_inv_val (q 0 0), one_smul]

theorem reflDelta_nilp (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (a : kerRightSubalgebra (valMatrix q)) : (reflDelta q)^[N₀] a = 0 := by
  have hcomm : ∀ (k : ℕ) (y : NicholsAlgebra (valMatrix q)),
      nicholsSkewDeriv (valMatrix q) 0
          ((nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹))^[k] y) =
        (((q 0 0)⁻¹ : Kˣ) : K) ^ k •
          (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹))^[k]
            (nicholsSkewDeriv (valMatrix q) 0 y) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ihk =>
      intro y
      rw [Function.iterate_succ_apply', nicholsSkewDeriv_nicholsDiagTwist, ihk, map_smul,
        smul_smul, pow_succ', ← Function.iterate_succ_apply' (nicholsDiagTwist _ _)]
  have hiter : ∀ (n : ℕ) (x : kerRightSubalgebra (valMatrix q)), ∃ s : K,
      ((reflDelta q)^[n] x).1 = s • (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹))^[n]
        ((nicholsSkewDeriv (valMatrix q) 0)^[n] x.1) := fun n ↦ by
    induction n with
    | zero => intro x; exact ⟨1, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨s, hs⟩ := ih x
      refine ⟨s * (((q 0 0)⁻¹ : Kˣ) : K) ^ n, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (nicholsSkewDeriv _ 0),
        Function.iterate_succ_apply' (nicholsDiagTwist _ _)]
      change nicholsDiagTwist _ _ (nicholsSkewDeriv _ 0 ((reflDelta q)^[n] x).1) = _
      rw [hs, map_smul, hcomm n, map_smul, map_smul, smul_smul]
  obtain ⟨s, hs⟩ := hiter N₀ a
  ext
  rw [hs, iterate_nicholsSkewDeriv_eq_zero (valMatrix q) 0 hN₀ a.1]
  have hz : ∀ k : ℕ, (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹))^[k] 0 = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [hz, smul_zero]; rfl

theorem counit_reflDelta (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) : counit (valMatrix q) (reflDelta q a).1 = 0 := by
  change counit (valMatrix q) (nicholsDiagTwist _ _ (nicholsSkewDeriv _ 0 a.1)) = 0
  rw [counit_nicholsDiagTwist]
  obtain ⟨u, hu⟩ := mk_surjective (valMatrix q) a.1
  rw [← hu, nicholsSkewDeriv_mk, counit_mk, ← algebraMapInv_rightSkewDeriv_eq_skewDeriv,
    ← counit_mk (valMatrix q), ← nicholsRightSkewDeriv_mk, hu, a.2, map_zero]

theorem reflTau0_reflAlpha (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflTau0A q (reflAlpha q a) = reflAlpha q (reflTau0A q a) :=
  Subtype.ext (nicholsDiagTwist_comm _ _ _ _)

theorem reflTau1_reflAlpha (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflTau1A q (reflAlpha q a) = reflAlpha q (reflTau1A q a) :=
  Subtype.ext (nicholsDiagTwist_comm _ _ _ _)

theorem reflTau0_reflDelta (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflTau0A q (reflDelta q a) = valMatrix q 0 0 • reflDelta q (reflTau0A q a) := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
        (nicholsSkewDeriv (valMatrix q) 0 a.1)) =
    valMatrix q 0 0 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsSkewDeriv (valMatrix q) 0
        (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹) a.1))
  rw [nicholsSkewDeriv_nicholsDiagTwist, map_smul, smul_smul, nicholsDiagTwist_comm,
    valMatrix_apply, unit_mul_inv_val (q 0 0), one_smul]

theorem reflTau1_reflDelta (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflTau1A q (reflDelta q a) = reflQ'' q 0 1 • reflDelta q (reflTau1A q a) := by
  set m := rootStringLen (valMatrix q) 0 1
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ q 0 i ^ m * q 1 i)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
        (nicholsSkewDeriv (valMatrix q) 0 a.1)) =
    reflQ'' q 0 1 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsSkewDeriv (valMatrix q) 0
        (nicholsDiagTwist (valMatrix q) (fun i ↦ q 0 i ^ m * q 1 i) a.1))
  rw [nicholsSkewDeriv_nicholsDiagTwist, map_smul, smul_smul, nicholsDiagTwist_comm, reflQ''_01]
  have hmul : ((q 0 0 ^ (-(m : ℤ)) * (q 1 0)⁻¹ : Kˣ) : K) *
      ((q 0 0 ^ m * q 1 0 : Kˣ) : K) = 1 := by
    rw [← Units.val_mul]
    have hu : (q 0 0 ^ (-(m : ℤ)) * (q 1 0)⁻¹) * (q 0 0 ^ m * q 1 0) = 1 := by
      rw [← zpow_natCast (q 0 0) m, mul_mul_mul_comm, zpow_neg, inv_mul_cancel, inv_mul_cancel,
        one_mul]
    rw [hu, Units.val_one]
  change _ = (((q 0 0 ^ (-(m : ℤ)) * (q 1 0)⁻¹ : Kˣ) : K) *
      ((q 0 0 ^ m * q 1 0 : Kˣ) : K)) • _
  rw [hmul, one_smul]

theorem reflCapDelta0_one (q : Matrix (Fin 2) (Fin 2) Kˣ) : reflCapDelta0 q 1 = 0 := by
  ext
  change nicholsDiagTwist _ _ (nicholsBraidedAdjoint (valMatrix q) 0 1) = 0
  rw [nicholsBraidedAdjoint_apply, map_one, mul_one, one_mul, sub_self, map_zero]

theorem reflCapDelta0_mul (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (b a : kerRightSubalgebra (valMatrix q)) :
    reflCapDelta0 q (b * a) = reflCapDelta0 q b * reflTau0A q a + b * reflCapDelta0 q a := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
      (nicholsBraidedAdjoint (valMatrix q) 0 (b.1 * a.1)) =
    (reflCapDelta0 q b).1 * (reflTau0A q a).1 + b.1 * (reflCapDelta0 q a).1
  rw [nicholsBraidedAdjoint_mul, map_add, map_mul, map_mul]
  congr 1
  rw [nicholsRowTwist_eq_nicholsDiagTwist, nicholsDiagTwist_comp]
  have h1 : (fun i ↦ (q 0 i)⁻¹ * q 0 i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel (q 0 i)
  rw [h1, nicholsDiagTwist_one]; rfl

theorem reflAlpha_braidedAdjoint (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) (nicholsBraidedAdjoint (valMatrix q) 0 x) =
      (((q 0 0)⁻¹ : Kˣ) : K) •
        nicholsBraidedAdjoint (valMatrix q) 0
          (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) x) := by
  rw [nicholsBraidedAdjoint_apply, nicholsBraidedAdjoint_apply, map_sub, map_mul, map_mul,
    nicholsDiagTwist_ι, nicholsRowTwist_eq_nicholsDiagTwist, nicholsRowTwist_eq_nicholsDiagTwist,
    nicholsDiagTwist_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

theorem reflCapDelta0_reflAlpha (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflCapDelta0 q (reflAlpha q a) = valMatrix q 0 0 • reflAlpha q (reflCapDelta0 q a) := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
      (nicholsBraidedAdjoint (valMatrix q) 0
        (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) a.1)) =
    valMatrix q 0 0 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
        (nicholsBraidedAdjoint (valMatrix q) 0 a.1))
  rw [nicholsDiagTwist_comm, reflAlpha_braidedAdjoint, map_smul, smul_smul, valMatrix_apply,
    unit_mul_inv_val (q 0 0), one_smul]

theorem reflCapDelta0_reflDelta_comm (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflCapDelta0 q (reflDelta q a) - valMatrix q 0 0 • reflDelta q (reflCapDelta0 q a) =
      a - reflTau0A q (reflAlpha q a) := by
  have hraw : nicholsSkewDeriv (valMatrix q) 0 (nicholsBraidedAdjoint (valMatrix q) 0 a.1) =
      a.1 - nicholsColTwist (valMatrix q) 0 (nicholsRowTwist (valMatrix q) 0 a.1) +
        valMatrix q 0 0 • nicholsBraidedAdjoint (valMatrix q) 0
          (nicholsSkewDeriv (valMatrix q) 0 a.1) := by
    rw [nicholsBraidedAdjoint_apply, map_sub, nicholsSkewDeriv_mul, nicholsSkewDeriv_mul,
      nicholsSkewDeriv_ι_self, one_mul, mul_one, nicholsColTwist_ι, Algebra.smul_mul_assoc,
      nicholsRowTwist_eq_nicholsDiagTwist, nicholsSkewDeriv_nicholsDiagTwist,
      ← nicholsRowTwist_eq_nicholsDiagTwist, Algebra.smul_mul_assoc,
      nicholsBraidedAdjoint_apply, smul_sub, valMatrix_apply]
    abel
  have hstep := congrArg
    (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) ∘
      nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)) hraw
  simp only [Function.comp_apply, map_add, map_sub, map_smul] at hstep
  have hLHS : nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
        (nicholsSkewDeriv (valMatrix q) 0 (nicholsBraidedAdjoint (valMatrix q) 0 a.1))) =
      valMatrix q 0 0 • (reflDelta q (reflCapDelta0 q a)).1 := by
    change _ = valMatrix q 0 0 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsSkewDeriv (valMatrix q) 0 (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
        (nicholsBraidedAdjoint (valMatrix q) 0 a.1)))
    rw [nicholsSkewDeriv_nicholsDiagTwist, map_smul, smul_smul, valMatrix_apply,
      unit_mul_inv_val (q 0 0), one_smul]
  have hRHS1 : nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
        (nicholsColTwist (valMatrix q) 0 (nicholsRowTwist (valMatrix q) 0 a.1))) = a.1 := by
    rw [nicholsRowTwist_eq_nicholsDiagTwist, nicholsColTwist_eq_nicholsDiagTwist,
      nicholsDiagTwist_comm (c₁ := fun i ↦ (q 0 i)⁻¹), nicholsDiagTwist_comp,
      nicholsDiagTwist_comp, nicholsDiagTwist_comp]
    have h1 : (fun i ↦ (q i 0)⁻¹ * q i 0 * (q 0 i)⁻¹ * q 0 i) = fun _ ↦ 1 :=
      funext fun i ↦ by rw [inv_mul_cancel, one_mul, inv_mul_cancel]
    rw [h1, nicholsDiagTwist_one]
  have hRHS2 : valMatrix q 0 0 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
        (nicholsBraidedAdjoint (valMatrix q) 0 (nicholsSkewDeriv (valMatrix q) 0 a.1))) =
      (reflCapDelta0 q (reflDelta q a)).1 := by
    rw [nicholsDiagTwist_comm, reflAlpha_braidedAdjoint, map_smul, smul_smul, valMatrix_apply,
      unit_mul_inv_val (q 0 0), one_smul]; rfl
  have hRHS0 : nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹) a.1) =
        (reflTau0A q (reflAlpha q a)).1 :=
    nicholsDiagTwist_comm _ _ _ _
  rw [hLHS, hRHS0, hRHS1, hRHS2] at hstep
  ext
  change (reflCapDelta0 q (reflDelta q a)).1 -
      valMatrix q 0 0 • (reflDelta q (reflCapDelta0 q a)).1 =
    a.1 - (reflTau0A q (reflAlpha q a)).1
  rw [hstep]
  abel

theorem reflCapDelta0_zm (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) : reflCapDelta0 q (reflZm q) = 0 := by
  ext
  change nicholsDiagTwist _ _
    (nicholsBraidedAdjoint (valMatrix q) 0 (nicholsRootVector (valMatrix q) 0 1 _)) = 0
  rw [← nicholsRootVector_succ,
    nicholsRootVector_rootStringLen_succ_eq_zero (by decide : (0 : Fin 2) ≠ 1) hadm, map_zero]

theorem reflD1A_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) : reflD1A q hN₀ hadm 1 = 0 := by
  ext
  change (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
    (nicholsRightSkewDeriv (valMatrix q) 1 1) = 0
  rw [nicholsRightSkewDeriv_one, iterate_linearMap_zero, smul_zero]

theorem reflD1A_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) (b a : kerRightSubalgebra (valMatrix q)) :
    reflD1A q hN₀ hadm (b * a) =
      reflD1A q hN₀ hadm b * reflTau1A q a + b * reflD1A q hN₀ hadm a := by
  set m := rootStringLen (valMatrix q) 0 1
  have hτ₁ : (nicholsRowTwist (valMatrix q) 0)^[m] (nicholsRowTwist (valMatrix q) 1 a.1) =
      (reflTau1A q a).1 := by
    have hpow : ∀ (n : ℕ) (y : NicholsAlgebra (valMatrix q)),
        (nicholsRowTwist (valMatrix q) 0)^[n] y =
          nicholsDiagTwist (valMatrix q) (fun i ↦ q 0 i ^ n) y := fun n ↦ by
      induction n with
      | zero => intro y; simpa using (nicholsDiagTwist_one (valMatrix q) y).symm
      | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply', ih, nicholsRowTwist_eq_nicholsDiagTwist,
          nicholsDiagTwist_comp]
        have hf : (fun a ↦ q 0 a * q 0 a ^ n) = fun i ↦ q 0 i ^ (n + 1) :=
          funext fun i ↦ (pow_succ' _ _).symm
        rw [hf]
    rw [hpow, nicholsRowTwist_eq_nicholsDiagTwist, nicholsDiagTwist_comp]; rfl
  ext
  change (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[m]
      (nicholsRightSkewDeriv (valMatrix q) 1 (b.1 * a.1)) =
    (reflD1A q hN₀ hadm b).1 * (reflTau1A q a).1 + b.1 * (reflD1A q hN₀ hadm a).1
  rw [iterate_nicholsRightSkewDeriv_zero_one_mul (valMatrix q) m b.2 a.2, hτ₁, smul_add,
    ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  rfl

theorem reflD1A_zm (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) : reflD1A q hN₀ hadm (reflZm q) = 1 := by
  ext
  change (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
    (nicholsRightSkewDeriv (valMatrix q) 1 (nicholsRootVector (valMatrix q) 0 1 _)) = 1
  rw [iterate_nicholsRightSkewDeriv_zero_one_nicholsRootVector, smul_smul]
  change ((reflMu q)⁻¹ * reflMu q) • (1 : NicholsAlgebra (valMatrix q)) = 1
  rw [inv_mul_cancel₀ (reflMu_ne_zero q), one_smul]

theorem reflD1A_reflAlpha (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) (a : kerRightSubalgebra (valMatrix q)) :
    reflD1A q hN₀ hadm (reflAlpha q a) = reflQ'' q 0 1 • reflAlpha q (reflD1A q hN₀ hadm a) := by
  set m := rootStringLen (valMatrix q) 0 1
  have hcomm : ∀ (k : ℕ) (y : NicholsAlgebra (valMatrix q)),
      (nicholsRightSkewDeriv (valMatrix q) 0)^[k]
          (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) y) =
        (((q 0 0)⁻¹ : Kˣ) : K) ^ k •
          nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
            ((nicholsRightSkewDeriv (valMatrix q) 0)^[k] y) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul,
        nicholsRightSkewDeriv_nicholsDiagTwist, smul_smul, pow_succ]
  ext
  change (reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[m]
      (nicholsRightSkewDeriv (valMatrix q) 1
        (nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹) a.1)) =
    reflQ'' q 0 1 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      ((reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[m]
        (nicholsRightSkewDeriv (valMatrix q) 1 a.1))
  rw [nicholsRightSkewDeriv_nicholsDiagTwist, iterate_linearMap_smul, hcomm, map_smul, smul_smul,
    smul_smul, smul_smul, reflQ''_01]
  congr 1
  have hpow : ((((q 0 0)⁻¹ : Kˣ) : K) ^ m) * (((q 1 0)⁻¹ : Kˣ) : K) =
      ((q 0 0 ^ (-(m : ℤ)) * (q 1 0)⁻¹ : Kˣ) : K) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← zpow_natCast, zpow_neg]
  change (reflMu q)⁻¹ * (((q 1 0)⁻¹ : Kˣ) : K) * ((((q 0 0)⁻¹ : Kˣ) : K) ^ m) =
    ((q 0 0 ^ (-(m : ℤ)) * (q 1 0)⁻¹ : Kˣ) : K) * (reflMu q)⁻¹
  rw [← hpow]; ring

theorem reflD1A_reflDelta (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (hadm : IsAdmissibleAt (valMatrix q) 0 1) (a : kerRightSubalgebra (valMatrix q)) :
    reflD1A q hN₀ hadm (reflDelta q a) = reflQ'' q 0 1 • reflDelta q (reflD1A q hN₀ hadm a) := by
  have hcomm : ∀ (k : ℕ) (y : NicholsAlgebra (valMatrix q)),
      (nicholsRightSkewDeriv (valMatrix q) 0)^[k] (nicholsSkewDeriv (valMatrix q) 0 y) =
        nicholsSkewDeriv (valMatrix q) 0
          ((nicholsRightSkewDeriv (valMatrix q) 0)^[k] y) := fun k ↦ by
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        nicholsSkewDeriv_nicholsRightSkewDeriv_comm]
  have hstep := reflD1A_reflAlpha q hN₀ hadm ⟨nicholsSkewDeriv (valMatrix q) 0 a.1, by
    rw [mem_kerRightSubalgebra_iff, ← nicholsSkewDeriv_nicholsRightSkewDeriv_comm, a.2, map_zero]⟩
  refine hstep.trans ?_
  ext
  change reflQ'' q 0 1 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      ((reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
        (nicholsRightSkewDeriv (valMatrix q) 1 (nicholsSkewDeriv (valMatrix q) 0 a.1))) =
    reflQ'' q 0 1 • nicholsDiagTwist (valMatrix q) (fun i ↦ (q i 0)⁻¹)
      (nicholsSkewDeriv (valMatrix q) 0
        ((reflMu q)⁻¹ • (nicholsRightSkewDeriv (valMatrix q) 0)^[_]
          (nicholsRightSkewDeriv (valMatrix q) 1 a.1)))
  rw [← nicholsSkewDeriv_nicholsRightSkewDeriv_comm, hcomm, map_smul, map_smul, map_smul]

theorem reflTau0_zm (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflTau0A q (reflZm q) = reflQ'' q 1 0 • reflZm q := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ (q 0 i)⁻¹)
      (nicholsRootVector (valMatrix q) 0 1 _) =
    reflQ'' q 1 0 • nicholsRootVector (valMatrix q) 0 1 _
  rw [nicholsDiagTwist_eq_smul_of_mem_bidegSubmodule (valMatrix q) _
    (nicholsRootVector_mem_bidegSubmodule (valMatrix q) _), pow_one, reflQ''_10]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← zpow_natCast, zpow_neg]

theorem reflTau1_zm (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    reflTau1A q (reflZm q) = reflQ'' q 1 1 • reflZm q := by
  ext
  change nicholsDiagTwist (valMatrix q) (fun i ↦ q 0 i ^ _ * q 1 i)
      (nicholsRootVector (valMatrix q) 0 1 _) =
    reflQ'' q 1 1 • nicholsRootVector (valMatrix q) 0 1 _
  rw [nicholsDiagTwist_eq_smul_of_mem_bidegSubmodule (valMatrix q) _
    (nicholsRootVector_mem_bidegSubmodule (valMatrix q) _), pow_one, reflQ''_11]
  congr 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ring

theorem counit_reflZm (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    counit (valMatrix q) (reflZm q).1 = 0 := by
  obtain ⟨u, hu, hmk⟩ := mem_nicholsBidegSubmodule_iff.mp
    (nicholsRootVector_mem_bidegSubmodule (valMatrix q) (rootStringLen (valMatrix q) 0 1))
  change counit (valMatrix q) (nicholsRootVector (valMatrix q) 0 1 _) = 0
  rw [← hmk, counit_mk, FreeAlgebra.algebraMapInv_eq_coeff_one]
  exact hu 1 (by simp [wordBideg_one])

/-! ### 2. Endomorphism realization of the reflected Ore extension -/

/-- Coordinatewise right-multiplication operator on `Fin N₀ → kerRightSubalgebra`. -/
noncomputable def reflMulLeftA (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ)
    (a : kerRightSubalgebra (valMatrix q)) :
    Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) where
  toFun f r := f r * a
  map_add' f g := funext fun r ↦ add_mul (f r) (g r) a
  map_smul' r f := funext fun s ↦ smul_mul_assoc r (f s) a

@[simp] theorem reflMulLeftA_apply (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ)
    (a : kerRightSubalgebra (valMatrix q))
    (f : Fin N₀ → kerRightSubalgebra (valMatrix q)) (r : Fin N₀) :
    reflMulLeftA q N₀ a f r = f r * a := rfl

/-- Coordinatewise `reflDelta` operator on `Fin N₀ → kerRightSubalgebra`. -/
noncomputable def reflDiagDelta (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) :
    Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) where
  toFun f r := reflDelta q (f r)
  map_add' f g := funext fun r ↦ map_add (reflDelta q) (f r) (g r)
  map_smul' r f := funext fun s ↦ map_smul (reflDelta q) r (f s)

/-- The `reflAlpha`-twisted shift operator on `Fin N₀ → kerRightSubalgebra`. -/
noncomputable def reflShiftAlpha (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) :
    Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) where
  toFun f r := if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0
  map_add' f g := funext fun r ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' r f := funext fun s ↦ by
    dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [map_smul]

/-- The Ore generator endomorphism `T = reflDiagDelta + reflShiftAlpha`. -/
noncomputable def reflShiftT (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) :
    Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) :=
  reflDiagDelta q N₀ + reflShiftAlpha q N₀

theorem reflShiftT_mulLeftA (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ)
    (a : kerRightSubalgebra (valMatrix q)) :
    reflShiftT q N₀ * reflMulLeftA q N₀ a =
      reflMulLeftA q N₀ (reflAlpha q a) * reflShiftT q N₀ +
        reflMulLeftA q N₀ (reflDelta q a) := by
  refine LinearMap.ext fun f ↦ funext fun r ↦ ?_
  change reflDelta q (f r * a) +
      (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩ * a) else 0) =
    (reflDelta q (f r) +
      (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0)) * reflAlpha q a +
      f r * reflDelta q a
  rw [reflDelta_mul, add_mul]
  split_ifs with h
  · rw [map_mul]; abel
  · rw [zero_mul, add_zero, add_zero]

theorem reflShiftT_nilp (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    reflShiftT q N₀ ^ N₀ = 0 := by
  have hcomm : reflShiftAlpha q N₀ * reflDiagDelta q N₀ =
      valMatrix q 0 0 • (reflDiagDelta q N₀ * reflShiftAlpha q N₀) := by
    refine LinearMap.ext fun f ↦ funext fun r ↦ ?_
    change (if h : 1 ≤ r.val then reflAlpha q (reflDelta q (f ⟨r.val - 1, by omega⟩)) else 0) =
      valMatrix q 0 0 • reflDelta q
        (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0)
    split_ifs with h
    · exact reflAlpha_reflDelta q _
    · rw [map_zero, smul_zero]
  have hshiftPow : ∀ (k : ℕ) (f : Fin N₀ → kerRightSubalgebra (valMatrix q)) (r : Fin N₀),
      (reflShiftAlpha q N₀ ^ k) f r =
        if h : k ≤ r.val then (reflAlpha q)^[k] (f ⟨r.val - k, by omega⟩) else 0 := fun k ↦ by
    induction k with
    | zero => intro f r; simp
    | succ k ih =>
      intro f r
      rw [pow_succ', mul_apply_eq_comp]
      change (if h : 1 ≤ r.val then
        reflAlpha q ((reflShiftAlpha q N₀ ^ k) f ⟨r.val - 1, by omega⟩) else 0) = _
      split_ifs with h1 h2 h3
      · rw [ih]; simp only [show k ≤ r.val - 1 by omega, ↓reduceDIte,
          Function.iterate_succ_apply' (reflAlpha q), show r.val - 1 - k = r.val - (k + 1) by omega]
      · rw [ih]; simp only [show ¬ k ≤ r.val - 1 by omega, ↓reduceDIte, map_zero]
      · omega
      · rfl
  have hdiagPow : ∀ (k : ℕ) (f : Fin N₀ → kerRightSubalgebra (valMatrix q)) (r : Fin N₀),
      (reflDiagDelta q N₀ ^ k) f r = (reflDelta q)^[k] (f r) := fun k ↦ by
    induction k with
    | zero => intro f r; rfl
    | succ k ih =>
      intro f r
      rw [pow_succ', mul_apply_eq_comp]
      change reflDelta q ((reflDiagDelta q N₀ ^ k) f r) = (reflDelta q)^[k + 1] (f r)
      rw [ih, Function.iterate_succ_apply']
  rw [reflShiftT, add_pow_of_mul_eq_smul_mul hcomm N₀]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases eq_or_ne j 0 with rfl | hj0
  · have hdz : reflDiagDelta q N₀ ^ N₀ = 0 := by
      refine LinearMap.ext fun f ↦ funext fun r ↦ ?_
      rw [hdiagPow, reflDelta_nilp q hN₀]; rfl
    rw [Nat.sub_zero, hdz, zero_mul, smul_zero]
  · rcases eq_or_ne N₀ j with rfl | hjN
    · have hsz : reflShiftAlpha q N₀ ^ N₀ = 0 := by
        refine LinearMap.ext fun f ↦ funext fun r ↦ ?_
        rw [hshiftPow]
        simp only [show ¬ N₀ ≤ r.val by omega, ↓reduceDIte]; rfl
      rw [hsz, mul_zero, smul_zero]
    · rw [qBinom_eq_zero_of_quantumTruncOrder_eq_coe hN₀ (by omega) (by omega), zero_smul]

/-- The basis vector `e₀` supported at index `0` in `Fin N₀ → kerRightSubalgebra`. -/
noncomputable def reflEZero (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) :
    Fin N₀ → kerRightSubalgebra (valMatrix q) :=
  fun r ↦ if r.val = 0 then 1 else 0

@[simp] theorem reflEZero_apply (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) (r : Fin N₀) :
    reflEZero q N₀ r = if r.val = 0 then 1 else 0 := rfl

/-- The linear embedding `f ↦ ∑ r, R(f r) T^r` into `Module.End K (Fin N₀ → A)`. -/
noncomputable def reflToEnd (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) :
    (Fin N₀ → kerRightSubalgebra (valMatrix q)) →ₗ[K]
      Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) where
  toFun f := ∑ r : Fin N₀, reflMulLeftA q N₀ (f r) * reflShiftT q N₀ ^ r.val
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine LinearMap.ext fun h ↦ funext fun s ↦ ?_
    change (reflShiftT q N₀ ^ r.val) h s * (f r + g r) =
      (reflShiftT q N₀ ^ r.val) h s * f r + (reflShiftT q N₀ ^ r.val) h s * g r
    exact mul_add _ _ _
  map_smul' r f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine LinearMap.ext fun h ↦ funext fun t ↦ ?_
    change (reflShiftT q N₀ ^ s.val) h t * (r • f s) = r • ((reflShiftT q N₀ ^ s.val) h t * f s)
    exact mul_smul_comm _ _ _

theorem reflShiftT_pow_eZero (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ) (k : ℕ)
    (r : Fin N₀) :
    (reflShiftT q N₀ ^ k) (reflEZero q N₀) r = if r.val = k then 1 else 0 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change reflDelta q ((reflShiftT q N₀ ^ k) (reflEZero q N₀) r) +
      (if h : 1 ≤ r.val then reflAlpha q ((reflShiftT q N₀ ^ k) (reflEZero q N₀)
        ⟨r.val - 1, by omega⟩) else 0) = _
    rw [ih r]
    have hd0 : reflDelta q (if r.val = k then 1 else 0) = 0 := by
      split_ifs <;> simp [reflDelta_one]
    rw [hd0, zero_add]
    split_ifs with h1 h2
    · rw [ih ⟨r.val - 1, by omega⟩]
      simp only [show r.val - 1 = k by omega, ↓reduceIte, map_one]
    · rw [ih ⟨r.val - 1, by omega⟩]
      simp only [show r.val - 1 ≠ k by omega, ↓reduceIte, map_zero]
    · omega
    · rfl

theorem reflToEnd_eval_eZero (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ)
    (f : Fin N₀ → kerRightSubalgebra (valMatrix q)) :
    reflToEnd q N₀ f (reflEZero q N₀) = f := by
  refine funext fun r ↦ ?_
  simp only [reflToEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, reflMulLeftA_apply]
  rw [Finset.sum_eq_single r]
  · rw [reflShiftT_pow_eZero]; simp
  · intro s _ hsr
    have hne : r.val ≠ s.val := fun h ↦ hsr (Fin.ext h.symm)
    rw [reflShiftT_pow_eZero]; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

theorem reflToEnd_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    reflToEnd q N₀ (reflEZero q N₀) = 1 := by
  have hpos : 0 < N₀ := by have := two_le_of_quantumTruncOrder_eq_coe hN₀; omega
  change (∑ r : Fin N₀, reflMulLeftA q N₀ (reflEZero q N₀ r) * reflShiftT q N₀ ^ r.val) = 1
  rw [Finset.sum_eq_single ⟨0, hpos⟩]
  · have h1 : reflMulLeftA q N₀ 1 = 1 :=
      LinearMap.ext fun h ↦ funext fun s ↦ mul_one (h s)
    simp [reflEZero, h1]
  · intro r _ hr
    have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
    have hz : reflMulLeftA q N₀ 0 = 0 :=
      LinearMap.ext fun h ↦ funext fun s ↦ mul_zero (h s)
    simp [reflEZero, hr0, hz]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem reflMulLeftA_mul_toEnd (q : Matrix (Fin 2) (Fin 2) Kˣ) (N₀ : ℕ)
    (a : kerRightSubalgebra (valMatrix q)) (f : Fin N₀ → kerRightSubalgebra (valMatrix q)) :
    reflMulLeftA q N₀ a * reflToEnd q N₀ f = reflToEnd q N₀ (reflMulLeftA q N₀ a f) := by
  change reflMulLeftA q N₀ a * (∑ r : Fin N₀, reflMulLeftA q N₀ (f r) * reflShiftT q N₀ ^ r.val) =
    ∑ r : Fin N₀, reflMulLeftA q N₀ (f r * a) * reflShiftT q N₀ ^ r.val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  refine LinearMap.ext fun h ↦ funext fun s ↦ ?_
  exact mul_assoc (h s) (f r) a

theorem reflShiftT_mul_toEnd (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (f : Fin N₀ → kerRightSubalgebra (valMatrix q)) :
    reflShiftT q N₀ * reflToEnd q N₀ f = reflToEnd q N₀ (reflShiftT q N₀ f) := by
  have hge2 : 2 ≤ N₀ := two_le_of_quantumTruncOrder_eq_coe hN₀
  change reflShiftT q N₀ * (∑ r : Fin N₀, reflMulLeftA q N₀ (f r) * reflShiftT q N₀ ^ r.val) =
    ∑ r : Fin N₀, reflMulLeftA q N₀ (reflDelta q (f r) +
      (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0)) *
      reflShiftT q N₀ ^ r.val
  rw [Finset.mul_sum]
  have hsplit : (∑ r : Fin N₀, reflShiftT q N₀ *
        (reflMulLeftA q N₀ (f r) * reflShiftT q N₀ ^ r.val)) =
      (∑ r : Fin N₀, reflMulLeftA q N₀ (reflDelta q (f r)) * reflShiftT q N₀ ^ r.val) +
        ∑ r : Fin N₀, reflMulLeftA q N₀ (reflAlpha q (f r)) * reflShiftT q N₀ ^ (r.val + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, reflShiftT_mulLeftA, add_mul, mul_assoc, ← pow_succ', add_comm]
  have hshift : (∑ r : Fin N₀, reflMulLeftA q N₀ (reflAlpha q (f r)) *
        reflShiftT q N₀ ^ (r.val + 1)) =
      ∑ r : Fin N₀, reflMulLeftA q N₀
        (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0) *
        reflShiftT q N₀ ^ r.val := by
    let g : ℕ → Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) := fun k ↦
      if h : k < N₀ then reflMulLeftA q N₀ (reflAlpha q (f ⟨k, h⟩)) * reflShiftT q N₀ ^ (k + 1)
      else 0
    have hL : (∑ r : Fin N₀, reflMulLeftA q N₀ (reflAlpha q (f r)) *
        reflShiftT q N₀ ^ (r.val + 1)) = ∑ k ∈ Finset.range N₀, g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [g, r.isLt]
    have hR : (∑ r : Fin N₀, reflMulLeftA q N₀
        (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0) *
        reflShiftT q N₀ ^ r.val) = ∑ k ∈ Finset.range (N₀ - 1), g k := by
      let u : ℕ → Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q)) := fun k ↦
        if hk : k < N₀ then
          reflMulLeftA q N₀ (if h : 1 ≤ k then reflAlpha q (f ⟨k - 1, by omega⟩) else 0) *
            reflShiftT q N₀ ^ k
        else 0
      have hu : (∑ r : Fin N₀, reflMulLeftA q N₀
          (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0) *
          reflShiftT q N₀ ^ r.val) = ∑ k ∈ Finset.range N₀, u k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ by simp [u, r.isLt]
      have hrange : Finset.range N₀ = Finset.range ((N₀ - 1) + 1) := by congr 1; omega
      rw [hu, hrange, Finset.sum_range_succ']
      have hz : reflMulLeftA q N₀ 0 = 0 :=
        LinearMap.ext fun h ↦ funext fun s ↦ mul_zero (h s)
      have hu0 : u 0 = 0 := by
        simp only [u, show 0 < N₀ by omega, ↓reduceDIte, show ¬ 1 ≤ 0 by omega, hz, zero_mul]
      rw [hu0, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k < N₀ - 1 := Finset.mem_range.mp hk
      simp only [u, g, show k + 1 < N₀ by omega, show k < N₀ by omega,
        show 1 ≤ k + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
    have hrange : Finset.range N₀ = Finset.range ((N₀ - 1) + 1) := by congr 1; omega
    rw [hL, hR, hrange, Finset.sum_range_succ]
    have htop : g (N₀ - 1) = 0 := by
      simp only [g, show N₀ - 1 < N₀ by omega, ↓reduceDIte,
        show N₀ - 1 + 1 = N₀ by omega, reflShiftT_nilp q hN₀, mul_zero]
    rw [htop, add_zero]
  rw [hsplit, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine LinearMap.ext fun h ↦ funext fun s ↦ ?_
  change (reflShiftT q N₀ ^ r.val) h s * reflDelta q (f r) +
      (reflShiftT q N₀ ^ r.val) h s *
        (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0) =
    (reflShiftT q N₀ ^ r.val) h s * (reflDelta q (f r) +
      (if h : 1 ≤ r.val then reflAlpha q (f ⟨r.val - 1, by omega⟩) else 0))
  exact (mul_add _ _ _).symm

theorem reflToEnd_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (g f : Fin N₀ → kerRightSubalgebra (valMatrix q)) :
    reflToEnd q N₀ g * reflToEnd q N₀ f = reflToEnd q N₀ (reflToEnd q N₀ g f) := by
  have hpow : ∀ (k : ℕ) (v : Fin N₀ → kerRightSubalgebra (valMatrix q)),
      reflShiftT q N₀ ^ k * reflToEnd q N₀ v =
        reflToEnd q N₀ ((reflShiftT q N₀ ^ k) v) := fun k ↦ by
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', mul_assoc, ih, reflShiftT_mul_toEnd q hN₀, mul_apply_eq_comp]
  change (∑ r : Fin N₀, reflMulLeftA q N₀ (g r) * reflShiftT q N₀ ^ r.val) * reflToEnd q N₀ f = _
  rw [Finset.sum_mul]
  have hstep : ∀ r : Fin N₀,
      (reflMulLeftA q N₀ (g r) * reflShiftT q N₀ ^ r.val) * reflToEnd q N₀ f =
        reflToEnd q N₀ ((reflMulLeftA q N₀ (g r) * reflShiftT q N₀ ^ r.val) f) := fun r ↦ by
    rw [mul_assoc, hpow, reflMulLeftA_mul_toEnd]; rfl
  simp_rw [hstep, ← map_sum]
  congr 1
  simp only [reflToEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply]

/-- The truncated Ore extension subalgebra inside `Module.End K (Fin N₀ → A)`. -/
noncomputable def reflEndSubalgebra (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    Subalgebra K (Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q))) where
  carrier := Set.range (reflToEnd q N₀)
  mul_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨f, rfl⟩
    exact ⟨reflToEnd q N₀ g f, (reflToEnd_mul q hN₀ g f).symm⟩
  one_mem' := ⟨reflEZero q N₀, reflToEnd_one q hN₀⟩
  add_mem' := by rintro _ _ ⟨g, rfl⟩ ⟨f, rfl⟩; exact ⟨g + f, map_add (reflToEnd q N₀) g f⟩
  zero_mem' := ⟨0, map_zero (reflToEnd q N₀)⟩
  algebraMap_mem' r := ⟨r • reflEZero q N₀, by
    rw [map_smul, reflToEnd_one q hN₀, Algebra.algebraMap_eq_smul_one]⟩

/-- The `K`-linear equivalence identifying `Fin N₀ → kerRightSubalgebra` with
`reflEndSubalgebra`. -/
noncomputable def reflToE (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    (Fin N₀ → kerRightSubalgebra (valMatrix q)) ≃ₗ[K] reflEndSubalgebra q hN₀ :=
  LinearEquiv.ofBijective
    ((reflToEnd q N₀).codRestrict (reflEndSubalgebra q hN₀).toSubmodule fun f ↦ ⟨f, rfl⟩)
    ⟨fun f g hfg ↦ by
      have hval : reflToEnd q N₀ f (reflEZero q N₀) = reflToEnd q N₀ g (reflEZero q N₀) :=
        congrArg (fun Φ : Module.End K _ ↦ Φ (reflEZero q N₀)) (congrArg Subtype.val hfg)
      rwa [reflToEnd_eval_eZero, reflToEnd_eval_eZero] at hval,
     fun ⟨_, f, hf⟩ ↦ ⟨f, Subtype.ext hf⟩⟩

theorem reflToE_symm_eq (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (u : reflEndSubalgebra q hN₀) :
    (reflToE q hN₀).symm u = u.1 (reflEZero q N₀) := by
  rcases u with ⟨_, f, rfl⟩
  change (reflToE q hN₀).symm (reflToE q hN₀ f) = reflToEnd q N₀ f (reflEZero q N₀)
  rw [(reflToE q hN₀).symm_apply_apply, reflToEnd_eval_eZero]

theorem reflToE_symm_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    (reflToE q hN₀).symm 1 = reflEZero q N₀ := by
  rw [reflToE_symm_eq]; rfl

theorem reflToE_symm_mul (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (u v : reflEndSubalgebra q hN₀) :
    (reflToE q hN₀).symm (u * v) = u.1 ((reflToE q hN₀).symm v) := by
  rcases u with ⟨_, g, rfl⟩
  rcases v with ⟨_, f, rfl⟩
  rw [reflToE_symm_eq, reflToE_symm_eq, reflToEnd_eval_eZero]
  change (reflToEnd q N₀ g * reflToEnd q N₀ f) (reflEZero q N₀) = reflToEnd q N₀ g f
  rw [reflToEnd_mul q hN₀, reflToEnd_eval_eZero]

/-- Embedding of `kerRightSubalgebra` into `reflEndSubalgebra`. -/
noncomputable def reflEmbA (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (a : kerRightSubalgebra (valMatrix q)) : reflEndSubalgebra q hN₀ :=
  ⟨reflMulLeftA q N₀ a, ⟨reflMulLeftA q N₀ a (reflEZero q N₀), by
    have := reflMulLeftA_mul_toEnd q N₀ a (reflEZero q N₀)
    rw [reflToEnd_one q hN₀, mul_one] at this
    exact this.symm⟩⟩

/-- The distinguished generator `X₀` of `reflEndSubalgebra`. -/
noncomputable def reflX0 (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) : reflEndSubalgebra q hN₀ :=
  ⟨reflShiftT q N₀, ⟨reflShiftT q N₀ (reflEZero q N₀), by
    have := reflShiftT_mul_toEnd q hN₀ (reflEZero q N₀)
    rw [reflToEnd_one q hN₀, mul_one] at this
    exact this.symm⟩⟩

@[simp] theorem reflEmbA_val (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (a : kerRightSubalgebra (valMatrix q)) :
    (reflEmbA q hN₀ a : Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q))) =
      reflMulLeftA q N₀ a := rfl

@[simp] theorem reflX0_val (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞)) :
    (reflX0 q hN₀ : Module.End K (Fin N₀ → kerRightSubalgebra (valMatrix q))) =
      reflShiftT q N₀ := rfl

theorem reflEndSubalgebra_eq_top (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    (S' : Subalgebra K (reflEndSubalgebra q hN₀))
    (hA : ∀ a, reflEmbA q hN₀ a ∈ S') (hX : reflX0 q hN₀ ∈ S') : S' = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨_, f, rfl⟩ _
  have heq : (⟨reflToEnd q N₀ f, ⟨f, rfl⟩⟩ : reflEndSubalgebra q hN₀) =
      ∑ r : Fin N₀, reflEmbA q hN₀ (f r) * reflX0 q hN₀ ^ r.val := by
    ext : 1
    change (∑ r : Fin N₀, reflMulLeftA q N₀ (f r) * reflShiftT q N₀ ^ r.val) =
      (reflEndSubalgebra q hN₀).val (∑ r : Fin N₀, reflEmbA q hN₀ (f r) * reflX0 q hN₀ ^ r.val)
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      simp only [map_mul, map_pow, Subalgebra.coe_val, reflEmbA_val, reflX0_val]
  rw [heq]
  exact S'.toSubmodule.sum_mem fun r _ ↦ S'.mul_mem (hA (f r)) (S'.pow_mem hX r.val)


end ReflectionOre

end NicholsAlgebra
