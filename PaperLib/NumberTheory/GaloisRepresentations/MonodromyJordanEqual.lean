module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Weight–Monodromy Purity and Monodromy–Jordan Equality

Algebraic Jacobson–Morozov mechanism underlying local-global monodromy-weight compatibility
(after Taylor–Yoshida and Rapoport–Zink): Weil–Deligne Weyr invariants, Zelevinsky multisegments,
weight-monodromy purity, Artin conductors, and rational sharpness.

The arithmetic-geometric purity input is axiomatized via `IsWeightPure`; this module establishes
the linear-algebraic deduction of Jordan-block, Weyr-step, and Artin-conductor equality.
-/
@[expose] public section
open scoped BigOperators
namespace NumberTheory.GaloisRepresentations.MonodromyJordanEqual

section WeilDeligneKernel
/-- A Weil–Deligne operator pair `(Φ_w, N, q_w, n)` on a `K`-vector space `V`. -/
structure WeilDelignePair (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- Invertible linearized Frobenius automorphism `Φ_w`. -/
  frobOp : V ≃ₗ[K] V
  /-- Nilpotent monodromy endomorphism `N`. -/
  monoOp : V →ₗ[K] V
  /-- Local residue field cardinality `q_w`. -/
  normCard : ℕ
  /-- Nilpotency exponent bound `n` for `N`. -/
  nilpExp : ℕ
section BasicWD
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Admissibility of `WeilDelignePair`: `2 ≤ q_w`, `2 ≤ n`, `N ^ n = 0`, `Φ_w N = q_w • N Φ_w`. -/
def IsWeilDeligne [CharZero K] (P : WeilDelignePair K V) : Prop :=
  have _ := ‹CharZero K›
  2 ≤ P.normCard ∧ 2 ≤ P.nilpExp ∧ P.monoOp ^ P.nilpExp = 0 ∧
    P.frobOp.toLinearMap.comp P.monoOp = (P.normCard : K) • (P.monoOp.comp P.frobOp.toLinearMap)
private theorem end_pow_succ_apply (f : V →ₗ[K] V) (k : ℕ) (v : V) :
    (f ^ (k + 1)) v = f ((f ^ k) v) := LinearMap.congr_fun (pow_succ' f k) v
private theorem end_pow_succ_apply' (f : V →ₗ[K] V) (k : ℕ) (v : V) :
    (f ^ (k + 1)) v = (f ^ k) (f v) := LinearMap.congr_fun (pow_succ f k) v
private theorem pow_zero_of_le {R : Type*} [Semiring R] {x : R} {m n : ℕ} (hmn : m ≤ n)
    (hx : x ^ m = 0) : x ^ n = 0 := by rw [← Nat.add_sub_of_le hmn, pow_add, hx, zero_mul]
/-- Iterated Frobenius-monodromy commutation `Φ_w ∘ N ^ k = q_w ^ k • (N ^ k ∘ Φ_w)`. -/
theorem frobOp_comp_monoOp_pow [CharZero K] {P : WeilDelignePair K V} (hP : IsWeilDeligne P)
    (k : ℕ) : P.frobOp.toLinearMap.comp (P.monoOp ^ k) =
      ((P.normCard : K) ^ k) • ((P.monoOp ^ k).comp P.frobOp.toLinearMap) := by
  induction k with
  | zero => exact LinearMap.ext (fun _ => by simp)
  | succ k ih =>
    refine LinearMap.ext (fun v => ?_)
    have hcomm := LinearMap.congr_fun hP.2.2.2 ((P.monoOp ^ k) v)
    have hih := LinearMap.congr_fun ih v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm hih ⊢
    rw [end_pow_succ_apply, hcomm, hih, map_smul, smul_smul, end_pow_succ_apply, pow_succ']
/-- Monotonicity of consecutive iterated kernels `ker (N ^ k) ≤ ker (N ^ (k + 1))`. -/
theorem ker_pow_le_succ (N : V →ₗ[K] V) (k : ℕ) :
    LinearMap.ker (N ^ k) ≤ LinearMap.ker (N ^ (k + 1)) := fun v hv => by
  rw [LinearMap.mem_ker, end_pow_succ_apply, LinearMap.mem_ker.mp hv, map_zero]
/-- The `k`-th Weyr kernel-nullity invariant `dim_K ker (N ^ k)` of a `K`-linear endomorphism. -/
noncomputable def kerNullity [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) : ℕ :=
  have _ := ‹FiniteDimensional K V›
  Module.finrank K (LinearMap.ker (N ^ k))
/-- Monotonicity of consecutive kernel nullities `kerNullity N k ≤ kerNullity N (k + 1)`. -/
theorem kerNullity_le_succ [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) :
    kerNullity N k ≤ kerNullity N (k + 1) := Submodule.finrank_mono (ker_pow_le_succ N k)
/-- At exponent `0`, `N ^ 0 = id` has trivial kernel and zero nullity. -/
@[scoped simp]
theorem kerNullity_zero [FiniteDimensional K V] (N : V →ₗ[K] V) : kerNullity N 0 = 0 := by
  rw [kerNullity, (Submodule.ext (fun _ => by simp) : LinearMap.ker (N ^ 0) = ⊥), finrank_bot]
/-- Whenever `N ^ n = 0`, the `n`-th kernel nullity stabilizes at `finrank K V`. -/
theorem kerNullity_of_pow_eq_zero [FiniteDimensional K V] {N : V →ₗ[K] V} {n : ℕ} (hN : N ^ n = 0) :
    kerNullity N n = Module.finrank K V := by rw [kerNullity, hN, LinearMap.ker_zero, finrank_top]
/-- Positive powers of the zero endomorphism have full kernel nullity `finrank K V`. -/
@[scoped simp]
theorem kerNullity_zero_op_succ [FiniteDimensional K V] (k : ℕ) :
    kerNullity (0 : V →ₗ[K] V) (k + 1) = Module.finrank K V :=
  kerNullity_of_pow_eq_zero (zero_pow (Nat.succ_ne_zero k))
/-- The `k`-th Weyr step `kerNullity N (k + 1) - kerNullity N k` of the kernel filtration. -/
noncomputable def weyrStep [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) : ℕ :=
  kerNullity N (k + 1) - kerNullity N k
private theorem weyrStep_eq_sub [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) :
    weyrStep N k = kerNullity N (k + 1) - kerNullity N k := rfl
/-- Additive recovery identity `weyrStep N k + kerNullity N k = kerNullity N (k + 1)`. -/
@[scoped simp]
theorem weyrStep_add_kerNullity [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) :
    weyrStep N k + kerNullity N k = kerNullity N (k + 1) :=
  Nat.sub_add_cancel (kerNullity_le_succ N k)
/-- Once `N ^ k = 0`, all subsequent Weyr steps vanish starting at `k`. -/
theorem weyrStep_of_pow_eq_zero [FiniteDimensional K V] {N : V →ₗ[K] V} {k : ℕ} (hN : N ^ k = 0) :
    weyrStep N k = 0 := by
  rw [weyrStep_eq_sub, kerNullity_of_pow_eq_zero hN,
    kerNullity_of_pow_eq_zero (pow_zero_of_le (Nat.le_succ k) hN), Nat.sub_self]
private def powOnKerSucc (N : V →ₗ[K] V) (k : ℕ) : LinearMap.ker (N ^ (k + 1)) →ₗ[K] V :=
  (N ^ k).comp (LinearMap.ker (N ^ (k + 1))).subtype
private theorem range_powOnKerSucc (N : V →ₗ[K] V) (k : ℕ) :
    LinearMap.range (powOnKerSucc N k) = LinearMap.range (N ^ k) ⊓ LinearMap.ker N := by
  ext w
  simp only [powOnKerSucc, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
    Submodule.mem_inf, LinearMap.mem_ker]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, rfl⟩, by rwa [LinearMap.mem_ker, end_pow_succ_apply] at hx⟩
  · rintro ⟨⟨x, rfl⟩, hw⟩
    exact ⟨⟨x, by rwa [LinearMap.mem_ker, end_pow_succ_apply]⟩, rfl⟩
private def kerPowOnKerSuccEquiv (N : V →ₗ[K] V) (k : ℕ) :
    LinearMap.ker (powOnKerSucc N k) ≃ₗ[K] LinearMap.ker (N ^ k) where
  toFun u := ⟨u.1.1, u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨⟨v.1, ker_pow_le_succ N k v.2⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Dual characterization of the `k`-th Weyr step as `finrank K (range (N ^ k) ⊓ ker N)`. -/
theorem weyrStep_eq_range_inf_ker [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) :
    weyrStep N k = Module.finrank K ↥(LinearMap.range (N ^ k) ⊓ LinearMap.ker N) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (powOnKerSucc N k)
  rw [range_powOnKerSucc N k, LinearEquiv.finrank_eq (kerPowOnKerSuccEquiv N k)] at hrn
  have hadd := weyrStep_add_kerNullity N k
  dsimp [kerNullity] at hadd
  omega
/-- **Weyr Decreasing Step / Partition Concavity Theorem**: `weyrStep N (k + 1) ≤ weyrStep N k`. -/
theorem weyrStep_succ_le [FiniteDimensional K V] (N : V →ₗ[K] V) (k : ℕ) :
    weyrStep N (k + 1) ≤ weyrStep N k := by
  rw [weyrStep_eq_range_inf_ker N (k + 1), weyrStep_eq_range_inf_ker N k]
  refine Submodule.finrank_mono (fun w hw => ?_)
  rcases Submodule.mem_inf.mp hw with ⟨⟨x, rfl⟩, hker⟩
  exact Submodule.mem_inf.mpr ⟨⟨N x, (end_pow_succ_apply' N k x).symm⟩, hker⟩
/-- **Telescoping Weyr Sum**: summing `weyrStep N k` for `0 ≤ k < m` recovers `kerNullity N m`. -/
theorem sum_weyrStep_range [FiniteDimensional K V] (N : V →ₗ[K] V) (m : ℕ) :
    ∑ k ∈ Finset.range m, weyrStep N k = kerNullity N m := by
  induction m with
  | zero => rw [Finset.range_zero, Finset.sum_empty, kerNullity_zero]
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, weyrStep_add_kerNullity]
/-- Multiplicity of Jordan blocks of exact size `b ≥ 1`, given by the Weyr step difference. -/
noncomputable def exactBlockMult [FiniteDimensional K V] (N : V →ₗ[K] V) (b : ℕ)
    (_hb : 1 ≤ b) : ℕ :=
  weyrStep N (b - 1) - weyrStep N b
private theorem exactBlockMult_eq_sub [FiniteDimensional K V] (N : V →ₗ[K] V) (b : ℕ)
    (hb : 1 ≤ b) : exactBlockMult N b hb = weyrStep N (b - 1) - weyrStep N b := rfl
private theorem sum_blockMult_Ico_add_step [FiniteDimensional K V] (N : V →ₗ[K] V) (k d : ℕ) :
    (∑ j ∈ Finset.Ico k (k + d), exactBlockMult N (j + 1) (Nat.le_add_left 1 j)) +
      weyrStep N (k + d) = weyrStep N k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k d), exactBlockMult_eq_sub]
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_assoc, Nat.sub_add_cancel (weyrStep_succ_le N (k + d)), ih]
/-- Telescoping recovery of `weyrStep N k` from Jordan-block multiplicities for `N ^ n = 0`. -/
theorem weyrStep_eq_sum_blockMult [FiniteDimensional K V] {N : V →ₗ[K] V} {n : ℕ} (hN : N ^ n = 0)
    {k : ℕ} (hk : k ≤ n) :
    weyrStep N k = ∑ j ∈ Finset.Ico k n, exactBlockMult N (j + 1) (Nat.le_add_left 1 j) := by
  have htel := sum_blockMult_Ico_add_step N k (n - k)
  rw [Nat.add_sub_of_le hk, weyrStep_of_pow_eq_zero hN, add_zero] at htel
  exact htel.symm
end BasicWD
section ConjAndEquiv
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
private theorem conj_pow_eq (e : V ≃ₗ[K] W) (N : V →ₗ[K] V) (k : ℕ) :
    (e.conj N) ^ k = e.conj (N ^ k) := by
  induction k with
  | zero => exact (LinearEquiv.conj_id e).symm
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    exact (LinearEquiv.conj_comp e (N ^ k) N).symm
private def kerConjEquiv (e : V ≃ₗ[K] W) (f : V →ₗ[K] V) :
    LinearMap.ker f ≃ₗ[K] LinearMap.ker (e.conj f) where
  toFun v := ⟨e v.1, by
    rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply, e.symm_apply_apply, v.2, map_zero]⟩
  map_add' u v := Subtype.ext (map_add e u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul e c v.1)
  invFun w := ⟨e.symm w.1, by
    have hw := w.2
    rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply] at hw
    exact (LinearEquiv.map_eq_zero_iff e).mp hw⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
/-- Conjugation invariance of `kerNullity` under any `K`-linear equivalence `e : V ≃ₗ[K] W`. -/
theorem kerNullity_conj [FiniteDimensional K V] [FiniteDimensional K W] (e : V ≃ₗ[K] W)
    (N : V →ₗ[K] V) (k : ℕ) : kerNullity (e.conj N) k = kerNullity N k := by
  rw [kerNullity, kerNullity, conj_pow_eq e N k, LinearEquiv.finrank_eq (kerConjEquiv e (N ^ k))]
/-- Conjugation invariance of `weyrStep` under any `K`-linear equivalence `e : V ≃ₗ[K] W`. -/
theorem weyrStep_conj [FiniteDimensional K V] [FiniteDimensional K W] (e : V ≃ₗ[K] W)
    (N : V →ₗ[K] V) (k : ℕ) : weyrStep (e.conj N) k = weyrStep N k := by
  rw [weyrStep_eq_sub, weyrStep_eq_sub, kerNullity_conj e N (k + 1), kerNullity_conj e N k]
/-- Two operators have identical kernel-nullity sequences iff they have identical Weyr steps. -/
theorem kerNullity_iff_weyrStep [FiniteDimensional K V] [FiniteDimensional K W]
    (N₁ : V →ₗ[K] V) (N₂ : W →ₗ[K] W) :
    (∀ k : ℕ, kerNullity N₁ k = kerNullity N₂ k) ↔ (∀ k : ℕ, weyrStep N₁ k = weyrStep N₂ k) := by
  refine ⟨fun h k => by rw [weyrStep_eq_sub, weyrStep_eq_sub, h (k + 1), h k], fun h m => ?_⟩
  rw [← sum_weyrStep_range N₁ m, ← sum_weyrStep_range N₂ m]
  exact Finset.sum_congr rfl (fun k _ => h k)
/-- Kernel-nullity equality for nilpotent operators iff exact Jordan-block multiplicities match. -/
theorem kerNullity_iff_blockMult [FiniteDimensional K V] [FiniteDimensional K W]
    {N₁ : V →ₗ[K] V} {N₂ : W →ₗ[K] W} {n : ℕ} (hN₁ : N₁ ^ n = 0) (hN₂ : N₂ ^ n = 0) :
    (∀ k : ℕ, kerNullity N₁ k = kerNullity N₂ k) ↔
      (∀ b : ℕ, ∀ hb : 1 ≤ b, exactBlockMult N₁ b hb = exactBlockMult N₂ b hb) := by
  rw [kerNullity_iff_weyrStep]
  refine ⟨fun h b hb => by rw [exactBlockMult_eq_sub, exactBlockMult_eq_sub, h (b - 1), h b],
    fun h k => ?_⟩
  by_cases hkn : k ≤ n
  · rw [weyrStep_eq_sum_blockMult hN₁ hkn, weyrStep_eq_sum_blockMult hN₂ hkn]
    exact Finset.sum_congr rfl (fun j _ => h (j + 1) (Nat.le_add_left 1 j))
  · rw [weyrStep_of_pow_eq_zero (pow_zero_of_le (by omega) hN₁),
      weyrStep_of_pow_eq_zero (pow_zero_of_le (by omega) hN₂)]
end ConjAndEquiv
end WeilDeligneKernel

section ZelevinskyJordan
/-- Standard nilpotent Jordan shift operator on `Fin b → K` sending `e_j` to `e_{j + 1}` or `0`. -/
def jordanShiftBlock (K : Type*) [Field K] (b : ℕ) : (Fin b → K) →ₗ[K] (Fin b → K) where
  toFun v i := match hi : i.1 with | 0 => 0 | m + 1 => v ⟨m, Nat.lt_of_succ_lt (hi ▸ i.2)⟩
  map_add' _ _ := by
    ext ⟨_ | _, _⟩
    · simp
    · rfl
  map_smul' _ _ := by
    ext ⟨_ | _, _⟩
    · simp
    · rfl
/-- On basis vector `Pi.single j 1` with `j + 1 < b`, `jordanShiftBlock K b` shifts to `j + 1`. -/
theorem jordanShiftBlock_single_lt (K : Type*) [Field K] {b : ℕ} (j : Fin b) (hj : j.1 + 1 < b) :
    jordanShiftBlock K b (Pi.single j (1 : K) : Fin b → K) =
      (Pi.single ⟨j.1 + 1, hj⟩ (1 : K) : Fin b → K) := by
  ext ⟨_ | m, hi⟩
  · change (0 : K) = (Pi.single (⟨j.1 + 1, hj⟩ : Fin b) (1 : K) : Fin b → K) ⟨0, hi⟩
    rw [Pi.single_eq_of_ne]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · change (Pi.single j (1 : K) : Fin b → K) ⟨m, Nat.lt_of_succ_lt hi⟩ =
      (Pi.single (⟨j.1 + 1, hj⟩ : Fin b) (1 : K) : Fin b → K) ⟨m + 1, hi⟩
    by_cases hmj : m = j.1
    · subst hmj
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun heq => hmj (congrArg Fin.val heq)),
        Pi.single_eq_of_ne (fun heq => hmj (by simpa using congrArg Fin.val heq))]
private theorem jordanShiftBlock_pow_apply (K : Type*) [Field K] (b k : ℕ) (v : Fin b → K)
    (i : Fin b) : ((jordanShiftBlock K b ^ k) v) i =
      if _ : k ≤ i.1 then v ⟨i.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le i.1 k) i.2⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [end_pow_succ_apply]
    rcases i with ⟨_ | m, hi⟩
    · simp [jordanShiftBlock]
    · change ((jordanShiftBlock K b ^ k) v) ⟨m, Nat.lt_of_succ_lt hi⟩ = _
      rw [ih ⟨m, Nat.lt_of_succ_lt hi⟩]
      by_cases hkm : k ≤ m
      · simp only [hkm, Nat.add_le_add_right hkm 1, ↓reduceDIte]
        exact congrArg v (Fin.ext (Nat.succ_sub_succ_eq_sub m k).symm)
      · have hk1 : ¬ (k + 1 ≤ m + 1) := by omega
        simp only [hkm, hk1, ↓reduceDIte]
/-- Exact nilpotency `(jordanShiftBlock K b) ^ b = 0` at exponent `b`. -/
@[scoped simp]
theorem jordanShiftBlock_pow_self (K : Type*) [Field K] (b : ℕ) : jordanShiftBlock K b ^ b = 0 :=
  LinearMap.ext (fun v => funext (fun i => by
    rw [jordanShiftBlock_pow_apply]
    simp [Nat.not_le_of_gt i.2]))
private theorem mem_ker_jordanShiftBlock_pow {K : Type*} [Field K] {b k : ℕ} {v : Fin b → K} :
    v ∈ LinearMap.ker (jordanShiftBlock K b ^ k) ↔ ∀ j : Fin b, j.1 + k < b → v j = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hv j hj => ?_, fun hv => ?_⟩
  · have hi := congrFun hv ⟨j.1 + k, hj⟩
    rw [jordanShiftBlock_pow_apply, Pi.zero_apply] at hi
    simp only [Nat.le_add_left k j.1, ↓reduceDIte] at hi
    exact (Fin.ext (Nat.add_sub_cancel j.1 k) :
      (⟨j.1 + k - k, Nat.lt_of_le_of_lt (Nat.sub_le (j.1 + k) k) hj⟩ : Fin b) = j) ▸ hi
  · ext i
    rw [jordanShiftBlock_pow_apply, Pi.zero_apply]
    split_ifs
    · exact hv _ (by
        dsimp
        omega)
    · rfl
private def kerJordanShiftEquiv (K : Type*) [Field K] (b k : ℕ) :
    (Fin (min k b) → K) ≃ₗ[K] LinearMap.ker (jordanShiftBlock K b ^ k) where
  toFun u := ⟨fun j =>
    if hj : b - min k b ≤ j.1 then u ⟨j.1 - (b - min k b), by omega⟩ else 0, by
      rw [mem_ker_jordanShiftBlock_pow]
      intro j hj
      simp [show ¬ (b - min k b ≤ j.1) by omega]⟩
  map_add' _ _ := Subtype.ext (funext (fun _ => by
    dsimp
    split_ifs
    all_goals simp))
  map_smul' _ _ := Subtype.ext (funext (fun _ => by
    dsimp
    split_ifs
    all_goals simp))
  invFun v t := v.1 ⟨b - min k b + t.1, by omega⟩
  left_inv u := funext (fun t => by
    dsimp
    simp only [Nat.le_add_right (b - min k b) t.1, ↓reduceDIte]
    exact congrArg u (Fin.ext (Nat.add_sub_cancel_left (b - min k b) t.1)))
  right_inv v := Subtype.ext (funext (fun j => by
    dsimp
    split_ifs with hj
    · exact congrArg v.1 (Fin.ext (Nat.add_sub_of_le hj))
    · exact ((mem_ker_jordanShiftBlock_pow.mp v.2) j (by omega)).symm))
/-- Exact kernel nullity `kerNullity (jordanShiftBlock K b) k = min k b` for all `b, k : ℕ`. -/
theorem kerNullity_jordanShiftBlock (K : Type*) [Field K] (b k : ℕ) :
    kerNullity (jordanShiftBlock K b) k = min k b := by
  rw [kerNullity, ← LinearEquiv.finrank_eq (kerJordanShiftEquiv K b k),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
/-- Exact Weyr step `weyrStep (jordanShiftBlock K b) k = if k < b then 1 else 0`. -/
theorem weyrStep_jordanShiftBlock (K : Type*) [Field K] (b k : ℕ) :
    weyrStep (jordanShiftBlock K b) k = if k < b then 1 else 0 := by
  rw [weyrStep_eq_sub, kerNullity_jordanShiftBlock, kerNullity_jordanShiftBlock]
  split_ifs
  all_goals omega
/-- A single Zelevinsky segment parameter `([π, b])` with degree, length, and integer twist. -/
structure ZelevinskySegment where
  /-- Degree `d_i ≥ 1` of the underlying supercuspidal representation `π_i`. -/
  cuspDeg : ℕ
  /-- Segment length `b_i ≥ 1` (size of each associated Jordan block). -/
  segLen : ℕ
  /-- Integer valuation or central-character twist shift attached to `π_i`. -/
  baseTwist : ℤ
/-- A Zelevinsky multisegment parameter `Δ = {([π_i, b_i])}` for `GL_n(E_w)`. -/
structure MultisegmentParam where
  /-- Total ambient dimension `n` of the `GL_n(E_w)` representation. -/
  totalDim : ℕ
  /-- Finite ordered list of Zelevinsky segments constituting `Δ`. -/
  segs : List ZelevinskySegment
/-- Admissibility of a Zelevinsky multisegment parameter (`2 ≤ n` and `∑_i d_i * b_i = n`). -/
def IsAdmissibleMulti (M : MultisegmentParam) : Prop := 2 ≤ M.totalDim ∧ 1 ≤ M.segs.length ∧
    (∀ i : Fin M.segs.length, 1 ≤ (M.segs[i]).cuspDeg ∧ 1 ≤ (M.segs[i]).segLen) ∧
    (∑ i : Fin M.segs.length, (M.segs[i]).cuspDeg * (M.segs[i]).segLen = M.totalDim)
section DiagFamily
variable {K ι : Type*} [Field K] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
/-- Coordinatewise block-diagonal endomorphism on a finite product `∀ i : ι, W i`. -/
def diagEndFamily (T : ∀ i : ι, W i →ₗ[K] W i) : (∀ i : ι, W i) →ₗ[K] (∀ i : ι, W i) where
  toFun v i := T i (v i)
  map_add' u v := funext (fun i => map_add (T i) (u i) (v i))
  map_smul' c v := funext (fun i => map_smul (T i) c (v i))
private theorem diagEndFamily_pow (T : ∀ i : ι, W i →ₗ[K] W i) (k : ℕ) :
    diagEndFamily T ^ k = diagEndFamily (fun i => T i ^ k) := by
  induction k with
  | zero => exact LinearMap.ext (fun _ => rfl)
  | succ k ih =>
    refine LinearMap.ext (fun v => funext (fun i => ?_))
    rw [end_pow_succ_apply, ih]
    exact (end_pow_succ_apply (T i) k (v i)).symm
private def kerDiagEndEquiv (T : ∀ i : ι, W i →ₗ[K] W i) :
    LinearMap.ker (diagEndFamily T) ≃ₗ[K] (∀ i : ι, LinearMap.ker (T i)) where
  toFun v i := ⟨v.1 i, congrFun v.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun i => (u i).1, funext (fun i => (u i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Additivity of `kerNullity` across a finite block-diagonal family `diagEndFamily T`. -/
theorem kerNullity_diagEndFamily [Fintype ι] [∀ i, FiniteDimensional K (W i)]
    (T : ∀ i : ι, W i →ₗ[K] W i) (k : ℕ) :
    kerNullity (diagEndFamily T) k = ∑ i : ι, kerNullity (T i) k := by
  unfold kerNullity
  rw [diagEndFamily_pow, LinearEquiv.finrank_eq (kerDiagEndEquiv (fun i => T i ^ k)),
    Module.finrank_pi_fintype]
/-- Additivity of `weyrStep` across a finite block-diagonal family `diagEndFamily T`. -/
theorem weyrStep_diagEndFamily [Fintype ι] [∀ i, FiniteDimensional K (W i)]
    (T : ∀ i : ι, W i →ₗ[K] W i) (k : ℕ) :
    weyrStep (diagEndFamily T) k = ∑ i : ι, weyrStep (T i) k := by
  have hsum : (∑ i : ι, weyrStep (T i) k) + (∑ i : ι, kerNullity (T i) k) =
      ∑ i : ι, kerNullity (T i) (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => weyrStep_add_kerNullity (T i) k)
  have htot := weyrStep_add_kerNullity (diagEndFamily T) k
  rw [kerNullity_diagEndFamily T k, kerNullity_diagEndFamily T (k + 1)] at htot
  omega
end DiagFamily
/-- Concrete direct-sum Zelevinsky nilpotent monodromy operator `N_Δ` of a multisegment `M`. -/
def zelevinskyMonoOp (K : Type*) [Field K] (M : MultisegmentParam) :
    (∀ i : Fin M.segs.length, Fin (M.segs[i]).cuspDeg → Fin (M.segs[i]).segLen → K) →ₗ[K]
      (∀ i : Fin M.segs.length, Fin (M.segs[i]).cuspDeg → Fin (M.segs[i]).segLen → K) :=
  diagEndFamily (fun i =>
    diagEndFamily (fun _ : Fin (M.segs[i]).cuspDeg => jordanShiftBlock K (M.segs[i]).segLen))
private theorem finrank_zelevinskyDom (K : Type*) [Field K] {M : MultisegmentParam}
    (hM : IsAdmissibleMulti M) : Module.finrank K
      (∀ i : Fin M.segs.length, Fin (M.segs[i]).cuspDeg → Fin (M.segs[i]).segLen → K) =
      M.totalDim := by
  rw [Module.finrank_pi_fintype]
  have hseg : ∀ i : Fin M.segs.length,
      Module.finrank K (Fin (M.segs[i]).cuspDeg → Fin (M.segs[i]).segLen → K) =
        (M.segs[i]).cuspDeg * (M.segs[i]).segLen := fun _ => by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  simp_rw [hseg]
  exact hM.2.2.2
/-- Nilpotency `(zelevinskyMonoOp K M) ^ M.totalDim = 0` for any admissible multisegment `M`. -/
theorem zelevinskyMonoOp_nilp (K : Type*) [Field K] {M : MultisegmentParam}
    (hM : IsAdmissibleMulti M) : zelevinskyMonoOp K M ^ M.totalDim = 0 := by
  unfold zelevinskyMonoOp
  rw [diagEndFamily_pow]
  refine LinearMap.ext (fun v => funext (fun i => funext (fun c => funext (fun j => ?_))))
  change ((diagEndFamily (fun _ : Fin (M.segs[i]).cuspDeg =>
    jordanShiftBlock K (M.segs[i]).segLen) ^ M.totalDim) (v i)) c j = 0
  rw [diagEndFamily_pow]
  change ((jordanShiftBlock K (M.segs[i]).segLen ^ M.totalDim) (v i c)) j = 0
  have hle_sum : (M.segs[i]).cuspDeg * (M.segs[i]).segLen ≤ M.totalDim := hM.2.2.2 ▸
    Finset.single_le_sum (f := fun m : Fin M.segs.length =>
      (M.segs[m]).cuspDeg * (M.segs[m]).segLen) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [pow_zero_of_le ((Nat.le_mul_of_pos_left _ (hM.2.2.1 i).1).trans hle_sum)
    (jordanShiftBlock_pow_self K _)]
  rfl
/-- Analytical kernel-nullity sum `∑_i d_i * min(k, b_i)` of a multisegment parameter `M`. -/
def segNullitySum (M : MultisegmentParam) (k : ℕ) : ℕ :=
  ∑ i : Fin M.segs.length, (M.segs[i]).cuspDeg * min k (M.segs[i]).segLen
/-- Analytical Weyr step sum `∑_{i : k < b_i} d_i` of a multisegment parameter `M`. -/
def segStepSum (M : MultisegmentParam) (k : ℕ) : ℕ :=
  ∑ i : Fin M.segs.length, if k < (M.segs[i]).segLen then (M.segs[i]).cuspDeg else 0
/-- Total supercuspidal multiplicity `∑_{i : b_i = b} d_i` of segments of exact length `b`. -/
def segExactWeight (M : MultisegmentParam) (b : ℕ) : ℕ :=
  ∑ i : Fin M.segs.length, if (M.segs[i]).segLen = b then (M.segs[i]).cuspDeg else 0
/-- Exact Zelevinsky nullity formula `kerNullity (zelevinskyMonoOp K M) k = segNullitySum M k`. -/
theorem kerNullity_zelevinskyMonoOp (K : Type*) [Field K] (M : MultisegmentParam) (k : ℕ) :
    kerNullity (zelevinskyMonoOp K M) k = segNullitySum M k := by
  unfold zelevinskyMonoOp segNullitySum
  rw [kerNullity_diagEndFamily]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [kerNullity_diagEndFamily]
  simp [kerNullity_jordanShiftBlock]
/-- Exact Zelevinsky Weyr step formula `weyrStep (zelevinskyMonoOp K M) k = segStepSum M k`. -/
theorem weyrStep_zelevinskyMonoOp (K : Type*) [Field K] (M : MultisegmentParam) (k : ℕ) :
    weyrStep (zelevinskyMonoOp K M) k = segStepSum M k := by
  unfold zelevinskyMonoOp segStepSum
  rw [weyrStep_diagEndFamily]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [weyrStep_diagEndFamily]
  simp only [weyrStep_jordanShiftBlock]
  split_ifs
  all_goals simp
/-- Exact recovery of `segExactWeight M b` as `exactBlockMult (zelevinskyMonoOp K M) b hb`. -/
theorem blockMult_zelevinskyMonoOp (K : Type*) [Field K] (M : MultisegmentParam) (b : ℕ)
    (hb : 1 ≤ b) : exactBlockMult (zelevinskyMonoOp K M) b hb = segExactWeight M b := by
  have hadd : segExactWeight M b + segStepSum M b = segStepSum M (b - 1) := by
    unfold segExactWeight segStepSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    split_ifs
    all_goals omega
  rw [exactBlockMult_eq_sub, weyrStep_zelevinskyMonoOp, weyrStep_zelevinskyMonoOp]
  omega
/-- Multisegment nullity sums agree for all `k` iff Weyr step sums agree for all `k`. -/
theorem multi_nullity_iff_step (M₁ M₂ : MultisegmentParam) :
    (∀ k : ℕ, segNullitySum M₁ k = segNullitySum M₂ k) ↔
      (∀ k : ℕ, segStepSum M₁ k = segStepSum M₂ k) := by
  simp_rw [← kerNullity_zelevinskyMonoOp ℚ, ← weyrStep_zelevinskyMonoOp ℚ]
  exact kerNullity_iff_weyrStep (zelevinskyMonoOp ℚ M₁) (zelevinskyMonoOp ℚ M₂)
/-- **Jordan Partition Uniqueness**: admissible multisegments match in nullity iff weights match. -/
theorem multi_nullity_iff_weight (K : Type*) [Field K] {M₁ M₂ : MultisegmentParam}
    (hM₁ : IsAdmissibleMulti M₁) (hM₂ : IsAdmissibleMulti M₂) :
    (∀ k : ℕ, kerNullity (zelevinskyMonoOp K M₁) k = kerNullity (zelevinskyMonoOp K M₂) k) ↔
      (∀ b : ℕ, 1 ≤ b → segExactWeight M₁ b = segExactWeight M₂ b) := by
  have hnil₁ := pow_zero_of_le (le_max_left M₁.totalDim M₂.totalDim) (zelevinskyMonoOp_nilp K hM₁)
  have hnil₂ := pow_zero_of_le (le_max_right M₁.totalDim M₂.totalDim) (zelevinskyMonoOp_nilp K hM₂)
  rw [kerNullity_iff_blockMult hnil₁ hnil₂]
  simp_rw [blockMult_zelevinskyMonoOp]
end ZelevinskyJordan

section TaylorYoshidaTheorem
private theorem end_pow_add_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (a b : ℕ) (v : V) : (f ^ (a + b)) v = (f ^ a) ((f ^ b) v) :=
  LinearMap.congr_fun (pow_add f a b) v
/-- Pure weight-monodromy grading `(wdPair, baseWt, wtSpan, wtProj)` on `WeilDelignePair K V`. -/
structure PureWeightGrading (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- Underlying Weil–Deligne pair `(Φ_w, N, q_w, n)`. -/
  wdPair : WeilDelignePair K V
  /-- Central motivic weight `w_0 ∈ ℤ` (in doubled integer normalization). -/
  baseWt : ℤ
  /-- Nonnegative weight half-span `B` bounding nonzero weights inside `[w_0 - B, w_0 + B]`. -/
  wtSpan : ℕ
  /-- Orthogonal weight-space projectors `π_m : V →ₗ[K] V` indexed by `m ∈ ℤ`. -/
  wtProj : ℤ → (V →ₗ[K] V)
/-- Dimension `dim_K range(π_m)` of the `m`-th weight space of `G`. -/
noncomputable def wtDim {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (G : PureWeightGrading K V) (m : ℤ) : ℕ :=
  have _ := ‹FiniteDimensional K V›
  Module.finrank K (LinearMap.range (G.wtProj m))
/-- Jacobson–Morozov weight-monodromy purity predicate with Lefschetz bijections `monoOp ^ r`. -/
def IsWeightPure {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (G : PureWeightGrading K V) : Prop := IsWeilDeligne G.wdPair ∧ 1 ≤ G.wtSpan ∧
    (∀ m : ℤ, (m < G.baseWt - (G.wtSpan : ℤ) ∨ G.baseWt + (G.wtSpan : ℤ) < m) → G.wtProj m = 0) ∧
    (∀ m : ℤ, (G.wtProj m).comp (G.wtProj m) = G.wtProj m) ∧
    (∀ m₁ m₂ : ℤ, m₁ ≠ m₂ → (G.wtProj m₁).comp (G.wtProj m₂) = 0) ∧
    (∑ t ∈ Finset.range (2 * G.wtSpan + 1),
      G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t : ℤ)) = LinearMap.id) ∧
    (∀ m : ℤ, G.wdPair.frobOp.toLinearMap.comp (G.wtProj m) =
      (G.wtProj m).comp G.wdPair.frobOp.toLinearMap) ∧
    (∀ m : ℤ, G.wdPair.monoOp.comp (G.wtProj m) = (G.wtProj (m + 2)).comp G.wdPair.monoOp) ∧
    (∀ r : ℕ, (∀ v : V, G.wtProj (G.baseWt - (r : ℤ)) v = v → (G.wdPair.monoOp ^ r) v = 0 → v = 0) ∧
      (∀ w : V, G.wtProj (G.baseWt + (r : ℤ)) w = w →
        ∃ v : V, G.wtProj (G.baseWt - (r : ℤ)) v = v ∧ (G.wdPair.monoOp ^ r) v = w))
section PureWeightProofs
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
private theorem mem_range_wtProj_iff {G : PureWeightGrading K V} (hG : IsWeightPure G)
    (m : ℤ) (v : V) : v ∈ LinearMap.range (G.wtProj m) ↔ G.wtProj m v = v :=
  ⟨fun ⟨u, hu⟩ => hu ▸ LinearMap.congr_fun (hG.2.2.2.1 m) u, fun hv => ⟨v, hv⟩⟩
private theorem wtDim_eq_zero_of_out [FiniteDimensional K V] {G : PureWeightGrading K V}
    (hG : IsWeightPure G)
    {m : ℤ} (hm : m < G.baseWt - (G.wtSpan : ℤ) ∨ G.baseWt + (G.wtSpan : ℤ) < m) :
    wtDim G m = 0 := by rw [wtDim, hG.2.2.1 m hm, LinearMap.range_zero, finrank_bot]
private theorem monoOp_pow_comp_wtProj {G : PureWeightGrading K V} (hG : IsWeightPure G)
    (k : ℕ) (m : ℤ) : (G.wdPair.monoOp ^ k).comp (G.wtProj m) =
      (G.wtProj (m + 2 * (k : ℤ))).comp (G.wdPair.monoOp ^ k) := by
  induction k generalizing m with
  | zero => exact LinearMap.ext (fun _ => by simp)
  | succ k ih =>
    refine LinearMap.ext (fun v => ?_)
    simp only [LinearMap.comp_apply, end_pow_succ_apply]
    have hstep := LinearMap.congr_fun (hG.2.2.2.2.2.2.2.1 (m + 2 * (k : ℤ)))
      ((G.wdPair.monoOp ^ k) v)
    have hih := LinearMap.congr_fun (ih m) v
    simp only [LinearMap.comp_apply] at hstep hih
    rw [hih, hstep]
    exact congrArg (fun z => G.wtProj z (G.wdPair.monoOp ((G.wdPair.monoOp ^ k) v))) (by omega)
private def invSubProjEquiv {G : PureWeightGrading K V} (hG : IsWeightPure G) (U : Submodule K V)
    (hU : ∀ m : ℤ, ∀ u ∈ U, G.wtProj m u ∈ U) : U ≃ₗ[K] (∀ t : Fin (2 * G.wtSpan + 1),
      ↥(U ⊓ LinearMap.range (G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t.1 : ℤ))))) where
  toFun u t := ⟨G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t.1 : ℤ)) u.1, ⟨hU _ u.1 u.2, ⟨u.1, rfl⟩⟩⟩
  map_add' u v := funext (fun _ => Subtype.ext (map_add _ u.1 v.1))
  map_smul' c u := funext (fun _ => Subtype.ext (map_smul _ c u.1))
  invFun f := ⟨∑ t : Fin (2 * G.wtSpan + 1), (f t).1, Submodule.sum_mem U (fun t _ => (f t).2.1)⟩
  left_inv u := Subtype.ext (by
    dsimp
    rw [Fin.sum_univ_eq_sum_range (fun t => G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t : ℤ)) u.1)]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hG.2.2.2.2.2.1 u.1)
  right_inv f := funext (fun t₀ => Subtype.ext (by
    dsimp
    rw [map_sum, Finset.sum_eq_single t₀]
    · exact (mem_range_wtProj_iff hG _ (f t₀).1).mp (f t₀).2.2
    · intro t _ hne
      rw [← (mem_range_wtProj_iff hG _ (f t).1).mp (f t).2.2]
      have hne_z : G.baseWt - (G.wtSpan : ℤ) + (t₀.1 : ℤ) ≠
          G.baseWt - (G.wtSpan : ℤ) + (t.1 : ℤ) := fun heq => hne (Fin.ext (by omega))
      simpa using LinearMap.congr_fun (hG.2.2.2.2.1 _ _ hne_z) (f t).1
    · exact fun ht₀ => False.elim (ht₀ (Finset.mem_univ t₀))))
private theorem finrank_invSub_eq_sum [FiniteDimensional K V] {G : PureWeightGrading K V}
    (hG : IsWeightPure G) (U : Submodule K V) (hU : ∀ m : ℤ, ∀ u ∈ U, G.wtProj m u ∈ U) :
    Module.finrank K U = ∑ t ∈ Finset.range (2 * G.wtSpan + 1), Module.finrank K
      ↥(U ⊓ LinearMap.range (G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t : ℤ)))) := by
  rw [LinearEquiv.finrank_eq (invSubProjEquiv hG U hU), Module.finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun t => Module.finrank K
    ↥(U ⊓ LinearMap.range (G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t : ℤ))))) (2 * G.wtSpan + 1)
/-- Hard Lefschetz weight-space symmetry `wtDim G (baseWt - r) = wtDim G (baseWt + r)`. -/
theorem wtDim_symm [FiniteDimensional K V] {G : PureWeightGrading K V} (hG : IsWeightPure G)
    (r : ℕ) : wtDim G (G.baseWt - (r : ℤ)) = wtDim G (G.baseWt + (r : ℤ)) := by
  let f : LinearMap.range (G.wtProj (G.baseWt - (r : ℤ))) →ₗ[K]
      LinearMap.range (G.wtProj (G.baseWt + (r : ℤ))) :=
    LinearMap.restrict (G.wdPair.monoOp ^ r) (fun v hv => by
      rw [mem_range_wtProj_iff hG] at hv ⊢
      have hcomm := LinearMap.congr_fun (monoOp_pow_comp_wtProj hG r (G.baseWt - (r : ℤ))) v
      simp only [LinearMap.comp_apply] at hcomm
      rw [hv, show G.baseWt - (r : ℤ) + 2 * (r : ℤ) = G.baseWt + (r : ℤ) by ring] at hcomm
      exact hcomm.symm)
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨fun u₁ u₂ heq => ?_, fun w => ?_⟩)
  · have hsub : f (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
    exact Subtype.ext (sub_eq_zero.mp ((hG.2.2.2.2.2.2.2.2 r).1 (u₁.1 - u₂.1)
      ((mem_range_wtProj_iff hG _ _).mp (u₁ - u₂).2) (congrArg Subtype.val hsub)))
  · rcases (hG.2.2.2.2.2.2.2.2 r).2 w.1 ((mem_range_wtProj_iff hG _ _).mp w.2) with ⟨v, hv, hrv⟩
    exact ⟨⟨v, (mem_range_wtProj_iff hG _ _).mpr hv⟩, Subtype.ext hrv⟩
private theorem monoOp_pow_wtProj_pre {G : PureWeightGrading K V} (hG : IsWeightPure G)
    (k : ℕ) (m : ℤ) (x : V) : (G.wdPair.monoOp ^ k) (G.wtProj (m - 2 * (k : ℤ)) x) =
      G.wtProj m ((G.wdPair.monoOp ^ k) x) := by
  have hcomm := LinearMap.congr_fun (monoOp_pow_comp_wtProj hG k (m - 2 * (k : ℤ))) x
  simp only [LinearMap.comp_apply] at hcomm
  rwa [show m - 2 * (k : ℤ) + 2 * (k : ℤ) = m by ring] at hcomm
private theorem weyrPiece_bot_of_lt {G : PureWeightGrading K V} (hG : IsWeightPure G)
    (k : ℕ) {m : ℤ} (hm : m < G.baseWt + (k : ℤ)) :
    ((LinearMap.range (G.wdPair.monoOp ^ k) ⊓ LinearMap.ker G.wdPair.monoOp) ⊓
      LinearMap.range (G.wtProj m)) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rcases Submodule.mem_inf.mp hy with ⟨hy1, hym⟩
  rcases Submodule.mem_inf.mp hy1 with ⟨⟨x, rfl⟩, hker⟩
  rw [LinearMap.mem_ker] at hker
  let v : V := G.wtProj (m - 2 * (k : ℤ)) x
  have hkv : (G.wdPair.monoOp ^ k) v = (G.wdPair.monoOp ^ k) x :=
    (monoOp_pow_wtProj_pre hG k m x).trans ((mem_range_wtProj_iff hG m _).mp hym)
  let s : ℕ := (G.baseWt + 2 * (k : ℤ) - m).toNat
  have hms : m - 2 * (k : ℤ) = G.baseWt - (s : ℤ) := by omega
  have hpv : G.wtProj (G.baseWt - (s : ℤ)) v = v :=
    hms ▸ LinearMap.congr_fun (hG.2.2.2.1 (m - 2 * (k : ℤ))) x
  have hsv : (G.wdPair.monoOp ^ s) v = 0 := by
    rw [show s = (s - (k + 1)) + (k + 1) by omega, end_pow_add_apply, end_pow_succ_apply,
      hkv, hker, map_zero]
  rw [← hkv, (hG.2.2.2.2.2.2.2.2 s).1 v hpv hsv, map_zero]
  exact Submodule.zero_mem ⊥
private def monoRestrPos {G : PureWeightGrading K V} (hG : IsWeightPure G) (r : ℕ) :
    LinearMap.range (G.wtProj (G.baseWt + (r : ℤ))) →ₗ[K]
      LinearMap.range (G.wtProj (G.baseWt + ((r + 2 : ℕ) : ℤ))) :=
  LinearMap.restrict G.wdPair.monoOp (fun v hv => by
    rw [mem_range_wtProj_iff hG] at hv ⊢
    have hcomm := LinearMap.congr_fun (hG.2.2.2.2.2.2.2.1 (G.baseWt + (r : ℤ))) v
    simp only [LinearMap.comp_apply] at hcomm
    rw [hv, show G.baseWt + (r : ℤ) + 2 = G.baseWt + ((r + 2 : ℕ) : ℤ) by omega] at hcomm
    exact hcomm.symm)
private theorem monoRestrPos_surj {G : PureWeightGrading K V} (hG : IsWeightPure G) (r : ℕ) :
    Function.Surjective (monoRestrPos hG r) := fun z => by
  rcases (hG.2.2.2.2.2.2.2.2 (r + 2)).2 z.1 ((mem_range_wtProj_iff hG _ _).mp z.2) with
    ⟨u, hu, hru⟩
  refine ⟨⟨(G.wdPair.monoOp ^ (r + 1)) u, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_range_wtProj_iff hG]
    have hcomm := LinearMap.congr_fun
      (monoOp_pow_comp_wtProj hG (r + 1) (G.baseWt - ((r + 2 : ℕ) : ℤ))) u
    simp only [LinearMap.comp_apply] at hcomm
    rw [hu, show G.baseWt - ((r + 2 : ℕ) : ℤ) + 2 * ((r + 1 : ℕ) : ℤ) =
      G.baseWt + (r : ℤ) by omega] at hcomm
    exact hcomm.symm
  · change G.wdPair.monoOp ((G.wdPair.monoOp ^ (r + 1)) u) = z.1
    rwa [← end_pow_succ_apply]
/-- Above `baseWt`, weight dimensions decrease along parity steps: `wtDim (w_0 + r + 2) ≤ wtDim`. -/
theorem wtDim_succ_two_le [FiniteDimensional K V] {G : PureWeightGrading K V}
    (hG : IsWeightPure G) (r : ℕ) :
    wtDim G (G.baseWt + (r : ℤ) + 2) ≤ wtDim G (G.baseWt + (r : ℤ)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (monoRestrPos hG r)
  rw [LinearMap.range_eq_top.mpr (monoRestrPos_surj hG r), finrank_top] at hrn
  dsimp [wtDim]
  rw [← show G.baseWt + ((r + 2 : ℕ) : ℤ) = G.baseWt + (r : ℤ) + 2 by omega]
  omega
private theorem weyrPiece_finrank_of_ge [FiniteDimensional K V] {G : PureWeightGrading K V}
    (hG : IsWeightPure G) {k r : ℕ} (hkr : k ≤ r) :
    Module.finrank K ↥((LinearMap.range (G.wdPair.monoOp ^ k) ⊓ LinearMap.ker G.wdPair.monoOp) ⊓
        LinearMap.range (G.wtProj (G.baseWt + (r : ℤ)))) +
      wtDim G (G.baseWt + (r : ℤ) + 2) = wtDim G (G.baseWt + (r : ℤ)) := by
  have hsub : LinearMap.range (G.wtProj (G.baseWt + (r : ℤ))) ≤
      LinearMap.range (G.wdPair.monoOp ^ k) := fun w hw => by
    rcases (hG.2.2.2.2.2.2.2.2 r).2 w ((mem_range_wtProj_iff hG _ _).mp hw) with ⟨v, _, hrv⟩
    let d : ℕ := r - k
    exact ⟨(G.wdPair.monoOp ^ d) v,
      by rw [← hrv, (Nat.add_sub_of_le hkr : k + d = r).symm, end_pow_add_apply]⟩
  have hinf : ((LinearMap.range (G.wdPair.monoOp ^ k) ⊓ LinearMap.ker G.wdPair.monoOp) ⊓
      LinearMap.range (G.wtProj (G.baseWt + (r : ℤ)))) =
      LinearMap.ker G.wdPair.monoOp ⊓ LinearMap.range (G.wtProj (G.baseWt + (r : ℤ))) :=
    Submodule.ext (fun _ => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hsub h.2, h.1⟩, h.2⟩⟩)
  let eKer : LinearMap.ker (monoRestrPos hG r) ≃ₗ[K]
      ↥(LinearMap.ker G.wdPair.monoOp ⊓ LinearMap.range (G.wtProj (G.baseWt + (r : ℤ)))) :=
    { toFun := fun u => ⟨u.1.1, ⟨congrArg Subtype.val u.2, u.1.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨⟨v.1, v.2.2⟩, Subtype.ext v.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker (monoRestrPos hG r)
  rw [LinearMap.range_eq_top.mpr (monoRestrPos_surj hG r), finrank_top,
    LinearEquiv.finrank_eq eKer] at hrn
  rw [hinf]
  dsimp [wtDim]
  rw [← show G.baseWt + ((r + 2 : ℕ) : ℤ) = G.baseWt + (r : ℤ) + 2 by omega]
  omega
private theorem sum_two_step_diff (f : ℕ → ℕ) (hmono : ∀ r : ℕ, f (r + 2) ≤ f r) (k d : ℕ) :
    (∑ r ∈ Finset.Ico k (k + d), (f r - f (r + 2))) + f (k + d) + f (k + d + 1) =
      f k + f (k + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle := hmono (k + d)
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k d),
      show k + d + 1 + 1 = k + d + 2 from rfl]
    omega
/-- **Jacobson–Morozov Weight-to-Weyr**: `weyrStep N k = wtDim (w_0 + k) + wtDim (w_0 + k + 1)`. -/
theorem weyrStep_eq_wtDim_pair [FiniteDimensional K V] {G : PureWeightGrading K V}
    (hG : IsWeightPure G) (k : ℕ) : weyrStep G.wdPair.monoOp k =
      wtDim G (G.baseWt + (k : ℤ)) + wtDim G (G.baseWt + (k : ℤ) + 1) := by
  let U : Submodule K V := LinearMap.range (G.wdPair.monoOp ^ k) ⊓ LinearMap.ker G.wdPair.monoOp
  have hU : ∀ m : ℤ, ∀ u ∈ U, G.wtProj m u ∈ U := fun m u hu => by
    rcases Submodule.mem_inf.mp hu with ⟨⟨x, rfl⟩, hker⟩
    rw [LinearMap.mem_ker] at hker
    refine Submodule.mem_inf.mpr ⟨⟨G.wtProj (m - 2 * (k : ℤ)) x, monoOp_pow_wtProj_pre hG k m x⟩,
      ?_⟩
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun (hG.2.2.2.2.2.2.2.1 m) ((G.wdPair.monoOp ^ k) x)
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hker, map_zero]
  have hbot : ∀ t : ℕ, (t : ℤ) < (G.wtSpan : ℤ) + (k : ℤ) → Module.finrank K
      ↥(U ⊓ LinearMap.range (G.wtProj (G.baseWt - (G.wtSpan : ℤ) + (t : ℤ)))) = 0 := fun t ht => by
    rw [weyrPiece_bot_of_lt hG k (by omega), finrank_bot]
  rw [weyrStep_eq_range_inf_ker, finrank_invSub_eq_sum hG U hU]
  by_cases hkb : k ≤ G.wtSpan
  · rw [show 2 * G.wtSpan + 1 = (G.wtSpan + k) + (G.wtSpan + 1 - k) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun t ht => hbot t (by
        rw [Finset.mem_range] at ht
        omega)), zero_add]
    let f : ℕ → ℕ := fun r => wtDim G (G.baseWt + (r : ℤ))
    have hhigh : ∑ s ∈ Finset.range (G.wtSpan + 1 - k), Module.finrank K ↥(U ⊓ LinearMap.range
          (G.wtProj (G.baseWt - (G.wtSpan : ℤ) + ((G.wtSpan + k + s : ℕ) : ℤ)))) =
        ∑ r ∈ Finset.Ico k (k + (G.wtSpan + 1 - k)), (f r - f (r + 2)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr
        (congrArg Finset.range (Nat.add_sub_cancel_left k (G.wtSpan + 1 - k)).symm) (fun s _ => ?_)
      rw [show G.baseWt - (G.wtSpan : ℤ) + ((G.wtSpan + k + s : ℕ) : ℤ) =
        G.baseWt + ((k + s : ℕ) : ℤ) by omega]
      have hpiece := weyrPiece_finrank_of_ge hG (Nat.le_add_right k s)
      have hf2 : f (k + s + 2) = wtDim G (G.baseWt + ((k + s : ℕ) : ℤ) + 2) :=
        congrArg (wtDim G) (by omega)
      dsimp only [U]
      rw [show f (k + s) = wtDim G (G.baseWt + ((k + s : ℕ) : ℤ)) from rfl, hf2]
      omega
    rw [hhigh]
    have htel := sum_two_step_diff f (fun r => by
      change wtDim G (G.baseWt + ((r + 2 : ℕ) : ℤ)) ≤ wtDim G (G.baseWt + (r : ℤ))
      rw [show G.baseWt + ((r + 2 : ℕ) : ℤ) = G.baseWt + (r : ℤ) + 2 by omega]
      exact wtDim_succ_two_le hG r) k (G.wtSpan + 1 - k)
    have hd : k + (G.wtSpan + 1 - k) = G.wtSpan + 1 := Nat.add_sub_of_le (by omega)
    have hz1 : f (k + (G.wtSpan + 1 - k)) = 0 :=
      hd.symm ▸ wtDim_eq_zero_of_out hG (Or.inr (by omega))
    have hz2 : f (k + (G.wtSpan + 1 - k) + 1) = 0 :=
      hd.symm ▸ wtDim_eq_zero_of_out hG (Or.inr (by omega))
    rw [hz1, hz2, add_zero, add_zero] at htel
    rw [htel]
    exact congrArg (f k + ·) (congrArg (wtDim G) (by omega))
  · rw [Finset.sum_eq_zero (fun t ht => hbot t (by
        rw [Finset.mem_range] at ht
        omega)), wtDim_eq_zero_of_out hG (Or.inr (by omega)),
      wtDim_eq_zero_of_out hG (Or.inr (by omega)), add_zero]
/-- Exact Jordan-block multiplicity from primitive Frobenius weight differences. -/
theorem blockMult_eq_wtDim_diff [FiniteDimensional K V] {G : PureWeightGrading K V}
    (hG : IsWeightPure G) {b : ℕ} (hb : 1 ≤ b) : exactBlockMult G.wdPair.monoOp b hb =
      wtDim G (G.baseWt + ((b - 1 : ℕ) : ℤ)) - wtDim G (G.baseWt + ((b - 1 : ℕ) : ℤ) + 2) := by
  have hle := wtDim_succ_two_le hG (b - 1)
  have h1 := weyrStep_eq_wtDim_pair hG (b - 1)
  have h2 := weyrStep_eq_wtDim_pair hG b
  rw [show G.baseWt + (b : ℤ) + 1 = G.baseWt + ((b - 1 : ℕ) : ℤ) + 2 by omega,
    show G.baseWt + (b : ℤ) = G.baseWt + ((b - 1 : ℕ) : ℤ) + 1 by omega] at h2
  rw [exactBlockMult_eq_sub, h1, h2]
  omega
end PureWeightProofs
/-- Pure weight-monodromy rigidity: equal central weight and weight dimensions force equal Weyr. -/
theorem taylor_yoshida_pure_eq {K V W : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {G₁ : PureWeightGrading K V} {G₂ : PureWeightGrading K W}
    (hG₁ : IsWeightPure G₁) (hG₂ : IsWeightPure G₂) (hw : G₁.baseWt = G₂.baseWt)
    (hspec : ∀ m : ℤ, wtDim G₁ m = wtDim G₂ m) (k : ℕ) :
    weyrStep G₁.wdPair.monoOp k = weyrStep G₂.wdPair.monoOp k ∧
      kerNullity G₁.wdPair.monoOp k = kerNullity G₂.wdPair.monoOp k := by
  have hstep : ∀ j : ℕ, weyrStep G₁.wdPair.monoOp j = weyrStep G₂.wdPair.monoOp j := fun j => by
    rw [weyrStep_eq_wtDim_pair hG₁ j, weyrStep_eq_wtDim_pair hG₂ j, hw, hspec, hspec]
  exact ⟨hstep k, (kerNullity_iff_weyrStep G₁.wdPair.monoOp G₂.wdPair.monoOp).mpr hstep k⟩
/-- Frobenius weight multiplicity of weight `m ∈ ℤ` in a Zelevinsky multisegment `M` at `w₀`. -/
def zelevinskyWtMult (M : MultisegmentParam) (w₀ m : ℤ) : ℕ := ∑ i : Fin M.segs.length,
    if |m - w₀| ≤ ((M.segs[i]).segLen : ℤ) - 1 ∧
        (m - w₀ + ((M.segs[i]).segLen : ℤ) - 1) % 2 = 0 then (M.segs[i]).cuspDeg else 0
/-- Consecutive Frobenius weight multiplicities sum to `segStepSum M k` for admissible `M`. -/
theorem zelevinskyWtMult_pair_eq {M : MultisegmentParam} (hM : IsAdmissibleMulti M)
    (w₀ : ℤ) (k : ℕ) : zelevinskyWtMult M w₀ (w₀ + (k : ℤ)) +
      zelevinskyWtMult M w₀ (w₀ + (k : ℤ) + 1) = segStepSum M k := by
  unfold zelevinskyWtMult segStepSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hb : 1 ≤ (M.segs[i]).segLen := (hM.2.2.1 i).2
  generalize (M.segs[i]).segLen = b at hb ⊢
  generalize (M.segs[i]).cuspDeg = d
  rw [show w₀ + (k : ℤ) - w₀ = (k : ℤ) by ring, show w₀ + (k : ℤ) + 1 - w₀ = (k : ℤ) + 1 by ring,
    abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (by positivity)]
  split_ifs
  all_goals omega
/-- Local-global comparison parameter at a finite place `w ∤ ℓ`. -/
structure CuspidalLocalRec (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- Residue characteristic `p_w` of the local base field `E_w`. -/
  resChar : ℕ
  /-- Rational prime `ℓ` of the Galois representation coefficient field (`p_w ≠ ℓ`). -/
  ellChar : ℕ
  /-- Pure weight-monodromy Galois Weil–Deligne grading `WD(ρ_{Π, ι}|_{G_{E_w}})`. -/
  galPure : PureWeightGrading K V
  /-- Automorphic Zelevinsky multisegment parameter of `rec_{E_w}(Π_w ⊗ |det|^{(1 - n)/2})`. -/
  autoMulti : MultisegmentParam
section LocalRecAndConductor
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Compatibility hypotheses relating a pure weight-monodromy grading to a multisegment. -/
def IsCuspidalRec [CharZero K] [FiniteDimensional K V] (R : CuspidalLocalRec K V) : Prop :=
  2 ≤ R.resChar ∧ 2 ≤ R.ellChar ∧ R.resChar ≠ R.ellChar ∧
    IsWeightPure R.galPure ∧ IsAdmissibleMulti R.autoMulti ∧
    (∀ m : ℤ, wtDim R.galPure m = zelevinskyWtMult R.autoMulti R.galPure.baseWt m)
/-- Algebraic monodromy–Jordan equality from pure weight-monodromy data (`IsCuspidalRec`). -/
theorem taylor_yoshida_jordan_eq [CharZero K] [FiniteDimensional K V]
    {R : CuspidalLocalRec K V} (hR : IsCuspidalRec R) (k : ℕ) :
    kerNullity R.galPure.wdPair.monoOp k = kerNullity (zelevinskyMonoOp K R.autoMulti) k ∧
      weyrStep R.galPure.wdPair.monoOp k = weyrStep (zelevinskyMonoOp K R.autoMulti) k := by
  have hstep : ∀ j : ℕ, weyrStep R.galPure.wdPair.monoOp j =
      weyrStep (zelevinskyMonoOp K R.autoMulti) j := fun j => by
    rw [weyrStep_eq_wtDim_pair hR.2.2.2.1 j, hR.2.2.2.2.2, hR.2.2.2.2.2,
      zelevinskyWtMult_pair_eq hR.2.2.2.2.1 R.galPure.baseWt j,
      weyrStep_zelevinskyMonoOp K R.autoMulti j]
  exact ⟨(kerNullity_iff_weyrStep R.galPure.wdPair.monoOp (zelevinskyMonoOp K R.autoMulti)).mpr
    hstep k, hstep k⟩
/-- Exact Jordan-block multiplicity matching under `IsCuspidalRec` for every block size `b ≥ 1`. -/
theorem taylor_yoshida_block_eq [CharZero K] [FiniteDimensional K V] {R : CuspidalLocalRec K V}
    (hR : IsCuspidalRec R) {b : ℕ} (hb : 1 ≤ b) : exactBlockMult R.galPure.wdPair.monoOp b hb =
      exactBlockMult (zelevinskyMonoOp K R.autoMulti) b hb ∧
      exactBlockMult R.galPure.wdPair.monoOp b hb = segExactWeight R.autoMulti b := by
  have heq : exactBlockMult R.galPure.wdPair.monoOp b hb =
      exactBlockMult (zelevinskyMonoOp K R.autoMulti) b hb := by
    rw [exactBlockMult_eq_sub, exactBlockMult_eq_sub,
      (taylor_yoshida_jordan_eq hR (b - 1)).2, (taylor_yoshida_jordan_eq hR b).2]
  exact ⟨heq, heq.trans (blockMult_zelevinskyMonoOp K R.autoMulti b hb)⟩
private theorem finrank_inf_ker_le [FiniteDimensional K V] (invSub : Submodule K V)
    (N : V →ₗ[K] V) : Module.finrank K ↥(invSub ⊓ LinearMap.ker N) ≤ Module.finrank K invSub :=
  Submodule.finrank_mono inf_le_left
/-- Unipotent-invariant local Euler `L`-polynomial degree `dim_K (V^{I_w} ⊓ ker N)`. -/
noncomputable def localLDeg [FiniteDimensional K V] (invSub : Submodule K V) (N : V →ₗ[K] V) : ℕ :=
  have _ := ‹FiniteDimensional K V›
  Module.finrank K ↥(invSub ⊓ LinearMap.ker N)
/-- Guarded monodromy defect `dim_K V^{I_w} - dim_K (V^{I_w})^{N = 0}` on `invSub ≤ V`. -/
noncomputable def monodromyDefect [FiniteDimensional K V] (invSub : Submodule K V)
    (N : V →ₗ[K] V) : ℕ :=
  if localLDeg invSub N ≤ Module.finrank K invSub then Module.finrank K invSub - localLDeg invSub N
  else 0
private theorem monodromyDefect_eq_sub [FiniteDimensional K V] (invSub : Submodule K V)
    (N : V →ₗ[K] V) : monodromyDefect invSub N = Module.finrank K invSub - localLDeg invSub N := by
  unfold monodromyDefect localLDeg
  simp [finrank_inf_ker_le invSub N]
/-- Local Artin conductor `wildSwan + monodromyDefect invSub N` of a Weil–Deligne representation. -/
noncomputable def artinConductor [FiniteDimensional K V] (wildSwan : ℕ) (invSub : Submodule K V)
    (N : V →ₗ[K] V) : ℕ := wildSwan + monodromyDefect invSub N
/-- Complementary identity `localLDeg invSub N + monodromyDefect invSub N = finrank K invSub`. -/
@[scoped simp]
theorem localLDeg_add_defect [FiniteDimensional K V] (invSub : Submodule K V) (N : V →ₗ[K] V) :
    localLDeg invSub N + monodromyDefect invSub N = Module.finrank K invSub := by
  have hle : localLDeg invSub N ≤ Module.finrank K invSub := finrank_inf_ker_le invSub N
  rw [monodromyDefect_eq_sub]
  omega
/-- On unramified inertia, `artinConductor 0 ⊤ N = finrank K V - kerNullity N 1`. -/
theorem artinConductor_unram_sub [FiniteDimensional K V] (N : V →ₗ[K] V) :
    kerNullity N 1 ≤ Module.finrank K V ∧
      artinConductor 0 (⊤ : Submodule K V) N = Module.finrank K V - kerNullity N 1 :=
  ⟨Submodule.finrank_le _, by
    rw [artinConductor, zero_add, monodromyDefect_eq_sub, finrank_top, localLDeg, kerNullity,
      top_inf_eq, pow_one]⟩
/-- On unramified inertia, `artinConductor 0 ⊤ N` coincides with `finrank K (LinearMap.range N)`. -/
theorem artinConductor_unram_range [FiniteDimensional K V] (N : V →ₗ[K] V) :
    artinConductor 0 (⊤ : Submodule K V) N = Module.finrank K (LinearMap.range N) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker N
  have hsub := (artinConductor_unram_sub N).2
  rw [kerNullity, pow_one] at hsub
  omega
end LocalRecAndConductor
/-- Analytical formula `∑_i d_i * (b_i - 1)` for the unramified Artin conductor of `M`. -/
theorem artinConductor_zelevinsky (K : Type*) [Field K] {M : MultisegmentParam}
    (hM : IsAdmissibleMulti M) : artinConductor 0 ⊤ (zelevinskyMonoOp K M) =
      ∑ i : Fin M.segs.length, (M.segs[i]).cuspDeg * ((M.segs[i]).segLen - 1) := by
  rw [(artinConductor_unram_sub (zelevinskyMonoOp K M)).2, finrank_zelevinskyDom K hM,
    kerNullity_zelevinskyMonoOp K M 1, ← hM.2.2.2]
  unfold segNullitySum
  have hadd : (∑ i : Fin M.segs.length, (M.segs[i]).cuspDeg * ((M.segs[i]).segLen - 1)) +
      (∑ i : Fin M.segs.length, (M.segs[i]).cuspDeg * min 1 (M.segs[i]).segLen) =
      ∑ i : Fin M.segs.length, (M.segs[i]).cuspDeg * (M.segs[i]).segLen := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hb := (hM.2.2.1 i).2
    rw [Nat.min_eq_left hb, ← Nat.mul_add, Nat.sub_add_cancel hb]
  omega
/-- Single-segment Steinberg multisegment parameter `(d = 1, b = n)` on `GL_n(E_w)`. -/
def steinbergMulti (n : ℕ) : MultisegmentParam := ⟨n, [⟨1, n, 0⟩]⟩
/-- Steinberg specialization (`2 ≤ n`): `kerNullity = 1` and `artinConductor = n - 1 ≥ 1`. -/
theorem steinberg_conductor_eq (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    IsAdmissibleMulti (steinbergMulti n) ∧
      kerNullity (zelevinskyMonoOp K (steinbergMulti n)) 1 = 1 ∧
      artinConductor 0 ⊤ (zelevinskyMonoOp K (steinbergMulti n)) = n - 1 ∧
      1 ≤ artinConductor 0 ⊤ (zelevinskyMonoOp K (steinbergMulti n)) := by
  have hadm : IsAdmissibleMulti (steinbergMulti n) := ⟨hn, le_rfl, fun i => by
      rw [(Fin.ext (Nat.lt_one_iff.mp i.2) : i = ⟨0, Nat.zero_lt_one⟩)]
      exact ⟨le_rfl, Nat.le_trans (by decide : 1 ≤ 2) hn⟩,
    (Fin.sum_univ_one (f := fun i =>
      ((steinbergMulti n).segs[i]).cuspDeg * ((steinbergMulti n).segs[i]).segLen)).trans
      (Nat.one_mul n)⟩
  have hker : kerNullity (zelevinskyMonoOp K (steinbergMulti n)) 1 = 1 :=
    (kerNullity_zelevinskyMonoOp K (steinbergMulti n) 1).trans ((Fin.sum_univ_one (f := fun i =>
      ((steinbergMulti n).segs[i]).cuspDeg * min 1 ((steinbergMulti n).segs[i]).segLen)).trans
      ((Nat.one_mul (min 1 n)).trans (Nat.min_eq_left (by omega))))
  have hcond : artinConductor 0 ⊤ (zelevinskyMonoOp K (steinbergMulti n)) = n - 1 :=
    (artinConductor_zelevinsky K hadm).trans ((Fin.sum_univ_one (f := fun i =>
      ((steinbergMulti n).segs[i]).cuspDeg * (((steinbergMulti n).segs[i]).segLen - 1))).trans
      (Nat.one_mul (n - 1)))
  exact ⟨hadm, hker, hcond, by omega⟩
/-- Unramified principal series (`∀ i, b_i = 1`): `N = 0`, `kerNullity = n`, and conductor `0`. -/
theorem principal_conductor_eq (K : Type*) [Field K] {M : MultisegmentParam}
    (hM : IsAdmissibleMulti M) (hlen : ∀ i : Fin M.segs.length, (M.segs[i]).segLen = 1) :
    zelevinskyMonoOp K M = 0 ∧ kerNullity (zelevinskyMonoOp K M) 1 = M.totalDim ∧
      artinConductor 0 ⊤ (zelevinskyMonoOp K M) = 0 := by
  have hzero : zelevinskyMonoOp K M = 0 :=
    LinearMap.ext (fun _ => funext (fun i => funext (fun _ => funext (fun j => by
      rcases j with ⟨_ | m, hj⟩
      · rfl
      · exfalso
        have hji : m + 1 < 1 := hlen i ▸ hj
        omega))))
  refine ⟨hzero, by rw [hzero, kerNullity_zero_op_succ 0, finrank_zelevinskyDom K hM], ?_⟩
  rw [artinConductor_zelevinsky K hM]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [hlen i]
  simp
/-- Exact matching of local Artin conductors and `L`-polynomial degrees under `IsCuspidalRec`. -/
theorem taylor_yoshida_cond_eq {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {R : CuspidalLocalRec K V}
    (hR : IsCuspidalRec R) (wildSwan : ℕ) : artinConductor wildSwan ⊤ R.galPure.wdPair.monoOp =
      artinConductor wildSwan ⊤ (zelevinskyMonoOp K R.autoMulti) ∧
      localLDeg ⊤ R.galPure.wdPair.monoOp = localLDeg ⊤ (zelevinskyMonoOp K R.autoMulti) := by
  have hker_m := (taylor_yoshida_jordan_eq hR (max R.galPure.wdPair.nilpExp R.autoMulti.totalDim)).1
  rw [kerNullity_of_pow_eq_zero (pow_zero_of_le (le_max_left _ _) hR.2.2.2.1.1.2.2.1),
    kerNullity_of_pow_eq_zero (pow_zero_of_le (le_max_right _ _)
      (zelevinskyMonoOp_nilp K hR.2.2.2.2.1))] at hker_m
  have hker_1 := (taylor_yoshida_jordan_eq hR 1).1
  have hL : localLDeg ⊤ R.galPure.wdPair.monoOp = localLDeg ⊤ (zelevinskyMonoOp K R.autoMulti) := by
    rw [localLDeg, localLDeg, top_inf_eq, top_inf_eq]
    rwa [kerNullity, kerNullity, pow_one, pow_one] at hker_1
  have ha1 := localLDeg_add_defect (⊤ : Submodule K V) R.galPure.wdPair.monoOp
  have ha2 := localLDeg_add_defect ⊤ (zelevinskyMonoOp K R.autoMulti)
  rw [finrank_top, hL, hker_m] at ha1
  rw [finrank_top] at ha2
  exact ⟨by rw [artinConductor, artinConductor, show monodromyDefect ⊤ R.galPure.wdPair.monoOp =
    monodromyDefect ⊤ (zelevinskyMonoOp K R.autoMulti) by omega], hL⟩
end TaylorYoshidaTheorem

section GroundAndSharpness
/-- Invertible diagonal `LinearEquiv` on `Fin n → K` from entries `d` and inverses `dInv`. -/
def diagLinEquiv {K : Type*} [Field K] {n : ℕ} (d dInv : Fin n → K)
    (hd : ∀ i : Fin n, d i * dInv i = 1) : (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun v i := d i * v i
  map_add' u v := funext (fun i => mul_add (d i) (u i) (v i))
  map_smul' c v := funext (fun i => mul_left_comm (d i) c (v i))
  invFun v i := dInv i * v i
  left_inv v := funext (fun i => by
    dsimp
    rw [← mul_assoc, mul_comm (dInv i), hd i, one_mul])
  right_inv v := funext (fun i => by
    dsimp
    rw [← mul_assoc, hd i, one_mul])
/-- Coordinatewise evaluation of `diagLinEquiv`. -/
@[scoped simp]
theorem diagLinEquiv_apply {K : Type*} [Field K] {n : ℕ} (d dInv : Fin n → K)
    (hd : ∀ i : Fin n, d i * dInv i = 1) (v : Fin n → K) (i : Fin n) :
    diagLinEquiv d dInv hd v i = d i * v i := rfl
/-- Even-weight coordinate projector onto coordinate `i` when `m = 2 * i` on `Fin 3 → ℚ`. -/
def evenWtProjQ3 (m : ℤ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := if m = 2 * (i.1 : ℤ) then v i else 0
  map_add' _ _ := funext (fun i => by
    by_cases h : m = 2 * (i.1 : ℤ)
    all_goals simp [h])
  map_smul' _ _ := funext (fun i => by
    by_cases h : m = 2 * (i.1 : ℤ)
    all_goals simp [h])
/-- Coordinatewise evaluation of `evenWtProjQ3`. -/
@[scoped simp]
theorem evenWtProjQ3_apply (m : ℤ) (v : Fin 3 → ℚ) (i : Fin 3) :
    evenWtProjQ3 m v i = if m = 2 * (i.1 : ℤ) then v i else 0 := rfl
private theorem ext_pi3 {f g : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)} (h : ∀ v i, f v i = g v i) :
    f = g := LinearMap.ext (fun v => funext (h v))
private theorem eq_zero_of_evenWtProjQ3 {m : ℤ} {v : Fin 3 → ℚ} (hv : evenWtProjQ3 m v = v)
    (hm : ∀ i : Fin 3, m ≠ 2 * (i.1 : ℤ)) : v = 0 := funext (fun i => by
  have hi := congrFun hv i
  rw [evenWtProjQ3_apply] at hi
  simp [hm i] at hi
  exact hi.symm)
/-- Concrete `3 × 3` Steinberg Frobenius diagonal matrix `diag(1, 5, 25)` over `ℚ`. -/
def steinbergMat : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal (fun i : Fin 3 => (5 : ℚ) ^ i.1)
/-- Invertible Steinberg Frobenius `LinearEquiv` on `Fin 3 → ℚ`. -/
def steinbergEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  diagLinEquiv (fun i => (5 : ℚ) ^ i.1) (fun i => ((5 : ℚ)⁻¹) ^ i.1)
    (fun _ => by norm_num [← mul_pow])
/-- Determinant `125`, unit, inverse, and `Matrix.toLin'` evaluations for `steinbergMat`. -/
theorem det_steinbergMat : steinbergMat.det = 125 ∧ IsUnit steinbergMat.det ∧
      steinbergMat * Matrix.diagonal (fun i : Fin 3 => ((5 : ℚ)⁻¹) ^ i.1) = 1 ∧
      steinbergEquiv.toLinearMap = Matrix.toLin' steinbergMat := by
  have hdet : steinbergMat.det = 125 := by
    rw [steinbergMat, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  refine ⟨hdet, hdet ▸ isUnit_iff_ne_zero.mpr (by norm_num), ?_, ext_pi3 (fun v i => ?_)⟩
  · rw [steinbergMat, Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · norm_num [← mul_pow]
    · rfl
  · rw [Matrix.toLin'_apply, steinbergMat, Matrix.mulVec_diagonal]
    rfl
/-- Ground `WeilDelignePair` 1: Steinberg `[3]` representation on `Fin 3 → ℚ` at `q_w = 5`. -/
def steinbergPairQ3 : WeilDelignePair ℚ (Fin 3 → ℚ) := ⟨steinbergEquiv, jordanShiftBlock ℚ 3, 5, 3⟩
/-- Ground `WeilDelignePair` 2: unramified `[1, 1, 1]` pair with identical Frobenius. -/
def unramifiedPairQ3 : WeilDelignePair ℚ (Fin 3 → ℚ) := ⟨steinbergEquiv, 0, 5, 3⟩
/-- Complete field evaluations for `steinbergPairQ3`. -/
theorem steinbergPairQ3_eval :
    steinbergPairQ3.frobOp = steinbergEquiv ∧ steinbergPairQ3.monoOp = jordanShiftBlock ℚ 3 ∧
      steinbergPairQ3.normCard = 5 ∧ steinbergPairQ3.nilpExp = 3 := ⟨rfl, rfl, rfl, rfl⟩
/-- Field evaluations for `unramifiedPairQ3` and `steinbergPairQ3 ≠ unramifiedPairQ3`. -/
theorem unramifiedPairQ3_eval_ne :
    unramifiedPairQ3.frobOp = steinbergEquiv ∧ unramifiedPairQ3.monoOp = 0 ∧
      unramifiedPairQ3.nilpExp = 3 ∧ steinbergPairQ3 ≠ unramifiedPairQ3 := by
  refine ⟨rfl, rfl, rfl, fun heq => ?_⟩
  have h1 := congrFun (LinearMap.congr_fun (congrArg WeilDelignePair.monoOp heq) (fun _ => 1)) 1
  norm_num [steinbergPairQ3, unramifiedPairQ3, jordanShiftBlock] at h1
/-- Ground admissibility proof `IsWeilDeligne steinbergPairQ3`. -/
theorem isWeilDeligne_steinbergQ3 : IsWeilDeligne steinbergPairQ3 := by
  refine ⟨by decide, by decide, jordanShiftBlock_pow_self ℚ 3, ext_pi3 (fun v i => ?_)⟩
  rcases i with ⟨_ | k, hi⟩
  · change (5 : ℚ) ^ 0 * 0 = 5 * 0
    norm_num
  · change (5 : ℚ) ^ (k + 1) * v ⟨k, Nat.lt_of_succ_lt hi⟩ = 5 * ((5 : ℚ) ^ k * v ⟨k, _⟩)
    rw [pow_succ']
    ring
/-- Ground admissibility proof `IsWeilDeligne unramifiedPairQ3`. -/
theorem isWeilDeligne_unramifiedQ3 : IsWeilDeligne unramifiedPairQ3 :=
  ⟨by decide, by decide, by simp [unramifiedPairQ3],
    LinearMap.ext (fun _ => by simp [unramifiedPairQ3])⟩
/-- **Sharpness Counterexample 1**: identical Frobenius `Φ_w`, yet `kerNullity 1 = 1 ≠ 3`. -/
theorem sharpness_purity_needed : steinbergPairQ3.frobOp = unramifiedPairQ3.frobOp ∧
      kerNullity steinbergPairQ3.monoOp 1 = 1 ∧ kerNullity unramifiedPairQ3.monoOp 1 = 3 ∧
      artinConductor 0 ⊤ steinbergPairQ3.monoOp ≠ artinConductor 0 ⊤ unramifiedPairQ3.monoOp := by
  have hk1 : kerNullity steinbergPairQ3.monoOp 1 = 1 := by
    rw [show steinbergPairQ3.monoOp = jordanShiftBlock ℚ 3 from rfl, kerNullity_jordanShiftBlock]
    decide
  have hk2 : kerNullity unramifiedPairQ3.monoOp 1 = 3 := by
    rw [show unramifiedPairQ3.monoOp = 0 from rfl, kerNullity_zero_op_succ 0,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨rfl, hk1, hk2, ?_⟩
  rw [(artinConductor_unram_sub steinbergPairQ3.monoOp).2,
    (artinConductor_unram_sub unramifiedPairQ3.monoOp).2, hk1, hk2,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  decide
private theorem prodMap_pow {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (f : V₁ →ₗ[K] V₁) (g : V₂ →ₗ[K] V₂) (k : ℕ) :
    LinearMap.prodMap f g ^ k = LinearMap.prodMap (f ^ k) (g ^ k) := by
  induction k with
  | zero => exact LinearMap.ext (fun _ => rfl)
  | succ k ih =>
    refine LinearMap.ext (fun p => Prod.ext ?_ ?_)
    · rw [end_pow_succ_apply, ih]
      exact (end_pow_succ_apply f k p.1).symm
    · rw [end_pow_succ_apply, ih]
      exact (end_pow_succ_apply g k p.2).symm
private theorem kerNullity_prodMap {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (f : V₁ →ₗ[K] V₁) (g : V₂ →ₗ[K] V₂) (k : ℕ) :
    kerNullity (LinearMap.prodMap f g) k = kerNullity f k + kerNullity g k := by
  let e : LinearMap.ker (LinearMap.prodMap (f ^ k) (g ^ k)) ≃ₗ[K]
      LinearMap.ker (f ^ k) × LinearMap.ker (g ^ k) :=
    { toFun := fun x => (⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold kerNullity
  rw [prodMap_pow, LinearEquiv.finrank_eq e, Module.finrank_prod]
/-- Block-coordinate linear equivalence `((Fin 2 → ℚ) × (Fin 2 → ℚ)) ≃ₗ[ℚ] (Fin 4 → ℚ)`. -/
noncomputable def split22Equiv : ((Fin 2 → ℚ) × (Fin 2 → ℚ)) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun p i := match i.1 with | 0 => p.1 0 | 1 => p.1 1 | 2 => p.2 0 | _ => p.2 1
  map_add' _ _ := funext (fun i => by
    fin_cases i
    all_goals rfl)
  map_smul' _ _ := funext (fun i => by
    fin_cases i
    all_goals rfl)
  invFun v := (fun j => if j.1 = 0 then v 0 else v 1, fun j => if j.1 = 0 then v 2 else v 3)
  left_inv _ := Prod.ext (funext (fun j => by
    fin_cases j
    all_goals rfl)) (funext (fun j => by
    fin_cases j
    all_goals rfl))
  right_inv _ := funext (fun i => by
    fin_cases i
    all_goals rfl)
/-- Block-coordinate linear equivalence `((Fin 3 → ℚ) × ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ)`. -/
noncomputable def split31Equiv : ((Fin 3 → ℚ) × ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun p i := match i.1 with | 0 => p.1 0 | 1 => p.1 1 | 2 => p.1 2 | _ => p.2
  map_add' _ _ := funext (fun i => by
    fin_cases i
    all_goals rfl)
  map_smul' _ _ := funext (fun i => by
    fin_cases i
    all_goals rfl)
  invFun v := (fun j => match j.1 with | 0 => v 0 | 1 => v 1 | _ => v 2, v 3)
  left_inv _ := Prod.ext (funext (fun j => by
    fin_cases j
    all_goals rfl)) rfl
  right_inv _ := funext (fun i => by
    fin_cases i
    all_goals rfl)
/-- Explicit `4 × 4` nilpotent operator `monoOp22` of Jordan type `[2, 2]` on `Fin 4 → ℚ`. -/
noncomputable def monoOp22 : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  split22Equiv.conj (LinearMap.prodMap (jordanShiftBlock ℚ 2) (jordanShiftBlock ℚ 2))
/-- Explicit `4 × 4` nilpotent operator `monoOp31` of Jordan type `[3, 1]` on `Fin 4 → ℚ`. -/
noncomputable def monoOp31 : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  split31Equiv.conj (LinearMap.prodMap (jordanShiftBlock ℚ 3) (0 : ℚ →ₗ[ℚ] ℚ))
/-- Operator-power sharpness on `Fin 4 → ℚ`: `monoOp22 ^ 2 = 0` whereas `monoOp31 ^ 2 ≠ 0`. -/
theorem sharpness_higher_pow_ne :
    split22Equiv (fun _ => 1, fun _ => 0) 0 = 1 ∧ split31Equiv (fun _ => 0, 7) 3 = 7 ∧
      monoOp22 ^ 2 = 0 ∧ monoOp31 ^ 2 ≠ 0 := by
  have hp22 : monoOp22 ^ 2 = 0 := by
    rw [monoOp22, conj_pow_eq, prodMap_pow, jordanShiftBlock_pow_self]
    exact LinearMap.ext (fun _ => by simp [LinearEquiv.conj_apply])
  refine ⟨rfl, rfl, hp22, fun h0 => ?_⟩
  have h2 := congrFun (LinearMap.congr_fun h0 (fun _ => 1)) 2
  change (monoOp31 (monoOp31 (fun _ => 1))) 2 = 0 at h2
  norm_num [monoOp31, LinearEquiv.conj_apply_apply, split31Equiv, jordanShiftBlock] at h2
/-- **Sharpness Counterexample 2**: `[3, 1]` and `[2, 2]` match in `ker N`, not in `ker (N ^ 2)`. -/
theorem sharpness_higher_blocks : kerNullity monoOp31 1 = 2 ∧ kerNullity monoOp22 1 = 2 ∧
      artinConductor 0 ⊤ monoOp31 = artinConductor 0 ⊤ monoOp22 ∧
      kerNullity monoOp31 2 ≠ kerNullity monoOp22 2 := by
  have hk31 : ∀ k : ℕ, kerNullity monoOp31 (k + 1) = min (k + 1) 3 + 1 := fun k => by
    rw [monoOp31, kerNullity_conj, kerNullity_prodMap, kerNullity_jordanShiftBlock,
      kerNullity_zero_op_succ k, Module.finrank_self]
  have hk22 : ∀ k : ℕ, kerNullity monoOp22 k = min k 2 + min k 2 := fun k => by
    rw [monoOp22, kerNullity_conj, kerNullity_prodMap, kerNullity_jordanShiftBlock]
  refine ⟨(hk31 0).trans (by decide), (hk22 1).trans (by decide), ?_, ?_⟩
  · rw [(artinConductor_unram_sub monoOp31).2, (artinConductor_unram_sub monoOp22).2,
      hk31 0, hk22 1]
    simp
  · rw [hk31 1, hk22 2]
    decide
/-- Ground `ZelevinskySegment` producer 1: Steinberg segment `(d = 1, b = 3, twist = 0)`. -/
def steinbergSeg3 : ZelevinskySegment := ⟨1, 3, 0⟩
/-- Ground `ZelevinskySegment` producer 2: quadratic segment `(d = 2, b = 2, twist = 1)`. -/
def biquadSeg2 : ZelevinskySegment := ⟨2, 2, 1⟩
/-- Complete field evaluations and `steinbergSeg3 ≠ biquadSeg2` for `ZelevinskySegment`. -/
theorem steinbergSeg3_eval_ne : steinbergSeg3.cuspDeg = 1 ∧ steinbergSeg3.segLen = 3 ∧
      steinbergSeg3.baseTwist = 0 ∧ steinbergSeg3 ≠ biquadSeg2 :=
  ⟨rfl, rfl, rfl, fun heq => nomatch congrArg ZelevinskySegment.cuspDeg heq⟩
/-- Ground `MultisegmentParam` producer 1: partition `[2, 2]` on `GL_4`. -/
def multiPair22 : MultisegmentParam := ⟨4, [⟨1, 2, 0⟩, ⟨1, 2, 1⟩]⟩
/-- Ground `MultisegmentParam` producer 2: subregular partition `[3, 1]` on `GL_4`. -/
def multiSubreg31 : MultisegmentParam := ⟨4, [⟨1, 3, 0⟩, ⟨1, 1, 2⟩]⟩
/-- Ground `MultisegmentParam` producer 3: unramified principal series `[1, 1, 1]` on `GL_3`. -/
def multiPrincipal3 : MultisegmentParam := ⟨3, [⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 1, 2⟩]⟩
/-- Admissibility proof `IsAdmissibleMulti multiPair22`. -/
theorem isAdmissible_multiPair22 : IsAdmissibleMulti multiPair22 :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Admissibility proof `IsAdmissibleMulti multiSubreg31`. -/
theorem isAdmissible_multiSubreg31 : IsAdmissibleMulti multiSubreg31 :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Complete field evaluations and `multiPair22 ≠ multiSubreg31` for `MultisegmentParam`. -/
theorem multiPair22_eval_ne : multiPair22.totalDim = 4 ∧ multiPair22.segs = [⟨1, 2, 0⟩, ⟨1, 2, 1⟩] ∧
      multiSubreg31.segs = [⟨1, 3, 0⟩, ⟨1, 1, 2⟩] ∧ multiPair22 ≠ multiSubreg31 :=
  ⟨rfl, rfl, rfl, fun heq => nomatch congrArg (fun M => M.segs.head?) heq⟩
/-- **Sharpness Counterexample 3**: scalar `F = μ • id` (`μ ≠ 0, q_w ≥ 2`) forces `N = 0`. -/
theorem monoOp_zero_of_scalar_frob {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (F : V ≃ₗ[K] V) (N : V →ₗ[K] V)
    {μ : K} (hμ : μ ≠ 0) (hF : ∀ v : V, F v = μ • v) {qw : ℕ} (hqw : 2 ≤ qw)
    (hcomm : F.toLinearMap.comp N = (qw : K) • (N.comp F.toLinearMap)) : N = 0 := by
  refine LinearMap.ext (fun v => ?_)
  have hv := LinearMap.congr_fun hcomm v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, hF, map_smul,
    smul_smul] at hv
  have hsub : (1 - (qw : K)) * μ ≠ 0 := mul_ne_zero (fun h1 => by
    have hqn : qw = 1 := by exact_mod_cast (sub_eq_zero.mp h1).symm
    omega) hμ
  have hzero : ((1 - (qw : K)) * μ) • N v = 0 := by rw [sub_mul, one_mul, sub_smul, hv, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left hsub
/-- Concrete `Fin 3 → ℚ` instance of Counterexample 3 at `q_w = 5`. -/
theorem sharpness_scalar_frob_q3 (F : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    {μ : ℚ} (hμ : μ ≠ 0) (hF : ∀ v : Fin 3 → ℚ, F v = μ • v) :
    F.toLinearMap.comp steinbergPairQ3.monoOp ≠
      (5 : ℚ) • (steinbergPairQ3.monoOp.comp F.toLinearMap) := fun hcomm => by
  have h1 := congrFun (LinearMap.congr_fun
    (monoOp_zero_of_scalar_frob F steinbergPairQ3.monoOp hμ hF (by decide) hcomm) (fun _ => 1)) 1
  norm_num [steinbergPairQ3, jordanShiftBlock] at h1
/-- Ground `PureWeightGrading` producer 1: Steinberg `[3]` grading centered at `w_0 = 2`. -/
def steinbergPureQ3 : PureWeightGrading ℚ (Fin 3 → ℚ) := ⟨steinbergPairQ3, 2, 2, evenWtProjQ3⟩
/-- Ground `PureWeightGrading` producer 2: pure weight-2 principal-series grading on `Fin 3 → ℚ`. -/
def principalPureQ3 : PureWeightGrading ℚ (Fin 3 → ℚ) :=
  ⟨unramifiedPairQ3, 2, 1, fun m => if m = 2 then LinearMap.id else 0⟩
/-- Complete field evaluations for `steinbergPureQ3`. -/
theorem steinbergPureQ3_eval :
    steinbergPureQ3.wdPair = steinbergPairQ3 ∧ steinbergPureQ3.baseWt = 2 ∧
      steinbergPureQ3.wtSpan = 2 ∧ steinbergPureQ3.wtProj = evenWtProjQ3 := ⟨rfl, rfl, rfl, rfl⟩
/-- Field evaluations for `principalPureQ3` and `steinbergPureQ3 ≠ principalPureQ3`. -/
theorem principalPureQ3_eval_ne : principalPureQ3.wdPair.normCard = 5 ∧ principalPureQ3.baseWt = 2 ∧
      principalPureQ3.wtSpan = 1 ∧ steinbergPureQ3 ≠ principalPureQ3 :=
  ⟨rfl, rfl, rfl, fun heq => nomatch congrArg PureWeightGrading.wtSpan heq⟩
/-- Purity verification for `principalPureQ3` (`IsWeightPure principalPureQ3`). -/
theorem isWeightPure_principalQ3 : IsWeightPure principalPureQ3 := by
  have hpz : ∀ z : ℤ, z ≠ 2 → principalPureQ3.wtProj z = 0 := fun z hz => by
    simp [principalPureQ3, hz]
  refine ⟨isWeilDeligne_unramifiedQ3, by decide, fun m hm => hpz m (by
      dsimp [principalPureQ3] at hm
      omega), fun m => ?_, fun m₁ m₂ hne => ?_,
    LinearMap.ext (fun _ => by simp [principalPureQ3, Finset.sum_range_succ]), fun m => ?_,
    fun _ => LinearMap.ext (fun _ => by simp [principalPureQ3, unramifiedPairQ3]), fun r => ?_⟩
  · by_cases hm : m = 2
    all_goals simp [principalPureQ3, hm]
  · by_cases h1 : m₁ = 2
    · rw [hpz m₂ (by omega), LinearMap.comp_zero]
    · rw [hpz m₁ h1, LinearMap.zero_comp]
  · by_cases hm : m = 2
    all_goals simp [principalPureQ3, hm]
  · rcases r with _ | r
    · exact ⟨fun _ _ hv => by simpa using hv, fun w _ => ⟨w, by simp [principalPureQ3], by simp⟩⟩
    · refine ⟨fun v hv _ => ?_, fun w hw => ?_⟩
      · rw [hpz (principalPureQ3.baseWt - ((r + 1 : ℕ) : ℤ)) (by
          dsimp [principalPureQ3]
          omega)] at hv
        exact hv.symm
      · rw [hpz (principalPureQ3.baseWt + ((r + 1 : ℕ) : ℤ)) (by
          dsimp [principalPureQ3]
          omega), LinearMap.zero_apply] at hw
        exact ⟨0, by simp, by rw [← hw, map_zero]⟩
/-- Purity verification for `steinbergPureQ3` (`IsWeightPure steinbergPureQ3`). -/
theorem isWeightPure_steinbergQ3 : IsWeightPure steinbergPureQ3 := by
  refine ⟨isWeilDeligne_steinbergQ3, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun m hm => ext_pi3 (fun v i => ?_)
    dsimp [steinbergPureQ3] at hm
    change evenWtProjQ3 m v i = 0
    rw [evenWtProjQ3_apply]
    split_ifs
    · omega
    · rfl
  · refine fun m => ext_pi3 (fun v i => ?_)
    change evenWtProjQ3 m (evenWtProjQ3 m v) i = evenWtProjQ3 m v i
    by_cases h : m = 2 * (i.1 : ℤ)
    all_goals simp [evenWtProjQ3_apply, h]
  · refine fun m₁ m₂ hne => ext_pi3 (fun v i => ?_)
    change evenWtProjQ3 m₁ (evenWtProjQ3 m₂ v) i = 0
    by_cases h2 : m₂ = 2 * (i.1 : ℤ)
    · simp [evenWtProjQ3_apply, h2, show m₁ ≠ 2 * (i.1 : ℤ) by omega]
    · simp [evenWtProjQ3_apply, h2]
  · refine ext_pi3 (fun v i => ?_)
    change (∑ t ∈ Finset.range 5, evenWtProjQ3 ((2 : ℤ) - 2 + (t : ℤ))) v i = v i
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      LinearMap.add_apply]
    fin_cases i
    all_goals simp [evenWtProjQ3_apply]
  · refine fun m => ext_pi3 (fun v i => ?_)
    change steinbergEquiv (evenWtProjQ3 m v) i = evenWtProjQ3 m (steinbergEquiv v) i
    by_cases h : m = 2 * (i.1 : ℤ)
    all_goals simp [steinbergEquiv, diagLinEquiv_apply, evenWtProjQ3_apply, h]
  · refine fun m => ext_pi3 (fun v i => ?_)
    rcases i with ⟨_ | k, hi⟩
    · exact (ite_self (0 : ℚ)).symm
    · dsimp [steinbergPureQ3, steinbergPairQ3, jordanShiftBlock, evenWtProjQ3]
      split_ifs
      all_goals first | rfl | omega
  · intro r
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨fun _ _ hv => by simpa using hv, fun w hw => ⟨w, hw, by simp⟩⟩
    · by_cases hr2 : r = 2
      · subst hr2
        refine ⟨fun v hv hz => funext (fun i => ?_), fun w hw => ⟨Pi.single 0 (w 2), ?_, ?_⟩⟩
        · have hi := congrFun hv i
          change evenWtProjQ3 0 v i = v i at hi
          fin_cases i
          · exact congrFun hz 2
          · simpa [evenWtProjQ3_apply] using hi.symm
          · simpa [evenWtProjQ3_apply] using hi.symm
        · refine funext (fun i => ?_)
          change evenWtProjQ3 0 (Pi.single 0 (w 2)) i = _
          fin_cases i
          all_goals simp [evenWtProjQ3_apply]
        · refine funext (fun i => ?_)
          have hi := congrFun hw i
          change evenWtProjQ3 4 w i = w i at hi
          rw [show steinbergPureQ3.wdPair.monoOp = jordanShiftBlock ℚ 3 from rfl,
            jordanShiftBlock_pow_apply]
          fin_cases i
          · simpa [evenWtProjQ3_apply] using hi
          · simpa [evenWtProjQ3_apply] using hi
          · simp
      · refine ⟨fun v hv _ => eq_zero_of_evenWtProjQ3 hv (fun i => by
            dsimp [steinbergPureQ3]
            fin_cases i
            all_goals omega), fun w hw => ?_⟩
        have hw0 := eq_zero_of_evenWtProjQ3 hw (fun i => by
          dsimp [steinbergPureQ3]
          fin_cases i
          all_goals omega)
        exact ⟨0, by simp, by rw [hw0, map_zero]⟩
/-- Ground `CuspidalLocalRec` producer 1: Steinberg local-global parameter at `(p_w = 5, ℓ = 7)`. -/
def steinbergRecQ3 : CuspidalLocalRec ℚ (Fin 3 → ℚ) := ⟨5, 7, steinbergPureQ3, steinbergMulti 3⟩
/-- Ground `CuspidalLocalRec` producer 2: principal-series parameter at `(p_w = 5, ℓ = 11)`. -/
def principalRecQ3 : CuspidalLocalRec ℚ (Fin 3 → ℚ) := ⟨5, 11, principalPureQ3, multiPrincipal3⟩
/-- Complete field evaluations for `steinbergRecQ3`. -/
theorem steinbergRecQ3_eval : steinbergRecQ3.resChar = 5 ∧ steinbergRecQ3.ellChar = 7 ∧
      steinbergRecQ3.galPure = steinbergPureQ3 ∧ steinbergRecQ3.autoMulti = steinbergMulti 3 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Field evaluations for `principalRecQ3` and `steinbergRecQ3 ≠ principalRecQ3`. -/
theorem principalRecQ3_eval_ne : principalRecQ3.resChar = 5 ∧ principalRecQ3.ellChar = 11 ∧
      principalRecQ3.autoMulti = multiPrincipal3 ∧ steinbergRecQ3 ≠ principalRecQ3 :=
  ⟨rfl, rfl, rfl, fun heq => nomatch congrArg CuspidalLocalRec.ellChar heq⟩
/-- Ground compatibility verification `IsCuspidalRec principalRecQ3` over `ℚ`. -/
theorem isCuspidalRec_principalQ3 : IsCuspidalRec principalRecQ3 := by
  refine ⟨by decide, by decide, by decide, isWeightPure_principalQ3,
    ⟨by decide, by decide, by decide, by decide⟩, fun m => ?_⟩
  change wtDim principalPureQ3 m = zelevinskyWtMult multiPrincipal3 2 m
  by_cases hm : m = 2
  · subst hm
    rw [wtDim, show principalPureQ3.wtProj 2 = LinearMap.id from rfl, LinearMap.range_id,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    decide
  · rw [wtDim, show principalPureQ3.wtProj m = 0 by simp [principalPureQ3, hm],
      LinearMap.range_zero, finrank_bot]
    symm
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hlen : ∀ j : Fin multiPrincipal3.segs.length, (multiPrincipal3.segs[j]).segLen = 1 :=
      by decide
    rw [hlen i]
    split_ifs with hc
    · rcases hc with ⟨habs, _⟩
      rw [abs_le] at habs
      omega
    · rfl
/-- Ground compatibility verification `IsCuspidalRec steinbergRecQ3` over `ℚ`. -/
theorem isCuspidalRec_steinbergQ3 : IsCuspidalRec steinbergRecQ3 := by
  have hw_out : ∀ m : ℤ, m ≠ 0 → m ≠ 2 → m ≠ 4 → wtDim steinbergPureQ3 m = 0 :=
    fun m h0 h2 h4 => by
      have hp : steinbergPureQ3.wtProj m = 0 := ext_pi3 (fun v i => by
        change evenWtProjQ3 m v i = 0
        fin_cases i
        all_goals simp [evenWtProjQ3_apply, h0, h2, h4])
      rw [wtDim, hp, LinearMap.range_zero, finrank_bot]
  have hp0 := weyrStep_eq_wtDim_pair isWeightPure_steinbergQ3 0
  have hp2 := weyrStep_eq_wtDim_pair isWeightPure_steinbergQ3 2
  have hsym : wtDim steinbergPureQ3 0 = wtDim steinbergPureQ3 4 :=
    wtDim_symm isWeightPure_steinbergQ3 2
  change weyrStep (jordanShiftBlock ℚ 3) 0 =
    wtDim steinbergPureQ3 2 + wtDim steinbergPureQ3 3 at hp0
  change weyrStep (jordanShiftBlock ℚ 3) 2 =
    wtDim steinbergPureQ3 4 + wtDim steinbergPureQ3 5 at hp2
  rw [weyrStep_jordanShiftBlock, hw_out 3 (by decide) (by decide) (by decide)] at hp0
  rw [weyrStep_jordanShiftBlock, hw_out 5 (by decide) (by decide) (by decide)] at hp2
  norm_num at hp0 hp2
  refine ⟨by decide, by decide, by decide, isWeightPure_steinbergQ3,
    (steinberg_conductor_eq ℚ (by decide : 2 ≤ 3)).1, fun m => ?_⟩
  change wtDim steinbergPureQ3 m = zelevinskyWtMult (steinbergMulti 3) 2 m
  rcases Decidable.em (m = 0) with rfl | h0
  · exact (hsym.trans hp2.symm).trans (by decide)
  · rcases Decidable.em (m = 2) with rfl | h2
    · exact hp0.symm.trans (by decide)
    · rcases Decidable.em (m = 4) with rfl | h4
      · exact hp2.symm.trans (by decide)
      · rw [hw_out m h0 h2 h4]
        symm
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [(Fin.ext (Nat.lt_one_iff.mp i.2) : i = ⟨0, Nat.zero_lt_one⟩)]
        change (if |m - 2| ≤ 2 ∧ (m - 2 + 3 - 1) % 2 = 0 then (1 : ℕ) else 0) = 0
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro habs _
        rw [abs_le] at habs
        omega
/-- Ground evaluations of `exactBlockMult`, `segExactWeight`, `monodromyDefect`, `localLDeg`. -/
theorem cuspidalRec_ground_eval : exactBlockMult steinbergPairQ3.monoOp 3 (by decide) = 1 ∧
      segExactWeight multiPrincipal3 1 = 3 ∧
      monodromyDefect (⊤ : Submodule ℚ (Fin 3 → ℚ)) steinbergPairQ3.monoOp = 2 ∧
      localLDeg (⊤ : Submodule ℚ (Fin 3 → ℚ)) principalPureQ3.wdPair.monoOp = 3 := by
  have hex : exactBlockMult steinbergPairQ3.monoOp 3 (by decide) = 1 :=
    ((taylor_yoshida_block_eq isCuspidalRec_steinbergQ3 (by decide : 1 ≤ 3)).2).trans (by decide)
  have hdef : monodromyDefect (⊤ : Submodule ℚ (Fin 3 → ℚ)) steinbergPairQ3.monoOp = 2 := by
    have hce := (taylor_yoshida_cond_eq isCuspidalRec_steinbergQ3 0).1
    change artinConductor 0 ⊤ steinbergPairQ3.monoOp =
      artinConductor 0 ⊤ (zelevinskyMonoOp ℚ (steinbergMulti 3)) at hce
    rw [(steinberg_conductor_eq ℚ (by decide : 2 ≤ 3)).2.2.1] at hce
    unfold artinConductor at hce
    omega
  have hL : localLDeg (⊤ : Submodule ℚ (Fin 3 → ℚ)) principalPureQ3.wdPair.monoOp = 3 := by
    rw [localLDeg, show principalPureQ3.wdPair.monoOp = 0 from rfl, LinearMap.ker_zero,
      inf_top_eq, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact ⟨hex, by decide, hdef, hL⟩
end GroundAndSharpness
end NumberTheory.GaloisRepresentations.MonodromyJordanEqual
