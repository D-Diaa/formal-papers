module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Matrix Weil–Deligne Representations and Monodromy Algebra

Linear-algebraic and representation-theoretic foundations of matrix Weil–Deligne representations
`(Φ, N)` of rank `n` with Frobenius scale `q`, grounded in Deligne (1973), Harris–Taylor (2001,
Ch. I), Shin (2011, Section 3), and Caraiani (2012, Section 2.2).

## Main declarations

* `WeilDeligneCommPair`, `WeilDeligneRep`: pre-nilpotent commutation pairs and Weil–Deligne
  representations `(Φ, N)` satisfying `N * Φ = q • (Φ * N)`.
* `WeilDeligneCommPair.trace_monodromy_pow_eq_zero_of_pow_ne_one`,
  `WeilDeligneCommPair.linearIndependent_monodromy_chain`,
  `WeilDeligneCommPair.monodromy_pow_dim_eq_zero`: trace vanishing, monodromy-chain linear
  independence, and unconditional automatic nilpotency `N ^ n = 0` when `∀ k ∈ Icc 1 n, q ^ k ≠ 1`.
* `Intertwines`, `WeilDeligneIso`, `IsIsomorphic`, `unramifiedWD`, `twistBy`, `dualWD`,
  `directSumWD`, `tensorWD`, `steinbergWD`, `qOneCounterexamplePair`,
  `negOneRootCounterexamplePair`: morphisms, invariants, functorial operations, Steinberg blocks,
  and sharpness counterexamples under standard Lean axioms (`\label{sec:ag05-wdm-main}`).
-/

@[expose] public section

namespace GaloisRepresentations.SplitPlaceCompatibility.WeilDeligneMonodromy

open Matrix Polynomial Kronecker

universe u v

/-! ### Pre-nilpotent Weil–Deligne commutation pairs and trace vanishing -/

/-- Pre-nilpotent matrix Weil–Deligne commutation pair `(Φ, ΦInv, N)` of rank `n` and scale `q`. -/
structure WeilDeligneCommPair (K : Type u) [CommRing K] (n : ℕ) (q : K) : Type u where
  /-- Underlying Frobenius matrix `Φ ∈ M_n(K)`. -/
  Φ : Matrix (Fin n) (Fin n) K
  /-- Explicit two-sided inverse matrix `Φ⁻¹ ∈ M_n(K)`. -/
  ΦInv : Matrix (Fin n) (Fin n) K
  /-- Underlying monodromy matrix `N ∈ M_n(K)`. -/
  N : Matrix (Fin n) (Fin n) K
  /-- Right-inverse identity `Φ * ΦInv = 1`. -/
  mul_inv : Φ * ΦInv = 1
  /-- Left-inverse identity `ΦInv * Φ = 1`. -/
  inv_mul : ΦInv * Φ = 1
  /-- Weil–Deligne Frobenius–monodromy commutation relation `N * Φ = q • (Φ * N)`. -/
  comm_rel : N * Φ = q • (Φ * N)

section CommPairRing

variable {K : Type u} [CommRing K] {n : ℕ} {q : K}

/-- The inverse matrix `ΦInv` in `WeilDeligneCommPair` is uniquely determined by `Φ`. -/
theorem WeilDeligneCommPair.frob_inv_unique
    {P₁ P₂ : WeilDeligneCommPair K n q} (hΦ : P₁.Φ = P₂.Φ) : P₁.ΦInv = P₂.ΦInv := by
  rw [← Matrix.mul_one P₁.ΦInv, ← P₂.mul_inv, ← Matrix.mul_assoc, ← hΦ, P₁.inv_mul, Matrix.one_mul]
/-- Two `WeilDeligneCommPair`s are equal if and only if their `Φ` and `N` matrices agree. -/
@[ext] theorem WeilDeligneCommPair.ext
    {P₁ P₂ : WeilDeligneCommPair K n q} (hΦ : P₁.Φ = P₂.Φ) (hN : P₁.N = P₂.N) : P₁ = P₂ := by
  have hinv := WeilDeligneCommPair.frob_inv_unique hΦ
  cases P₁
  cases P₂
  simp only [WeilDeligneCommPair.mk.injEq] at *
  exact ⟨hΦ, hinv, hN⟩
/-- Product of `det Φ` and `det ΦInv` equals `1`. -/
theorem WeilDeligneCommPair.det_frob_mul_det_frob_inv (P : WeilDeligneCommPair K n q) :
    P.Φ.det * P.ΦInv.det = 1 := by rw [← Matrix.det_mul, P.mul_inv, Matrix.det_one]
/-- The determinant of the Frobenius matrix `Φ` in any `WeilDeligneCommPair` is a unit in `K`. -/
theorem WeilDeligneCommPair.isUnit_frob (P : WeilDeligneCommPair K n q) : IsUnit P.Φ.det :=
  ⟨⟨P.Φ.det, P.ΦInv.det, P.det_frob_mul_det_frob_inv,
    by rw [← Matrix.det_mul, P.inv_mul, Matrix.det_one]⟩, rfl⟩
/-- Inverse commutation relation `ΦInv * N = q • (N * ΦInv)` for arithmetic Frobenius `ΦInv`. -/
theorem WeilDeligneCommPair.comm_rel_inv (P : WeilDeligneCommPair K n q) :
    P.ΦInv * P.N = q • (P.N * P.ΦInv) := by
  calc
    P.ΦInv * P.N = P.ΦInv * ((P.N * P.Φ) * P.ΦInv) := by
      rw [Matrix.mul_assoc P.N P.Φ P.ΦInv, P.mul_inv, Matrix.mul_one]
    _ = q • ((P.ΦInv * P.Φ) * P.N * P.ΦInv) := by
      rw [P.comm_rel, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _ = q • (P.N * P.ΦInv) := by rw [P.inv_mul, Matrix.one_mul]
/-- Inductive power commutation `(N ^ k) * Φ = (q ^ k) • (Φ * (N ^ k))` for all `k : ℕ`. -/
theorem WeilDeligneCommPair.monodromy_pow_mul_frob (P : WeilDeligneCommPair K n q) (k : ℕ) :
    (P.N ^ k) * P.Φ = (q ^ k) • (P.Φ * (P.N ^ k)) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul, one_smul]
  | succ k ih =>
    calc
      (P.N ^ (k + 1)) * P.Φ = q • (((P.N ^ k) * P.Φ) * P.N) := by
        rw [pow_succ, Matrix.mul_assoc, P.comm_rel, Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = (q ^ (k + 1)) • (P.Φ * (P.N ^ (k + 1))) := by
        rw [ih, Matrix.smul_mul, smul_smul, mul_comm q (q ^ k), ← pow_succ q k,
          Matrix.mul_assoc, ← pow_succ P.N k]
/-- Conjugation of monodromy powers `ΦInv * N ^ k * Φ = (q ^ k) • N ^ k`. -/
theorem WeilDeligneCommPair.frob_conj_monodromy_pow (P : WeilDeligneCommPair K n q) (k : ℕ) :
    P.ΦInv * (P.N ^ k) * P.Φ = (q ^ k) • (P.N ^ k) := by
  rw [Matrix.mul_assoc, P.monodromy_pow_mul_frob k, Matrix.mul_smul, ← Matrix.mul_assoc,
    P.inv_mul, Matrix.one_mul]
/-- Iterated power commutation `(N ^ k) * (Φ ^ r) = (q ^ (r * k)) • ((Φ ^ r) * (N ^ k))`. -/
theorem WeilDeligneCommPair.frob_pow_mul_monodromy_pow
    (P : WeilDeligneCommPair K n q) (r k : ℕ) :
    (P.N ^ k) * (P.Φ ^ r) = (q ^ (r * k)) • ((P.Φ ^ r) * (P.N ^ k)) := by
  induction r with
  | zero => simp only [pow_zero, zero_mul, Matrix.one_mul, Matrix.mul_one, one_smul]
  | succ r ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc,
      P.monodromy_pow_mul_frob k, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
      ← pow_succ P.Φ r, ← pow_add]
    ring_nf
/-- Universal trace scaling law `(N ^ k).trace = (q ^ k) * (N ^ k).trace`. -/
theorem WeilDeligneCommPair.trace_monodromy_pow_eq_q_pow_mul
    (P : WeilDeligneCommPair K n q) (k : ℕ) : (P.N ^ k).trace = (q ^ k) * (P.N ^ k).trace := by
  have hconj := congr_arg Matrix.trace (P.frob_conj_monodromy_pow k)
  rw [Matrix.trace_smul, smul_eq_mul] at hconj
  rw [← hconj, Matrix.trace_mul_comm (P.ΦInv * P.N ^ k) P.Φ, ← Matrix.mul_assoc,
    P.mul_inv, Matrix.one_mul]
/-- Annihilation identity `(1 - q ^ k) * (N ^ k).trace = 0` for every `k : ℕ`. -/
theorem WeilDeligneCommPair.one_sub_q_pow_mul_trace_monodromy_pow
    (P : WeilDeligneCommPair K n q) (k : ℕ) : (1 - q ^ k) * (P.N ^ k).trace = 0 := by
  rw [sub_mul, one_mul, sub_eq_zero]
  exact P.trace_monodromy_pow_eq_q_pow_mul k
/-- Over an integral domain, `(N ^ k).trace = 0` whenever `q ^ k ≠ 1`. -/
theorem WeilDeligneCommPair.trace_monodromy_pow_eq_zero_of_pow_ne_one [IsDomain K]
    (P : WeilDeligneCommPair K n q) {k : ℕ} (hqk : q ^ k ≠ 1) : (P.N ^ k).trace = 0 := by
  rcases mul_eq_zero.mp (P.one_sub_q_pow_mul_trace_monodromy_pow k) with hsub | htr
  · exact False.elim (hqk (eq_of_sub_eq_zero hsub).symm)
  · exact htr
/-- Pushforward of a `WeilDeligneCommPair` along a ring homomorphism `f : K →+* L`. -/
def WeilDeligneCommPair.mapRingHom {L : Type v} [CommRing L]
    (P : WeilDeligneCommPair K n q) (f : K →+* L) : WeilDeligneCommPair L n (f q) where
  Φ := P.Φ.map f
  ΦInv := P.ΦInv.map f
  N := P.N.map f
  mul_inv := by rw [← Matrix.map_mul, P.mul_inv, Matrix.map_one f (map_zero f) (map_one f)]
  inv_mul := by rw [← Matrix.map_mul, P.inv_mul, Matrix.map_one f (map_zero f) (map_one f)]
  comm_rel := Matrix.ext fun i j ↦ by
    have hij := congr_arg f (congr_fun (congr_fun P.comm_rel i) j)
    simpa only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul] using hij
/-- Definitional characterization of `WeilDeligneCommPair.mapRingHom`. -/
theorem WeilDeligneCommPair.mapRingHom_def {L : Type v} [CommRing L]
    (P : WeilDeligneCommPair K n q) (f : K →+* L) :
    (P.mapRingHom f).Φ = P.Φ.map f ∧ (P.mapRingHom f).N = P.N.map f := ⟨rfl, rfl⟩
/-- Frobenius matrix of `WeilDeligneCommPair.mapRingHom`. -/
@[simp] theorem WeilDeligneCommPair.mapRingHom_frob {L : Type v} [CommRing L]
    (P : WeilDeligneCommPair K n q) (f : K →+* L) : (P.mapRingHom f).Φ = P.Φ.map f := rfl
/-- Monodromy matrix of `WeilDeligneCommPair.mapRingHom`. -/
@[simp] theorem WeilDeligneCommPair.mapRingHom_monodromy {L : Type v} [CommRing L]
    (P : WeilDeligneCommPair K n q) (f : K →+* L) : (P.mapRingHom f).N = P.N.map f := rfl

end CommPairRing
/-- Over `ℂ`, if `1 < ‖z‖`, then `z ^ k ≠ 1` for every positive exponent `k ≥ 1`. -/
theorem complex_pow_ne_one_of_one_lt_norm {z : ℂ} (hz : (1 : ℝ) < ‖z‖) {k : ℕ} (hk : 1 ≤ k) :
    z ^ k ≠ 1 := fun hpow ↦ by
  have hnorm : ‖z ^ k‖ = 1 := by rw [hpow, norm_one]
  rw [norm_pow] at hnorm
  linarith [one_lt_pow₀ hz (Nat.one_le_iff_ne_zero.mp hk)]
/-- Over `ℂ`, if `1 < ‖z‖`, then `(P.N ^ k).trace = 0` for every positive integer `k ≥ 1`. -/
theorem WeilDeligneCommPair.trace_monodromy_pow_eq_zero_of_norm_gt_one
    {n : ℕ} {z : ℂ} (P : WeilDeligneCommPair ℂ n z) (hz : (1 : ℝ) < ‖z‖) {k : ℕ} (hk : 1 ≤ k) :
    (P.N ^ k).trace = 0 :=
  P.trace_monodromy_pow_eq_zero_of_pow_ne_one (complex_pow_ne_one_of_one_lt_norm hz hk)
/-- Over `ℝ`, if `1 < q`, then `(P.N ^ k).trace = 0` for every positive integer `k ≥ 1`. -/
theorem WeilDeligneCommPair.trace_monodromy_pow_eq_zero_of_one_lt
    {n : ℕ} {q : ℝ} (P : WeilDeligneCommPair ℝ n q) (hq : (1 : ℝ) < q) {k : ℕ} (hk : 1 ≤ k) :
    (P.N ^ k).trace = 0 :=
  P.trace_monodromy_pow_eq_zero_of_pow_ne_one
    (ne_of_gt (one_lt_pow₀ hq (Nat.one_le_iff_ne_zero.mp hk)))

/-! ### Generalized eigenspace shift, monodromy chains, and automatic nilpotency -/

section EigenspaceAndNilpotency

/-- Over a field with `q ≠ 0`, geometric Frobenius satisfies
`Φ * (N ^ k) = ((q⁻¹) ^ k) • ((N ^ k) * Φ)`. -/
theorem WeilDeligneCommPair.frob_mul_monodromy_pow {K : Type u} [Field K] {n : ℕ} {q : K}
    (P : WeilDeligneCommPair K n q) (hq0 : q ≠ 0) (k : ℕ) :
    P.Φ * (P.N ^ k) = ((q⁻¹) ^ k) • ((P.N ^ k) * P.Φ) := by
  have hpow : ((q⁻¹) ^ k) • ((P.N ^ k) * P.Φ) =
      ((q⁻¹) ^ k) • ((q ^ k) • (P.Φ * (P.N ^ k))) :=
    congr_arg (((q⁻¹) ^ k) • ·) (P.monodromy_pow_mul_frob k)
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_smul] at hpow
  exact hpow.symm
/-- Applying `N ^ k` shifts any `Φ`-eigenvector of eigenvalue `μ` to eigenvalue `(q⁻¹) ^ k * μ`
when `q ≠ 0`. -/
theorem WeilDeligneCommPair.eigenvector_monodromy_pow {K : Type u} [Field K] {n : ℕ} {q μ : K}
    (P : WeilDeligneCommPair K n q) (hq0 : q ≠ 0) {v : Fin n → K} (hv : P.Φ *ᵥ v = μ • v)
    (k : ℕ) :
    P.Φ *ᵥ ((P.N ^ k) *ᵥ v) = ((q⁻¹) ^ k * μ) • ((P.N ^ k) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, P.frob_mul_monodromy_pow hq0 k, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, smul_smul]
/-- Shifted Frobenius power identity
`((Φ - ((q⁻¹) ^ k * μ) • 1) ^ l) * (N ^ k) = ((q⁻¹) ^ (k * l)) • ((N ^ k) * (Φ - μ • 1) ^ l)`. -/
theorem WeilDeligneCommPair.shifted_frob_pow_mul_monodromy_pow
    {K : Type u} [Field K] {n : ℕ} {q μ : K} (P : WeilDeligneCommPair K n q) (hq0 : q ≠ 0)
    (k l : ℕ) :
    ((P.Φ - ((q⁻¹) ^ k * μ) • (1 : Matrix (Fin n) (Fin n) K)) ^ l) * (P.N ^ k) =
      ((q⁻¹) ^ (k * l)) • ((P.N ^ k) * ((P.Φ - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ l)) := by
  have hstep : (P.Φ - ((q⁻¹) ^ k * μ) • (1 : Matrix (Fin n) (Fin n) K)) * (P.N ^ k) =
      ((q⁻¹) ^ k) • ((P.N ^ k) * (P.Φ - μ • (1 : Matrix (Fin n) (Fin n) K))) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, P.frob_mul_monodromy_pow hq0 k, smul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  induction l with
  | zero => simp only [pow_zero, mul_zero, Matrix.one_mul, Matrix.mul_one, one_smul]
  | succ l ih =>
    rw [pow_succ, Matrix.mul_assoc, hstep, Matrix.mul_smul, ← Matrix.mul_assoc _ (P.N ^ k),
      ih, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← pow_succ _ l, ← pow_add]
    ring_nf
private lemma mulVecLin_pow_apply {K : Type u} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (l : ℕ) (v : Fin n → K) :
    ((M.mulVecLin : Module.End K (Fin n → K)) ^ l) v = (M ^ l) *ᵥ v := by
  induction l generalizing v with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_mulVec]
    rfl
  | succ l ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ← pow_succ']
/-- `(N ^ k).mulVecLin` maps the generalized `μ`-eigenspace of `Φ.mulVecLin` into the generalized
`((q⁻¹) ^ k * μ)`-eigenspace when `q ≠ 0`. -/
theorem WeilDeligneCommPair.mapsTo_maxGenEigenspace_monodromy_pow
    {K : Type u} [Field K] {n : ℕ} {q μ : K} (P : WeilDeligneCommPair K n q) (hq0 : q ≠ 0) (k : ℕ)
    {v : Fin n → K} (hv : v ∈ Module.End.maxGenEigenspace P.Φ.mulVecLin μ) :
    (P.N ^ k) *ᵥ v ∈ Module.End.maxGenEigenspace P.Φ.mulVecLin ((q⁻¹) ^ k * μ) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  rcases hv with ⟨l, hl⟩
  have hlin_sub : ∀ c : K, (P.Φ.mulVecLin : Module.End K (Fin n → K)) - c • 1 =
      (P.Φ - c • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin := fun c ↦ LinearMap.ext fun w ↦ by
    change P.Φ *ᵥ w - c • w = (P.Φ - c • 1) *ᵥ w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin_sub, mulVecLin_pow_apply] at hl
  refine ⟨l, ?_⟩
  rw [hlin_sub, mulVecLin_pow_apply, Matrix.mulVec_mulVec,
    P.shifted_frob_pow_mul_monodromy_pow hq0 k l, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hl, Matrix.mulVec_zero, smul_zero]
/-- Nonzero generalized eigenvectors of an invertible Frobenius matrix `Φ` have `μ ≠ 0`. -/
theorem WeilDeligneCommPair.eigenvalue_ne_zero_of_mem_maxGenEigenspace
    {K : Type u} [Field K] {n : ℕ} {q μ : K} (P : WeilDeligneCommPair K n q) {v : Fin n → K}
    (hv : v ∈ Module.End.maxGenEigenspace P.Φ.mulVecLin μ) (hv_ne : v ≠ 0) : μ ≠ 0 := by
  have hinv_pow : ∀ l : ℕ, (P.ΦInv ^ l) * (P.Φ ^ l) = 1 := fun l ↦ by
    induction l with
    | zero => simp only [pow_zero, Matrix.mul_one]
    | succ l ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc P.ΦInv P.Φ,
        P.inv_mul, Matrix.one_mul, ih]
  rintro rfl
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hv
  rcases hv with ⟨l, hl⟩
  rw [mulVecLin_pow_apply] at hl
  exact hv_ne (by rw [← Matrix.one_mulVec v, ← hinv_pow l, ← Matrix.mulVec_mulVec, hl,
    Matrix.mulVec_zero])
private lemma injective_q_pow_mul {K : Type u} [Field K] {q μ : K} {m : ℕ}
    (hq0 : q ≠ 0) (hμ0 : μ ≠ 0) (hq_root : ∀ k ∈ Finset.Icc 1 m, q ^ k ≠ 1) :
    Function.Injective (fun j : Fin (m + 1) ↦ q ^ (j : ℕ) * μ) := by
  intro i j hij
  have hpow : q ^ (i : ℕ) = q ^ (j : ℕ) := mul_right_cancel₀ hμ0 hij
  by_contra hne
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have hsplit : q ^ (j : ℕ) = q ^ ((j : ℕ) - (i : ℕ)) * q ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    exact hq_root ((j : ℕ) - (i : ℕ)) (Finset.mem_Icc.mpr (by omega))
      (mul_right_cancel₀ (pow_ne_zero (i : ℕ) hq0) (by rw [one_mul, ← hsplit, hpow]))
  · exact hne (Fin.ext heq)
  · have hsplit : q ^ (i : ℕ) = q ^ ((i : ℕ) - (j : ℕ)) * q ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
    exact hq_root ((i : ℕ) - (j : ℕ)) (Finset.mem_Icc.mpr (by omega))
      (mul_right_cancel₀ (pow_ne_zero (j : ℕ) hq0) (by rw [one_mul, ← hsplit, ← hpow]))
/-- If `v` lies in the generalized `μ`-eigenspace of `Φ` and `(N ^ m) *ᵥ v ≠ 0`, while `q ≠ 0`
and `q ^ k ≠ 1` for `1 ≤ k ≤ m`, then `j ↦ (N ^ j) *ᵥ v` (`0 ≤ j ≤ m`) is linearly independent. -/
theorem WeilDeligneCommPair.linearIndependent_monodromy_chain
    {K : Type u} [Field K] {n m : ℕ} {q μ : K} (P : WeilDeligneCommPair K n q) {v : Fin n → K}
    (hv : v ∈ Module.End.maxGenEigenspace P.Φ.mulVecLin μ) (hNm : (P.N ^ m) *ᵥ v ≠ 0)
    (hq0 : q ≠ 0) (hq_root : ∀ k ∈ Finset.Icc 1 m, q ^ k ≠ 1) :
    LinearIndependent K (fun j : Fin (m + 1) ↦ (P.N ^ (j : ℕ)) *ᵥ v) := by
  have hv_ne : v ≠ 0 := fun hv0 ↦ hNm (by rw [hv0, Matrix.mulVec_zero])
  have hμ0 : μ ≠ 0 := P.eigenvalue_ne_zero_of_mem_maxGenEigenspace hv hv_ne
  have hq_inv_root : ∀ k ∈ Finset.Icc 1 m, (q⁻¹) ^ k ≠ 1 := fun k hk hinv ↦ by
    rw [inv_pow, inv_eq_one] at hinv
    exact hq_root k hk hinv
  have hindep := (Module.End.independent_maxGenEigenspace P.Φ.mulVecLin).comp
    (injective_q_pow_mul (inv_ne_zero hq0) hμ0 hq_inv_root)
  refine hindep.linearIndependent _
    (fun j ↦ P.mapsTo_maxGenEigenspace_monodromy_pow hq0 (j : ℕ) hv) ?_
  intro j hj0
  have hrem : (P.N ^ m) *ᵥ v = (P.N ^ (m - (j : ℕ))) *ᵥ ((P.N ^ (j : ℕ)) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
  rw [hj0, Matrix.mulVec_zero] at hrem
  exact hNm hrem
/-- Specialization of `linearIndependent_monodromy_chain` to `Φ *ᵥ v = μ • v`. -/
theorem WeilDeligneCommPair.linearIndependent_eigenvector_monodromy_chain
    {K : Type u} [Field K] {n m : ℕ} {q μ : K} (P : WeilDeligneCommPair K n q) {v : Fin n → K}
    (hv : P.Φ *ᵥ v = μ • v) (hNm : (P.N ^ m) *ᵥ v ≠ 0) (hq0 : q ≠ 0)
    (hq_root : ∀ k ∈ Finset.Icc 1 m, q ^ k ≠ 1) :
    LinearIndependent K (fun j : Fin (m + 1) ↦ (P.N ^ (j : ℕ)) *ᵥ v) := by
  have hmem : v ∈ Module.End.maxGenEigenspace P.Φ.mulVecLin μ := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one]
    change P.Φ *ᵥ v - μ • v = 0
    rw [hv, sub_self]
  exact P.linearIndependent_monodromy_chain hmem hNm hq0 hq_root
/-- Over an algebraically closed field `L`, if `q ^ k ≠ 1` for `1 ≤ k ≤ n`, then `N ^ n = 0`. -/
theorem WeilDeligneCommPair.monodromy_pow_dim_eq_zero_of_isAlgClosed
    {L : Type u} [Field L] [IsAlgClosed L] {n : ℕ} {q : L}
    (P : WeilDeligneCommPair L n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) : P.N ^ n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Matrix.ext fun i _ ↦ Fin.elim0 i
  · by_cases hq0 : q = 0
    · have hsmul0 : ∀ M : Matrix (Fin n) (Fin n) L, q • M = 0 := fun M ↦ by rw [hq0, zero_smul]
      have hcomm0 : P.N * P.Φ = 0 := P.comm_rel.trans (hsmul0 (P.Φ * P.N))
      have hN0 : P.N = 0 := by
        rw [← Matrix.mul_one P.N, ← P.mul_inv, ← Matrix.mul_assoc, hcomm0, Matrix.zero_mul]
      rw [hN0, zero_pow (Nat.pos_iff_ne_zero.mp hn_pos)]
    · by_contra hNn
      have hlin_ne : (P.N ^ n).mulVecLin ≠ 0 := fun hzero ↦ hNn <| Matrix.ext fun i j ↦ by
        have hij := congr_fun (congr_fun (congr_arg DFunLike.coe hzero) (Pi.single j 1)) i
        rw [Matrix.zero_apply]
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
          LinearMap.zero_apply, Pi.zero_apply] using hij
      have hspan := Module.End.iSup_maxGenEigenspace_eq_top P.Φ.mulVecLin
      have hex : ∃ μ : L, ∃ v ∈ Module.End.maxGenEigenspace P.Φ.mulVecLin μ,
          (P.N ^ n) *ᵥ v ≠ 0 := by
        by_contra hall
        push Not at hall
        refine hlin_ne (LinearMap.ext fun w ↦ ?_)
        have hw_top : w ∈ (⨆ μ : L, Module.End.maxGenEigenspace P.Φ.mulVecLin μ) := by
          rw [hspan]
          exact Submodule.mem_top
        have hker : (⨆ μ : L, Module.End.maxGenEigenspace P.Φ.mulVecLin μ) ≤
            LinearMap.ker (P.N ^ n).mulVecLin := iSup_le fun μ v hv ↦ by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          exact hall μ v hv
        exact hker hw_top
      rcases hex with ⟨μ, v, hv, hNnv⟩
      have hcard := (P.linearIndependent_monodromy_chain hv hNnv hq0 hq).fintype_card_le_finrank
      simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
      omega
private lemma map_ringHom_pow {K : Type u} {L : Type v} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) (k : ℕ) : (M.map f) ^ k = (M ^ k).map f := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.map_one f (map_zero f) (map_one f)]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
/-- Unconditional automatic nilpotency over any field `K`: in any rank-`n` Weil–Deligne
commutation pair `(Φ, N)` with scale `q`, if `q ^ k ≠ 1` for `1 ≤ k ≤ n`, then `N ^ n = 0`. -/
theorem WeilDeligneCommPair.monodromy_pow_dim_eq_zero {K : Type u} [Field K] {n : ℕ} {q : K}
    (P : WeilDeligneCommPair K n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) : P.N ^ n = 0 := by
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hqbar : ∀ k ∈ Finset.Icc 1 n, (f q) ^ k ≠ 1 := fun k hk hpow ↦
    hq k hk (f.injective (by rw [map_pow, map_one, hpow]))
  have hbar := (P.mapRingHom f).monodromy_pow_dim_eq_zero_of_isAlgClosed hqbar
  refine Matrix.ext fun i j ↦ f.injective ?_
  have hij := congr_fun (congr_fun hbar i) j
  rw [WeilDeligneCommPair.mapRingHom_monodromy, map_ringHom_pow] at hij
  simpa only [Matrix.map_apply, Matrix.zero_apply, map_zero] using hij
/-- Automatic nilpotency `IsNilpotent P.N` over any field when `q ^ k ≠ 1` for `1 ≤ k ≤ n`. -/
theorem WeilDeligneCommPair.isNilpotent_monodromy_of_pow_ne_one
    {K : Type u} [Field K] {n : ℕ} {q : K}
    (P : WeilDeligneCommPair K n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) : IsNilpotent P.N :=
  ⟨n, P.monodromy_pow_dim_eq_zero hq⟩
/-- Over `ℂ`, if `1 < ‖z‖`, then `P.N ^ n = 0` automatically without assuming nilpotency. -/
theorem WeilDeligneCommPair.monodromy_pow_dim_eq_zero_of_norm_gt_one
    {n : ℕ} {z : ℂ} (P : WeilDeligneCommPair ℂ n z) (hz : (1 : ℝ) < ‖z‖) : P.N ^ n = 0 :=
  P.monodromy_pow_dim_eq_zero fun _ hk ↦
    complex_pow_ne_one_of_one_lt_norm hz (Finset.mem_Icc.mp hk).1
/-- Over `ℝ`, if `1 < q`, then `P.N ^ n = 0` automatically without assuming nilpotency. -/
theorem WeilDeligneCommPair.monodromy_pow_dim_eq_zero_of_one_lt
    {n : ℕ} {q : ℝ} (P : WeilDeligneCommPair ℝ n q) (hq : (1 : ℝ) < q) : P.N ^ n = 0 :=
  P.monodromy_pow_dim_eq_zero fun _ hk ↦
    ne_of_gt (one_lt_pow₀ hq (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1))

end EigenspaceAndNilpotency

/-! ### Core Weil–Deligne representation carrier -/

/-- Matrix Weil–Deligne representation `(Φ, N)` of rank `n` and Frobenius scale `q` over `K`. -/
structure WeilDeligneRep (K : Type u) [CommRing K] (n : ℕ) (q : K) : Type u
    extends WeilDeligneCommPair K n q where
  /-- Nilpotency witness `∃ m : ℕ, N ^ m = 0` for the monodromy operator. -/
  exists_nilpotent : ∃ m : ℕ, N ^ m = 0

section WeilDeligneRepBasic

variable {K : Type u} [CommRing K] {n : ℕ} {q : K}

/-- Two `WeilDeligneRep`s are equal if and only if their `Φ` and `N` matrices agree. -/
@[ext] theorem WeilDeligneRep.ext
    {R₁ R₂ : WeilDeligneRep K n q} (hΦ : R₁.Φ = R₂.Φ) (hN : R₁.N = R₂.N) : R₁ = R₂ := by
  have hbase := WeilDeligneCommPair.ext hΦ hN
  cases R₁
  cases R₂
  simp only [WeilDeligneRep.mk.injEq] at *
  exact hbase
/-- The Frobenius determinant `R.Φ.det` of any `WeilDeligneRep` is a unit in `K`. -/
theorem WeilDeligneRep.isUnit_frob (R : WeilDeligneRep K n q) : IsUnit R.Φ.det :=
  R.toWeilDeligneCommPair.isUnit_frob
/-- The monodromy operator `R.N` of any `WeilDeligneRep` is nilpotent. -/
theorem WeilDeligneRep.isNilpotent_monodromy (R : WeilDeligneRep K n q) : IsNilpotent R.N :=
  R.exists_nilpotent

end WeilDeligneRepBasic
/-- Promotion of a `WeilDeligneCommPair` over a field `K` to `WeilDeligneRep` when `q ^ k ≠ 1`. -/
def WeilDeligneCommPair.toWeilDeligneRep {K : Type u} [Field K] {n : ℕ} {q : K}
    (P : WeilDeligneCommPair K n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) :
    WeilDeligneRep K n q :=
  { toWeilDeligneCommPair := P, exists_nilpotent := ⟨n, P.monodromy_pow_dim_eq_zero hq⟩ }
/-- Definitional characterization of `WeilDeligneCommPair.toWeilDeligneRep`. -/
theorem WeilDeligneCommPair.toWeilDeligneRep_def {K : Type u} [Field K] {n : ℕ} {q : K}
    (P : WeilDeligneCommPair K n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) :
    (P.toWeilDeligneRep hq).toWeilDeligneCommPair = P := rfl
/-- Frobenius matrix of `WeilDeligneCommPair.toWeilDeligneRep`. -/
@[simp] theorem WeilDeligneCommPair.toWeilDeligneRep_frob {K : Type u} [Field K] {n : ℕ} {q : K}
    (P : WeilDeligneCommPair K n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) :
    (P.toWeilDeligneRep hq).Φ = P.Φ := rfl
/-- Monodromy matrix of `WeilDeligneCommPair.toWeilDeligneRep`. -/
@[simp] theorem WeilDeligneCommPair.toWeilDeligneRep_monodromy {K : Type u} [Field K] {n : ℕ}
    {q : K} (P : WeilDeligneCommPair K n q) (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) :
    (P.toWeilDeligneRep hq).N = P.N := rfl

/-! ### Morphisms, isomorphisms, equivalence, and spectral/monodromy invariants -/

section MorphismsAndInvariants

variable {K : Type u} [CommRing K] {n n₁ n₂ n₃ : ℕ} {q : K}

/-- Equivariant intertwining predicate `T * R₁.Φ = R₂.Φ * T ∧ T * R₁.N = R₂.N * T`. -/
def Intertwines (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q)
    (T : Matrix (Fin n₂) (Fin n₁) K) : Prop :=
  T * R₁.Φ = R₂.Φ * T ∧ T * R₁.N = R₂.N * T
/-- Definitional unfolding lemma for `Intertwines`. -/
theorem intertwines_def (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q)
    (T : Matrix (Fin n₂) (Fin n₁) K) :
    Intertwines R₁ R₂ T = (T * R₁.Φ = R₂.Φ * T ∧ T * R₁.N = R₂.N * T) := rfl
/-- Identity matrix intertwines any `WeilDeligneRep` with itself. -/
theorem Intertwines.id (R : WeilDeligneRep K n q) :
    Intertwines R R (1 : Matrix (Fin n) (Fin n) K) :=
  ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩
/-- Composition of intertwining matrices is an intertwining matrix. -/
theorem Intertwines.comp {R₁ : WeilDeligneRep K n₁ q} {R₂ : WeilDeligneRep K n₂ q}
    {R₃ : WeilDeligneRep K n₃ q} {S : Matrix (Fin n₃) (Fin n₂) K} {T : Matrix (Fin n₂) (Fin n₁) K}
    (hS : Intertwines R₂ R₃ S) (hT : Intertwines R₁ R₂ T) : Intertwines R₁ R₃ (S * T) :=
  ⟨by rw [Matrix.mul_assoc, hT.1, ← Matrix.mul_assoc, hS.1, Matrix.mul_assoc],
   by rw [Matrix.mul_assoc, hT.2, ← Matrix.mul_assoc, hS.2, Matrix.mul_assoc]⟩
/-- Scalar multiples of `1` intertwine any `WeilDeligneRep` with itself. -/
theorem Intertwines.smul_one (R : WeilDeligneRep K n q) (c : K) :
    Intertwines R R (c • (1 : Matrix (Fin n) (Fin n) K)) :=
  ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one],
   by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]⟩
/-- An intertwining matrix commutes equivariantly with all powers of Frobenius. -/
theorem Intertwines.frob_pow {R₁ : WeilDeligneRep K n₁ q} {R₂ : WeilDeligneRep K n₂ q}
    {T : Matrix (Fin n₂) (Fin n₁) K} (hT : Intertwines R₁ R₂ T) (r : ℕ) :
    T * (R₁.Φ ^ r) = (R₂.Φ ^ r) * T := by
  induction r with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ r ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hT.1, ← Matrix.mul_assoc, ← pow_succ]
/-- An intertwining matrix commutes equivariantly with all powers of monodromy. -/
theorem Intertwines.monodromy_pow {R₁ : WeilDeligneRep K n₁ q} {R₂ : WeilDeligneRep K n₂ q}
    {T : Matrix (Fin n₂) (Fin n₁) K} (hT : Intertwines R₁ R₂ T) (k : ℕ) :
    T * (R₁.N ^ k) = (R₂.N ^ k) * T := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hT.2, ← Matrix.mul_assoc, ← pow_succ]
/-- Explicit matrix isomorphism between two rank-`n` Weil–Deligne representations `R₁` and `R₂`. -/
structure WeilDeligneIso (R₁ R₂ : WeilDeligneRep K n q) : Type u where
  /-- Forward change-of-basis matrix `P`. -/
  P : Matrix (Fin n) (Fin n) K
  /-- Inverse change-of-basis matrix `PInv`. -/
  PInv : Matrix (Fin n) (Fin n) K
  /-- Right-inverse witness `P * PInv = 1`. -/
  mul_inv : P * PInv = 1
  /-- Left-inverse witness `PInv * P = 1`. -/
  inv_mul : PInv * P = 1
  /-- Equivariance witness `Intertwines R₁ R₂ P`. -/
  intertwines : Intertwines R₁ R₂ P
/-- Reflexive identity isomorphism of a Weil–Deligne representation. -/
def WeilDeligneIso.refl (R : WeilDeligneRep K n q) : WeilDeligneIso R R :=
  { P := 1, PInv := 1, mul_inv := Matrix.mul_one 1, inv_mul := Matrix.mul_one 1,
    intertwines := Intertwines.id R }
/-- Definitional characterization of `WeilDeligneIso.refl`. -/
theorem WeilDeligneIso.refl_def (R : WeilDeligneRep K n q) :
    (WeilDeligneIso.refl R).P = 1 ∧ (WeilDeligneIso.refl R).PInv = 1 := ⟨rfl, rfl⟩
/-- Symmetric inverse of a `WeilDeligneIso`. -/
def WeilDeligneIso.symm {R₁ R₂ : WeilDeligneRep K n q}
    (e : WeilDeligneIso R₁ R₂) : WeilDeligneIso R₂ R₁ where
  P := e.PInv
  PInv := e.P
  mul_inv := e.inv_mul
  inv_mul := e.mul_inv
  intertwines := ⟨by
    rw [← Matrix.mul_one (e.PInv * R₂.Φ), ← e.mul_inv, ← Matrix.mul_assoc (e.PInv * R₂.Φ),
      Matrix.mul_assoc e.PInv R₂.Φ e.P, ← e.intertwines.1, ← Matrix.mul_assoc e.PInv e.P R₁.Φ,
      e.inv_mul, Matrix.one_mul],
    by
    rw [← Matrix.mul_one (e.PInv * R₂.N), ← e.mul_inv, ← Matrix.mul_assoc (e.PInv * R₂.N),
      Matrix.mul_assoc e.PInv R₂.N e.P, ← e.intertwines.2, ← Matrix.mul_assoc e.PInv e.P R₁.N,
      e.inv_mul, Matrix.one_mul]⟩
/-- Definitional characterization of `WeilDeligneIso.symm`. -/
theorem WeilDeligneIso.symm_def {R₁ R₂ : WeilDeligneRep K n q} (e : WeilDeligneIso R₁ R₂) :
    e.symm.P = e.PInv ∧ e.symm.PInv = e.P := ⟨rfl, rfl⟩
/-- Transitive composition of two `WeilDeligneIso`s. -/
def WeilDeligneIso.trans {R₁ R₂ R₃ : WeilDeligneRep K n q}
    (e₁₂ : WeilDeligneIso R₁ R₂) (e₂₃ : WeilDeligneIso R₂ R₃) : WeilDeligneIso R₁ R₃ where
  P := e₂₃.P * e₁₂.P
  PInv := e₁₂.PInv * e₂₃.PInv
  mul_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc e₁₂.P, e₁₂.mul_inv, Matrix.one_mul, e₂₃.mul_inv]
  inv_mul := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc e₂₃.PInv, e₂₃.inv_mul, Matrix.one_mul, e₁₂.inv_mul]
  intertwines := e₂₃.intertwines.comp e₁₂.intertwines
/-- Definitional characterization of `WeilDeligneIso.trans`. -/
theorem WeilDeligneIso.trans_def {R₁ R₂ R₃ : WeilDeligneRep K n q}
    (e₁₂ : WeilDeligneIso R₁ R₂) (e₂₃ : WeilDeligneIso R₂ R₃) :
    (e₁₂.trans e₂₃).P = e₂₃.P * e₁₂.P ∧ (e₁₂.trans e₂₃).PInv = e₁₂.PInv * e₂₃.PInv :=
  ⟨rfl, rfl⟩
/-- Linear equivalence between `ker (R₁.N ^ k)` and `ker (R₂.N ^ k)` induced by `WeilDeligneIso`. -/
def WeilDeligneIso.monodromyPowKerEquiv {R₁ R₂ : WeilDeligneRep K n q}
    (e : WeilDeligneIso R₁ R₂) (k : ℕ) :
    LinearMap.ker (R₁.N ^ k).mulVecLin ≃ₗ[K] LinearMap.ker (R₂.N ^ k).mulVecLin where
  toFun v := ⟨e.P *ᵥ v.1, by
    have hv : (R₁.N ^ k) *ᵥ v.1 = 0 := v.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← e.intertwines.monodromy_pow k, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
  invFun w := ⟨e.PInv *ᵥ w.1, by
    have hsymm : e.PInv * (R₂.N ^ k) = (R₁.N ^ k) * e.PInv := e.symm.intertwines.monodromy_pow k
    have hw : (R₂.N ^ k) *ᵥ w.1 = 0 := w.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← hsymm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]⟩
  map_add' u v := Subtype.ext (Matrix.mulVec_add e.P u.1 v.1)
  map_smul' c v := Subtype.ext (Matrix.mulVec_smul e.P c v.1)
  left_inv v := Subtype.ext (by
    dsimp only
    rw [Matrix.mulVec_mulVec, e.inv_mul, Matrix.one_mulVec])
  right_inv w := Subtype.ext (by
    dsimp only
    rw [Matrix.mulVec_mulVec, e.mul_inv, Matrix.one_mulVec])
/-- Definitional unfolding lemma for `WeilDeligneIso.monodromyPowKerEquiv`. -/
theorem WeilDeligneIso.monodromyPowKerEquiv_def {R₁ R₂ : WeilDeligneRep K n q}
    (e : WeilDeligneIso R₁ R₂) (k : ℕ) (v : LinearMap.ker (R₁.N ^ k).mulVecLin) :
    ((e.monodromyPowKerEquiv k v) : Fin n → K) = e.P *ᵥ v.1 := rfl
/-- Underlying vector of `WeilDeligneIso.monodromyPowKerEquiv`. -/
theorem WeilDeligneIso.coe_monodromyPowKerEquiv_apply {R₁ R₂ : WeilDeligneRep K n q}
    (e : WeilDeligneIso R₁ R₂) (k : ℕ) (v : LinearMap.ker (R₁.N ^ k).mulVecLin) :
    ((e.monodromyPowKerEquiv k v) : Fin n → K) = e.P *ᵥ v.1 := rfl
/-- Propositional isomorphism equivalence between two `WeilDeligneRep`s. -/
def IsIsomorphic (R₁ R₂ : WeilDeligneRep K n q) : Prop := Nonempty (WeilDeligneIso R₁ R₂)
/-- Definitional unfolding lemma for `IsIsomorphic`. -/
theorem isIsomorphic_def (R₁ R₂ : WeilDeligneRep K n q) :
    IsIsomorphic R₁ R₂ = Nonempty (WeilDeligneIso R₁ R₂) := rfl
/-- Reflexivity of `IsIsomorphic`. -/
theorem IsIsomorphic.refl (R : WeilDeligneRep K n q) : IsIsomorphic R R := ⟨WeilDeligneIso.refl R⟩
/-- Symmetry of `IsIsomorphic`. -/
theorem IsIsomorphic.symm {R₁ R₂ : WeilDeligneRep K n q} (h : IsIsomorphic R₁ R₂) :
    IsIsomorphic R₂ R₁ := let ⟨e⟩ := h
  ⟨e.symm⟩
/-- Transitivity of `IsIsomorphic`. -/
theorem IsIsomorphic.trans {R₁ R₂ R₃ : WeilDeligneRep K n q}
    (h₁₂ : IsIsomorphic R₁ R₂) (h₂₃ : IsIsomorphic R₂ R₃) : IsIsomorphic R₁ R₃ :=
  let ⟨e₁₂⟩ := h₁₂
  let ⟨e₂₃⟩ := h₂₃
  ⟨e₁₂.trans e₂₃⟩
/-- `IsIsomorphic` is an equivalence relation on `WeilDeligneRep K n q`. -/
theorem isIsomorphic_equivalence : Equivalence (@IsIsomorphic K _ n q) :=
  ⟨IsIsomorphic.refl, IsIsomorphic.symm, IsIsomorphic.trans⟩
private lemma conj_frob_pow {R₁ R₂ : WeilDeligneRep K n q} (e : WeilDeligneIso R₁ R₂) (r : ℕ) :
    R₂.Φ ^ r = (e.P * (R₁.Φ ^ r)) * e.PInv := by
  rw [e.intertwines.frob_pow r, Matrix.mul_assoc, e.mul_inv, Matrix.mul_one]
/-- Isomorphic Weil–Deligne representations have identical traces `(Φ ^ r).trace`. -/
theorem IsIsomorphic.trace_frob_pow_eq {R₁ R₂ : WeilDeligneRep K n q}
    (h : IsIsomorphic R₁ R₂) (r : ℕ) : (R₁.Φ ^ r).trace = (R₂.Φ ^ r).trace := by
  rcases h with ⟨e⟩
  rw [conj_frob_pow e r, Matrix.trace_mul_comm (e.P * R₁.Φ ^ r) e.PInv,
    ← Matrix.mul_assoc, e.inv_mul, Matrix.one_mul]
/-- Isomorphic Weil–Deligne representations have identical Frobenius determinants `Φ.det`. -/
theorem IsIsomorphic.det_frob_eq {R₁ R₂ : WeilDeligneRep K n q} (h : IsIsomorphic R₁ R₂) :
    R₁.Φ.det = R₂.Φ.det := by
  rcases h with ⟨e⟩
  have h1 : R₂.Φ = (e.P * R₁.Φ) * e.PInv := by simpa only [pow_one] using conj_frob_pow e 1
  rw [h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    e.mul_inv, Matrix.det_one, one_mul]
/-- Isomorphic Weil–Deligne representations have identical Frobenius characteristic polynomials. -/
theorem IsIsomorphic.charpoly_frob_eq {R₁ R₂ : WeilDeligneRep K n q} (h : IsIsomorphic R₁ R₂) :
    R₁.Φ.charpoly = R₂.Φ.charpoly := by
  rcases h with ⟨e⟩
  have h1 : R₂.Φ = (e.P * R₁.Φ) * e.PInv := by simpa only [pow_one] using conj_frob_pow e 1
  rw [h1, Matrix.charpoly_mul_comm (e.P * R₁.Φ) e.PInv, ← Matrix.mul_assoc,
    e.inv_mul, Matrix.one_mul]
/-- Isomorphic Weil–Deligne representations have equal `Module.rank` on `ker (N ^ k)`. -/
theorem IsIsomorphic.rank_ker_monodromy_pow_eq {R₁ R₂ : WeilDeligneRep K n q}
    (h : IsIsomorphic R₁ R₂) (k : ℕ) :
    Module.rank K (LinearMap.ker (R₁.N ^ k).mulVecLin) =
      Module.rank K (LinearMap.ker (R₂.N ^ k).mulVecLin) :=
  let ⟨e⟩ := h
  (e.monodromyPowKerEquiv k).rank_eq
/-- Isomorphic Weil–Deligne representations have identical vanishing exponents of monodromy. -/
theorem IsIsomorphic.monodromy_pow_eq_zero_iff {R₁ R₂ : WeilDeligneRep K n q}
    (h : IsIsomorphic R₁ R₂) (k : ℕ) : R₁.N ^ k = 0 ↔ R₂.N ^ k = 0 := by
  rcases h with ⟨e⟩
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [← Matrix.mul_one (R₂.N ^ k), ← e.mul_inv, ← Matrix.mul_assoc,
      ← e.intertwines.monodromy_pow k, h1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Matrix.one_mul (R₁.N ^ k), ← e.inv_mul, Matrix.mul_assoc,
      e.intertwines.monodromy_pow k, h2, Matrix.zero_mul, Matrix.mul_zero]

end MorphismsAndInvariants

/-! ### Unramified constructor, twists, contragredient dual, direct sum, and tensor product -/

/-- Unramified Weil–Deligne representation `(Φ, 0)` associated to an invertible Frobenius matrix. -/
def unramifiedWD (K : Type u) [CommRing K] (n : ℕ) (q : K)
    (Φ ΦInv : Matrix (Fin n) (Fin n) K) (hmul : Φ * ΦInv = 1) (hinv : ΦInv * Φ = 1) :
    WeilDeligneRep K n q :=
  { Φ := Φ, ΦInv := ΦInv, N := 0, mul_inv := hmul, inv_mul := hinv,
    comm_rel := by simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero],
    exists_nilpotent := ⟨1, pow_one 0⟩ }

section Constructions

variable {K : Type u} [CommRing K] {n n₁ n₂ : ℕ} {q : K}

private lemma trace_reindex_self {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ K) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i ↦ M i i)
/-- Definitional characterization of `unramifiedWD`. -/
theorem unramifiedWD_def (Φ ΦInv : Matrix (Fin n) (Fin n) K)
    (hmul : Φ * ΦInv = 1) (hinv : ΦInv * Φ = 1) :
    (unramifiedWD K n q Φ ΦInv hmul hinv).Φ = Φ ∧
    (unramifiedWD K n q Φ ΦInv hmul hinv).N = 0 := ⟨rfl, rfl⟩
/-- Frobenius matrix of `unramifiedWD`. -/
@[simp] theorem unramifiedWD_frob (Φ ΦInv : Matrix (Fin n) (Fin n) K)
    (hmul : Φ * ΦInv = 1) (hinv : ΦInv * Φ = 1) :
    (unramifiedWD K n q Φ ΦInv hmul hinv).Φ = Φ := rfl
/-- Monodromy matrix of `unramifiedWD` is `0`. -/
@[simp] theorem unramifiedWD_monodromy (Φ ΦInv : Matrix (Fin n) (Fin n) K)
    (hmul : Φ * ΦInv = 1) (hinv : ΦInv * Φ = 1) :
    (unramifiedWD K n q Φ ΦInv hmul hinv).N = 0 := rfl
/-- Scalar / Tate-type twist `(c • R.Φ, R.N)` of a Weil–Deligne representation. -/
def twistBy (R : WeilDeligneRep K n q) (c c_inv : K) (hc : c * c_inv = 1) :
    WeilDeligneRep K n q where
  Φ := c • R.Φ
  ΦInv := c_inv • R.ΦInv
  N := R.N
  mul_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul, R.mul_inv]
  inv_mul := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c_inv c, hc, one_smul, R.inv_mul]
  comm_rel := by rw [Matrix.mul_smul, R.comm_rel, Matrix.smul_mul, smul_comm c q]
  exists_nilpotent := R.exists_nilpotent
/-- Definitional characterization of `twistBy`. -/
theorem twistBy_def (R : WeilDeligneRep K n q) (c c_inv : K) (hc : c * c_inv = 1) :
    (twistBy R c c_inv hc).Φ = c • R.Φ ∧ (twistBy R c c_inv hc).N = R.N := ⟨rfl, rfl⟩
/-- Frobenius matrix of `twistBy`. -/
@[simp] theorem twistBy_frob (R : WeilDeligneRep K n q) (c c_inv : K) (hc : c * c_inv = 1) :
    (twistBy R c c_inv hc).Φ = c • R.Φ := rfl
/-- Monodromy matrix of `twistBy`. -/
@[simp] theorem twistBy_monodromy (R : WeilDeligneRep K n q) (c c_inv : K) (hc : c * c_inv = 1) :
    (twistBy R c c_inv hc).N = R.N := rfl
/-- Determinant scaling `(twistBy R c c_inv hc).Φ.det = c ^ n * R.Φ.det`. -/
theorem twistBy_det_frob (R : WeilDeligneRep K n q) (c c_inv : K) (hc : c * c_inv = 1) :
    (twistBy R c c_inv hc).Φ.det = c ^ n * R.Φ.det := by
  rw [twistBy_frob, Matrix.det_smul, Fintype.card_fin]
/-- Contragredient / dual Weil–Deligne representation `(R.ΦInvᵀ, -R.Nᵀ)` at the same scale `q`. -/
def dualWD (R : WeilDeligneRep K n q) : WeilDeligneRep K n q where
  Φ := R.ΦInvᵀ
  ΦInv := R.Φᵀ
  N := -R.Nᵀ
  mul_inv := by rw [← Matrix.transpose_mul, R.mul_inv, Matrix.transpose_one]
  inv_mul := by rw [← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one]
  comm_rel := by
    have htr := congr_arg Matrix.transpose R.comm_rel_inv
    rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul] at htr
    rw [Matrix.neg_mul, Matrix.mul_neg, htr, smul_neg]
  exists_nilpotent := by
    have hpow : ∀ k : ℕ, (-R.Nᵀ) ^ k = ((-1 : K) ^ k) • (R.N ^ k)ᵀ := fun k ↦ by
      induction k with
      | zero => simp only [pow_zero, Matrix.transpose_one, one_smul]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ (-1 : K) k, Matrix.smul_mul, Matrix.mul_neg,
          ← Matrix.transpose_mul, ← pow_succ' R.N k, smul_neg, ← neg_smul,
          neg_eq_neg_one_mul, mul_comm (-1 : K)]
    rcases R.exists_nilpotent with ⟨m, hm⟩
    exact ⟨m, by rw [hpow m, hm, Matrix.transpose_zero, smul_zero]⟩
/-- Definitional characterization of `dualWD`. -/
theorem dualWD_def (R : WeilDeligneRep K n q) :
    (dualWD R).Φ = R.ΦInvᵀ ∧ (dualWD R).N = -R.Nᵀ := ⟨rfl, rfl⟩
/-- Frobenius matrix of `dualWD`. -/
@[simp] theorem dualWD_frob (R : WeilDeligneRep K n q) : (dualWD R).Φ = R.ΦInvᵀ := rfl
/-- Monodromy matrix of `dualWD`. -/
@[simp] theorem dualWD_monodromy (R : WeilDeligneRep K n q) : (dualWD R).N = -R.Nᵀ := rfl
/-- Double duality `dualWD (dualWD R) = R` is strictly involutive. -/
@[simp] theorem dualWD_dualWD (R : WeilDeligneRep K n q) : dualWD (dualWD R) = R := by
  ext i j
  · rfl
  · simp only [dualWD_monodromy, Matrix.neg_apply, Matrix.transpose_apply, neg_neg]
/-- Product of `det Φ` on `dualWD R` and `R` equals `1`. -/
theorem dualWD_det_frob_mul (R : WeilDeligneRep K n q) : (dualWD R).Φ.det * R.Φ.det = 1 := by
  rw [dualWD_frob, Matrix.det_transpose, mul_comm, R.det_frob_mul_det_frob_inv]
/-- Block-diagonal matrix on `Fin (n₁ + n₂)` built from `A` on `Fin n₁` and `B` on `Fin n₂`. -/
def blockDiagFin (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
/-- Definitional unfolding lemma for `blockDiagFin`. -/
theorem blockDiagFin_def (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    blockDiagFin A B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) := rfl
private lemma blockDiagFin_mul
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) K) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) K) :
    blockDiagFin A₁ B₁ * blockDiagFin A₂ B₂ = blockDiagFin (A₁ * A₂) (B₁ * B₂) := by
  simp only [blockDiagFin, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
private lemma blockDiagFin_one :
    blockDiagFin (1 : Matrix (Fin n₁) (Fin n₁) K) (1 : Matrix (Fin n₂) (Fin n₂) K) = 1 := by
  simp only [blockDiagFin, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
private lemma blockDiagFin_smul (c : K)
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    c • blockDiagFin A B = blockDiagFin (c • A) (c • B) := by
  ext i j
  simp only [blockDiagFin, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂
  · rcases finSumFinEquiv.symm j with j₁ | j₂
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, smul_zero]
  · rcases finSumFinEquiv.symm j with j₁ | j₂
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, smul_zero]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply]
private lemma blockDiagFin_pow
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) (k : ℕ) :
    (blockDiagFin A B) ^ k = blockDiagFin (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp only [pow_zero, blockDiagFin_one]
  | succ k ih => rw [pow_succ, ih, blockDiagFin_mul, ← pow_succ, ← pow_succ]
/-- Direct sum `R₁ ⊕ R₂` of two Weil–Deligne representations of ranks `n₁` and `n₂`. -/
def directSumWD (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    WeilDeligneRep K (n₁ + n₂) q where
  Φ := blockDiagFin R₁.Φ R₂.Φ
  ΦInv := blockDiagFin R₁.ΦInv R₂.ΦInv
  N := blockDiagFin R₁.N R₂.N
  mul_inv := by rw [blockDiagFin_mul, R₁.mul_inv, R₂.mul_inv, blockDiagFin_one]
  inv_mul := by rw [blockDiagFin_mul, R₁.inv_mul, R₂.inv_mul, blockDiagFin_one]
  comm_rel := by
    rw [blockDiagFin_mul, R₁.comm_rel, R₂.comm_rel, ← blockDiagFin_smul, blockDiagFin_mul]
  exists_nilpotent := by
    rcases R₁.exists_nilpotent with ⟨m₁, hm₁⟩
    rcases R₂.exists_nilpotent with ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    rw [blockDiagFin_pow, pow_add R₁.N m₁ m₂, hm₁, Matrix.zero_mul,
       add_comm m₁ m₂, pow_add R₂.N m₂ m₁, hm₂, Matrix.zero_mul]
    exact Matrix.ext fun _ _ ↦ by simp [blockDiagFin]
/-- Definitional characterization of `directSumWD`. -/
theorem directSumWD_def (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (directSumWD R₁ R₂).Φ = blockDiagFin R₁.Φ R₂.Φ ∧
    (directSumWD R₁ R₂).N = blockDiagFin R₁.N R₂.N := ⟨rfl, rfl⟩
/-- Frobenius matrix of `directSumWD`. -/
@[simp] theorem directSumWD_frob (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (directSumWD R₁ R₂).Φ = blockDiagFin R₁.Φ R₂.Φ := rfl
/-- Monodromy matrix of `directSumWD`. -/
@[simp] theorem directSumWD_monodromy (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (directSumWD R₁ R₂).N = blockDiagFin R₁.N R₂.N := rfl
/-- Additivity of Frobenius power traces on `directSumWD`. -/
theorem directSumWD_trace_frob_pow
    (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) (r : ℕ) :
    ((directSumWD R₁ R₂).Φ ^ r).trace = (R₁.Φ ^ r).trace + (R₂.Φ ^ r).trace := by
  rw [directSumWD_frob, blockDiagFin_pow, blockDiagFin_def, trace_reindex_self]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
/-- Multiplicativity of Frobenius determinants on `directSumWD`. -/
theorem directSumWD_det_frob (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (directSumWD R₁ R₂).Φ.det = R₁.Φ.det * R₂.Φ.det := by
  rw [directSumWD_frob, blockDiagFin_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
/-- Reindexed Kronecker product on `Fin (n₁ * n₂)` via `finProdFinEquiv`. -/
def kroneckerFin (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)
/-- Definitional unfolding lemma for `kroneckerFin`. -/
theorem kroneckerFin_def (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    kroneckerFin A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := rfl
private lemma kroneckerFin_mul
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) K) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) K) :
    kroneckerFin A₁ B₁ * kroneckerFin A₂ B₂ = kroneckerFin (A₁ * A₂) (B₁ * B₂) := by
  simp only [kroneckerFin, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm, ← Matrix.mul_kronecker_mul]
private lemma kroneckerFin_one :
    kroneckerFin (1 : Matrix (Fin n₁) (Fin n₁) K) (1 : Matrix (Fin n₂) (Fin n₂) K) = 1 := by
  simp only [kroneckerFin, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]
private lemma kroneckerFin_pow (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K)
    (k : ℕ) : (kroneckerFin A B) ^ k = kroneckerFin (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp only [pow_zero, kroneckerFin_one]
  | succ k ih => rw [pow_succ, ih, kroneckerFin_mul, ← pow_succ, ← pow_succ]
/-- Kronecker tensor product `(Φ₁ ⊗ₖ Φ₂, N₁ ⊗ₖ 1 + 1 ⊗ₖ N₂)` of two Weil–Deligne representations. -/
def tensorWD (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    WeilDeligneRep K (n₁ * n₂) q where
  Φ := kroneckerFin R₁.Φ R₂.Φ
  ΦInv := kroneckerFin R₁.ΦInv R₂.ΦInv
  N := kroneckerFin R₁.N 1 + kroneckerFin 1 R₂.N
  mul_inv := by rw [kroneckerFin_mul, R₁.mul_inv, R₂.mul_inv, kroneckerFin_one]
  inv_mul := by rw [kroneckerFin_mul, R₁.inv_mul, R₂.inv_mul, kroneckerFin_one]
  comm_rel := by
    rw [Matrix.add_mul, Matrix.mul_add, kroneckerFin_mul, kroneckerFin_mul,
      kroneckerFin_mul, kroneckerFin_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, R₁.comm_rel, R₂.comm_rel, smul_add]
    simp only [kroneckerFin, Matrix.smul_kronecker, Matrix.kronecker_smul]
    rfl
  exists_nilpotent := by
    have hcomm : Commute (kroneckerFin R₁.N (1 : Matrix (Fin n₂) (Fin n₂) K))
        (kroneckerFin (1 : Matrix (Fin n₁) (Fin n₁) K) R₂.N) := by
      change kroneckerFin R₁.N 1 * kroneckerFin 1 R₂.N = kroneckerFin 1 R₂.N * kroneckerFin R₁.N 1
      rw [kroneckerFin_mul, kroneckerFin_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one]
    rcases R₁.exists_nilpotent with ⟨m₁, hm₁⟩
    rcases R₂.exists_nilpotent with ⟨m₂, hm₂⟩
    refine hcomm.isNilpotent_add ⟨m₁, ?_⟩ ⟨m₂, ?_⟩
    · rw [kroneckerFin_pow, hm₁]
      exact Matrix.ext fun _ _ ↦ by simp [kroneckerFin]
    · rw [kroneckerFin_pow, hm₂]
      exact Matrix.ext fun _ _ ↦ by simp [kroneckerFin]
/-- Definitional characterization of `tensorWD`. -/
theorem tensorWD_def (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (tensorWD R₁ R₂).Φ = kroneckerFin R₁.Φ R₂.Φ ∧
    (tensorWD R₁ R₂).N = kroneckerFin R₁.N 1 + kroneckerFin 1 R₂.N := ⟨rfl, rfl⟩
/-- Frobenius matrix of `tensorWD`. -/
@[simp] theorem tensorWD_frob (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (tensorWD R₁ R₂).Φ = kroneckerFin R₁.Φ R₂.Φ := rfl
/-- Monodromy matrix of `tensorWD`. -/
@[simp] theorem tensorWD_monodromy (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (tensorWD R₁ R₂).N = kroneckerFin R₁.N 1 + kroneckerFin 1 R₂.N := rfl
/-- Multiplicativity of Frobenius traces `(tensorWD R₁ R₂).Φ.trace = R₁.Φ.trace * R₂.Φ.trace`. -/
theorem tensorWD_trace_frob (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (tensorWD R₁ R₂).Φ.trace = R₁.Φ.trace * R₂.Φ.trace := by
  rw [tensorWD_frob, kroneckerFin_def, trace_reindex_self, Matrix.trace_kronecker]
/-- Determinant formula `(tensorWD R₁ R₂).Φ.det = R₁.Φ.det ^ n₂ * R₂.Φ.det ^ n₁`. -/
theorem tensorWD_det_frob (R₁ : WeilDeligneRep K n₁ q) (R₂ : WeilDeligneRep K n₂ q) :
    (tensorWD R₁ R₂).Φ.det = R₁.Φ.det ^ n₂ * R₂.Φ.det ^ n₁ := by
  rw [tensorWD_frob, kroneckerFin_def, Matrix.det_reindex_self, Matrix.det_kronecker,
    Fintype.card_fin, Fintype.card_fin]

end Constructions

/-! ### Canonical Steinberg / Zelevinsky block `Sp_n(α)` -/

section SteinbergBlock

/-- Diagonal Frobenius matrix `diag(α, α q, ..., α q^{n-1})` of `Sp_n(α)`. -/
def steinbergFrob (K : Type u) [CommRing K] (n : ℕ) (q α : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i : Fin n ↦ α * q ^ (i : ℕ))
/-- Definitional unfolding lemma for `steinbergFrob`. -/
theorem steinbergFrob_def (K : Type u) [CommRing K] (n : ℕ) (q α : K) :
    steinbergFrob K n q α = Matrix.diagonal (fun i : Fin n ↦ α * q ^ (i : ℕ)) := rfl
/-- Diagonal entry of `steinbergFrob`. -/
@[simp] theorem steinbergFrob_apply_same {K : Type u} [CommRing K] {n : ℕ} (q α : K) (i : Fin n) :
    steinbergFrob K n q α i i = α * q ^ (i : ℕ) := Matrix.diagonal_apply_eq _ i
/-- Superdiagonal monodromy shift matrix `N_{i, j} = 1` if `i + 1 = j` and `0` otherwise
(`N e_{j+1} = e_j`, `N e_0 = 0`). -/
def steinbergMonodromy (K : Type u) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j : Fin n ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0)
/-- Definitional unfolding lemma for `steinbergMonodromy`. -/
theorem steinbergMonodromy_def (K : Type u) [CommRing K] (n : ℕ) :
    steinbergMonodromy K n =
      Matrix.of (fun i j : Fin n ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := rfl
/-- Entry formula for `steinbergMonodromy`. -/
@[simp] theorem steinbergMonodromy_apply {K : Type u} [CommRing K] {n : ℕ} (i j : Fin n) :
    steinbergMonodromy K n i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl
/-- Commutation `steinbergMonodromy * steinbergFrob = q • (steinbergFrob * steinbergMonodromy)`. -/
theorem steinberg_comm_rel {K : Type u} [CommRing K] (n : ℕ) (q α : K) :
    steinbergMonodromy K n * steinbergFrob K n q α =
      q • (steinbergFrob K n q α * steinbergMonodromy K n) := by
  ext i j
  rw [steinbergFrob_def, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul,
    smul_eq_mul, steinbergMonodromy_apply]
  split_ifs with hij
  · rw [← hij, pow_succ]
    ring
  · ring
/-- Exact entry formula for all powers `(steinbergMonodromy K n) ^ k`. -/
theorem steinbergMonodromy_pow_apply {K : Type u} [CommRing K] {n : ℕ} (k : ℕ) (i j : Fin n) :
    ((steinbergMonodromy K n) ^ k) i j = if (i : ℕ) + k = (j : ℕ) then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (congr_arg Fin.val h1))
    · exact False.elim (h1 (Fin.ext h2))
    · rfl
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, steinbergMonodromy_apply]
    split_ifs with htarget
    · let m₀ : Fin n := ⟨(i : ℕ) + k, by omega⟩
      rw [Finset.sum_eq_single m₀]
      · have hm₀_eq : (i : ℕ) + k = (m₀ : ℕ) := rfl
        have hj_eq : (m₀ : ℕ) + 1 = (j : ℕ) := by omega
        simp only [hm₀_eq, hj_eq, ↓reduceIte, mul_one]
      · intro m _ hm_ne
        have hm_val : (i : ℕ) + k ≠ (m : ℕ) := fun hval ↦ hm_ne (Fin.ext hval.symm)
        simp only [hm_val, ↓reduceIte, zero_mul]
      · exact fun hm₀_abs ↦ False.elim (hm₀_abs (Finset.mem_univ m₀))
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with h1 h2 h2
      · exact False.elim (htarget (by omega))
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
/-- Nilpotency at exponent `n`: `(steinbergMonodromy K n) ^ n = 0` over any commutative ring. -/
theorem steinbergMonodromy_pow_self {K : Type u} [CommRing K] (n : ℕ) :
    (steinbergMonodromy K n) ^ n = 0 := Matrix.ext fun i j ↦ by
  have hne : (i : ℕ) + n ≠ (j : ℕ) := by omega
  simp only [steinbergMonodromy_pow_apply, Matrix.zero_apply, hne, ↓reduceIte]
/-- Sharp nilpotency index: `(steinbergMonodromy K n) ^ k = 0 ↔ n ≤ k`. -/
theorem steinbergMonodromy_pow_eq_zero_iff {K : Type u} [CommRing K] [Nontrivial K] (n k : ℕ) :
    (steinbergMonodromy K n) ^ k = 0 ↔ n ≤ k := by
  refine ⟨fun hk0 ↦ ?_, fun hle ↦ Matrix.ext fun i j ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    let i₀ : Fin n := ⟨0, Nat.zero_le k |>.trans_lt hlt⟩
    let j₀ : Fin n := ⟨k, hlt⟩
    have hij := congr_fun (congr_fun hk0 i₀) j₀
    have hcond : (i₀ : ℕ) + k = (j₀ : ℕ) := by
      change 0 + k = k
      omega
    simp only [steinbergMonodromy_pow_apply, Matrix.zero_apply, hcond, ↓reduceIte] at hij
    exact one_ne_zero hij
  · have hne : (i : ℕ) + k ≠ (j : ℕ) := by omega
    simp only [steinbergMonodromy_pow_apply, Matrix.zero_apply, hne, ↓reduceIte]
/-- Maximal non-vanishing power `(steinbergMonodromy K n) ^ (n - 1) ≠ 0` when `n ≥ 1`. -/
theorem steinbergMonodromy_pow_pred_ne_zero {K : Type u} [CommRing K] [Nontrivial K]
    {n : ℕ} (hn : 0 < n) : (steinbergMonodromy K n) ^ (n - 1) ≠ 0 := by
  rw [ne_eq, steinbergMonodromy_pow_eq_zero_iff]
  omega
/-- Canonical `n`-dimensional Steinberg / Zelevinsky Weil–Deligne representation `Sp_n(α)`. -/
def steinbergWD (K : Type u) [Field K] (n : ℕ) (q α : K) (hq : q ≠ 0) (hα : α ≠ 0) :
    WeilDeligneRep K n q where
  Φ := steinbergFrob K n q α
  ΦInv := Matrix.diagonal (fun i : Fin n ↦ α⁻¹ * (q⁻¹) ^ (i : ℕ))
  N := steinbergMonodromy K n
  mul_inv := by
    rw [steinbergFrob_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hα, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
  inv_mul := by
    rw [steinbergFrob_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hα, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]
  comm_rel := steinberg_comm_rel n q α
  exists_nilpotent := ⟨n, steinbergMonodromy_pow_self n⟩
/-- Definitional characterization of `steinbergWD`. -/
theorem steinbergWD_def (K : Type u) [Field K] (n : ℕ) (q α : K) (hq : q ≠ 0) (hα : α ≠ 0) :
    (steinbergWD K n q α hq hα).Φ = steinbergFrob K n q α ∧
    (steinbergWD K n q α hq hα).N = steinbergMonodromy K n := ⟨rfl, rfl⟩
/-- Frobenius matrix of `steinbergWD`. -/
@[simp] theorem steinbergWD_frob {K : Type u} [Field K] {n : ℕ} {q α : K} (hq : q ≠ 0)
    (hα : α ≠ 0) : (steinbergWD K n q α hq hα).Φ = steinbergFrob K n q α := rfl
/-- Monodromy matrix of `steinbergWD`. -/
@[simp] theorem steinbergWD_monodromy {K : Type u} [Field K] {n : ℕ} {q α : K} (hq : q ≠ 0)
    (hα : α ≠ 0) : (steinbergWD K n q α hq hα).N = steinbergMonodromy K n := rfl
/-- Exact Frobenius determinant
`(steinbergWD K n q α hq hα).Φ.det = α ^ n * q ^ (n * (n - 1) / 2)`. -/
theorem steinbergWD_det_frob {K : Type u} [Field K] (n : ℕ) {q α : K} (hq : q ≠ 0) (hα : α ≠ 0) :
    (steinbergWD K n q α hq hα).Φ.det = α ^ n * q ^ (n * (n - 1) / 2) := by
  rw [steinbergWD_frob, steinbergFrob_def, Matrix.det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ m) n, Finset.sum_range_id]
/-- Exact formula for Frobenius powers `(steinbergWD K n q α hq hα).Φ ^ r`. -/
theorem steinbergWD_frob_pow {K : Type u} [Field K] (n : ℕ) {q α : K}
    (hq : q ≠ 0) (hα : α ≠ 0) (r : ℕ) :
    (steinbergWD K n q α hq hα).Φ ^ r =
      Matrix.diagonal (fun i : Fin n ↦ α ^ r * (q ^ r) ^ (i : ℕ)) := by
  rw [steinbergWD_frob, steinbergFrob_def, Matrix.diagonal_pow]
  refine congr_arg Matrix.diagonal (funext fun _ ↦ ?_)
  simp only [Pi.pow_apply, mul_pow, ← pow_mul, mul_comm _ r]
/-- Exact Frobenius power trace
`((steinbergWD K n q α hq hα).Φ ^ r).trace = α ^ r * ∑ i, (q ^ r) ^ i`. -/
theorem steinbergWD_trace_frob_pow {K : Type u} [Field K] (n : ℕ) {q α : K}
    (hq : q ≠ 0) (hα : α ≠ 0) (r : ℕ) :
    ((steinbergWD K n q α hq hα).Φ ^ r).trace = α ^ r * ∑ i : Fin n, (q ^ r) ^ (i : ℕ) := by
  rw [steinbergWD_frob_pow n hq hα r, Matrix.trace_diagonal, ← Finset.mul_sum]
/-- Characteristic polynomial of the Frobenius operator on `steinbergWD`. -/
theorem steinbergWD_charpoly_frob {K : Type u} [Field K] (n : ℕ) {q α : K}
    (hq : q ≠ 0) (hα : α ≠ 0) :
    (steinbergWD K n q α hq hα).Φ.charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α * q ^ (i : ℕ))) := by
  rw [steinbergWD_frob, steinbergFrob_def, Matrix.charpoly_diagonal]
/-- Kernel characterization on `Fin n`: `v ∈ ker (steinbergMonodromy K n)` iff `v j = 0` for all
`(j : ℕ) ≠ 0`. -/
theorem mem_ker_steinbergMonodromy_iff {K : Type u} [CommRing K] {n : ℕ} (v : Fin n → K) :
    v ∈ LinearMap.ker (steinbergMonodromy K n).mulVecLin ↔
      ∀ j : Fin n, (j : ℕ) ≠ 0 → v j = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine ⟨fun hv j hj ↦ ?_, fun hv i ↦ ?_⟩
  · have hjpos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero hj
    let i : Fin n := ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hij : (i : ℕ) + 1 = (j : ℕ) := Nat.sub_add_cancel hjpos
    have hi := hv i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single j] at hi
    · simpa only [steinbergMonodromy_apply, hij, ↓reduceIte, one_mul] using hi
    · intro k _ hkj
      have hik : (i : ℕ) + 1 ≠ (k : ℕ) := fun heq ↦ hkj (Fin.ext (by omega))
      simp only [steinbergMonodromy_apply, hik, ↓reduceIte, zero_mul]
    · exact fun hj_abs ↦ False.elim (hj_abs (Finset.mem_univ j))
  · rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [steinbergMonodromy_apply]
    split_ifs with hij
    · rw [hv j (by omega), mul_zero]
    · exact zero_mul _
/-- For `1 ≤ n`, `ker (steinbergMonodromy K n)` is spanned by `Pi.single ⟨0, hn⟩ 1`. -/
theorem ker_steinbergMonodromy_of_pos {K : Type u} [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.ker (steinbergMonodromy K n).mulVecLin =
      Submodule.span K {Pi.single ⟨0, hn⟩ (1 : K)} := by
  apply le_antisymm
  · intro v hv
    rw [mem_ker_steinbergMonodromy_iff] at hv
    refine Submodule.mem_span_singleton.mpr ⟨v ⟨0, hn⟩, funext fun j ↦ ?_⟩
    by_cases hj0 : (j : ℕ) = 0
    · have hj : j = ⟨0, hn⟩ := Fin.ext hj0
      subst hj
      rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · have hjne : j ≠ ⟨0, hn⟩ := fun heq ↦ hj0 (congr_arg Fin.val heq)
      rw [Pi.smul_apply, Pi.single_eq_of_ne hjne, smul_zero, hv j hj0]
  · rw [Submodule.span_singleton_le_iff_mem, mem_ker_steinbergMonodromy_iff]
    exact fun j hj ↦ Pi.single_eq_of_ne (fun heq ↦ hj (congr_arg Fin.val heq)) 1
/-- `ker (steinbergMonodromy K (m + 1))` is spanned by `Pi.single 0 1`. -/
theorem ker_steinbergMonodromy {K : Type u} [CommRing K] (m : ℕ) :
    LinearMap.ker (steinbergMonodromy K (m + 1)).mulVecLin =
      Submodule.span K {Pi.single 0 (1 : K)} :=
  ker_steinbergMonodromy_of_pos (Nat.succ_pos m)
/-- `Pi.single ⟨0, hn⟩ 1` is a `Φ`-eigenvector on `steinbergFrob` of base eigenvalue `α`. -/
theorem steinbergFrob_mulVec_zero_of_pos {K : Type u} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    (q α : K) :
    steinbergFrob K n q α *ᵥ Pi.single ⟨0, hn⟩ (1 : K) =
      α • Pi.single ⟨0, hn⟩ (1 : K) := by
  ext i
  rw [steinbergFrob_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp only [pow_zero, mul_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi, mul_zero, mul_zero]
/-- `Pi.single 0 1` is a `Φ`-eigenvector on `steinbergFrob K (m + 1)` of base eigenvalue `α`. -/
theorem steinbergFrob_mulVec_zero {K : Type u} [CommRing K] (m : ℕ) (q α : K) :
    steinbergFrob K (m + 1) q α *ᵥ Pi.single 0 (1 : K) =
      α • Pi.single 0 (1 : K) :=
  steinbergFrob_mulVec_zero_of_pos (Nat.succ_pos m) q α
/-- Endomorphism simplicity (Schur property) of `steinbergWD`: when `n ≥ 1` and `q ^ k ≠ 1` for
`1 ≤ k ≤ n - 1`, every Weil–Deligne endomorphism of `Sp_n(α)` is a scalar multiple of `1`. -/
theorem intertwines_steinbergWD_self_iff {K : Type u} [Field K] {n : ℕ} (hn : 0 < n)
    {q α : K} (hq : q ≠ 0) (hα : α ≠ 0) (hq_root : ∀ k ∈ Finset.Icc 1 (n - 1), q ^ k ≠ 1)
    (T : Matrix (Fin n) (Fin n) K) :
    Intertwines (steinbergWD K n q α hq hα) (steinbergWD K n q α hq hα) T ↔
      ∃ c : K, T = c • (1 : Matrix (Fin n) (Fin n) K) := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ hc ▸ Intertwines.smul_one _ c⟩
  rintro ⟨hTΦ, hTN⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [steinbergWD_frob, steinbergFrob_def] at hTΦ
  rw [steinbergWD_monodromy] at hTN
  have hinj := injective_q_pow_mul hq hα (by simpa only [Nat.add_sub_cancel] using hq_root)
  have hoff : ∀ i j : Fin (m + 1), i ≠ j → T i j = 0 := fun i j hij ↦ by
    have hentry := congr_fun (congr_fun hTΦ i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hsub : T i j * (α * q ^ (j : ℕ) - α * q ^ (i : ℕ)) = 0 := by linear_combination hentry
    rcases mul_eq_zero.mp hsub with hT0 | hdiff
    · exact hT0
    · refine False.elim (hij (hinj ?_).symm)
      simpa only [mul_comm] using sub_eq_zero.mp hdiff
  let z₀ : Fin (m + 1) := 0
  have hstep_diag : ∀ k : ℕ, (hk : k < m + 1) → T ⟨k, hk⟩ ⟨k, hk⟩ = T z₀ z₀ := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro hk1
      let ik1 : Fin (m + 1) := ⟨k + 1, hk1⟩
      let ik : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt hk1⟩
      have hik1_val : (ik1 : ℕ) = k + 1 := rfl
      have hik_val : (ik : ℕ) = k := rfl
      have hentry := congr_fun (congr_fun hTN ik) ik1
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ik,
        Finset.sum_eq_single ik1] at hentry
      · simp only [steinbergMonodromy_apply, hik1_val, hik_val, ↓reduceIte, mul_one,
          one_mul] at hentry
        exact hentry.symm.trans (ih (Nat.lt_of_succ_lt hk1))
      · intro r _ hr
        have hrval : k + 1 ≠ (r : ℕ) := fun hv ↦ hr (Fin.ext hv.symm)
        simp only [steinbergMonodromy_apply, hik_val, hrval, ↓reduceIte, zero_mul]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ ik1))
      · intro r _ hr
        have hrval : (r : ℕ) + 1 ≠ k + 1 := fun hv ↦ hr (Fin.ext (by omega))
        simp only [steinbergMonodromy_apply, hik1_val, hrval, ↓reduceIte, mul_zero]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ ik))
  refine ⟨T z₀ z₀, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact hstep_diag (i : ℕ) i.isLt
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hoff i j hij]

end SteinbergBlock

/-! ### Concrete unconditional producers and sharpness counterexamples -/

section ConcreteProducersAndSharpness

/-- First concrete `WeilDeligneRep` producer: rank-`2` unramified representation over `ℂ`. -/
noncomputable def unramifiedExample2 : WeilDeligneRep ℂ 2 2 :=
  unramifiedWD ℂ 2 2 (steinbergFrob ℂ 2 2 3)
    (steinbergWD ℂ 2 2 3 (by norm_num) (by norm_num)).ΦInv
    (steinbergWD ℂ 2 2 3 (by norm_num) (by norm_num)).mul_inv
    (steinbergWD ℂ 2 2 3 (by norm_num) (by norm_num)).inv_mul
/-- Definitional characterization of `unramifiedExample2`. -/
theorem unramifiedExample2_def :
    unramifiedExample2.Φ = steinbergFrob ℂ 2 2 3 ∧ unramifiedExample2.N = 0 := ⟨rfl, rfl⟩
/-- Spectral verification of `unramifiedExample2`: `det Φ = 18`, `trace Φ = 9`, `N = 0`. -/
theorem unramifiedExample2_invariants :
    unramifiedExample2.Φ.det = 18 ∧ unramifiedExample2.Φ.trace = 9 ∧
    unramifiedExample2.N = 0 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [unramifiedExample2_def.1, steinbergFrob_def, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  · rw [unramifiedExample2_def.1, steinbergFrob_def, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
/-- Second concrete `WeilDeligneRep` producer: rank-`2` Steinberg block `Sp_2(1)` over `ℂ`. -/
noncomputable def steinbergExample2 : WeilDeligneRep ℂ 2 2 :=
  steinbergWD ℂ 2 2 1 (by norm_num) one_ne_zero
/-- Definitional unfolding lemma for `steinbergExample2`. -/
theorem steinbergExample2_def :
    steinbergExample2 = steinbergWD ℂ 2 2 1 (by norm_num) one_ne_zero := rfl
/-- Explicit invariants of `steinbergExample2`: `N ≠ 0`, `N ^ 2 = 0`, `det Φ = 2`, `trace Φ = 3`. -/
theorem steinbergExample2_invariants :
    steinbergExample2.N ≠ 0 ∧ steinbergExample2.N ^ 2 = 0 ∧
    steinbergExample2.Φ.det = 2 ∧ steinbergExample2.Φ.trace = 3 := by
  refine ⟨?_, steinbergMonodromy_pow_self 2, ?_, ?_⟩
  · simpa [steinbergExample2] using steinbergMonodromy_pow_pred_ne_zero (K := ℂ) (n := 2) (by omega)
  · rw [steinbergExample2_def, steinbergWD_det_frob]
    norm_num
  · have htr := steinbergWD_trace_frob_pow 2 (q := (2 : ℂ)) (α := (1 : ℂ))
      (by norm_num) one_ne_zero 1
    rw [pow_one] at htr
    rw [steinbergExample2_def, htr, Fin.sum_univ_two]
    norm_num
/-- Third concrete `WeilDeligneRep` producer: rank-`3` Steinberg block `Sp_3(2)` over `ℚ`. -/
def steinbergExample3 : WeilDeligneRep ℚ 3 3 := steinbergWD ℚ 3 3 2 (by norm_num) (by norm_num)
/-- Definitional unfolding lemma for `steinbergExample3`. -/
theorem steinbergExample3_def :
    steinbergExample3 = steinbergWD ℚ 3 3 2 (by norm_num) (by norm_num) := rfl
/-- Invariants of `steinbergExample3`: `N ^ 2 ≠ 0`, `N ^ 3 = 0`, `det Φ = 216`, `trace Φ = 26`. -/
theorem steinbergExample3_invariants :
    steinbergExample3.N ^ 2 ≠ 0 ∧ steinbergExample3.N ^ 3 = 0 ∧
    steinbergExample3.Φ.det = 216 ∧ steinbergExample3.Φ.trace = 26 := by
  refine ⟨steinbergMonodromy_pow_pred_ne_zero (K := ℚ) (n := 3) (by omega),
    steinbergMonodromy_pow_self 3, ?_, ?_⟩
  · rw [steinbergExample3_def, steinbergWD_det_frob]
    norm_num
  · have htr := steinbergWD_trace_frob_pow 3 (q := (3 : ℚ)) (α := (2 : ℚ))
      (by norm_num) (by norm_num) 1
    rw [pow_one] at htr
    rw [steinbergExample3_def, htr, Fin.sum_univ_three]
    norm_num
/-- Rectangular `3 × 2` top-left inclusion matrix embedding `Sp_2(1)` as the `ker N^2`
subrepresentation of `Sp_3(1)` via `e_0 ↦ e_0`, `e_1 ↦ e_1`. -/
def steinbergSubrepInclusion : Matrix (Fin 3) (Fin 2) ℚ :=
  Matrix.of (fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0)
/-- Definitional unfolding lemma for `steinbergSubrepInclusion`. -/
theorem steinbergSubrepInclusion_def :
    steinbergSubrepInclusion =
      Matrix.of (fun (i : Fin 3) (j : Fin 2) ↦ if (i : ℕ) = (j : ℕ) then (1 : ℚ) else 0) :=
  rfl
/-- Concrete rectangular `Intertwines` producer: `steinbergSubrepInclusion` embeds `Sp_2(1)`
into `Sp_3(1)` at `q = 3`. -/
theorem intertwines_steinbergSubrepInclusion :
    steinbergSubrepInclusion ≠ 0 ∧
    Intertwines (steinbergWD ℚ 2 3 1 (by norm_num) one_ne_zero)
      (steinbergWD ℚ 3 3 1 (by norm_num) one_ne_zero) steinbergSubrepInclusion := by
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · have h00 := congr_fun (congr_fun h0 0) 0
    norm_num [steinbergSubrepInclusion] at h00
  · ext i j
    rw [steinbergWD_frob, steinbergWD_frob, steinbergFrob_def, steinbergFrob_def,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp only [steinbergSubrepInclusion, Matrix.of_apply, hij, ↓reduceIte]
      ring
    · simp only [steinbergSubrepInclusion, Matrix.of_apply, hij, ↓reduceIte, mul_zero, zero_mul]
  · ext i j
    rw [steinbergWD_monodromy, steinbergWD_monodromy, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases i
    · fin_cases j
      · norm_num [steinbergSubrepInclusion, steinbergMonodromy]
      · norm_num [steinbergSubrepInclusion, steinbergMonodromy]
    · fin_cases j
      · norm_num [steinbergSubrepInclusion, steinbergMonodromy]
      · norm_num [steinbergSubrepInclusion, steinbergMonodromy]
    · fin_cases j
      · norm_num [steinbergSubrepInclusion, steinbergMonodromy]
      · norm_num [steinbergSubrepInclusion, steinbergMonodromy]
/-- Second concrete `Intertwines` producer: nonzero scalar endomorphism `(5 : ℂ) • 1` on
`steinbergExample2`. -/
theorem intertwines_steinbergExample2_five :
    ((5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 ∧
    Intertwines steinbergExample2 steinbergExample2 ((5 : ℂ) • 1) :=
  ⟨fun hzero ↦ by
    have h00 := congr_fun (congr_fun hzero 0) 0
    norm_num at h00, Intertwines.smul_one steinbergExample2 5⟩
/-- Steinberg block `(Φ, c • N)` with monodromy scaled by `c`. -/
def scaledSteinbergWD (K : Type u) [Field K] (n : ℕ) (q α c : K) (hq : q ≠ 0) (hα : α ≠ 0) :
    WeilDeligneRep K n q where
  Φ := steinbergFrob K n q α
  ΦInv := (steinbergWD K n q α hq hα).ΦInv
  N := c • steinbergMonodromy K n
  mul_inv := (steinbergWD K n q α hq hα).mul_inv
  inv_mul := (steinbergWD K n q α hq hα).inv_mul
  comm_rel := by rw [Matrix.smul_mul, steinberg_comm_rel n q α, Matrix.mul_smul, smul_comm c q]
  exists_nilpotent := ⟨n, by rw [smul_pow, steinbergMonodromy_pow_self n, smul_zero]⟩
/-- Definitional characterization of `scaledSteinbergWD`. -/
theorem scaledSteinbergWD_def (K : Type u) [Field K] (n : ℕ) (q α c : K)
    (hq : q ≠ 0) (hα : α ≠ 0) :
    (scaledSteinbergWD K n q α c hq hα).Φ = steinbergFrob K n q α ∧
    (scaledSteinbergWD K n q α c hq hα).N = c • steinbergMonodromy K n := ⟨rfl, rfl⟩
/-- Diagonal gauge isomorphism `diag(1, c⁻¹, ..., (c⁻¹)^{n-1})` from `Sp_n(α)` to
`scaledSteinbergWD`. -/
def steinbergScalingIso (K : Type u) [Field K] (n : ℕ) (q α c : K)
    (hq : q ≠ 0) (hα : α ≠ 0) (hc : c ≠ 0) :
    WeilDeligneIso (steinbergWD K n q α hq hα) (scaledSteinbergWD K n q α c hq hα) where
  P := steinbergFrob K n c⁻¹ 1
  PInv := (steinbergWD K n c⁻¹ 1 (inv_ne_zero hc) one_ne_zero).ΦInv
  mul_inv := (steinbergWD K n c⁻¹ 1 (inv_ne_zero hc) one_ne_zero).mul_inv
  inv_mul := (steinbergWD K n c⁻¹ 1 (inv_ne_zero hc) one_ne_zero).inv_mul
  intertwines := ⟨by
    rw [steinbergWD_frob, (scaledSteinbergWD_def K n q α c hq hα).1, steinbergFrob_def,
      steinbergFrob_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congr_arg Matrix.diagonal (funext fun _ ↦ mul_comm _ _),
    by
    rw [steinbergWD_monodromy, (scaledSteinbergWD_def K n q α c hq hα).2, Matrix.smul_mul,
      steinberg_comm_rel n c⁻¹ 1, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
/-- Definitional characterization of `steinbergScalingIso`. -/
theorem steinbergScalingIso_def (K : Type u) [Field K] (n : ℕ) (q α c : K)
    (hq : q ≠ 0) (hα : α ≠ 0) (hc : c ≠ 0) :
    (steinbergScalingIso K n q α c hq hα hc).P = steinbergFrob K n c⁻¹ 1 := rfl
/-- First concrete non-identity `WeilDeligneIso` and `IsIsomorphic` witness on `ℂ^2` (`c = 3`). -/
theorem isIsomorphic_steinbergExample2_scaled :
    steinbergExample2 ≠ scaledSteinbergWD ℂ 2 2 1 3 (by norm_num) one_ne_zero ∧
    IsIsomorphic steinbergExample2 (scaledSteinbergWD ℂ 2 2 1 3 (by norm_num) one_ne_zero) := by
  refine ⟨fun heq ↦ ?_, ⟨steinbergScalingIso ℂ 2 2 1 3 (by norm_num) one_ne_zero (by norm_num)⟩⟩
  have hN := congr_arg WeilDeligneCommPair.N (congr_arg WeilDeligneRep.toWeilDeligneCommPair heq)
  have h01 := congr_fun (congr_fun hN 0) 1
  norm_num [steinbergExample2, scaledSteinbergWD] at h01
/-- Second concrete non-identity `WeilDeligneIso` and `IsIsomorphic` witness on `ℚ^3` (`c = 5`). -/
theorem isIsomorphic_steinbergExample3_scaled :
    steinbergExample3 ≠ scaledSteinbergWD ℚ 3 3 2 5 (by norm_num) (by norm_num) ∧
    IsIsomorphic steinbergExample3 (scaledSteinbergWD ℚ 3 3 2 5 (by norm_num) (by norm_num)) := by
  refine ⟨fun heq ↦ ?_, ⟨steinbergScalingIso ℚ 3 3 2 5 (by norm_num) (by norm_num) (by norm_num)⟩⟩
  have hN := congr_arg WeilDeligneCommPair.N (congr_arg WeilDeligneRep.toWeilDeligneCommPair heq)
  have h01 := congr_fun (congr_fun hN 0) 1
  norm_num [steinbergExample3, scaledSteinbergWD] at h01
/-- First sharpness counterexample (`q = 1`): `(Φ = 1, N = 1)` on `Fin 2` over `ℂ`. -/
def qOneCounterexamplePair : WeilDeligneCommPair ℂ 2 1 :=
  { Φ := 1, ΦInv := 1, N := 1, mul_inv := Matrix.mul_one 1, inv_mul := Matrix.mul_one 1,
    comm_rel := by simp only [Matrix.mul_one, one_smul] }
/-- Definitional characterization of `qOneCounterexamplePair`. -/
theorem qOneCounterexamplePair_def :
    qOneCounterexamplePair.Φ = 1 ∧ qOneCounterexamplePair.N = 1 := ⟨rfl, rfl⟩
/-- Sharpness at `q = 1`: `IsUnit Φ.det` holds, yet `N ^ k ≠ 0` for all `k : ℕ`, `¬ IsNilpotent N`,
and `N.trace = 2 ≠ 0`, proving strict necessity of `q ≠ 1`. -/
theorem qOneCounterexamplePair_sharpness :
    IsUnit qOneCounterexamplePair.Φ.det ∧ (∀ k : ℕ, qOneCounterexamplePair.N ^ k ≠ 0) ∧
    ¬ IsNilpotent qOneCounterexamplePair.N ∧ qOneCounterexamplePair.N.trace ≠ 0 := by
  have hpow_ne : ∀ k : ℕ, qOneCounterexamplePair.N ^ k ≠ 0 := fun k hk ↦ by
    rw [qOneCounterexamplePair_def.2, one_pow] at hk
    have h00 := congr_fun (congr_fun hk 0) 0
    norm_num at h00
  refine ⟨qOneCounterexamplePair.isUnit_frob, hpow_ne, fun ⟨k, hk⟩ ↦ hpow_ne k hk, ?_⟩
  rw [qOneCounterexamplePair_def.2, Matrix.trace_one, Fintype.card_fin]
  norm_num
/-- Second sharpness counterexample (`q = -1`, square root of unity): `(diag(1, -1), swap)` on
`Fin 2` over `ℚ` satisfies `q ≠ 1`, yet `N ^ 2 = 1` is non-nilpotent. -/
def negOneRootCounterexamplePair : WeilDeligneCommPair ℚ 2 (-1) where
  Φ := Matrix.diagonal (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 1 else -1)
  ΦInv := Matrix.diagonal (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 1 else -1)
  N := Matrix.of (fun i j : Fin 2 ↦ if (i : ℕ) + (j : ℕ) = 1 then 1 else 0)
  mul_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte, mul_one]
    · simp only [hi, ↓reduceIte, neg_mul_neg, mul_one]
  inv_mul := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congr_arg Matrix.diagonal (funext fun i ↦ ?_)
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte, mul_one]
    · simp only [hi, ↓reduceIte, neg_mul_neg, mul_one]
  comm_rel := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul]
    by_cases hij : (i : ℕ) + (j : ℕ) = 1
    · have hcase : ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) := by omega
      rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [Matrix.of_apply, hi, hj]
        norm_num
      · simp only [Matrix.of_apply, hi, hj]
        norm_num
    · simp only [Matrix.of_apply, hij, ↓reduceIte, mul_zero, zero_mul, smul_zero]
/-- Definitional characterization of `negOneRootCounterexamplePair`. -/
theorem negOneRootCounterexamplePair_def :
    negOneRootCounterexamplePair.N =
      Matrix.of (fun i j : Fin 2 ↦ if (i : ℕ) + (j : ℕ) = 1 then (1 : ℚ) else 0) := rfl
/-- Sharpness at `q = -1`: although `(-1 : ℚ) ≠ 1` and `IsUnit Φ.det`, `N ^ 2 = 1` forces
`N ^ k ≠ 0` for all `k : ℕ` and `¬ IsNilpotent N`. -/
theorem negOneRootCounterexamplePair_sharpness :
    (-1 : ℚ) ≠ 1 ∧ IsUnit negOneRootCounterexamplePair.Φ.det ∧
    negOneRootCounterexamplePair.N ^ 2 = 1 ∧
    (∀ k : ℕ, negOneRootCounterexamplePair.N ^ k ≠ 0) ∧
    ¬ IsNilpotent negOneRootCounterexamplePair.N := by
  have hsq : negOneRootCounterexamplePair.N ^ 2 = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · norm_num [sq, negOneRootCounterexamplePair_def, Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [sq, negOneRootCounterexamplePair_def, Matrix.mul_apply, Fin.sum_univ_two]
      · omega
    · rcases j with _ | _ | j
      · norm_num [sq, negOneRootCounterexamplePair_def, Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [sq, negOneRootCounterexamplePair_def, Matrix.mul_apply, Fin.sum_univ_two]
      · omega
    · omega
  have hone_ne : (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    norm_num at h00
  have hpow_ne : ∀ k : ℕ, negOneRootCounterexamplePair.N ^ k ≠ 0 := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [pow_zero] at hk
      exact hone_ne hk
    · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) = (negOneRootCounterexamplePair.N ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k 2, pow_mul, hsq, one_pow]
      rw [hk, zero_pow (by omega)] at h1
      exact hone_ne h1
  exact ⟨by norm_num, negOneRootCounterexamplePair.isUnit_frob, hsq, hpow_ne,
    fun ⟨k, hk⟩ ↦ hpow_ne k hk⟩

end ConcreteProducersAndSharpness

end GaloisRepresentations.SplitPlaceCompatibility.WeilDeligneMonodromy
