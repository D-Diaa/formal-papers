module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\mathrm{GL}_3$ Subgroup Adequacy, Adjoint Coinvariants, and Cohomology Vanishing

For $k$ of prime characteristic $\ell \ge 7$, we formalize Guralnick–Herzig–Taylor–Thorne (2012,
Prop. A.2, Lem. A.4, Thm. A.9) and Serre (1994, Thm. 1) for finite subgroups $H \le \mathrm{GL}_3$:
unit lemmas (`two_ne_zero_of_seven_le`, `three_ne_zero_of_seven_le`, `six_ne_zero_of_seven_le`,
`fifteen_ne_zero_of_seven_le`), $\mathrm{Mat}_{3 \times 3}(k) = k I_3 \oplus \mathrm{ad}^0(k)$,
trace-pairing duality $(\mathrm{ad}^0)_H = 0 \iff (\mathrm{ad}^0)^H = 0$, Maschke–Schur averaging,
monomial and Chevalley $H^1$ vanishing, `ZMod 7`/`ZMod 11` ground groups, and sharpness examples.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.IrredCoinvZero3
open Matrix (GeneralLinearGroup)
/-! ## Prime Characteristic $\ell \ge 7$ Arithmetic and Trace-Zero Adjoint $\mathrm{ad}^0(k)$ -/
/-- Scoped primality fact for $\ell = 3$ enabling field synthesis on `ZMod 3`. -/
scoped instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Scoped primality fact for $\ell = 7$ enabling field synthesis on `ZMod 7`. -/
scoped instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Scoped primality fact for $\ell = 11$ enabling field synthesis on `ZMod 11`. -/
scoped instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private theorem gl3_entry {k : Type*} [CommRing k] {g h : GeneralLinearGroup (Fin 3) k} (heq : g =
  h) (i j : Fin 3) : g.val i j = h.val i j := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M i j)
  (Units.ext_iff.mp heq)
private theorem sum_fin3_single {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) (hf : ∀ m
  : Fin 3, m ≠ i → f m = 0) : (∑ m : Fin 3, f m) = f i := Finset.sum_eq_single i (fun m _ hm ↦ hf m
  hm) fun h ↦ False.elim (h (Finset.mem_univ i))
private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, _⟩ => False.elim (by omega)
/-- A natural number not divisible by $\mathrm{char}(k) = l$ casts to a nonzero element of $k$. -/
theorem natCast_ne_zero_of_not_dvd {k : Type*} [Field k] {l : ℕ} [CharP k l] {n : ℕ}
    (hn : ¬ l ∣ n) : (n : k) ≠ 0 := fun hzero ↦ hn ((CharP.cast_eq_zero_iff k l n).mp hzero)
/-- Any divisor $m \mid 6$ casts to a nonzero unit in $k$ when $\mathrm{char}(k) = l \ge 7$. -/
theorem natCast_ne_zero_of_dvd_six {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l) {m : ℕ}
  (hm : m ∣ 6) : (m : k) ≠ 0 :=
  have hmle : m ≤ 6 := Nat.le_of_dvd (by omega) hm
  natCast_ne_zero_of_not_dvd (@Nat.not_dvd_of_pos_of_lt m l
    (Nat.pos_of_dvd_of_pos hm (by omega)) (by omega))
/-- In characteristic $l \ge 7$, $(2 : k) \ne 0$. -/
theorem two_ne_zero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l) :
    (2 : k) ≠ 0 := by simpa using natCast_ne_zero_of_dvd_six (k := k) hl (show 2 ∣ 6 by decide)
/-- In characteristic $l \ge 7$, $(3 : k) \ne 0$, separating $\mathrm{ad}^0(k)$ from scalars. -/
theorem three_ne_zero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l) :
    (3 : k) ≠ 0 := by simpa using natCast_ne_zero_of_dvd_six (k := k) hl (show 3 ∣ 6 by decide)
/-- In characteristic $l \ge 7$, $(6 : k) \ne 0$, making $|S_3| = 6$ invertible in $k$. -/
theorem six_ne_zero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l) :
    (6 : k) ≠ 0 := by simpa using natCast_ne_zero_of_dvd_six (k := k) hl dvd_rfl
/-- In prime characteristic $l \ge 7$, $(15 : k) = 2^4 - 1 \ne 0$ in $k$. -/
theorem fifteen_ne_zero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime l)]
  (hl : 7 ≤ l) : (15 : k) ≠ 0 := by
  simpa using natCast_ne_zero_of_not_dvd (k := k) fun hdvd : l ∣ 15 ↦
    ((Fact.out : Nat.Prime l).dvd_mul.mp (show l ∣ 3 * 5 from hdvd)).elim
      (fun h3 ↦ absurd (Nat.le_of_dvd (by omega) h3) (by omega))
      (fun h5 ↦ absurd (Nat.le_of_dvd (by omega) h5) (by omega))
/-- Serre's bound $l > 2 \cdot 3 - 2 = 4$ and the GHTT bound $l > 2 \cdot 3 = 6$ for $l \ge 7$. -/
theorem serre_and_ghtt_prime_bounds {l : ℕ} (hl : 7 ≤ l) : 2 * 3 - 2 < l ∧ 2 * 3 < l ∧ Nat.factorial
  3 < l :=
  ⟨by omega, by omega, show 6 < l by omega⟩
/-- Trace-zero adjoint $k$-submodule $\mathrm{ad}^0(k) = \{X \mid \mathrm{tr}(X) = 0\}$. -/
def adZeroSubmodule (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | Matrix.trace X = 0}
  add_mem' {X Y} hX hY := (Matrix.trace_add X Y).trans (by rw [hX, hY, add_zero])
  zero_mem' := Matrix.trace_zero (Fin 3) k
  smul_mem' c {X} hX := (Matrix.trace_smul c X).trans (by rw [hX, smul_zero])
/-- Membership in `adZeroSubmodule k` is equivalent to vanishing matrix trace. -/
@[scoped simp] theorem mem_adZeroSubmodule {k : Type*} [CommRing k] {X : Matrix (Fin 3) (Fin 3) k} :
  X ∈ adZeroSubmodule k ↔ Matrix.trace X = 0 := Iff.rfl
/-- Adjoint conjugation action $\mathrm{Ad}(g)(X) = g X g^{-1}$ on $3 \times 3$ matrices. -/
def conjAct {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (X : Matrix (Fin 3) (Fin 3)
  k) : Matrix (Fin 3) (Fin 3) k := g.val * X * g.inv
/-- Identity element of $\mathrm{GL}_3(k)$ acts trivially under `conjAct`. -/
@[scoped simp] theorem conjAct_one {k : Type*} [CommRing k] (X : Matrix (Fin 3) (Fin 3) k) :
    conjAct 1 X = X := by simp [conjAct]
/-- Multiplicative associativity $\mathrm{Ad}(g h)(X) = \mathrm{Ad}(g)(\mathrm{Ad}(h)(X))$. -/
theorem conjAct_mul {k : Type*} [CommRing k] (g h : GeneralLinearGroup (Fin 3) k) (X : Matrix (Fin
  3) (Fin 3) k) : conjAct (g * h) X = conjAct g (conjAct h X) := by
  simp only [conjAct, Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev, Matrix.mul_assoc]
/-- Adjoint conjugation preserves the zero matrix. -/
@[scoped simp] theorem conjAct_zero {k : Type*} [CommRing k]
    (g : GeneralLinearGroup (Fin 3) k) : conjAct g 0 = 0 := by simp [conjAct]
/-- Adjoint conjugation distributes over addition, subtraction, and scalar action. -/
theorem conjAct_linear {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (c : k) (X Y :
  Matrix (Fin 3) (Fin 3) k) : conjAct g (X + Y) = conjAct g X + conjAct g Y ∧ conjAct g (X - Y) =
  conjAct g X - conjAct g Y ∧ conjAct g (c • X) = c • conjAct g X :=
  ⟨by simp [conjAct, Matrix.mul_add, Matrix.add_mul],
   by simp [conjAct, Matrix.mul_sub, Matrix.sub_mul], by simp [conjAct]⟩
private theorem scalar_eq_smul_one {k : Type*} [CommRing k] (c : k) :
    Matrix.scalar (Fin 3) c = c • (1 : Matrix (Fin 3) (Fin 3) k) := Matrix.ext fun i j ↦ by
  by_cases hij : i = j
  · exact hij ▸ by simp
  · simp [hij]
/-- Adjoint conjugation fixes every scalar matrix $c \cdot I_3$. -/
@[scoped simp] theorem conjAct_scalar {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (c
  : k) : conjAct g (Matrix.scalar (Fin 3) c) = Matrix.scalar (Fin 3) c := by
  rw [scalar_eq_smul_one, (conjAct_linear g c 1 0).2.2, show conjAct g 1 = 1 by simp [conjAct]]
/-- Inverse cancellation $\mathrm{Ad}(g^{-1})(\mathrm{Ad}(g)(X)) = X$ and dual. -/
theorem conjAct_inv_cancel {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (X : Matrix
  (Fin 3) (Fin 3) k) : conjAct g⁻¹ (conjAct g X) = X ∧ conjAct g (conjAct g⁻¹ X) = X :=
  ⟨by rw [← conjAct_mul, inv_mul_cancel, conjAct_one],
   by rw [← conjAct_mul, mul_inv_cancel, conjAct_one]⟩
/-- Fixed-point characterization $\mathrm{Ad}(g)(X) = X \iff g X = X g$. -/
theorem conjAct_eq_self_iff_comm {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (X :
  Matrix (Fin 3) (Fin 3) k) : conjAct g X = X ↔ g.val * X = X * g.val := by
  refine ⟨fun h ↦ by simpa [conjAct, Matrix.mul_assoc, g.inv_val] using congrArg (· * g.val) h,
    fun h ↦ ?_⟩
  change (g.val * X) * g.inv = X
  rw [h, Matrix.mul_assoc, g.val_inv, Matrix.mul_one]
/-- Cyclicity of trace renders `Matrix.trace` invariant under `conjAct`. -/
@[scoped simp] theorem trace_conjAct {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (X
  : Matrix (Fin 3) (Fin 3) k) : Matrix.trace (conjAct g X) = Matrix.trace X := by
  rw [conjAct, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]
private theorem conjAct_mem_adZeroSubmodule {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3)
  k) {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ adZeroSubmodule k) : conjAct g X ∈ adZeroSubmodule k
  := (trace_conjAct g X).trans hX
/-- Matrix commutator Lie bracket $[X, Y] = X Y - Y X$ on $\mathrm{Mat}_{3 \times 3}(k)$. -/
def lieBracket {k : Type*} [CommRing k] (X Y : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k
  := X * Y - Y * X
/-- Every commutator `lieBracket X Y` has trace zero. -/
@[scoped simp] theorem trace_lieBracket {k : Type*} [CommRing k] (X Y : Matrix (Fin 3) (Fin 3) k) :
  Matrix.trace (lieBracket X Y) = 0 := by
  rw [lieBracket, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
/-- `lieBracket` lands in `adZeroSubmodule k` and is equivariant under `conjAct`. -/
theorem lieBracket_mem_and_conjAct {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (X Y
  : Matrix (Fin 3) (Fin 3) k) : lieBracket X Y ∈ adZeroSubmodule k ∧ conjAct g (lieBracket X Y) =
  lieBracket (conjAct g X) (conjAct g Y) := by
  refine ⟨trace_lieBracket X Y, ?_⟩
  simp only [lieBracket, conjAct, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g.inv g.val (Y * g.inv), ← Matrix.mul_assoc g.inv g.val (X * g.inv),
    g.inv_val, Matrix.one_mul, Matrix.one_mul]
/-- Scalar matrix submodule $k \cdot I_3 \le \mathrm{Mat}_{3 \times 3}(k)$. -/
def scalarSubmodule3 (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | ∃ c : k, X = Matrix.scalar (Fin 3) c}
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, map_add]⟩
  zero_mem' := ⟨0, (map_zero (Matrix.scalar (Fin 3))).symm⟩
  smul_mem' := fun c _ ⟨a, ha⟩ ↦
    ⟨c * a, by rw [ha, scalar_eq_smul_one, scalar_eq_smul_one, smul_smul]⟩
/-- Trace of the $3 \times 3$ identity matrix equals $(3 : k)$. -/
@[scoped simp] theorem trace_one_fin3 (k : Type*) [CommRing k] : Matrix.trace (1 : Matrix (Fin 3)
  (Fin 3) k) = 3 := by
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.one_apply_eq]
  ring
/-- Trace-scalar projection $X \mapsto (\mathrm{tr}(X) / 3) \cdot I_3$. -/
def traceProj3 (k : Type*) [Field k] : Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun X := (Matrix.trace X / 3) • (1 : Matrix (Fin 3) (Fin 3) k)
  map_add' X Y := by simp [Matrix.trace_add, add_div, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul]
/-- Traceless projection $X \mapsto X - (\mathrm{tr}(X) / 3) \cdot I_3$ onto $\mathrm{ad}^0(k)$. -/
def tracelessProj3 (k : Type*) [Field k] : Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k
  where
  toFun X := X - (Matrix.trace X / 3) • (1 : Matrix (Fin 3) (Fin 3) k)
  map_add' X Y := by
    simp only [Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub]
/-- Images, sum identity, and $\mathrm{Ad}(g)$-equivariance of `traceProj3` and `tracelessProj3`. -/
theorem tracelessProj3_properties {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) (g : GeneralLinearGroup
  (Fin 3) k) (X : Matrix (Fin 3) (Fin 3) k) : traceProj3 k X ∈ scalarSubmodule3 k ∧ tracelessProj3 k
  X ∈ adZeroSubmodule k ∧ traceProj3 k X + tracelessProj3 k X = X ∧ conjAct g (tracelessProj3 k X) =
  tracelessProj3 k (conjAct g X) := by
  refine ⟨⟨Matrix.trace X / 3, scalar_eq_smul_one (Matrix.trace X / 3) ▸ rfl⟩, ?_, ?_, ?_⟩
  · change Matrix.trace (X - (Matrix.trace X / 3) • (1 : Matrix (Fin 3) (Fin 3) k)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_one_fin3, smul_eq_mul, div_mul_cancel₀ _ h3,
      sub_self]
  · change (Matrix.trace X / 3) • 1 + (X - (Matrix.trace X / 3) • 1) = X
    abel
  · change conjAct g (X - (Matrix.trace X / 3) • 1) = conjAct g X - (Matrix.trace (conjAct g X) / 3)
      • 1
    rw [(conjAct_linear g 1 X _).2.1, (conjAct_linear g (Matrix.trace X / 3) 1 0).2.2,
      trace_conjAct, show conjAct g 1 = 1 by simp [conjAct]]
/-- Splitting $\mathrm{Mat}_{3 \times 3}(k) = k I_3 \oplus \mathrm{ad}^0(k)$ for $3 \ne 0$. -/
theorem isCompl_scalarSubmodule3_adZeroSubmodule {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) : IsCompl
  (scalarSubmodule3 k) (adZeroSubmodule k) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ by simp [h]⟩
    rintro ⟨⟨c, rfl⟩, htr⟩
    rw [mem_adZeroSubmodule, scalar_eq_smul_one, Matrix.trace_smul, trace_one_fin3, smul_eq_mul,
      mul_comm] at htr
    simp [(mul_eq_zero.mp htr).resolve_left h3]
  · ext X
    simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    have hp := tracelessProj3_properties h3 1 X
    exact ⟨traceProj3 k X, hp.1, tracelessProj3 k X, hp.2.1, hp.2.2.1⟩
/-- Splitting $\mathrm{Mat}_{3 \times 3}(k) = k I_3 \oplus \mathrm{ad}^0(k)$ when $l \ge 7$. -/
theorem isCompl_scalar_adZero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l) :
  IsCompl (scalarSubmodule3 k) (adZeroSubmodule k) := isCompl_scalarSubmodule3_adZeroSubmodule
  (three_ne_zero_of_seven_le hl)
/-- Symmetric $k$-bilinear trace pairing $(X, Y) \mapsto \mathrm{tr}(X Y)$. -/
def tracePairing3 (k : Type*) [CommRing k] : Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k
  →ₗ[k] k where
  toFun X := { toFun := fun Y ↦ Matrix.trace (X * Y)
               map_add' := fun Y Z ↦ by simp [Matrix.mul_add, Matrix.trace_add]
               map_smul' := fun c Y ↦ by simp [Matrix.trace_smul] }
  map_add' X Y := LinearMap.ext fun Z ↦ by simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := LinearMap.ext fun Z ↦ by simp [Matrix.trace_smul]
/-- Symmetry, $\mathrm{Ad}(g)$-invariance, and Lie-bracket invariance of `tracePairing3`. -/
theorem tracePairing3_invariance {k : Type*} [CommRing k] (g : GeneralLinearGroup (Fin 3) k) (X Y Z
  : Matrix (Fin 3) (Fin 3) k) : tracePairing3 k X Y = tracePairing3 k Y X ∧ tracePairing3 k (conjAct
  g X) (conjAct g Y) = tracePairing3 k X Y ∧ tracePairing3 k (lieBracket X Y) Z = tracePairing3 k X
  (lieBracket Y Z) := by
  refine ⟨Matrix.trace_mul_comm X Y, ?_, ?_⟩
  · change Matrix.trace (conjAct g X * conjAct g Y) = Matrix.trace (X * Y)
    have hmid : conjAct g X * conjAct g Y = conjAct g (X * Y) := by
      simp only [conjAct, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g.inv g.val (Y * g.inv), g.inv_val, Matrix.one_mul]
    rw [hmid, trace_conjAct]
  · change Matrix.trace (lieBracket X Y * Z) = Matrix.trace (X * lieBracket Y Z)
    simp only [lieBracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    rw [Matrix.mul_assoc X Y Z, Matrix.trace_mul_comm (Y * X) Z, ← Matrix.mul_assoc Z Y X,
      Matrix.trace_mul_comm (Z * Y) X]
/-- Testing `tracePairing3 k X` against standard matrix units extracts every entry $X_{i, j}$. -/
theorem tracePairing3_single {k : Type*} [CommRing k] (X : Matrix (Fin 3) (Fin 3) k) (i j : Fin 3) :
  tracePairing3 k X (Matrix.single j i 1) = X i j := by
  change Matrix.trace (X * Matrix.single j i 1) = X i j
  rw [Matrix.trace, sum_fin3_single i _ fun r hri ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [hri.symm]]
  rw [Matrix.diag_apply, Matrix.mul_apply, sum_fin3_single j _ fun m hmj ↦ by simp [Ne.symm hmj]]
  simp
/-- Nondegeneracy of `tracePairing3` on $\mathrm{ad}^0(k)$ when $(3 : k) \ne 0$. -/
theorem tracePairing3_adZero_nondegenerate {k : Type*} [Field k] (h3 : (3 : k) ≠ 0)
    {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ adZeroSubmodule k)
    (horth : ∀ Y ∈ adZeroSubmodule k, tracePairing3 k X Y = 0) : X = 0 := Matrix.ext fun i j ↦ by
  have hzero := horth (tracelessProj3 k (Matrix.single j i 1)) (tracelessProj3_properties h3 1
    (Matrix.single j i 1)).2.1
  change Matrix.trace (X * (Matrix.single j i 1 - (Matrix.trace (Matrix.single j i (1 : k)) / 3) •
    1)) = 0 at hzero
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    mem_adZeroSubmodule.mp hX, smul_zero, sub_zero] at hzero
  rwa [← tracePairing3_single X i j]
/-- Explicit Riesz-representing matrix attached to $\varphi : \mathrm{ad}^0(k) \to k$. -/
def rieszMatrix3 {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) (φ : adZeroSubmodule k →ₗ[k] k) : Matrix
  (Fin 3) (Fin 3) k := Matrix.of fun i j ↦ φ ⟨tracelessProj3 k (Matrix.single j i 1),
  (tracelessProj3_properties h3 1 (Matrix.single j i 1)).2.1⟩
/-- Every $\varphi : \mathrm{ad}^0(k) \to k$ is represented by `rieszMatrix3 h3 φ` for $3 \ne 0$. -/
theorem rieszMatrix3_represents {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) (φ : adZeroSubmodule k
  →ₗ[k] k) : rieszMatrix3 h3 φ ∈ adZeroSubmodule k ∧ (∀ (Y : adZeroSubmodule k), φ Y =
  tracePairing3 k (rieszMatrix3 h3 φ) Y.1) := by
  have hsum_one : (∑ i : Fin 3, Matrix.single i i (1 : k)) = 1 := Matrix.ext fun i j ↦ by
    rw [Matrix.sum_apply, sum_fin3_single i _ fun m hmi ↦ by simp [hmi]]
    by_cases hij : i = j
    · exact hij ▸ by simp
    · simp [hij]
  refine ⟨?_, fun Y ↦ ?_⟩
  · change ∑ i : Fin 3, φ ⟨tracelessProj3 k (Matrix.single i i 1), _⟩ = 0
    have hsub : (∑ i : Fin 3, (⟨tracelessProj3 k (Matrix.single i i 1),
        (tracelessProj3_properties h3 1 _).2.1⟩ : adZeroSubmodule k)) = 0 := Subtype.ext (by
      rw [Submodule.coe_sum, Submodule.coe_zero, ← map_sum, hsum_one]
      change (1 : Matrix (Fin 3) (Fin 3) k) - (Matrix.trace (1 : Matrix (Fin 3) (Fin 3) k) / 3) • 1
        = 0
      rw [trace_one_fin3, div_self h3, one_smul, sub_self])
    rw [← map_sum, hsub, map_zero]
  · have hmat : Y.1 = ∑ i : Fin 3, ∑ j : Fin 3, Y.1 i j • Matrix.single i j 1 :=
      Matrix.ext fun r s ↦ by
        rw [Matrix.sum_apply, sum_fin3_single r _ fun m hmr ↦
          (Matrix.sum_apply _ _ _ _).trans (Finset.sum_eq_zero fun _ _ ↦ by simp [hmr]),
          Matrix.sum_apply, sum_fin3_single s _ fun m hms ↦ by simp [hms]]
        simp
    have hself : Y.1 = tracelessProj3 k Y.1 := by
      change Y.1 = Y.1 - (Matrix.trace Y.1 / 3) • (1 : Matrix (Fin 3) (Fin 3) k)
      simp [mem_adZeroSubmodule.mp Y.2]
    have hproj_Y : Y.1 = ∑ i : Fin 3, ∑ j : Fin 3, Y.1 i j • tracelessProj3 k (Matrix.single i j 1)
      := by
      nth_rw 1 [hself, hmat]
      simp only [map_sum, LinearMap.map_smul]
    have hsub_eq : Y = ∑ i : Fin 3, ∑ j : Fin 3, Y.1 i j •
        (⟨tracelessProj3 k (Matrix.single i j 1),
          (tracelessProj3_properties h3 1 _).2.1⟩ : adZeroSubmodule k) :=
      Subtype.ext (by simpa [Submodule.coe_sum] using hproj_Y)
    nth_rw 1 [hsub_eq]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul]
    change (∑ i : Fin 3, ∑ j : Fin 3, Y.1 i j * rieszMatrix3 h3 φ j i) = ∑ j : Fin 3, (rieszMatrix3
      h3 φ * Y.1) j j
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, mul_comm]
/-! ## Schur Centralizers, $(\mathrm{ad}^0)^H = 0$, and Coinvariants $(\mathrm{ad}^0)_H = 0$ -/
/-- Schur scalar-centralizer condition on $H \le \mathrm{GL}_3(k)$. -/
def HasScalarCentralizer {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) :
  Prop := ∀ X : Matrix (Fin 3) (Fin 3) k, (∀ h ∈ H, conjAct h X = X) → ∃ c : k, X = Matrix.scalar
  (Fin 3) c
/-- The $k$-submodule $(\mathrm{ad}^0)^H$ of $H$-invariant trace-zero $3 \times 3$ matrices. -/
def adZeroInvariants {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) :
  Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | X ∈ adZeroSubmodule k ∧ ∀ h ∈ H, conjAct h X = X}
  add_mem' {X Y} hX hY := ⟨(adZeroSubmodule k).add_mem hX.1 hY.1, fun h hh ↦ by
    rw [(conjAct_linear h 1 X Y).1, hX.2 h hh, hY.2 h hh]⟩
  zero_mem' := ⟨(adZeroSubmodule k).zero_mem, fun h _ ↦ conjAct_zero h⟩
  smul_mem' c {X} hX := ⟨(adZeroSubmodule k).smul_mem c hX.1, fun h hh ↦ by
    rw [(conjAct_linear h c X 0).2.2, hX.2 h hh]⟩
/-- When $(3 : k) \ne 0$, $(\mathrm{ad}^0)^H = 0$ holds iff `HasScalarCentralizer H` holds. -/
theorem adZeroInvariants_eq_bot_iff {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) (H : Subgroup
  (GeneralLinearGroup (Fin 3) k)) : adZeroInvariants H = ⊥ ↔ HasScalarCentralizer H := by
  refine ⟨fun hbot X hfix ↦ ?_, fun hsc ↦ eq_bot_iff.mpr fun X hX ↦ ?_⟩
  · have hmem : tracelessProj3 k X ∈ adZeroInvariants H :=
      ⟨(tracelessProj3_properties h3 1 X).2.1,
        fun h hh ↦ by rw [(tracelessProj3_properties h3 h X).2.2.2, hfix h hh]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hsum := (tracelessProj3_properties h3 1 X).2.2.1
    rw [hmem, add_zero] at hsum
    exact ⟨Matrix.trace X / 3, scalar_eq_smul_one (Matrix.trace X / 3) ▸ hsum.symm⟩
  · rcases hsc X hX.2 with ⟨c, rfl⟩
    have htr := mem_adZeroSubmodule.mp hX.1
    rw [scalar_eq_smul_one, Matrix.trace_smul, trace_one_fin3, smul_eq_mul, mul_comm] at htr
    simp [(mul_eq_zero.mp htr).resolve_left h3]
/-- Dual coinvariant vanishing $(\mathrm{ad}^0)_H = 0$. -/
def CoinvVanishes3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) : Prop :=
  ∀ φ : adZeroSubmodule k →ₗ[k] k, (∀ h ∈ H, ∀ X : adZeroSubmodule k,
    φ ⟨conjAct h X.1 - X.1,
      by rw [mem_adZeroSubmodule, Matrix.trace_sub, trace_conjAct, sub_self]⟩ = 0) → φ = 0
/-- Duality theorem: when $(3 : k) \ne 0$, $(\mathrm{ad}^0)_H = 0 \iff (\mathrm{ad}^0)^H = 0$. -/
theorem coinvVanishes3_iff_invariants_eq_bot {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) (H : Subgroup
  (GeneralLinearGroup (Fin 3) k)) : CoinvVanishes3 H ↔ adZeroInvariants H = ⊥ := by
  refine ⟨fun hcoinv ↦ eq_bot_iff.mpr fun X hX ↦ ?_, fun hbot φ hann ↦ ?_⟩
  · have hφ0 := hcoinv ((tracePairing3 k X).comp (adZeroSubmodule k).subtype) fun h hh Y ↦ by
      change tracePairing3 k X (conjAct h Y.1 - Y.1) = 0
      have hinv := (tracePairing3_invariance h (conjAct h⁻¹ X) Y.1 0).2.1
      rw [(conjAct_inv_cancel h X).2, hX.2 h⁻¹ (H.inv_mem hh)] at hinv
      rw [map_sub, ← hinv, sub_self]
    exact tracePairing3_adZero_nondegenerate h3 hX.1 fun Y hY ↦ LinearMap.congr_fun hφ0 ⟨Y, hY⟩
  · have hrep := rieszMatrix3_represents h3 φ
    have hmem : rieszMatrix3 h3 φ ∈ adZeroInvariants H := ⟨hrep.1, fun h hh ↦
      sub_eq_zero.mp (tracePairing3_adZero_nondegenerate h3
        ((adZeroSubmodule k).sub_mem (conjAct_mem_adZeroSubmodule h hrep.1) hrep.1) fun Y hY ↦ by
        have h0 := hann h⁻¹ (H.inv_mem hh) ⟨Y, hY⟩
        rw [hrep.2] at h0
        have hinv := (tracePairing3_invariance h (rieszMatrix3 h3 φ) (conjAct h⁻¹ Y) 0).2.1
        rw [(conjAct_inv_cancel h Y).2] at hinv
        rwa [map_sub, LinearMap.sub_apply, hinv, ← map_sub])⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact LinearMap.ext fun Y ↦ by simp [hrep.2 Y, hmem]
/-- At $l \ge 7$, scalar centralizer implies $(\mathrm{ad}^0)^H = 0$ and $(\mathrm{ad}^0)_H = 0$. -/
theorem invariants_and_coinv_zero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l)
  {H : Subgroup (GeneralLinearGroup (Fin 3) k)} (hH : HasScalarCentralizer H) : adZeroInvariants H =
  ⊥ ∧ CoinvVanishes3 H := by
  have h3 := three_ne_zero_of_seven_le (k := k) hl
  have hbot := (adZeroInvariants_eq_bot_iff h3 H).mpr hH
  exact ⟨hbot, (coinvVanishes3_iff_invariants_eq_bot h3 H).mpr hbot⟩
/-! ## Group $1$-Cocycles $Z^1$, $1$-Coboundaries $B^1$, and Maschke–Schur $\ell'$-Averaging -/
/-- Additive $1$-cocycle $d : H \to k$ with trivial action ($d(gh) = d(g) + d(h)$). -/
def IsTrivialCocycle {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) (d : H →
  k) : Prop := ∀ g h : H, d (g * h) = d g + d h
/-- Vanishing of trivial-coefficient first cohomology $H^1(H, k) = \mathrm{Hom}(H, (k, +)) = 0$. -/
def TrivialCohomZero {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) : Prop
  := ∀ d : H → k, IsTrivialCocycle H d → d = 0
/-- Adjoint $1$-cocycle $d : H \to \mathrm{Mat}_{3 \times 3}(k)$ valued in `adZeroSubmodule k`. -/
def IsAdCocycle3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) (d : H →
  Matrix (Fin 3) (Fin 3) k) : Prop := (∀ g : H, d g ∈ adZeroSubmodule k) ∧ ∀ g h : H, d (g * h) = d
  g + conjAct g.1 (d h)
/-- Explicit $1$-coboundary $g \mapsto \mathrm{Ad}(g)(Y) - Y$ attached to $Y$. -/
def adCoboundary3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) (Y : Matrix
  (Fin 3) (Fin 3) k) (g : H) : Matrix (Fin 3) (Fin 3) k := conjAct g.1 Y - Y
/-- Predicate asserting that $d$ belongs to $B^1(H, \mathrm{ad}^0)$. -/
def IsAdCoboundary3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) (d : H →
  Matrix (Fin 3) (Fin 3) k) : Prop := ∃ Y ∈ adZeroSubmodule k, d = adCoboundary3 H Y
/-- Vanishing of first adjoint cohomology $H^1(H, \mathrm{ad}^0) = 0$. -/
def AdCohomZero3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) : Prop := ∀
  d : H → Matrix (Fin 3) (Fin 3) k, IsAdCocycle3 H d → IsAdCoboundary3 H d
/-- Submodule spanned by coboundary differences $\mathrm{Ad}(h)(X) - X$ on $\mathrm{ad}^0(k)$. -/
def coboundarySpan3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) :
  Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  Submodule.span k {Z | ∃ h ∈ H, ∃ X ∈ adZeroSubmodule k, Z = conjAct h X - X}
/-- Under `AdCohomZero3 H`, every $d \in Z^1(H, \mathrm{ad}^0)$ lands in `coboundarySpan3 H`. -/
theorem adCocycle_mem_coboundarySpan3 {k : Type*} [CommRing k] {H : Subgroup (GeneralLinearGroup
  (Fin 3) k)} (hH : AdCohomZero3 H) {d : H → Matrix (Fin 3) (Fin 3) k} (hd : IsAdCocycle3 H d) (g :
  H) : coboundarySpan3 H ≤ adZeroSubmodule k ∧ d g ∈ coboundarySpan3 H := by
  refine ⟨Submodule.span_le.mpr ?_, ?_⟩
  · rintro Z ⟨h, _, X, hX, rfl⟩
    exact (adZeroSubmodule k).sub_mem (conjAct_mem_adZeroSubmodule h hX) hX
  · rcases hH d hd with ⟨Y, hY, rfl⟩
    exact Submodule.subset_span ⟨g.1, g.2, Y, hY, rfl⟩
/-- Basic identities for `IsTrivialCocycle`: evaluation at $1$, inverses, powers, commutators. -/
theorem isTrivialCocycle_basic {k : Type*} [CommRing k] {H : Subgroup (GeneralLinearGroup (Fin 3)
  k)} {d : H → k} (hd : IsTrivialCocycle H d) (g h : H) (n : ℕ) : d 1 = 0 ∧ d g⁻¹ = -d g ∧ d (g ^ n)
  = (n : k) * d g ∧ d (g * h * g⁻¹ * h⁻¹) = 0 := by
  have h1 : d 1 = 0 := add_left_cancel ((hd 1 1).symm.trans (by rw [mul_one, add_zero]))
  have hinv : ∀ x : H, d x⁻¹ = -d x := fun x ↦
    eq_neg_of_add_eq_zero_right ((hd x x⁻¹).symm.trans (by rw [mul_inv_cancel, h1]))
  have hpow : d (g ^ n) = (n : k) * d g := by
    induction n with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ, hd, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  refine ⟨h1, hinv g, hpow, ?_⟩
  rw [hd, hd, hd, hinv g, hinv h]
  abel
/-- Every `adCoboundary3 H Y` ($Y \in \mathrm{ad}^0(k)$) belongs to both $Z^1$ and $B^1$. -/
theorem isAdCocycle3_adCoboundary3 {k : Type*} [CommRing k] (H : Subgroup (GeneralLinearGroup (Fin
  3) k)) {Y : Matrix (Fin 3) (Fin 3) k} (hY : Y ∈ adZeroSubmodule k) : IsAdCocycle3 H (adCoboundary3
  H Y) ∧ IsAdCoboundary3 H (adCoboundary3 H Y) := by
  refine ⟨⟨fun g ↦ (adZeroSubmodule k).sub_mem (conjAct_mem_adZeroSubmodule g.1 hY) hY, fun g h ↦
    ?_⟩, ⟨Y, hY, rfl⟩⟩
  simp only [adCoboundary3, Subgroup.coe_mul, conjAct_mul, (conjAct_linear g.1 1 (conjAct h.1 Y)
    Y).2.1]
  abel
private theorem isAdCocycle3_sub {k : Type*} [CommRing k] {H : Subgroup (GeneralLinearGroup (Fin 3)
  k)} {d₁ d₂ : H → Matrix (Fin 3) (Fin 3) k} (hd₁ : IsAdCocycle3 H d₁) (hd₂ : IsAdCocycle3 H d₂) :
  IsAdCocycle3 H (d₁ - d₂) := by
  refine ⟨fun g ↦ (adZeroSubmodule k).sub_mem (hd₁.1 g) (hd₂.1 g), fun g h ↦ ?_⟩
  simp only [Pi.sub_apply, hd₁.2 g h, hd₂.2 g h, (conjAct_linear g.1 1 (d₁ h) (d₂ h)).2.1]
  abel
private theorem adCocycle3_one_and_inv {k : Type*} [CommRing k] {H : Subgroup (GeneralLinearGroup
  (Fin 3) k)} {d : H → Matrix (Fin 3) (Fin 3) k} (hd : IsAdCocycle3 H d) : d 1 = 0 ∧ ∀ (m : H), d m
  = 0 → d m⁻¹ = 0 := by
  have h1 : d 1 = 0 := add_left_cancel (by
    have heq := hd.2 1 1
    rw [mul_one, Subgroup.coe_one, conjAct_one] at heq
    rw [add_zero, ← heq])
  refine ⟨h1, fun m hm ↦ ?_⟩
  have heq := hd.2 m⁻¹ m
  rw [inv_mul_cancel, h1, hm, conjAct_zero, add_zero] at heq
  exact heq.symm
/-- Vanishing on subgroup closures for `IsTrivialCocycle` and `IsAdCocycle3`. -/
theorem cocycle_closure_zero {k : Type*} [CommRing k] {H : Subgroup (GeneralLinearGroup (Fin 3) k)}
  {S : Set (GeneralLinearGroup (Fin 3) k)} (hSH : Subgroup.closure S = H) : (∀ (dt : H → k),
  IsTrivialCocycle H dt → (∀ (s : H), s.1 ∈ S → dt s = 0) → dt = 0) ∧ (∀ (d : H → Matrix (Fin 3)
  (Fin 3) k), IsAdCocycle3 H d → (∀ (s : H), s.1 ∈ S → d s = 0) → d = 0) := by
  refine ⟨fun dt hdt hS0 ↦ funext fun g ↦ Subgroup.closure_induction
    (p := fun x hx ↦ dt ⟨x, hSH ▸ hx⟩ = 0)
    (fun x hx ↦ hS0 ⟨x, hSH ▸ Subgroup.subset_closure hx⟩ hx)
    (isTrivialCocycle_basic hdt 1 1 0).1 (fun x y hx hy ihx ihy ↦ ?_) (fun x hx ihx ↦ ?_)
    (hSH.symm ▸ g.2), fun d hd hS0 ↦ funext fun g ↦ Subgroup.closure_induction
      (p := fun x hx ↦ d ⟨x, hSH ▸ hx⟩ = 0)
      (fun x hx ↦ hS0 ⟨x, hSH ▸ Subgroup.subset_closure hx⟩ hx) (adCocycle3_one_and_inv hd).1
      (fun x y hx hy ihx ihy ↦ (hd.2 ⟨x, hSH ▸ hx⟩ ⟨y, hSH ▸ hy⟩).trans
        (by rw [ihx, ihy, conjAct_zero, add_zero]))
      (fun x hx ihx ↦ (adCocycle3_one_and_inv hd).2 ⟨x, hSH ▸ hx⟩ ihx) (hSH.symm ▸ g.2)⟩
  · exact (hdt ⟨x, hSH ▸ hx⟩ ⟨y, hSH ▸ hy⟩).trans (by rw [ihx, ihy, add_zero])
  · exact ((isTrivialCocycle_basic hdt ⟨x, hSH ▸ hx⟩ 1 0).2.1).trans (by rw [ihx, neg_zero])
private theorem conjAct_sum_and_neg {k : Type*} [CommRing k] {ι : Type*} (g : GeneralLinearGroup
  (Fin 3) k) (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) k) (X : Matrix (Fin 3) (Fin 3) k) :
  conjAct g (∑ i ∈ s, f i) = ∑ i ∈ s, conjAct g (f i) ∧ conjAct g (-X) = -conjAct g X := by
  refine ⟨?_, by simpa using (conjAct_linear g 1 0 X).2.1⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, (conjAct_linear g 1 _ _).1, ih]
private theorem avg_trivial_on_group {k : Type*} [Field k] {Q : Type*} [Group Q] [Fintype Q] (hqcard
  : (Fintype.card Q : k) ≠ 0) (q0 : Q) (qf : Q → k) (val : k) (hstep : ∀ x : Q, qf (q0 * x) = val +
  qf x) : val = 0 := by
  have hbij : (∑ x : Q, qf (q0 * x)) = ∑ x : Q, qf x := Equiv.sum_comp (Equiv.mulLeft q0) qf
  have hexp : (∑ x : Q, qf (q0 * x)) = (Fintype.card Q : k) * val + ∑ x : Q, qf x := by
    rw [Finset.sum_congr rfl fun x _ ↦ hstep x, Finset.sum_add_distrib]
    simp [nsmul_eq_mul]
  rw [hbij] at hexp
  exact (mul_eq_zero.mp (show (Fintype.card Q : k) * val = 0 by
    linear_combination -hexp)).resolve_left hqcard
private theorem avg_coboundary_on_group {k : Type*} [Field k] {Q : Type*} [Group Q] [Fintype Q]
  (hqcard : (Fintype.card Q : k) ≠ 0) (g : GeneralLinearGroup (Fin 3) k) (q0 : Q) (q : Q → Matrix
  (Fin 3) (Fin 3) k) (val : Matrix (Fin 3) (Fin 3) k) (hstep : ∀ x : Q, q (q0 * x) = val + conjAct g
  (q x)) : val = conjAct g (-((Fintype.card Q : k)⁻¹ • ∑ x : Q, q x)) - -((Fintype.card Q : k)⁻¹ • ∑
  x : Q, q x) := by
  have hbij : (∑ x : Q, q (q0 * x)) = ∑ x : Q, q x := Equiv.sum_comp (Equiv.mulLeft q0) q
  have hconj : conjAct g (∑ x : Q, q x) = ∑ x : Q, (q (q0 * x) - val) := by
    rw [(conjAct_sum_and_neg g Finset.univ q 0).1]
    exact Finset.sum_congr rfl fun x _ ↦ eq_sub_of_add_eq' (hstep x).symm
  have hdiff : conjAct g (∑ x : Q, q x) - ∑ x : Q, q x = -((Fintype.card Q : k) • val) := by
    rw [hconj, Finset.sum_sub_distrib, hbij, Finset.sum_const, Finset.card_univ, ←
      Nat.cast_smul_eq_nsmul k]
    abel
  simp only [(conjAct_sum_and_neg g ∅ q _).2, (conjAct_linear g (Fintype.card Q : k)⁻¹ _ 0).2.2]
  rw [show -((Fintype.card Q : k)⁻¹ • conjAct g (∑ x : Q, q x)) -
        -((Fintype.card Q : k)⁻¹ • ∑ x : Q, q x) =
      -((Fintype.card Q : k)⁻¹ • (conjAct g (∑ x : Q, q x) - ∑ x : Q, q x)) by
    rw [smul_sub]
    abel, hdiff, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hqcard, one_smul]
/-- Explicit Maschke–Schur averaging witness $Y_d = -|H|^{-1} \sum_{h \in H} d(h)$. -/
def maschkeAvg3 {k : Type*} [Field k] (H : Subgroup (GeneralLinearGroup (Fin 3) k)) [Fintype H] (d :
  H → Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k := -((Fintype.card H : k)⁻¹ • ∑ h : H, d
  h)
/-- When `(|H| : k) ≠ 0`, `maschkeAvg3 H d` trivializes every `IsAdCocycle3 H d`. -/
theorem maschkeAvg3_coboundary {k : Type*} [Field k] (H : Subgroup (GeneralLinearGroup (Fin 3) k))
  [Fintype H] (hcard : (Fintype.card H : k) ≠ 0) {d : H → Matrix (Fin 3) (Fin 3) k} (hd :
  IsAdCocycle3 H d) : maschkeAvg3 H d ∈ adZeroSubmodule k ∧ d = adCoboundary3 H (maschkeAvg3 H d) :=
  ⟨(adZeroSubmodule k).neg_mem ((adZeroSubmodule k).smul_mem _ ((adZeroSubmodule k).sum_mem fun h _
  ↦ hd.1 h)), funext fun g ↦ avg_coboundary_on_group hcard g.1 g d (d g) (hd.2 g)⟩
/-- GHTT Prop. A.2: $\neg (l \mid |H|)$ implies $H^1(H, k) = 0$ and $H^1(H, \mathrm{ad}^0) = 0$. -/
theorem coprime_natCard_cohom_zero {k : Type*} [Field k] {l : ℕ} [CharP k l] (H : Subgroup
  (GeneralLinearGroup (Fin 3) k)) [Finite H] (hcop : ¬ l ∣ Nat.card H) : TrivialCohomZero H ∧
  AdCohomZero3 H := by
  cases nonempty_fintype H
  rw [Nat.card_eq_fintype_card] at hcop
  have hcard := natCast_ne_zero_of_not_dvd (k := k) hcop
  exact ⟨fun d hd ↦ funext fun g ↦ avg_trivial_on_group hcard g d (d g) (hd g), fun d hd ↦
    ⟨maschkeAvg3 H d, (maschkeAvg3_coboundary H hcard hd).1, (maschkeAvg3_coboundary H hcard hd).2⟩⟩
/-! ## Inflation–Restriction and Monomial Irreducible Subgroups ($H \le D_3 \rtimes S_3$) -/
/-- Restriction of a trivial $1$-cocycle along a subgroup inclusion $N \le H$. -/
def resTrivialCocycle {k : Type*} [CommRing k] {N H : Subgroup (GeneralLinearGroup (Fin 3) k)} (hNH
  : N ≤ H) (d : H → k) (n : N) : k := d ⟨n.1, hNH n.2⟩
/-- Restriction of an adjoint $1$-cocycle along a subgroup inclusion $N \le H$. -/
def resAdCocycle3 {k : Type*} [CommRing k] {N H : Subgroup (GeneralLinearGroup (Fin 3) k)} (hNH : N
  ≤ H) (d : H → Matrix (Fin 3) (Fin 3) k) (n : N) : Matrix (Fin 3) (Fin 3) k := d ⟨n.1, hNH n.2⟩
/-- Restriction preserves `IsTrivialCocycle` and `IsAdCocycle3`. -/
theorem res_preserves_cocycles {k : Type*} [CommRing k] {N H : Subgroup (GeneralLinearGroup (Fin 3)
  k)} (hNH : N ≤ H) {dt : H → k} (hdt : IsTrivialCocycle H dt) {da : H → Matrix (Fin 3) (Fin 3) k}
  (hda : IsAdCocycle3 H da) : IsTrivialCocycle N (resTrivialCocycle hNH dt) ∧ IsAdCocycle3 N
  (resAdCocycle3 hNH da) := ⟨fun x y ↦ hdt ⟨x.1, hNH x.2⟩ ⟨y.1, hNH y.2⟩, ⟨fun x ↦ hda.1 ⟨x.1, hNH
  x.2⟩, fun x y ↦ hda.2 ⟨x.1, hNH x.2⟩ ⟨y.1, hNH y.2⟩⟩⟩
/-- Cocycle $d \in Z^1(H, \mathrm{ad}^0)$ vanishing on $N \trianglelefteq H$ lands in invariants. -/
theorem adCocycle_vanish_normal_invariants {k : Type*} [CommRing k] {N H : Subgroup
  (GeneralLinearGroup (Fin 3) k)} (hNH : N ≤ H) [hNorm : (N.subgroupOf H).Normal] {d : H → Matrix
  (Fin 3) (Fin 3) k} (hd : IsAdCocycle3 H d) (hN0 : resAdCocycle3 hNH d = 0) (h : H) (n : N) : d h ∈
  adZeroInvariants N ∧ d (h * ⟨n.1, hNH n.2⟩) = d h := by
  have hn0 : ∀ m : N, d ⟨m.1, hNH m.2⟩ = 0 := fun m ↦ congrFun hN0 m
  have hcoset : ∀ x : H, ∀ m : N, d (x * ⟨m.1, hNH m.2⟩) = d x := fun x m ↦ by
    rw [hd.2 x ⟨m.1, hNH m.2⟩, hn0 m, conjAct_zero, add_zero]
  refine ⟨⟨hd.1 h, fun m hm ↦ ?_⟩, hcoset h n⟩
  have hm_sub : (⟨m, hNH hm⟩ : H) ∈ N.subgroupOf H := hm
  have hconj_N : h.1⁻¹ * m * h.1 ∈ N := by
    change h⁻¹ * ⟨m, hNH hm⟩ * h ∈ N.subgroupOf H
    simpa [inv_inv] using hNorm.conj_mem ⟨m, hNH hm⟩ hm_sub h⁻¹
  have lhs := hd.2 ⟨m, hNH hm⟩ h
  rw [hn0 ⟨m, hm⟩, zero_add] at lhs
  have rhs := hcoset h ⟨h.1⁻¹ * m * h.1, hconj_N⟩
  rw [← show (⟨m, hNH hm⟩ : H) * h = h * ⟨h.1⁻¹ * m * h.1, hNH hconj_N⟩ from
    Subtype.ext (by simp [mul_assoc])] at rhs
  exact lhs.symm.trans rhs
/-- Normal inflation–restriction vanishing of $H^1(H, k)$ and $H^1(H, \mathrm{ad}^0)$. -/
theorem infl_res_cohom_zero {k : Type*} [Field k] {N H : Subgroup (GeneralLinearGroup (Fin 3) k)}
  (hNH : N ≤ H) [hNorm : (N.subgroupOf H).Normal] [Finite (H ⧸ N.subgroupOf H)] (hqcard : (Nat.card
  (H ⧸ N.subgroupOf H) : k) ≠ 0) (htN : TrivialCohomZero N) (haN : AdCohomZero3 N) :
  TrivialCohomZero H ∧ AdCohomZero3 H := by
  cases nonempty_fintype (H ⧸ N.subgroupOf H)
  rw [Nat.card_eq_fintype_card] at hqcard
  have h0ad : IsAdCocycle3 H (fun _ ↦ 0) :=
    ⟨fun _ ↦ (adZeroSubmodule k).zero_mem, fun _ _ ↦ by simp⟩
  have h0tr : IsTrivialCocycle H (fun _ ↦ 0) := fun _ _ ↦ (add_zero 0).symm
  refine ⟨fun dt hdt ↦ funext fun g ↦ ?_, fun d hd ↦ ?_⟩
  · have hres0 := htN _ (res_preserves_cocycles hNH hdt h0ad).1
    let qf : H ⧸ N.subgroupOf H → k := Quotient.lift dt fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ N.subgroupOf H := QuotientGroup.leftRel_apply.mp hab
      have h0 : dt (a⁻¹ * b) = 0 := congrFun hres0 ⟨(a⁻¹ * b).1, hmem⟩
      rw [hdt a⁻¹ b, (isTrivialCocycle_basic hdt a 1 0).2.1] at h0
      exact neg_add_eq_zero.mp h0
    exact avg_trivial_on_group hqcard (QuotientGroup.mk g) qf (dt g) fun x ↦ Quotient.inductionOn x
      fun y ↦ hdt g y
  · rcases haN (resAdCocycle3 hNH d) (res_preserves_cocycles hNH h0tr hd).2 with ⟨Y₁, hY₁, hresY₁⟩
    let d' : H → Matrix (Fin 3) (Fin 3) k := d - adCoboundary3 H Y₁
    have hd' : IsAdCocycle3 H d' := isAdCocycle3_sub hd (isAdCocycle3_adCoboundary3 H hY₁).1
    have hd'0 : resAdCocycle3 hNH d' = 0 := funext fun n ↦ sub_eq_zero.mpr (congrFun hresY₁ n)
    let q : H ⧸ N.subgroupOf H → Matrix (Fin 3) (Fin 3) k := Quotient.lift d' fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ N.subgroupOf H := QuotientGroup.leftRel_apply.mp hab
      rw [show b = a * ⟨(a⁻¹ * b).1, (a⁻¹ * b).2⟩ from Subtype.ext (by simp)]
      exact (adCocycle_vanish_normal_invariants hNH hd' hd'0 a ⟨(a⁻¹ * b).1, hmem⟩).2.symm
    let Y₂ := -((Fintype.card (H ⧸ N.subgroupOf H) : k)⁻¹ • ∑ x : H ⧸ N.subgroupOf H, q x)
    have hY₂ : Y₂ ∈ adZeroSubmodule k := (adZeroSubmodule k).neg_mem ((adZeroSubmodule k).smul_mem _
      ((adZeroSubmodule k).sum_mem fun x _ ↦ Quotient.inductionOn x fun y ↦ hd'.1 y))
    refine ⟨Y₁ + Y₂, (adZeroSubmodule k).add_mem hY₁ hY₂, funext fun g ↦ ?_⟩
    have hd'g : d' g = conjAct g.1 Y₂ - Y₂ := avg_coboundary_on_group hqcard g.1 (QuotientGroup.mk
      g) q (d' g) fun x ↦ Quotient.inductionOn x fun y ↦ hd'.2 g y
    change d g = conjAct g.1 (Y₁ + Y₂) - (Y₁ + Y₂)
    rw [show d g = d' g + (conjAct g.1 Y₁ - Y₁) by simp [d', adCoboundary3],
      hd'g, (conjAct_linear g.1 1 Y₁ Y₂).1]
    abel
/-- Monomial matrix $M(\sigma, d) \in \mathrm{GL}_3(k)$ sending $e_j$ to $d_j e_{\sigma(j)}$. -/
def monomialMat3 {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → kˣ) :
  GeneralLinearGroup (Fin 3) k where
  val := Matrix.of fun i j ↦ if i = σ j then (d j : k) else 0
  inv := Matrix.of fun i j ↦ if j = σ i then ((d i)⁻¹ : k) else 0
  val_inv := Matrix.ext fun i m ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin3_single (σ.symm i) _ fun j hj ↦ by
      simp [Matrix.of_apply, show i ≠ σ j from fun heq ↦ hj (by simp [heq])]]
    by_cases him : i = m
    · exact him ▸ by simp [Matrix.of_apply]
    · simp [Matrix.of_apply, him, Ne.symm him]
  inv_val := Matrix.ext fun i m ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply,
      sum_fin3_single (σ i) _ fun j hj ↦ by simp [Matrix.of_apply, hj]]
    by_cases him : i = m
    · exact him ▸ by simp [Matrix.of_apply]
    · simp [Matrix.of_apply, him, σ.injective.ne him]
/-- Identity monomial matrix $M(1, 1) = I_3$. -/
@[scoped simp] theorem monomialMat3_one (k : Type*) [Field k] : monomialMat3 1 (fun _ ↦ (1 : kˣ)) =
  1 :=
  Units.ext (Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · exact hij ▸ by simp [monomialMat3, Matrix.of_apply]
    · simp [monomialMat3, Matrix.of_apply, hij])
/-- Product law for `monomialMat3` and uniqueness of the underlying permutation $\sigma$. -/
theorem monomialMat3_mul_and_perm_unique {k : Type*} [Field k] (σ₁ σ₂ : Equiv.Perm (Fin 3)) (d₁ d₂ :
  Fin 3 → kˣ) : monomialMat3 σ₁ d₁ * monomialMat3 σ₂ d₂ = monomialMat3 (σ₁ * σ₂) (fun j ↦ d₁ (σ₂ j)
  * d₂ j) ∧ (monomialMat3 σ₁ d₁ = monomialMat3 σ₂ d₂ → σ₁ = σ₂) := by
  refine ⟨Units.ext (Matrix.ext fun i m ↦ ?_), fun heq ↦ ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply,
      sum_fin3_single (σ₂ m) _ fun j hj ↦ by simp [monomialMat3, Matrix.of_apply, hj]]
    by_cases h : i = σ₁ (σ₂ m)
    · simp [monomialMat3, Matrix.of_apply, h]
    · simp [monomialMat3, Matrix.of_apply, h]
  · ext j
    have hentry := gl3_entry heq (σ₁ j) j
    simp only [monomialMat3, Matrix.of_apply, ↓reduceIte] at hentry
    by_cases h : σ₁ j = σ₂ j
    · rw [h]
    · simp only [h, ↓reduceIte] at hentry
      exact False.elim (Units.ne_zero (d₁ j) hentry)
/-- Entrywise formula for `conjAct (monomialMat3 σ d) X`. -/
theorem conjAct_monomialMat3_apply {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → kˣ)
  (X : Matrix (Fin 3) (Fin 3) k) (i j : Fin 3) : conjAct (monomialMat3 σ d) X i j = (d (σ.symm i) :
  k) * X (σ.symm i) (σ.symm j) * ((d (σ.symm j))⁻¹ : k) := by
  rw [conjAct, Matrix.mul_apply, sum_fin3_single (σ.symm j) _ fun m hm ↦ by
    simp [monomialMat3, Matrix.of_apply, show j ≠ σ m from fun h ↦ hm (by simp [h])]]
  rw [Matrix.mul_apply, sum_fin3_single (σ.symm i) _ fun r hr ↦ by
    simp [monomialMat3, Matrix.of_apply, show i ≠ σ r from fun h ↦ hr (by simp [h])]]
  simp [monomialMat3, Matrix.of_apply]
/-- Diagonal torus $D_3(k) \le \mathrm{GL}_3(k)$ of invertible diagonal $3 \times 3$ matrices. -/
def diagTorus3 (k : Type*) [Field k] : Subgroup (GeneralLinearGroup (Fin 3) k) where
  carrier := {g | ∀ i j : Fin 3, i ≠ j → g.val i j = 0}
  mul_mem' {a b} ha hb i j hij := by
    rw [Units.val_mul, Matrix.mul_apply,
      sum_fin3_single i _ fun m him ↦ by rw [ha i m him.symm, zero_mul], hb i j hij, mul_zero]
  one_mem' _ _ hij := Matrix.one_apply_ne hij
  inv_mem' {a} ha i j hij := by
    have hprod := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M i j) a.inv_val
    rw [Matrix.one_apply_ne hij, Matrix.mul_apply,
      sum_fin3_single j _ fun m hmj ↦ by rw [ha m j hmj, mul_zero]] at hprod
    refine (mul_eq_zero.mp hprod).resolve_right fun hjj0 ↦ ?_
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M j j) a.val_inv
    rw [Matrix.one_apply_eq, Matrix.mul_apply,
      sum_fin3_single j _ fun m hmj ↦ by rw [ha j m hmj.symm, zero_mul], hjj0, zero_mul] at h1
    exact zero_ne_one h1
/-- Full monomial subgroup $D_3(k) \rtimes S_3 \le \mathrm{GL}_3(k)$. -/
def monomialSubgroup3 (k : Type*) [Field k] : Subgroup (GeneralLinearGroup (Fin 3) k) where
  carrier := {g | ∃ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → kˣ), g = monomialMat3 σ d}
  mul_mem' := fun ⟨σ₁, d₁, ha⟩ ⟨σ₂, d₂, hb⟩ ↦
    ⟨σ₁ * σ₂, fun j ↦ d₁ (σ₂ j) * d₂ j, by
      rw [ha, hb, (monomialMat3_mul_and_perm_unique σ₁ σ₂ d₁ d₂).1]⟩
  one_mem' := ⟨1, fun _ ↦ 1, (monomialMat3_one k).symm⟩
  inv_mem' := by
    rintro _ ⟨σ, d, rfl⟩
    refine ⟨σ⁻¹, fun j ↦ (d (σ⁻¹ j))⁻¹, mul_left_cancel (a := monomialMat3 σ d) ?_⟩
    rw [mul_inv_cancel, (monomialMat3_mul_and_perm_unique σ σ⁻¹ d _).1, mul_inv_cancel]
    simp
private theorem choose_monomial_perm {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → kˣ)
  {g : GeneralLinearGroup (Fin 3) k} (hm : ∃ σ' d', g = monomialMat3 σ' d') (hg : g = monomialMat3 σ
  d) : Classical.choose hm = σ := by
  rcases Classical.choose_spec hm with ⟨d', hd'⟩
  exact (monomialMat3_mul_and_perm_unique _ σ d' d).2 (hd'.symm.trans hg)
/-- Canonical Weyl permutation homomorphism `monomialSubgroup3 k →* Equiv.Perm (Fin 3)`. -/
noncomputable def monomialPermHom (k : Type*) [Field k] : monomialSubgroup3 k →* Equiv.Perm (Fin 3)
  where
  toFun g := Classical.choose (show ∃ σ d, g.1 = monomialMat3 σ d from g.2)
  map_one' := by exact choose_monomial_perm 1 (fun _ ↦ 1) _ (monomialMat3_one k).symm
  map_mul' g₁ g₂ := by
    let hm1 : ∃ σ d, g₁.1 = monomialMat3 σ d := g₁.2
    let hm2 : ∃ σ d, g₂.1 = monomialMat3 σ d := g₂.2
    rcases Classical.choose_spec hm1 with ⟨d₁, hd₁⟩
    rcases Classical.choose_spec hm2 with ⟨d₂, hd₂⟩
    exact choose_monomial_perm _ _ _ ((congrArg₂ (· * ·) hd₁ hd₂).trans
      (monomialMat3_mul_and_perm_unique _ _ d₁ d₂).1)
/-- Evaluation of `monomialPermHom` on `monomialMat3 σ d` and kernel equality with `diagTorus3`. -/
theorem monomialPermHom_spec {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → kˣ) :
  monomialPermHom k ⟨monomialMat3 σ d, ⟨σ, d, rfl⟩⟩ = σ ∧ diagTorus3 k ≤ monomialSubgroup3 k ∧ (∀ (g
  : monomialSubgroup3 k), g ∈ (monomialPermHom k).ker ↔ g.1 ∈ diagTorus3 k) := by
  have heval : ∀ (τ : Equiv.Perm (Fin 3)) (e : Fin 3 → kˣ) (hm : monomialMat3 τ e ∈
    monomialSubgroup3 k), monomialPermHom k ⟨monomialMat3 τ e, hm⟩ = τ := fun τ e hm ↦
    choose_monomial_perm τ e hm rfl
  have hle : diagTorus3 k ≤ monomialSubgroup3 k := fun g hg ↦ by
    have hu : ∀ j : Fin 3, IsUnit (g.val j j) := fun j ↦ isUnit_iff_exists_inv.mpr ⟨g.inv j j, by
      have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M j j) g.val_inv
      rwa [Matrix.one_apply_eq, Matrix.mul_apply,
        sum_fin3_single j _ fun m hmj ↦ by rw [hg j m hmj.symm, zero_mul]] at h1⟩
    refine ⟨1, fun j ↦ (hu j).unit, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    by_cases hij : i = j
    · exact hij ▸ by simp [monomialMat3, Matrix.of_apply, IsUnit.unit_spec]
    · simp [monomialMat3, Matrix.of_apply, hij, hg i j hij]
  refine ⟨heval σ d ⟨σ, d, rfl⟩, hle, fun g ↦ ?_⟩
  rcases g.2 with ⟨τ, e, hg_eq⟩
  let hm : monomialMat3 τ e ∈ monomialSubgroup3 k := ⟨τ, e, rfl⟩
  rw [MonoidHom.mem_ker, show monomialPermHom k g = τ by
    rw [show g = ⟨monomialMat3 τ e, hm⟩ from Subtype.ext hg_eq, heval τ e hm]]
  refine ⟨fun h1 i j hij ↦ by simp [hg_eq, h1, monomialMat3, Matrix.of_apply, hij], fun hdiag ↦ ?_⟩
  ext j
  change (τ j : ℕ) = j
  by_contra hne
  have hzero : g.1.val (τ j) j = 0 := hdiag (τ j) j fun heq ↦ hne (congrArg Fin.val heq)
  rw [hg_eq] at hzero
  simp only [monomialMat3, Matrix.of_apply, ↓reduceIte] at hzero
  exact Units.ne_zero (e j) hzero
/-- Cartan trace-zero diagonal submodule $\mathfrak{t}_0$. -/
def diagSubmodule3 (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {X | X ∈ adZeroSubmodule k ∧ ∀ i j : Fin 3, i ≠ j → X i j = 0}
  add_mem' {X Y} hX hY := ⟨(adZeroSubmodule k).add_mem hX.1 hY.1, fun i j hij ↦ by
    simp [hX.2 i j hij, hY.2 i j hij]⟩
  zero_mem' := ⟨(adZeroSubmodule k).zero_mem, fun _ _ _ ↦ rfl⟩
  smul_mem' c {X} hX := ⟨(adZeroSubmodule k).smul_mem c hX.1, fun i j hij ↦ by simp [hX.2 i j hij]⟩
/-- Regular coordinate-separation predicate on a diagonal subgroup $N \le D_3(k)$. -/
def SeparatesCoords {k : Type*} [Field k] (N : Subgroup (GeneralLinearGroup (Fin 3) k)) : Prop := N
  ≤ diagTorus3 k ∧ ∀ i j : Fin 3, i ≠ j → ∃ n ∈ N, n.val i i ≠ n.val j j
private theorem offdiag_zero_of_comm_diag {k : Type*} [Field k] {n : GeneralLinearGroup (Fin 3) k}
  (hn : n ∈ diagTorus3 k) {X : Matrix (Fin 3) (Fin 3) k} (hcomm : n.val * X = X * n.val) {i j : Fin
  3} (hne : n.val i i ≠ n.val j j) : X i j = 0 := by
  have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M i j) hcomm
  rw [Matrix.mul_apply, sum_fin3_single i _ fun m hmi ↦ by rw [hn i m hmi.symm, zero_mul],
    Matrix.mul_apply, sum_fin3_single j _ fun m hmj ↦ by rw [hn m j hmj, mul_zero]] at heq
  exact (mul_eq_zero.mp (show (n.val i i - n.val j j) * X i j = 0 by
    linear_combination heq)).resolve_left (sub_ne_zero.mpr hne)
/-- If $N \le D_3(k)$ separates coordinates, then $(\mathrm{ad}^0)^N = \mathfrak{t}_0$. -/
theorem adZeroInvariants_eq_diagSubmodule3 {k : Type*} [Field k] {N : Subgroup (GeneralLinearGroup
  (Fin 3) k)} (hsep : SeparatesCoords N) : adZeroInvariants N = diagSubmodule3 k := by
  ext X
  change (X ∈ adZeroSubmodule k ∧ ∀ n ∈ N, conjAct n X = X) ↔ (X ∈ adZeroSubmodule k ∧ ∀ i j : Fin
    3, i ≠ j → X i j = 0)
  refine ⟨fun ⟨hX0, hfix⟩ ↦ ⟨hX0, fun i j hij ↦ ?_⟩, fun ⟨hX0, hXdiag⟩ ↦ ⟨hX0, fun n hn ↦ ?_⟩⟩
  · rcases hsep.2 i j hij with ⟨n, hn, hneq⟩
    exact offdiag_zero_of_comm_diag (hsep.1 hn) ((conjAct_eq_self_iff_comm n X).mp (hfix n hn)) hneq
  · refine (conjAct_eq_self_iff_comm n X).mpr (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.mul_apply, sum_fin3_single i _ fun m hmi ↦ by rw [hsep.1 hn i m hmi.symm, zero_mul],
      Matrix.mul_apply, sum_fin3_single j _ fun m hmj ↦ by rw [hsep.1 hn m j hmj, mul_zero]]
    by_cases hij : i = j
    · exact hij ▸ mul_comm _ _
    · simp [hXdiag i j hij]
/-- Cyclic subgroup of a regular diagonal matrix has Cartan centralizer and separates coords. -/
theorem separatesCoords_and_invariants_of_injective {k : Type*} [Field k] {g : GeneralLinearGroup
  (Fin 3) k} (hg : g ∈ diagTorus3 k) (hinj : Function.Injective (fun i : Fin 3 ↦ g.val i i)) :
  adZeroInvariants (Subgroup.closure {g}) = diagSubmodule3 k ∧ SeparatesCoords (Subgroup.closure
  {g}) := by
  have hsep : SeparatesCoords (Subgroup.closure {g}) := ⟨(Subgroup.closure_le _).mpr
    (Set.singleton_subset_iff.mpr hg), fun i j hij ↦ ⟨g, Subgroup.subset_closure rfl, hinj.ne hij⟩⟩
  exact ⟨adZeroInvariants_eq_diagSubmodule3 hsep, hsep⟩
/-- Every finite subgroup $N \le D_3(k)$ in prime characteristic $l$ has $\neg (l \mid |N|)$. -/
theorem not_dvd_natCard_of_le_diagTorus3 {k : Type*} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime
  l)] {N : Subgroup (GeneralLinearGroup (Fin 3) k)} [Finite N] (hN : N ≤ diagTorus3 k) : ¬ l ∣
  Nat.card N := by
  intro hdvd
  rcases exists_prime_orderOf_dvd_card' (G := N) l hdvd with ⟨g, hord⟩
  have hpow : g.1 ^ l = 1 := by
    rw [← Subgroup.coe_pow, ← hord, pow_orderOf_eq_one, Subgroup.coe_one]
  have hdpow : ∀ (m : ℕ) (x : GeneralLinearGroup (Fin 3) k), x ∈ diagTorus3 k → ∀ i : Fin 3, (x ^
    m).val i i = (x.val i i) ^ m := by
    intro m x hx i
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Units.val_mul, Matrix.mul_apply,
        sum_fin3_single i _ fun j hji ↦ by rw [hx j i hji, mul_zero], ih, pow_succ]
  have hg1 : g = 1 := Subtype.ext (Units.ext (by
    change g.1.val = (1 : Matrix (Fin 3) (Fin 3) k)
    ext i j
    by_cases hij : i = j
    · subst hij
      have hp1 : (g.1 ^ l).val i i = 1 := by simpa [Units.val_one] using gl3_entry hpow i i
      rw [hdpow l g.1 (hN g.2) i] at hp1
      have hsub : (g.1.val i i - 1) ^ l = 0 := by rw [sub_pow_char, one_pow, hp1, sub_self]
      rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub), Matrix.one_apply_eq]
    · rw [hN g.2 i j hij, Matrix.one_apply_ne hij]))
  rw [hg1, orderOf_one] at hord
  exact (Fact.out : Nat.Prime l).ne_one hord.symm
private theorem not_dvd_natCard_of_le_monomial {k : Type*} [Field k] {l : ℕ} [CharP k l] [Fact
  (Nat.Prime l)] (hl : 7 ≤ l) {H : Subgroup (GeneralLinearGroup (Fin 3) k)} [Finite H] (hH : H ≤
  monomialSubgroup3 k) : ¬ l ∣ Nat.card H := by
  intro hdvd
  let N : Subgroup (GeneralLinearGroup (Fin 3) k) := H ⊓ diagTorus3 k
  have hfinN : Finite N := Finite.of_injective (Subgroup.inclusion inf_le_left)
    (Subgroup.inclusion_injective inf_le_left)
  let πH : H →* Equiv.Perm (Fin 3) := (monomialPermHom k).comp (Subgroup.inclusion hH)
  have hker : N.subgroupOf H = πH.ker := Subgroup.ext fun x ↦ by
    change (x.1 ∈ H ∧ x.1 ∈ diagTorus3 k) ↔ monomialPermHom k ⟨x.1, hH x.2⟩ = 1
    simp only [x.2, true_and]
    exact ((monomialPermHom_spec (k := k) 1 (fun _ ↦ 1)).2.2 ⟨x.1, hH x.2⟩).symm
  have hlgr := Subgroup.card_mul_index (N.subgroupOf H)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, Subgroup.index] at hlgr
  rw [← hlgr] at hdvd
  rcases (Fact.out : Nat.Prime l).dvd_mul.mp hdvd with hdvdN | hdvdQ
  · exact @not_dvd_natCard_of_le_diagTorus3 k _ l _ _ N hfinN inf_le_right hdvdN
  · rw [hker, Nat.card_congr (Equiv.ofInjective (QuotientGroup.kerLift πH)
      (QuotientGroup.kerLift_injective πH))] at hdvdQ
    have hdvd_perm := Subgroup.card_subgroup_dvd_card (QuotientGroup.kerLift πH).range
    rw [show Nat.card (Equiv.Perm (Fin 3)) = 6 by
      rw [Nat.card_eq_fintype_card]
      decide] at hdvd_perm
    exact absurd (Nat.le_of_dvd (by omega) (dvd_trans hdvdQ hdvd_perm)) (by omega)
/-- At $l \ge 7$, every finite $H \le \mathcal{M}_3(k)$ has $H^1(H, k) = 0$ and $H^1(H,
\mathrm{ad}^0) = 0$. -/
theorem monomial_cohom_zero_of_seven_le {k : Type*} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime
  l)] (hl : 7 ≤ l) {H : Subgroup (GeneralLinearGroup (Fin 3) k)} [Finite H] (hH : H ≤
  monomialSubgroup3 k) : TrivialCohomZero H ∧ AdCohomZero3 H := coprime_natCard_cohom_zero H
  (not_dvd_natCard_of_le_monomial hl hH)
/-- Cyclic coordinate permutation matrix $P_3 \in \mathrm{GL}_3(k)$. -/
def permCycle3 (k : Type*) [Field k] : GeneralLinearGroup (Fin 3) k :=
  monomialMat3
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
    (fun _ ↦ 1)
/-- Monomial subgroup with `permCycle3 k` and coordinate-separating torus has scalar centralizer. -/
theorem hasScalarCentralizer_of_monomial {k : Type*} [Field k] {N H : Subgroup (GeneralLinearGroup
  (Fin 3) k)} (hNH : N ≤ H) (hsep : SeparatesCoords N) (hP : permCycle3 k ∈ H) :
  HasScalarCentralizer H := by
  intro X hX
  have hX_diag : ∀ i j : Fin 3, i ≠ j → X i j = 0 := fun i j hij ↦ by
    rcases hsep.2 i j hij with ⟨n, hn, hneq⟩
    exact offdiag_zero_of_comm_diag (hsep.1 hn) ((conjAct_eq_self_iff_comm n X).mp (hX n (hNH hn)))
      hneq
  have h10 : X 0 0 = X 1 1 := by
    have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M 1 1) (hX (permCycle3 k) hP)
    rw [permCycle3, conjAct_monomialMat3_apply] at heq
    simpa using heq
  have h21 : X 1 1 = X 2 2 := by
    have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M 2 2) (hX (permCycle3 k) hP)
    rw [permCycle3, conjAct_monomialMat3_apply] at heq
    simpa using heq
  refine ⟨X 0 0, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    revert i
    exact fin3_forall (by simp) (by simp [h10]) (by simp [← h21, ← h10])
  · simp [hX_diag i j hij, hij]
/-! ## Chevalley Root-Torus Rigidity and the Full GHTT Theorem A.9 Synthesis -/
private theorem single_mul_and_add {k : Type*} [CommRing k] (i j : Fin 3) (hij : i ≠ j) (t s : k) :
  Matrix.single i j t * Matrix.single i j s = 0 ∧ Matrix.single i j t + Matrix.single i j s =
  Matrix.single i j (t + s) := by
  refine ⟨Matrix.ext fun r c ↦ ?_, Matrix.ext fun r c ↦ ?_⟩
  · rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact False.elim (hij (h2.1.trans h1.2.symm))
    · simp
    · simp
    · simp
  · simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs
    · rfl
    · exact add_zero 0
private theorem transvection3_inv_eq {k : Type*} [CommRing k] (i j : Fin 3) (hij : i ≠ j) (t : k) :
  (1 + Matrix.single i j t) * (1 + Matrix.single i j (-t)) = 1 := by
  simp only [mul_add, add_mul, mul_one, one_mul, (single_mul_and_add i j hij t (-t)).1, add_zero]
  rw [add_assoc, (single_mul_and_add i j hij t (-t)).2, add_neg_cancel]
  exact Matrix.ext fun _ _ ↦ by simp
/-- Elementary root transvection $u_{i,j}(t) = I_3 + t E_{i,j} \in \mathrm{GL}_3(k)$ ($i \ne j$). -/
def transvection3 {k : Type*} [CommRing k] (i j : Fin 3) (hij : i ≠ j) (t : k) : GeneralLinearGroup
  (Fin 3) k where
  val := 1 + Matrix.single i j t
  inv := 1 + Matrix.single i j (-t)
  val_inv := by exact transvection3_inv_eq i j hij t
  inv_val := by simpa [neg_neg] using transvection3_inv_eq i j hij (-t)
/-- One-parameter unipotent addition law $u_{i,j}(t) u_{i,j}(s) = u_{i,j}(t + s)$. -/
theorem transvection3_mul {k : Type*} [CommRing k] (i j : Fin 3) (hij : i ≠ j) (t s : k) :
  transvection3 i j hij t * transvection3 i j hij s = transvection3 i j hij (t + s) := by
  apply Units.ext
  change (1 + Matrix.single i j t) * (1 + Matrix.single i j s) = 1 + Matrix.single i j (t + s)
  simp only [mul_add, add_mul, mul_one, one_mul, (single_mul_and_add i j hij t s).1, add_zero]
  rw [add_assoc, (single_mul_and_add i j hij t s).2]
/-- Torus involution $\mathrm{diag}(-1, -1, 1) \in \mathrm{SL}_3(k) \cap D_3(k)$. -/
def torusSign01 (k : Type*) [Field k] : GeneralLinearGroup (Fin 3) k := monomialMat3 1 ![-1, -1, 1]
/-- Split prime-field coroot element $\mathrm{diag}(2, 2^{-1}, 1)$ when $(2 : k) \ne 0$. -/
def torusTwo01 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) : GeneralLinearGroup (Fin 3) k :=
  monomialMat3 1 ![Units.mk0 2 h2, (Units.mk0 2 h2)⁻¹, 1]
/-- Signed Weyl reflection $w_{0,1} = u_{0,1}(1) u_{1,0}(-1) u_{0,1}(1) \in \mathrm{SL}_3(k)$. -/
def weylSwap01 (k : Type*) [Field k] : GeneralLinearGroup (Fin 3) k := monomialMat3 (Equiv.swap 0 1)
  ![-1, 1, 1]
/-- Prime-field monomial Weyl-torus subgroup $W_3(k) \le \mathrm{monomialSubgroup3}\,k$. -/
def weylTorus3 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) : Subgroup (GeneralLinearGroup (Fin 3) k) :=
  Subgroup.closure {torusSign01 k, torusTwo01 h2, weylSwap01 k, permCycle3 k}
/-- Monomial inclusion of `weylTorus3 h2` and Bruhat relation for `weylSwap01 k`. -/
theorem weylTorus3_le_monomial_and_bruhat {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) : weylTorus3 h2 ≤
  monomialSubgroup3 k ∧ weylSwap01 k = transvection3 0 1 (by decide) 1 * transvection3 1 0 (by
  decide) (-1) * transvection3 0 1 (by decide) 1 := by
  refine ⟨(Subgroup.closure_le _).mpr ?_, Units.ext ?_⟩
  · rintro g (rfl | rfl | rfl | rfl)
    · exact ⟨1, ![-1, -1, 1], rfl⟩
    · exact ⟨1, ![Units.mk0 2 h2, (Units.mk0 2 h2)⁻¹, 1], rfl⟩
    · exact ⟨Equiv.swap 0 1, ![-1, 1, 1], rfl⟩
    · exact ⟨_, _, rfl⟩
  · have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    ext i j
    simp only [weylSwap01, monomialMat3, Matrix.of_apply, Units.val_mul, transvection3,
      Matrix.mul_apply, Fin.sum_univ_three]
    revert i j
    exact fin3_forall
      (fin3_forall (by simp [hs0]) (by simp [hs1]) (by simp [hs2]))
      (fin3_forall (by simp [hs0]) (by simp [hs1]) (by simp [hs2]))
      (fin3_forall (by simp [hs0]) (by simp [hs1]) (by simp [hs2]))
private theorem monomialMat3_conj_transvection3 {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) (d :
  Fin 3 → kˣ) (r c : Fin 3) (hrc : r ≠ c) (t : k) : monomialMat3 σ d * transvection3 r c hrc t *
  (monomialMat3 σ d)⁻¹ = transvection3 (σ r) (σ c) (σ.injective.ne hrc) ((d r : k) * t * ((d c)⁻¹ :
  k)) := by
  apply Units.ext
  change conjAct (monomialMat3 σ d) (1 + Matrix.single r c t) = 1 + Matrix.single (σ r) (σ c) ((d r
    : k) * t * ((d c)⁻¹ : k))
  rw [(conjAct_linear (monomialMat3 σ d) 1 1 (Matrix.single r c t)).1,
    show conjAct (monomialMat3 σ d) 1 = 1 by simp [conjAct]]
  refine congrArg (1 + ·) (Matrix.ext fun i j ↦ ?_)
  rw [conjAct_monomialMat3_apply]
  simp only [Matrix.single_apply]
  by_cases hi : r = σ.symm i
  · by_cases hj : c = σ.symm j
    · have hi' : σ r = i := by rw [hi, σ.apply_symm_apply]
      have hj' : σ c = j := by rw [hj, σ.apply_symm_apply]
      simp [← hi, ← hj, hi', hj']
    · simp [hi, hj, show ¬ σ c = j from fun h ↦ hj (by rw [← h, σ.symm_apply_apply])]
  · simp [hi, show ¬ σ r = i from fun h ↦ hi (by rw [← h, σ.symm_apply_apply])]
/-- Chevalley conjugation relations for root transvections under `weylTorus3` generators. -/
theorem chevalley_conj_rels {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) : (permCycle3 k * transvection3
  0 1 (by decide) 1 * (permCycle3 k)⁻¹ = transvection3 1 2 (by decide) 1 ∧ permCycle3 k *
  transvection3 1 2 (by decide) 1 * (permCycle3 k)⁻¹ = transvection3 2 0 (by decide) 1) ∧
  torusSign01 k * transvection3 0 1 (by decide) 1 * (torusSign01 k)⁻¹ = transvection3 0 1 (by
  decide) 1 ∧ torusTwo01 h2 * transvection3 0 1 (by decide) 1 * (torusTwo01 h2)⁻¹ = (transvection3 0
  1 (by decide) 1) ^ 4 ∧ weylSwap01 k * transvection3 0 1 (by decide) 1 * (weylSwap01 k)⁻¹ =
  transvection3 1 0 (by decide) (-1) := by
  have hpow4 : (transvection3 0 1 (by decide) (1 : k)) ^ 4 =
      transvection3 0 1 (by decide) (2 * 2) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, transvection3_mul, transvection3_mul]
    norm_num
  let cyc : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [permCycle3, cyc] using monomialMat3_conj_transvection3 cyc (fun _ ↦ (1 : kˣ)) 0 1
      (by decide) 1
  · simpa [permCycle3, cyc] using monomialMat3_conj_transvection3 cyc (fun _ ↦ (1 : kˣ)) 1 2
      (by decide) 1
  · simpa [torusSign01] using monomialMat3_conj_transvection3 (1 : Equiv.Perm (Fin 3))
      ![-1, -1, (1 : kˣ)] 0 1 (by decide) 1
  · rw [hpow4]
    simpa [torusTwo01] using monomialMat3_conj_transvection3 (1 : Equiv.Perm (Fin 3))
      ![Units.mk0 2 h2, (Units.mk0 2 h2)⁻¹, 1] 0 1 (by decide) 1
  · simpa [weylSwap01, hs0, hs1] using monomialMat3_conj_transvection3 (Equiv.swap 0 1)
      ![-1, 1, (1 : kˣ)] 0 1 (by decide) 1
/-- Subgroup containing `weylTorus3 h2` and $u_{0,1}(1)$ satisfies `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_of_weylTorus {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {H : Subgroup
  (GeneralLinearGroup (Fin 3) k)} (hW : weylTorus3 h2 ≤ H) (hu01 : transvection3 0 1 (by decide) 1 ∈
  H) : HasScalarCentralizer H := by
  have hP : permCycle3 k ∈ H := hW (Subgroup.subset_closure (by simp))
  have hc := (chevalley_conj_rels h2).1
  have hu12 : transvection3 1 2 (by decide) 1 ∈ H :=
    hc.1 ▸ H.mul_mem (H.mul_mem hP hu01) (H.inv_mem hP)
  have hu20 : transvection3 2 0 (by decide) 1 ∈ H :=
    hc.2 ▸ H.mul_mem (H.mul_mem hP hu12) (H.inv_mem hP)
  have hce : ∀ {X : Matrix (Fin 3) (Fin 3) k} (i j : Fin 3) (hij : i ≠ j), (transvection3 i j hij
    1).val * X = X * (transvection3 i j hij 1).val → ∀ r s : Fin 3, (if r = i then X j s else 0) =
    (if s = j then X r i else 0) := by
    intro X i j hij hcomm r s
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M r s) hcomm
    simp only [transvection3, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_apply] at h
    have heq := add_left_cancel h
    rw [Matrix.mul_apply, sum_fin3_single j _ fun m hmj ↦ by simp [hmj.symm],
      Matrix.mul_apply, sum_fin3_single i _ fun m hmi ↦ by simp [hmi.symm]] at heq
    simpa [Matrix.single_apply, eq_comm] using heq
  intro X hX
  have e01 := hce 0 1 (by decide) ((conjAct_eq_self_iff_comm _ X).mp (hX _ hu01))
  have e12 := hce 1 2 (by decide) ((conjAct_eq_self_iff_comm _ X).mp (hX _ hu12))
  have e20 := hce 2 0 (by decide) ((conjAct_eq_self_iff_comm _ X).mp (hX _ hu20))
  have hd01 : X 1 1 = X 0 0 := by simpa using e01 0 1
  have hd12 : X 2 2 = X 1 1 := by simpa using e12 1 2
  exact ⟨X 0 0, Matrix.ext (fin3_forall
    (fin3_forall (by simp) (by simpa using e20 2 1) (by simpa using e20 2 2))
    (fin3_forall (by simpa using e01 0 0) (by simp [hd01]) (by simpa using e01 0 2))
    (fin3_forall (by simpa using (e01 2 1).symm) (by simpa using e12 1 1) (by simp [hd12, hd01])))⟩
private theorem conjAct_transvection01_entries {k : Type*} [CommRing k] (t : k) (X : Matrix (Fin 3)
  (Fin 3) k) : conjAct (transvection3 0 1 (by decide) t) X 1 0 = X 1 0 ∧ (X 1 0 = 0 → ∀ i : Fin 3,
  conjAct (transvection3 0 1 (by decide) t) X i i = X i i) :=
  ⟨by simp [conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three], fun h10 ↦
    fin3_forall (by simp [conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three, h10])
      (by simp [conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three, h10])
      (by simp [conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three])⟩
/-- Chevalley root-torus cocycle annihilation (GHTT Lem. A.4): at prime $l \ge 7$, any cocycle in
$Z^1(H, k)$ or $Z^1(H, \mathrm{ad}^0)$ vanishing on `weylTorus3` vanishes at $u_{0,1}(1)$. -/
theorem chevalley_root_cocycle_zero {k : Type*} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime l)]
  (hl : 7 ≤ l) {H : Subgroup (GeneralLinearGroup (Fin 3) k)} (hW : weylTorus3
  (two_ne_zero_of_seven_le hl) ≤ H) (hu01 : transvection3 0 1 (by decide) 1 ∈ H) : (∀ (dt : H → k),
  IsTrivialCocycle H dt → resTrivialCocycle hW dt = 0 → dt ⟨transvection3 0 1 (by decide) 1, hu01⟩ =
  0) ∧ (∀ (d : H → Matrix (Fin 3) (Fin 3) k), IsAdCocycle3 H d → resAdCocycle3 hW d = 0 → d
  ⟨transvection3 0 1 (by decide) 1, hu01⟩ = 0) := by
  have h2 := two_ne_zero_of_seven_le (k := k) hl
  have h3 := three_ne_zero_of_seven_le (k := k) hl
  have h15 := fifteen_ne_zero_of_seven_le (k := k) hl
  have hconj := (chevalley_conj_rels h2).2
  have h1s : (1 : Equiv.Perm (Fin 3)).symm = 1 := rfl
  let u : H := ⟨transvection3 0 1 (by decide) 1, hu01⟩
  let ts : H := ⟨torusSign01 k, hW (Subgroup.subset_closure (by simp))⟩
  let t2 : H := ⟨torusTwo01 h2, hW (Subgroup.subset_closure (by simp))⟩
  let w : H := ⟨weylSwap01 k, hW (Subgroup.subset_closure (by simp))⟩
  refine ⟨fun dt hdt hW0 ↦ ?_, fun d hd hW0 ↦ ?_⟩
  · have ht20 : dt t2 = 0 := congrFun hW0 ⟨torusTwo01 h2, Subgroup.subset_closure (by simp)⟩
    have h4 : dt (t2 * u * t2⁻¹) = (4 : k) * dt u := by
      rw [show t2 * u * t2⁻¹ = u ^ 4 from Subtype.ext hconj.2.1]
      simpa using (isTrivialCocycle_basic hdt u 1 4).2.2.1
    rw [hdt (t2 * u) t2⁻¹, hdt t2 u, (isTrivialCocycle_basic hdt t2 1 0).2.1, ht20, neg_zero,
      zero_add, add_zero] at h4
    exact (mul_eq_zero.mp (show (3 : k) * dt u = 0 by linear_combination -h4)).resolve_left h3
  · have hts0 : d ts = 0 := congrFun hW0 ⟨torusSign01 k, Subgroup.subset_closure (by simp)⟩
    have ht20 : d t2 = 0 := congrFun hW0 ⟨torusTwo01 h2, Subgroup.subset_closure (by simp)⟩
    have hw0 : d w = 0 := congrFun hW0 ⟨weylSwap01 k, Subgroup.subset_closure (by simp)⟩
    have hts_eq : ∀ (g m : H), d m = 0 → d (m * g * m⁻¹) = conjAct m.1 (d g) := fun g m hm0 ↦ by
      rw [hd.2 (m * g) m⁻¹, (adCocycle3_one_and_inv hd).2 m hm0, conjAct_zero, add_zero, hd.2 m g,
        hm0, zero_add]
    set M := d u
    have hM_ts : conjAct (torusSign01 k) M = M := by
      have heq := hts_eq u ts hts0
      rwa [show ts * u * ts⁻¹ = u from Subtype.ext hconj.1, eq_comm] at heq
    have hts_kill : ∀ r s : Fin 3, conjAct (torusSign01 k) M r s = -M r s → M r s = 0 :=
      fun r s hneg ↦ (mul_eq_zero.mp (show (2 : k) * M r s = 0 by
        linear_combination hneg - congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A r s) hM_ts
          )).resolve_left h2
    have hM02 : M 0 2 = 0 := hts_kill 0 2 (by simp [torusSign01, conjAct_monomialMat3_apply, h1s])
    have hM12 : M 1 2 = 0 := hts_kill 1 2 (by simp [torusSign01, conjAct_monomialMat3_apply, h1s])
    have hM20 : M 2 0 = 0 := hts_kill 2 0 (by simp [torusSign01, conjAct_monomialMat3_apply, h1s])
    have hM21 : M 2 1 = 0 := hts_kill 2 1 (by simp [torusSign01, conjAct_monomialMat3_apply, h1s])
    have hu2_val : (u ^ 2).1 = transvection3 0 1 (by decide) 2 := by
      rw [Subgroup.coe_pow, sq, transvection3_mul]
      norm_num
    have hdu2 : d (u ^ 2) = M + conjAct (transvection3 0 1 (by decide) 1) M := by rw [sq, hd.2 u u]
    have hdu4 : d (u ^ 4) = d (u ^ 2) + conjAct (transvection3 0 1 (by decide) 2) (d (u ^ 2)) := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hd.2 (u ^ 2) (u ^ 2), hu2_val]
    have hM_t2 : conjAct (torusTwo01 h2) M = d (u ^ 4) := by
      have heq := (hts_eq u t2 ht20).symm
      rwa [show t2 * u * t2⁻¹ = u ^ 4 from Subtype.ext hconj.2.1] at heq
    have hdu4_10 : d (u ^ 4) 1 0 = 4 * M 1 0 := by
      rw [hdu4, Matrix.add_apply, (conjAct_transvection01_entries 2 (d (u ^ 2))).1, hdu2,
        Matrix.add_apply, (conjAct_transvection01_entries 1 M).1]
      ring
    have hM10 : M 1 0 = 0 := by
      have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A 1 0) hM_t2
      rw [hdu4_10, torusTwo01, conjAct_monomialMat3_apply, h1s] at h
      have hmul4 := congrArg ((4 : k) * ·)
        (show (2 : k)⁻¹ * M 1 0 * (2 : k)⁻¹ = 4 * M 1 0 by simpa using h)
      rw [show (4 : k) * (2⁻¹ * M 1 0 * 2⁻¹) = (2 * 2⁻¹) * M 1 0 * (2 * 2⁻¹) by ring,
        mul_inv_cancel₀ h2, one_mul, mul_one] at hmul4
      exact (mul_eq_zero.mp (show (15 : k) * M 1 0 = 0 by
        linear_combination -hmul4)).resolve_left h15
    have hdiag_kill : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
      have hdu2_10 : d (u ^ 2) 1 0 = 0 := by
        rw [hdu2, Matrix.add_apply, (conjAct_transvection01_entries 1 M).1, hM10, add_zero]
      have hdu4_ii : d (u ^ 4) i i = 4 * M i i := by
        rw [hdu4, Matrix.add_apply, (conjAct_transvection01_entries 2 (d (u ^ 2))).2 hdu2_10 i,
          hdu2, Matrix.add_apply, (conjAct_transvection01_entries 1 M).2 hM10 i]
        ring
      have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A i i) hM_t2
      rw [hdu4_ii, torusTwo01, conjAct_monomialMat3_apply, h1s] at h
      simp only [Equiv.Perm.coe_one, id_eq] at h
      let ui : kˣ := ![Units.mk0 2 h2, (Units.mk0 2 h2)⁻¹, 1] i
      have hc : (ui : k) * M i i * (ui : k)⁻¹ = M i i := by
        rw [mul_right_comm, mul_inv_cancel₀ (Units.ne_zero ui), one_mul]
      exact (mul_eq_zero.mp (show (3 : k) * M i i = 0 by
        linear_combination -(hc.symm.trans h))).resolve_left h3
    have hM_single : M = Matrix.single 0 1 (M 0 1) := Matrix.ext (fin3_forall
      (fin3_forall (by simp [hdiag_kill 0]) (by simp) (by simp [hM02]))
      (fin3_forall (by simp [hM10]) (by simp [hdiag_kill 1]) (by simp [hM12]))
      (fin3_forall (by simp [hM20]) (by simp [hM21]) (by simp [hdiag_kill 2])))
    let v : H := ⟨transvection3 1 0 (by decide) (-1),
      hconj.2.2 ▸ H.mul_mem (H.mul_mem w.2 hu01) (H.inv_mem w.2)⟩
    have hdv : d v = conjAct (weylSwap01 k) M := by
      have heq := hts_eq u w hw0
      rwa [show w * u * w⁻¹ = v from Subtype.ext hconj.2.2] at heq
    set N := d v + conjAct v.1 M
    have hdw_exp : d w = M + conjAct u.1 N := by
      nth_rw 1 [show w = u * (v * u) from
        Subtype.ext (by simpa [mul_assoc] using (weylTorus3_le_monomial_and_bruhat h2).2)]
      rw [hd.2 u (v * u), hd.2 v u]
    have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 3) k ↦ A 0 0) hdw_exp
    rw [hw0, Matrix.zero_apply, Matrix.add_apply, hdiag_kill 0, zero_add,
      show conjAct u.1 N 0 0 = N 0 0 + N 1 0 by
        simp [u, conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three]] at h00
    have hs0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
    have hs1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
    have hdv00 : d v 0 0 = 0 := by
      rw [hdv, weylSwap01, conjAct_monomialMat3_apply, hs0, hdiag_kill 1]
      simp
    have hdv10 : d v 1 0 = -M 0 1 := by
      rw [hdv, weylSwap01, conjAct_monomialMat3_apply, hs1, hs0]
      simp
    have hvM00 : conjAct v.1 M 0 0 = M 0 1 := by
      rw [hM_single]
      simp [v, conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three]
    have hvM10 : conjAct v.1 M 1 0 = -M 0 1 := by
      rw [hM_single]
      simp [v, conjAct, transvection3, Matrix.mul_apply, Fin.sum_univ_three]
    rw [show N 0 0 + N 1 0 = -M 0 1 by
      change (d v 0 0 + conjAct v.1 M 0 0) + (d v 1 0 + conjAct v.1 M 1 0) = -M 0 1
      rw [hdv00, hvM00, hdv10, hvM10]
      ring] at h00
    rw [hM_single, show M 0 1 = 0 by linear_combination h00]
    exact Matrix.ext fun _ _ ↦ by simp
/-- Concrete monomial subgroup generator pair in $\mathrm{GL}_3(k)$. -/
structure MonomialGroup3 (k : Type*) [Field k] where
  /-- Ambient monomial subgroup $H \le \mathrm{GL}_3(k)$. -/
  grp : Subgroup (GeneralLinearGroup (Fin 3) k)
  /-- Diagonal torus generator $\mathrm{diag}(a_0, a_1, a_2) \in \mathrm{GL}_3(k)$. -/
  diagGen : GeneralLinearGroup (Fin 3) k
  /-- Coordinate-permuting generator $P \in \mathrm{GL}_3(k)$. -/
  permGen : GeneralLinearGroup (Fin 3) k
/-- Irreducible monomial subgroup predicate on `MonomialGroup3 k`. -/
def IsIrredMonomial3 {k : Type*} [Field k] (M : MonomialGroup3 k) : Prop := M.grp = Subgroup.closure
  {M.diagGen, M.permGen} ∧ M.diagGen ∈ diagTorus3 k ∧ Function.Injective (fun i : Fin 3 ↦
  M.diagGen.val i i) ∧ M.permGen = permCycle3 k
/-- Chevalley subgroup configuration in $\mathrm{GL}_3(k)$ pairing `grp` with `weylTorus`. -/
structure ChevalleyGroup3 (k : Type*) [Field k] where
  /-- Ambient Lie-type subgroup $H \le \mathrm{GL}_3(k)$. -/
  grp : Subgroup (GeneralLinearGroup (Fin 3) k)
  /-- Prime-field monomial Weyl-torus subgroup $W \le \mathrm{GL}_3(k)$. -/
  weylTorus : Subgroup (GeneralLinearGroup (Fin 3) k)
/-- Chevalley generation predicate on `ChevalleyGroup3 k`. -/
def IsChevalley3 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (C : ChevalleyGroup3 k) : Prop :=
  C.weylTorus = weylTorus3 h2 ∧ C.grp = Subgroup.closure (insert (transvection3 0 1 (by decide) 1)
    (C.weylTorus : Set (GeneralLinearGroup (Fin 3) k)))
/-- Full GHTT three-class predicate on a subgroup $H \le \mathrm{GL}_3(k)$ at $l \ge 7$. -/
def InGhttClass3 {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l)
    (H : Subgroup (GeneralLinearGroup (Fin 3) k)) : Prop :=
  HasScalarCentralizer H ∧ ((Finite H ∧ ¬ l ∣ Nat.card H) ∨ H ≤ monomialSubgroup3 k ∨
    H = Subgroup.closure (insert (transvection3 0 1 (by decide) 1)
      (weylTorus3 (two_ne_zero_of_seven_le (k := k) hl) :
        Set (GeneralLinearGroup (Fin 3) k))))
/-- Every `MonomialGroup3 k` satisfying `IsIrredMonomial3` belongs to `InGhttClass3`. -/
theorem inGhttClass3_of_monomial {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l)
    (M : MonomialGroup3 k) (hM : IsIrredMonomial3 M) : InGhttClass3 hl M.grp := by
  have hd_mem : M.diagGen ∈ M.grp := hM.1 ▸ Subgroup.subset_closure (by simp)
  have hp_mem : permCycle3 k ∈ M.grp := hM.1 ▸ hM.2.2.2 ▸ Subgroup.subset_closure (by simp)
  have hsep := (separatesCoords_and_invariants_of_injective hM.2.1 hM.2.2.1).2
  have hle_mon : M.grp ≤ monomialSubgroup3 k := by
    rw [hM.1, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact (monomialPermHom_spec (k := k) 1 (fun _ ↦ 1)).2.1 hM.2.1
    · exact hM.2.2.2 ▸ ⟨_, _, rfl⟩
  exact ⟨hasScalarCentralizer_of_monomial ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
    hd_mem)) hsep hp_mem, Or.inr (Or.inl hle_mon)⟩
/-- Every `ChevalleyGroup3 k` satisfying `IsChevalley3` belongs to `InGhttClass3`. -/
theorem inGhttClass3_of_chevalley {k : Type*} [Field k] {l : ℕ} [CharP k l] (hl : 7 ≤ l)
    (C : ChevalleyGroup3 k) (hC : IsChevalley3 (two_ne_zero_of_seven_le (k := k) hl) C) :
    InGhttClass3 hl C.grp := by
  have hW_le : weylTorus3 (two_ne_zero_of_seven_le (k := k) hl) ≤ C.grp := by
    rw [← hC.1, hC.2]
    exact fun x hx ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
  exact ⟨hasScalarCentralizer_of_weylTorus (two_ne_zero_of_seven_le (k := k) hl) hW_le
    (hC.2 ▸ Subgroup.subset_closure (Set.mem_insert _ _)), Or.inr (Or.inr (by rw [hC.2, hC.1]))⟩
/-- **GHTT Theorem A.9 Synthesis**: at prime $l \ge 7$, every finite $H$ in `InGhttClass3 hl H`
satisfies $(\mathrm{ad}^0)^H = 0$, $(\mathrm{ad}^0)_H = 0$, $H^1(H, k) = 0$, and $H^1(H,
\mathrm{ad}^0) = 0$. -/
theorem ghtt_gl3_cohom_vanishing {k : Type*} [Field k] {l : ℕ} [CharP k l] [Fact (Nat.Prime l)] (hl
  : 7 ≤ l) (H : Subgroup (GeneralLinearGroup (Fin 3) k)) [Finite H] (hH : InGhttClass3 hl H) :
  adZeroInvariants H = ⊥ ∧ CoinvVanishes3 H ∧ TrivialCohomZero H ∧ AdCohomZero3 H := by
  have hinv := invariants_and_coinv_zero_of_seven_le hl hH.1
  refine ⟨hinv.1, hinv.2, ?_⟩
  rcases hH.2 with ⟨_, hcop⟩ | hmon | hchev
  · exact coprime_natCard_cohom_zero H hcop
  · exact monomial_cohom_zero_of_seven_le hl hmon
  · let W := weylTorus3 (two_ne_zero_of_seven_le (k := k) hl)
    have hW_le : W ≤ H := hchev ▸ fun x hx ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    have hu_mem : transvection3 0 1 (by decide) 1 ∈ H :=
      hchev ▸ Subgroup.subset_closure (Set.mem_insert _ _)
    have hW_fin : Finite W := Finite.of_injective (Subgroup.inclusion hW_le)
      (Subgroup.inclusion_injective hW_le)
    have hW_cohom := @monomial_cohom_zero_of_seven_le k _ l _ _ hl W hW_fin
      (weylTorus3_le_monomial_and_bruhat (two_ne_zero_of_seven_le (k := k) hl)).1
    have hroot := chevalley_root_cocycle_zero hl hW_le hu_mem
    have h0ad : IsAdCocycle3 H (fun _ ↦ 0) :=
      ⟨fun _ ↦ (adZeroSubmodule k).zero_mem, fun _ _ ↦ by simp⟩
    have h0tr : IsTrivialCocycle H (fun _ ↦ 0) := fun _ _ ↦ (add_zero 0).symm
    refine ⟨fun dt hdt ↦ ?_, fun d hd ↦ ?_⟩
    · have hresW := hW_cohom.1 _ (res_preserves_cocycles hW_le hdt h0ad).1
      exact (cocycle_closure_zero hchev.symm).1 dt hdt fun s hs ↦ hs.elim (fun hseq ↦ (Subtype.ext
        hseq : s = ⟨_, hu_mem⟩) ▸ hroot.1 dt hdt hresW) (fun hsW ↦ congrFun hresW ⟨s.1, hsW⟩)
    · rcases hW_cohom.2 (resAdCocycle3 hW_le d)
        (res_preserves_cocycles hW_le h0tr hd).2 with ⟨Y, hY, hresY⟩
      let d' : H → Matrix (Fin 3) (Fin 3) k := d - adCoboundary3 H Y
      have hd' : IsAdCocycle3 H d' := isAdCocycle3_sub hd (isAdCocycle3_adCoboundary3 H hY).1
      have hd'_W0 : resAdCocycle3 hW_le d' = 0 := funext fun w ↦ sub_eq_zero.mpr (congrFun hresY w)
      have hd'_zero : d' = 0 := (cocycle_closure_zero hchev.symm).2 d' hd' fun s hs ↦ hs.elim (fun
        hseq ↦ (Subtype.ext hseq : s = ⟨_, hu_mem⟩) ▸ hroot.2 d' hd' hd'_W0) (fun hsW ↦ congrFun
        hd'_W0 ⟨s.1, hsW⟩)
      exact ⟨Y, hY, funext fun g ↦ sub_eq_zero.mp (congrFun hd'_zero g)⟩
/-! ## Closed Ground Realizations (`ZMod 7` and `ZMod 11`) and Sharpness Counterexamples -/
private theorem monomialMat3_one_mem_diagTorus3 {k : Type*} [Field k] (d : Fin 3 → kˣ) :
    monomialMat3 1 d ∈ diagTorus3 k := fun i j hij ↦ by simp [monomialMat3, Matrix.of_apply, hij]
/-- First closed ground producer of `MonomialGroup3` over $\mathbb{Z}/7\mathbb{Z}$. -/
def monomialMod7 : MonomialGroup3 (ZMod 7) where
  diagGen := monomialMat3 1 ![Units.mk0 2 (by decide), Units.mk0 4 (by decide), 1]
  permGen := permCycle3 (ZMod 7)
  grp := Subgroup.closure
    {monomialMat3 1 ![Units.mk0 2 (by decide), Units.mk0 4 (by decide), 1], permCycle3 (ZMod 7)}
/-- Second closed ground producer of `MonomialGroup3` over $\mathbb{Z}/11\mathbb{Z}$. -/
def monomialMod11 : MonomialGroup3 (ZMod 11) where
  diagGen := monomialMat3 1 ![Units.mk0 3 (by decide), Units.mk0 9 (by decide),
    Units.mk0 5 (by decide)]
  permGen := permCycle3 (ZMod 11)
  grp := Subgroup.closure
    {monomialMat3 1 ![Units.mk0 3 (by decide), Units.mk0 9 (by decide), Units.mk0 5 (by decide)],
      permCycle3 (ZMod 11)}
/-- Closed ground verification for `monomialMod7` exercising `grp`, `diagGen`, and `permGen`. -/
theorem ground_monomialMod7_adequacy : IsIrredMonomial3 monomialMod7 ∧ monomialMod7.diagGen *
  monomialMod7.permGen ≠ monomialMod7.permGen * monomialMod7.diagGen ∧ CoinvVanishes3
  monomialMod7.grp ∧ AdCohomZero3 monomialMod7.grp := by
  have hirred : IsIrredMonomial3 monomialMod7 :=
    ⟨rfl, monomialMat3_one_mem_diagTorus3 _, by decide, rfl⟩
  have hg := ghtt_gl3_cohom_vanishing (l := 7) le_rfl monomialMod7.grp (inGhttClass3_of_monomial
    le_rfl _ hirred)
  refine ⟨hirred, fun hcomm ↦ ?_, hg.2.1, hg.2.2.2⟩
  have hentry := gl3_entry hcomm 1 0
  revert hentry
  decide
/-- Closed ground verification for `monomialMod11` exercising `grp`, `diagGen`, and `permGen`. -/
theorem ground_monomialMod11_adequacy : IsIrredMonomial3 monomialMod11 ∧ monomialMod11.diagGen *
  monomialMod11.permGen ≠ monomialMod11.permGen * monomialMod11.diagGen ∧ CoinvVanishes3
  monomialMod11.grp ∧ AdCohomZero3 monomialMod11.grp := by
  have hirred : IsIrredMonomial3 monomialMod11 :=
    ⟨rfl, monomialMat3_one_mem_diagTorus3 _, by decide, rfl⟩
  have hg := ghtt_gl3_cohom_vanishing (l := 11) (by omega) monomialMod11.grp
    (inGhttClass3_of_monomial (by omega) _ hirred)
  refine ⟨hirred, fun hcomm ↦ ?_, hg.2.1, hg.2.2.2⟩
  have hentry := gl3_entry hcomm 1 0
  revert hentry
  decide
/-- First closed ground producer of `ChevalleyGroup3` over $\mathbb{Z}/7\mathbb{Z}$. -/
def chevalleyMod7 : ChevalleyGroup3 (ZMod 7) where
  weylTorus := weylTorus3 (two_ne_zero_of_seven_le (k := ZMod 7) (l := 7) le_rfl)
  grp := Subgroup.closure (insert (transvection3 0 1 (by decide) 1)
    (weylTorus3 (two_ne_zero_of_seven_le (k := ZMod 7) (l := 7) le_rfl) :
      Set (GeneralLinearGroup (Fin 3) (ZMod 7))))
/-- Second closed ground producer of `ChevalleyGroup3` over $\mathbb{Z}/11\mathbb{Z}$. -/
def chevalleyMod11 : ChevalleyGroup3 (ZMod 11) where
  weylTorus := weylTorus3 (two_ne_zero_of_seven_le (k := ZMod 11) (l := 11) (by omega))
  grp := Subgroup.closure (insert (transvection3 0 1 (by decide) 1)
    (weylTorus3 (two_ne_zero_of_seven_le (k := ZMod 11) (l := 11) (by omega)) :
      Set (GeneralLinearGroup (Fin 3) (ZMod 11))))
private theorem prime_orders_chevalley (p : ℕ) [Fact (Nat.Prime p)] (hp7 : 7 ≤ p) (H : Subgroup
  (GeneralLinearGroup (Fin 3) (ZMod p))) (hu : transvection3 0 1 (by decide) 1 ∈ H) : Nat.Coprime p
  (Nat.card (weylTorus3 (two_ne_zero_of_seven_le (k := ZMod p) (l := p) hp7))) ∧ p ∣ Nat.card H :=
  by
  refine ⟨(Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (not_dvd_natCard_of_le_monomial hp7
    (weylTorus3_le_monomial_and_bruhat (two_ne_zero_of_seven_le (k := ZMod p) (l := p) hp7)).1), ?_⟩
  have hpow : ∀ n : ℕ, (transvection3 (k := ZMod p) 0 1 (by decide) 1) ^ n =
      transvection3 0 1 (by decide) (n : ZMod p) := fun n ↦ by
    induction n with
    | zero => exact Units.ext (Matrix.ext fun _ _ ↦ by simp [transvection3])
    | succ m ih => rw [pow_succ, ih, transvection3_mul, Nat.cast_add, Nat.cast_one]
  let uH : H := ⟨transvection3 0 1 (by decide) 1, hu⟩
  have hup : uH ^ p = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, hpow p, CharP.cast_eq_zero]
    exact Units.ext (Matrix.ext fun _ _ ↦ by simp [transvection3]))
  have hu_ne1 : uH ≠ 1 := fun h1 ↦ by
    have hentry := gl3_entry (congrArg Subtype.val h1) 0 1
    simp [uH, transvection3] at hentry
  rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd (orderOf uH)
      (orderOf_dvd_of_pow_eq_one hup) with h1 | hp
  · exact False.elim (hu_ne1 (orderOf_eq_one_iff.mp h1))
  · have hdvd := orderOf_dvd_natCard uH
    rwa [hp] at hdvd
/-- Closed ground verification for `chevalleyMod7` exercising `weylTorus` and `grp`. -/
theorem ground_chevalleyMod7_adequacy : IsChevalley3 (two_ne_zero_of_seven_le (k := ZMod 7) (l := 7)
  le_rfl) chevalleyMod7 ∧ Nat.Coprime 7 (Nat.card chevalleyMod7.weylTorus) ∧ 7 ∣ Nat.card
  chevalleyMod7.grp ∧ AdCohomZero3 chevalleyMod7.grp := by
  have hord := prime_orders_chevalley 7 le_rfl chevalleyMod7.grp (Subgroup.subset_closure
    (Set.mem_insert _ _))
  have hg := ghtt_gl3_cohom_vanishing (l := 7) le_rfl chevalleyMod7.grp (inGhttClass3_of_chevalley
    le_rfl chevalleyMod7 ⟨rfl, rfl⟩)
  exact ⟨⟨rfl, rfl⟩, hord.1, hord.2, hg.2.2.2⟩
/-- Closed ground verification for `chevalleyMod11` exercising `weylTorus` and `grp`. -/
theorem ground_chevalleyMod11_adequacy : IsChevalley3 (two_ne_zero_of_seven_le (k := ZMod 11) (l :=
  11) (by omega)) chevalleyMod11 ∧ Nat.Coprime 11 (Nat.card chevalleyMod11.weylTorus) ∧ 11 ∣
  Nat.card chevalleyMod11.grp ∧ AdCohomZero3 chevalleyMod11.grp := by
  have hord := prime_orders_chevalley 11 (by omega) chevalleyMod11.grp
    (Subgroup.subset_closure (Set.mem_insert _ _))
  have hg := ghtt_gl3_cohom_vanishing (l := 11) (by omega) chevalleyMod11.grp
    (inGhttClass3_of_chevalley (by omega) chevalleyMod11 ⟨rfl, rfl⟩)
  exact ⟨⟨rfl, rfl⟩, hord.1, hord.2, hg.2.2.2⟩
/-- Sharpness I ($\ell = 3$): $\mathrm{GL}_3(\mathbb{F}_3)$ has scalar centralizer, yet $I_3 \in
(\mathrm{ad}^0)^{\mathrm{GL}_3(\mathbb{F}_3)} \setminus \{0\}$. -/
theorem sharpness_char3_scalar_invariants : HasScalarCentralizer (⊤ : Subgroup (GeneralLinearGroup
  (Fin 3) (ZMod 3))) ∧ (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ adZeroInvariants (⊤ : Subgroup
  (GeneralLinearGroup (Fin 3) (ZMod 3))) ∧ adZeroInvariants (⊤ : Subgroup (GeneralLinearGroup (Fin
  3) (ZMod 3))) ≠ ⊥ := by
  have hone_tr : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ adZeroSubmodule (ZMod 3) := by
    rw [mem_adZeroSubmodule, trace_one_fin3]
    decide
  have hone_mem : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈
      adZeroInvariants (⊤ : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 3))) :=
    ⟨hone_tr, fun h _ ↦ by simp [conjAct]⟩
  refine ⟨hasScalarCentralizer_of_weylTorus (by decide) le_top trivial, hone_mem, fun hbot ↦ ?_⟩
  rw [hbot, Submodule.mem_bot] at hone_mem
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 3) ↦ M 0 0) hone_mem
  revert h00
  decide
private theorem permCycle3_mod3_pow_add (i j : Fin 3) : permCycle3 (ZMod 3) ^ i.1 * permCycle3 (ZMod
  3) ^ j.1 = permCycle3 (ZMod 3) ^ (i + j).1 := by
  let cyc : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  have hmul : ∀ σ₁ σ₂ : Equiv.Perm (Fin 3),
      monomialMat3 σ₁ (fun _ ↦ (1 : (ZMod 3)ˣ)) * monomialMat3 σ₂ (fun _ ↦ 1) =
        monomialMat3 (σ₁ * σ₂) (fun _ ↦ 1) := fun σ₁ σ₂ ↦ by
    simpa using (monomialMat3_mul_and_perm_unique σ₁ σ₂ (fun _ ↦ (1 : (ZMod 3)ˣ)) (fun _ ↦ 1)).1
  have hp3 : permCycle3 (ZMod 3) ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one, permCycle3, hmul, hmul,
      show cyc * cyc * cyc = 1 by decide, monomialMat3_one]
  have hmod : i.1 + j.1 = 3 * ((i.1 + j.1) / 3) + (i + j).1 := by
    rw [Fin.val_add]
    omega
  rw [← pow_add, hmod, pow_add, pow_mul, hp3, one_pow, one_mul]
/-- Explicit order-$3$ cyclic permutation subgroup $\langle P_3 \rangle = \{I_3, P_3, P_3^2\}$. -/
def cycPermMod3 : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 3)) where
  carrier := {g | ∃ i : Fin 3, g = permCycle3 (ZMod 3) ^ i.1}
  mul_mem' := fun ⟨i, ha⟩ ⟨j, hb⟩ ↦ ⟨i + j, by rw [ha, hb, permCycle3_mod3_pow_add]⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    refine ⟨-i, mul_left_cancel (a := permCycle3 (ZMod 3) ^ i.1) ?_⟩
    rw [mul_inv_cancel, permCycle3_mod3_pow_add i (-i), add_neg_cancel]
    rfl
/-- Explicit nonzero additive $1$-cocycle $d(g) = 2 g_{0,1} + g_{0,2}$ on `cycPermMod3`. -/
def cycCocycleMod3 (g : cycPermMod3) : ZMod 3 := 2 * g.1.val 0 1 + g.1.val 0 2
/-- `cycPermMod3` lies in `monomialSubgroup3 (ZMod 3)` with nonzero cocycle `cycCocycleMod3`. -/
theorem sharpness_char3_monomial_cocycle : cycPermMod3 ≤ monomialSubgroup3 (ZMod 3) ∧
  IsTrivialCocycle cycPermMod3 cycCocycleMod3 ∧ cycCocycleMod3 ≠ 0 := by
  have hadd : ∀ i j : Fin 3,
      2 * (permCycle3 (ZMod 3) ^ (i + j).1).val 0 1 + (permCycle3 (ZMod 3) ^ (i + j).1).val 0 2 =
      (2 * (permCycle3 (ZMod 3) ^ i.1).val 0 1 + (permCycle3 (ZMod 3) ^ i.1).val 0 2) +
        (2 * (permCycle3 (ZMod 3) ^ j.1).val 0 1 + (permCycle3 (ZMod 3) ^ j.1).val 0 2) :=
    fin3_forall (fin3_forall (by decide) (by decide) (by decide))
      (fin3_forall (by decide) (by decide) (by decide))
      (fin3_forall (by decide) (by decide) (by decide))
  refine ⟨fun _ ⟨i, hg⟩ ↦ hg ▸ (monomialSubgroup3 (ZMod 3)).pow_mem ⟨_, _, rfl⟩ i.1, fun g h ↦ ?_,
    fun h0 ↦ ?_⟩
  · rcases g.2 with ⟨i, hg⟩
    rcases h.2 with ⟨j, hh⟩
    have hgh : (g * h).1 = permCycle3 (ZMod 3) ^ (i + j).1 := by
      change g.1 * h.1 = _
      rw [hg, hh, permCycle3_mod3_pow_add]
    simpa [cycCocycleMod3, hg, hh, hgh] using hadd i j
  · have heval := congrFun h0 ⟨permCycle3 (ZMod 3), ⟨1, (pow_one (permCycle3 (ZMod 3))).symm⟩⟩
    change 2 * (permCycle3 (ZMod 3)).val 0 1 + (permCycle3 (ZMod 3)).val 0 2 = 0 at heval
    simp [permCycle3, monomialMat3] at heval
/-- Sharpness II ($\ell = 3 \le 6$): $H^1(\langle P_3 \rangle, \mathbb{F}_3) \ne 0$. -/
theorem sharpness_char3_monomial_h1_nonzero : ¬ TrivialCohomZero cycPermMod3 := fun htriv ↦
  sharpness_char3_monomial_cocycle.2.2 (htriv cycCocycleMod3 sharpness_char3_monomial_cocycle.2.1)
/-- Reducible unipotent subgroup $\langle I_3 + E_{0,2} \rangle \le \mathrm{GL}_3(\mathbb{F}_7)$. -/
def unipGroupMod7 : Subgroup (GeneralLinearGroup (Fin 3) (ZMod 7)) where
  carrier := {g | ∃ t : ZMod 7, g = transvection3 0 2 (by decide) t}
  mul_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
    exact ⟨t + s, transvection3_mul 0 2 (by decide) t s⟩
  one_mem' := ⟨0, Units.ext (Matrix.ext fun _ _ ↦ by simp [transvection3])⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, mul_left_cancel (a := transvection3 0 2 (by decide) t) ?_⟩
    rw [mul_inv_cancel, transvection3_mul, add_neg_cancel]
    exact Units.ext (Matrix.ext fun _ _ ↦ by simp [transvection3])
private theorem unipGroupMod7_entry_add (g h : unipGroupMod7) : (g * h).1.val 0 2 = g.1.val 0 2 +
  h.1.val 0 2 := by
  rcases g.2 with ⟨t, hg⟩
  rcases h.2 with ⟨s, hh⟩
  have hmul : (g * h).1 = transvection3 0 2 (by decide) (t + s) := by
    change g.1 * h.1 = _
    rw [hg, hh, transvection3_mul]
  simp [hg, hh, hmul, transvection3]
/-- Non-coboundary adjoint $1$-cocycle $g \mapsto g_{0,2} \cdot (I_3 - 3 E_{1,1})$. -/
def unipAdCocycle7 (g : unipGroupMod7) : Matrix (Fin 3) (Fin 3) (ZMod 7) := g.1.val 0 2 • (1 - (3 :
  ZMod 7) • Matrix.single 1 1 1)
/-- Nonzero invariant $E_{0,2}$ and adjoint $1$-cocycle `unipAdCocycle7` on `unipGroupMod7`. -/
theorem unipGroupMod7_invariants_and_cocycle : Matrix.single 0 2 (1 : ZMod 7) ∈ adZeroInvariants
  unipGroupMod7 ∧ IsAdCocycle3 unipGroupMod7 unipAdCocycle7 := by
  have hinv_mat : ∀ X : Matrix (Fin 3) (Fin 3) (ZMod 7), Matrix.trace X = 0 →
      (∀ t : ZMod 7, (transvection3 0 2 (by decide) t).val * X =
        X * (transvection3 0 2 (by decide) t).val) → X ∈ adZeroInvariants unipGroupMod7 :=
    fun X htr hcomm ↦ ⟨htr, fun _ ⟨t, hgt⟩ ↦ hgt ▸ (conjAct_eq_self_iff_comm _ _).mpr (hcomm t)⟩
  let Z0 : Matrix (Fin 3) (Fin 3) (ZMod 7) := 1 - (3 : ZMod 7) • Matrix.single 1 1 1
  have hZ := hinv_mat Z0 (by decide) (by decide)
  refine ⟨hinv_mat (Matrix.single 0 2 1) (by decide) (by decide),
    fun g ↦ (adZeroSubmodule (ZMod 7)).smul_mem _ hZ.1, fun g h ↦ ?_⟩
  change (g * h).1.val 0 2 • Z0 = g.1.val 0 2 • Z0 + conjAct g.1 (h.1.val 0 2 • Z0)
  rw [unipGroupMod7_entry_add g h, add_smul, (conjAct_linear g.1 (h.1.val 0 2) Z0 0).2.2, hZ.2 g.1
    g.2]
/-- Sharpness III (reducibility obstruction at $\ell = 7$): for `unipGroupMod7`, both $H^1(H,
\mathbb{F}_7) \ne 0$ and $H^1(H, \mathrm{ad}^0) \ne 0$ (`unipAdCocycle7` $\notin B^1$). -/
theorem sharpness_reducible_unipotent_mod7 : ¬ TrivialCohomZero unipGroupMod7 ∧ ¬ IsAdCoboundary3
  unipGroupMod7 unipAdCocycle7 ∧ ¬ AdCohomZero3 unipGroupMod7 := by
  have hnot_triv0 : ¬ TrivialCohomZero unipGroupMod7 := fun h0 ↦ by
    have heval := congrFun (h0 (fun g ↦ g.1.val 0 2) unipGroupMod7_entry_add)
      ⟨transvection3 0 2 (by decide) 1, ⟨1, rfl⟩⟩
    simp [transvection3] at heval
  have hnot_cob : ¬ IsAdCoboundary3 unipGroupMod7 unipAdCocycle7 := by
    rintro ⟨Y, _, hYeq⟩
    let u02 : unipGroupMod7 := ⟨transvection3 0 2 (by decide) 1, ⟨1, rfl⟩⟩
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 7) ↦ M 1 1) (congrFun hYeq u02)
    have hrhs0 : (adCoboundary3 unipGroupMod7 Y u02) 1 1 = 0 := by
      simp [adCoboundary3, conjAct, u02, transvection3, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hrhs0] at hentry
    revert hentry
    decide
  exact ⟨hnot_triv0, hnot_cob, fun had0 ↦ hnot_cob (had0 _ unipGroupMod7_invariants_and_cocycle.2)⟩

end NumberTheory.GaloisDeformation.IrredCoinvZero3
end
