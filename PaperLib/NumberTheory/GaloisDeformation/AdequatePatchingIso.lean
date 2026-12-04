module

public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupScheme
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.Tactic

/-!
# Thorne Adequacy, Diamond Power-Series Augmentation, and Patching Isomorphisms

This module develops Jack Thorne's adequacy criterion for finite subgroups of general linear groups
and the Taylor-Wiles-Kisin coinvariant patching isomorphism yielding `(R_univ)_red ≃+* T` and
minimal automorphy lifting.

## Mathematical overview

1. **Coprime degree, trace-free projection, and trace-pairing nondegeneracy**: Under `2 * (n + 1) <
   l` (`2 ≤ n`), we prove `Nat.Coprime l n`, construct `traceFreeProj`, establish `IsCompl
   (scalarSubmodule n k) (traceZeroSubmodule n k)`, and prove trace-pairing nondegeneracy.
2. **Schur centralizer rigidity, Maschke 1-cocycles, and Thorne adequacy**: Full spanning forces
   scalar centralizers, coprime group order forces `H¹(G, ad ρ) = 0`, and `spechtRep n (ZMod l)`
   satisfies `ThorneAdequacy` for all `2 ≤ n` and `l > 2 * (n + 1)`.
3. **Diamond power-series algebra and Taylor-Wiles packets**: Over `MvPowerSeries (Fin q) R`, we
   identify `diamondAugIdeal q R = Ideal.span (Set.range MvPowerSeries.X)`, build
   `diamondAugQuotEquiv`, and formalize `TaylorWilesPrimePacket` congruence and Selmer annihilation.
4. **Coinvariant specialization, reduced `R = T`, and minimal automorphy lifting**: For
   `PatchedHeckeTower`, we build `patchedCoinvariantEquiv` and `univRedEquivHecke` and prove unique
   factorization `∃! g : THecke →+* E, g.comp f = lam` into any reduced commutative ring `E`.
5. **Ground realizations and sharpness**: Certified over `GL_2(ZMod 7)`, `GL_3(ZMod 11)`, `ℤ`, and
   `DualNumber ℚ → ℚ`, with sharpness in characteristic `2`, reducible upper-triangular matrices,
   and `ℚ × ℚ →+* ℚ`.

## References

* L. Clozel, M. Harris, and R. Taylor, Automorphy for some l-adic lifts of automorphic mod l
  Galois representations, 2008, Theorem 3.5.1.
* J. Thorne, On the automorphy of l-adic Galois representations with small residual image, 2012,
  Definition 2.3 and Theorem 7.1.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.AdequatePatchingIso

universe u v w

/-! ### Section 1: Coprime Degree, Trace-Free Projection, and Trace-Pairing Nondegeneracy -/

/-- Scoped primality fact for `2`, enabling `Field (ZMod 2)` in characteristic-two sharpness. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Scoped primality fact for `7`, enabling `Field (ZMod 7)` in rank-two adequacy certifications. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped primality fact for `11`, enabling `Field (ZMod 11)` in rank-three certifications. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Thorne's prime bound `2 * (n + 1) < l` (`2 ≤ n`) strictly forces `Nat.Coprime l n`. -/
theorem enforce_thorne_adequacy_coprime_degree {l n : ℕ} [Fact l.Prime]
    (hn : 2 ≤ n) (hl : 2 * (n + 1) < l) : Nat.Coprime l n := by
  rw [(Fact.out : Nat.Prime l).coprime_iff_not_dvd]
  intro hdvd
  have hle : l ≤ n := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Under Thorne's bound `2 * (n + 1) < l`, `n` casts to a nonzero element of `ZMod l`. -/
theorem degree_cast_ne_zero_of_thorne_bound {l n : ℕ} [Fact l.Prime] (hn : 2 ≤ n)
    (hl : 2 * (n + 1) < l) : (n : ZMod l) ≠ 0 := by
  intro hzero
  have hdvd : l ∣ n := (ZMod.natCast_eq_zero_iff n l).mp hzero
  have hcop : Nat.Coprime l n := enforce_thorne_adequacy_coprime_degree hn hl
  exact (Fact.out : Nat.Prime l).ne_one (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd)

/-- Under Thorne's bound `2 * (n + 1) < l`, `(n + 1)!` casts to a nonzero element of `ZMod l`. -/
theorem factorial_cast_ne_zero_of_thorne_bound {l n : ℕ} [Fact l.Prime]
    (hl : 2 * (n + 1) < l) : ((n + 1).factorial : ZMod l) ≠ 0 := by
  have hprime : Nat.Prime l := Fact.out
  have hndvd : ∀ m : ℕ, m < l → ¬(l ∣ m.factorial) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ hprime.not_dvd_one
    | succ m ih =>
      intro hlt hdvd
      rcases hprime.dvd_mul.mp (Nat.factorial_succ m ▸ hdvd) with hm1 | hfac
      · have hle : l ≤ m + 1 := Nat.le_of_dvd (by omega) hm1
        omega
      · exact ih (by omega) hfac
  exact fun h0 ↦ hndvd (n + 1) (by omega) ((ZMod.natCast_eq_zero_iff (n + 1).factorial l).mp h0)

/-- Under Thorne's bound `2 * (n + 1) < l`, `n + 1` casts to a nonzero element in `ZMod l`. -/
theorem succ_cast_ne_zero_of_thorne_bound {l n : ℕ} [Fact l.Prime]
    (hl : 2 * (n + 1) < l) : ((n + 1 : ℕ) : ZMod l) ≠ 0 := by
  intro hzero
  have hle : l ≤ n + 1 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n + 1) l).mp hzero)
  omega

/-- The `k`-submodule `sl_n(k)` of `n × n` matrices with vanishing trace. -/
def traceZeroSubmodule (n : ℕ) (k : Type*) [Field k] : Submodule k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)

/-- The `k`-submodule of scalar matrices `k · I_n` inside `Matrix (Fin n) (Fin n) k`. -/
def scalarSubmodule (n : ℕ) (k : Type*) [Field k] : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k {(1 : Matrix (Fin n) (Fin n) k)}

/-- Unit-guarded trace-free `k`-linear projector `X ↦ X - (n⁻¹ * tr(X)) • I_n` for `(n : k) ≠ 0`. -/
def traceFreeProj (n : ℕ) (k : Type*) [Field k] (hn : (n : k) ≠ 0) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X := X - ((Units.mk0 (n : k) hn).inv * Matrix.trace X) • (1 : Matrix (Fin n) (Fin n) k)
  map_add' X Y := by
    ext i j
    simp [Matrix.trace_add]
    ring
  map_smul' c X := by
    ext i j
    simp [Matrix.trace_smul]
    ring

section TraceSplitting

variable {n : ℕ} {k : Type*} [Field k]

/-- Membership in `traceZeroSubmodule n k` is equivalent to vanishing matrix trace. -/
@[scoped simp]
theorem mem_traceZeroSubmodule {X : Matrix (Fin n) (Fin n) k} :
    X ∈ traceZeroSubmodule n k ↔ Matrix.trace X = 0 := Iff.rfl

/-- Every matrix commutator `A * B - B * A` lies in `traceZeroSubmodule n k`. -/
theorem commutator_mem_traceZeroSubmodule (A B : Matrix (Fin n) (Fin n) k) :
    A * B - B * A ∈ traceZeroSubmodule n k := by
  rw [mem_traceZeroSubmodule, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Conjugation action `g X g⁻¹` of `g ∈ GL_n(k)` on `Matrix (Fin n) (Fin n) k`. -/
def glConjLinear (g : Matrix.GeneralLinearGroup (Fin n) k) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X := g.val * X * g.inv
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by simp

/-- Evaluation formula for `glConjLinear`. -/
@[scoped simp]
theorem glConjLinear_apply (g : Matrix.GeneralLinearGroup (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) : glConjLinear g X = g.val * X * g.inv := rfl

/-- Conjugation by any `g ∈ GL_n(k)` preserves `traceZeroSubmodule n k`. -/
theorem conj_mem_traceZeroSubmodule (g : Matrix.GeneralLinearGroup (Fin n) k)
    {X : Matrix (Fin n) (Fin n) k} (hX : X ∈ traceZeroSubmodule n k) :
    glConjLinear g X ∈ traceZeroSubmodule n k := by
  rw [mem_traceZeroSubmodule] at hX ⊢
  rw [glConjLinear_apply, Matrix.trace_mul_comm, ← mul_assoc, g.inv_val, one_mul, hX]

/-- Membership in `scalarSubmodule n k` holds if and only if `X = c • 1` for some `c : k`. -/
theorem mem_scalarSubmodule_iff {X : Matrix (Fin n) (Fin n) k} :
    X ∈ scalarSubmodule n k ↔ ∃ c : k, c • (1 : Matrix (Fin n) (Fin n) k) = X :=
  Submodule.mem_span_singleton

/-- Every scalar multiple `c • 1` belongs to `scalarSubmodule n k`. -/
theorem smul_one_mem_scalarSubmodule (c : k) :
    c • (1 : Matrix (Fin n) (Fin n) k) ∈ scalarSubmodule n k :=
  Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- Every image `traceFreeProj n k hn X` lies in `traceZeroSubmodule n k`. -/
theorem traceFreeProj_mem_traceZero (hn : (n : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    traceFreeProj n k hn X ∈ traceZeroSubmodule n k := by
  rw [mem_traceZeroSubmodule]
  change Matrix.trace (X - ((Units.mk0 (n : k) hn).inv * Matrix.trace X) •
      (1 : Matrix (Fin n) (Fin n) k)) = 0
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hmul : (Units.mk0 (n : k) hn).inv * (n : k) = 1 := (Units.mk0 (n : k) hn).inv_val
  linear_combination -Matrix.trace X * hmul

/-- `traceFreeProj` acts as the identity on `traceZeroSubmodule n k`. -/
theorem traceFreeProj_eq_self_of_mem_traceZero (hn : (n : k) ≠ 0) {X : Matrix (Fin n) (Fin n) k}
    (hX : X ∈ traceZeroSubmodule n k) : traceFreeProj n k hn X = X := by
  change X - ((Units.mk0 (n : k) hn).inv * Matrix.trace X) • 1 = X
  rw [mem_traceZeroSubmodule.mp hX, mul_zero, zero_smul, sub_zero]

/-- `traceFreeProj` is an idempotent linear projection on `Matrix (Fin n) (Fin n) k`. -/
@[scoped simp]
theorem traceFreeProj_idem (hn : (n : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    traceFreeProj n k hn (traceFreeProj n k hn X) = traceFreeProj n k hn X :=
  traceFreeProj_eq_self_of_mem_traceZero hn (traceFreeProj_mem_traceZero hn X)

/-- `traceFreeProj` annihilates scalar matrices `c • 1`. -/
@[scoped simp]
theorem traceFreeProj_smul_one (hn : (n : k) ≠ 0) (c : k) :
    traceFreeProj n k hn (c • (1 : Matrix (Fin n) (Fin n) k)) = 0 := by
  change c • (1 : Matrix (Fin n) (Fin n) k) -
      ((Units.mk0 (n : k) hn).inv * Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) k))) • 1 = 0
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hmul : (Units.mk0 (n : k) hn).inv * (n : k) = 1 := (Units.mk0 (n : k) hn).inv_val
  have hcoeff : (Units.mk0 (n : k) hn).inv * (c * (n : k)) = c := by linear_combination c * hmul
  rw [hcoeff, sub_self]

/-- Additive decomposition of any matrix `X` into its scalar trace part and `traceFreeProj`. -/
theorem eq_scalar_add_traceFreeProj (hn : (n : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    X = ((Units.mk0 (n : k) hn).inv * Matrix.trace X) • (1 : Matrix (Fin n) (Fin n) k) +
      traceFreeProj n k hn X := by
  change X = ((Units.mk0 (n : k) hn).inv * Matrix.trace X) • 1 +
      (X - ((Units.mk0 (n : k) hn).inv * Matrix.trace X) • 1)
  rw [add_sub_cancel]

/-- Scalar and trace-zero matrices form complementary submodules whenever `(n : k) ≠ 0`. -/
theorem isCompl_scalar_traceZero (hn : (n : k) ≠ 0) :
    IsCompl (scalarSubmodule n k) (traceZeroSubmodule n k) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro X hX
    rcases Submodule.mem_inf.mp hX with ⟨hscal, htr⟩
    rcases mem_scalarSubmodule_iff.mp hscal with ⟨c, rfl⟩
    rw [mem_traceZeroSubmodule, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul] at htr
    rw [(mul_eq_zero.mp htr).resolve_right hn, zero_smul, Submodule.mem_bot]
  · rw [eq_top_iff]
    intro X _
    rw [eq_scalar_add_traceFreeProj hn X]
    exact Submodule.add_mem_sup (smul_one_mem_scalarSubmodule _) (traceFreeProj_mem_traceZero hn X)

private theorem entry_mul_single_left (Z : Matrix (Fin n) (Fin n) k) (i j r s : Fin n) :
    (Matrix.single i j (1 : k) * Z) r s = if r = i then Z j s else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hri : i = r
    · subst hri
      simp
    · have hir : ¬(r = i) := fun h ↦ hri h.symm
      simp [hri, hir]
  · intro m _ hmj
    have hjm : ¬(j = m) := fun h ↦ hmj h.symm
    simp [hjm]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

private theorem entry_mul_single_right (Z : Matrix (Fin n) (Fin n) k) (i j r s : Fin n) :
    (Z * Matrix.single i j (1 : k)) r s = if s = j then Z r i else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hsj : j = s
    · subst hsj
      simp
    · have hjs : ¬(s = j) := fun h ↦ hsj h.symm
      simp [hsj, hjs]
  · intro m _ hmi
    have him : ¬(i = m) := fun h ↦ hmi h.symm
    simp [him]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Trace of `X * Matrix.single j i 1` extracts the `(i, j)` matrix entry `X i j`. -/
theorem trace_mul_single_one (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    Matrix.trace (X * Matrix.single j i (1 : k)) = X i j := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, entry_mul_single_right]
  simp

/-- Full-matrix trace-pairing nondegeneracy: if `tr(X * Y) = 0` for all `Y`, then `X = 0`. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {X : Matrix (Fin n) (Fin n) k}
    (hX : ∀ Y : Matrix (Fin n) (Fin n) k, Matrix.trace (X * Y) = 0) : X = 0 := by
  ext i j
  rw [← trace_mul_single_one X i j]
  exact hX (Matrix.single j i 1)

/-- Restricted trace-pairing nondegeneracy on `traceZeroSubmodule n k` when `(n : k) ≠ 0`. -/
theorem eq_zero_of_traceZero_forall_trace_mul (hn : (n : k) ≠ 0) {X : Matrix (Fin n) (Fin n) k}
    (hX : X ∈ traceZeroSubmodule n k)
    (horth : ∀ Y ∈ traceZeroSubmodule n k, Matrix.trace (X * Y) = 0) : X = 0 := by
  apply eq_zero_of_forall_trace_mul_eq_zero
  intro Z
  rw [eq_scalar_add_traceFreeProj hn Z, mul_add, Matrix.trace_add]
  have hscal : Matrix.trace (X * (((Units.mk0 (n : k) hn).inv * Matrix.trace Z) • 1)) = 0 := by
    rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, mem_traceZeroSubmodule.mp hX, smul_zero]
  rw [hscal, horth (traceFreeProj n k hn Z) (traceFreeProj_mem_traceZero hn Z), add_zero]

end TraceSplitting

/-! ### Section 2: Schur Centralizer Rigidity, Maschke 1-Cocycles, and Thorne Adequacy -/

section CentralizerAndAdequacy

variable {G : Type*} [Group G] {n : ℕ} {k : Type*} [Field k]

/-- The `k`-submodule of matrices commuting with every element of a subset `S`. -/
def matrixCentralizer (S : Set (Matrix (Fin n) (Fin n) k)) :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {Z | ∀ A ∈ S, A * Z = Z * A}
  add_mem' {Z₁ Z₂} h₁ h₂ A hA := by rw [mul_add, add_mul, h₁ A hA, h₂ A hA]
  zero_mem' A _ := by rw [mul_zero, zero_mul]
  smul_mem' c {Z} hZ A hA := by rw [Matrix.mul_smul, Matrix.smul_mul, hZ A hA]

/-- Membership characterization for `matrixCentralizer S`. -/
@[scoped simp]
theorem mem_matrixCentralizer {S : Set (Matrix (Fin n) (Fin n) k)} {Z : Matrix (Fin n) (Fin n) k} :
    Z ∈ matrixCentralizer S ↔ ∀ A ∈ S, A * Z = Z * A := Iff.rfl

/-- Any `Z ∈ matrixCentralizer S` commutes with every matrix in `Submodule.span k S`. -/
theorem commutes_of_mem_span {S : Set (Matrix (Fin n) (Fin n) k)} {Z : Matrix (Fin n) (Fin n) k}
    (hZ : Z ∈ matrixCentralizer S) {B : Matrix (Fin n) (Fin n) k}
    (hB : B ∈ Submodule.span k S) : B * Z = Z * B := by
  induction hB using Submodule.span_induction with
  | mem x hx => exact hZ x hx
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ ihx ihy => rw [add_mul, mul_add, ihx, ihy]
  | smul c x _ ihx => rw [Matrix.smul_mul, Matrix.mul_smul, ihx]

/-- Schur centralizer rigidity: if `S` spans `Matrix (Fin n) (Fin n) k` (`2 ≤ n`), every matrix `Z`
commuting with `S` equals `Z ⟨0, _⟩ ⟨0, _⟩ • 1`. -/
theorem centralizer_eq_scalars_of_span_top (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) k)}
    (hspan : Submodule.span k S = ⊤) {Z : Matrix (Fin n) (Fin n) k}
    (hZ : Z ∈ matrixCentralizer S) :
    Z = Z ⟨0, by omega⟩ ⟨0, by omega⟩ • (1 : Matrix (Fin n) (Fin n) k) := by
  have hcomm : ∀ i j : Fin n,
      Matrix.single i j (1 : k) * Z = Z * Matrix.single i j (1 : k) :=
    fun i j ↦ commutes_of_mem_span hZ (hspan ▸ Submodule.mem_top)
  let i₀ : Fin n := ⟨0, by omega⟩
  ext r s
  by_cases hrs : r = s
  · subst hrs
    have heq := congr_fun (congr_fun (hcomm r i₀) r) i₀
    rw [entry_mul_single_left, entry_mul_single_right] at heq
    simp only [↓reduceIte] at heq
    change Z r r = (Z i₀ i₀ • (1 : Matrix (Fin n) (Fin n) k)) r r
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, heq]
  · have heq := congr_fun (congr_fun (hcomm r r) r) s
    rw [entry_mul_single_left, entry_mul_single_right] at heq
    have hsr : ¬(s = r) := fun h ↦ hrs h.symm
    simp only [↓reduceIte, hsr] at heq
    rw [Matrix.smul_apply, Matrix.one_apply_ne hrs, smul_zero, heq]

/-- Submodule form of Schur centralizer rigidity: `matrixCentralizer S = scalarSubmodule n k`. -/
theorem centralizer_submod_eq_scalars (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) k)}
    (hspan : Submodule.span k S = ⊤) : matrixCentralizer S = scalarSubmodule n k := by
  apply le_antisymm
  · intro Z hZ
    rw [centralizer_eq_scalars_of_span_top hn hspan hZ]
    exact smul_one_mem_scalarSubmodule _
  · intro Z hZ
    rcases mem_scalarSubmodule_iff.mp hZ with ⟨c, rfl⟩
    refine mem_matrixCentralizer.mpr fun A _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

/-- The matrix subset traced out by a group representation `ρ : G →* GL_n(k)`. -/
def repMatrixImage (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k) :
    Set (Matrix (Fin n) (Fin n) k) :=
  Set.range (fun g : G ↦ (ρ g).val)

/-- Inhomogeneous adjoint 1-cocycle condition `c(g * h) = c(g) + ρ(g) c(h) ρ(g)⁻¹`. -/
def IsAdjointCocycle (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (c : G → Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ g h : G, c (g * h) = c g + glConjLinear (ρ g) (c h)

/-- Inhomogeneous adjoint 1-coboundary condition `c(g) = ρ(g) Y ρ(g)⁻¹ - Y`. -/
def IsAdjointCoboundary (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    (c : G → Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ Y : Matrix (Fin n) (Fin n) k, ∀ g : G, c g = glConjLinear (ρ g) Y - Y

/-- Every inhomogeneous adjoint 1-coboundary is an adjoint 1-cocycle. -/
theorem isAdjointCocycle_of_coboundary (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k)
    {c : G → Matrix (Fin n) (Fin n) k} (hc : IsAdjointCoboundary ρ c) :
    IsAdjointCocycle ρ c := by
  rcases hc with ⟨Y, hY⟩
  intro g h
  rw [hY (g * h), hY g, hY h, LinearMap.map_sub]
  have hcomp : glConjLinear (ρ (g * h)) Y = glConjLinear (ρ g) (glConjLinear (ρ h) Y) := by
    simp only [map_mul, glConjLinear_apply, Units.val_mul]
    change (ρ g).val * (ρ h).val * Y * ((ρ g * ρ h)⁻¹).val =
      (ρ g).val * ((ρ h).val * Y * ((ρ h)⁻¹).val) * ((ρ g)⁻¹).val
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]
  rw [hcomp]
  abel

/-- Vanishing of the first adjoint cohomology group `H¹(G, ad ρ) = 0`. -/
def HasVanishingAdjointH1 (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k) : Prop :=
  ∀ c : G → Matrix (Fin n) (Fin n) k, IsAdjointCocycle ρ c → IsAdjointCoboundary ρ c

/-- Maschke averaging coboundary witness: when `(Fintype.card G : k) ≠ 0`, any adjoint 1-cocycle `c`
is an adjoint 1-coboundary. -/
theorem cocycle_isCoboundary_of_card_ne_zero [Fintype G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k) (hcard : (Fintype.card G : k) ≠ 0)
    {c : G → Matrix (Fin n) (Fin n) k} (hc : IsAdjointCocycle ρ c) :
    IsAdjointCoboundary ρ c := by
  let u : kˣ := Units.mk0 (Fintype.card G : k) hcard
  refine ⟨-((u⁻¹ : kˣ) : k) • ∑ h : G, c h, ?_⟩
  intro g
  rw [neg_smul, LinearMap.map_neg, LinearMap.map_smul, map_sum]
  have hconj : ∀ h : G, glConjLinear (ρ g) (c h) = c (g * h) - c g :=
    fun h ↦ eq_sub_of_add_eq' (hc g h).symm
  simp_rw [hconj, Finset.sum_sub_distrib]
  have hperm : (∑ h : G, c (g * h)) = ∑ x : G, c x := Equiv.sum_comp (Equiv.mulLeft g) c
  have hmul : ((u⁻¹ : kˣ) : k) * (Fintype.card G : k) = 1 := Units.inv_mul u
  rw [hperm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_sub, ← mul_smul,
    hmul, one_smul]
  abel

/-- Vanishing of `H¹(G, ad ρ)` for finite groups of order invertible in `k`. -/
theorem vanishingAdjointH1_of_card_ne_zero [Fintype G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k) (hcard : (Fintype.card G : k) ≠ 0) :
    HasVanishingAdjointH1 ρ :=
  fun _ hc ↦ cocycle_isCoboundary_of_card_ne_zero ρ hcard hc

/-- Jack Thorne's adequacy predicate (Definition 2.3) for `ρ : G →* GL_n(k)` of degree `2 ≤ n`:
vanishing adjoint `H¹`, invertible degree `(n : k) ≠ 0`, and full matrix-algebra spanning. -/
def ThorneAdequacy (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k) : Prop :=
  2 ≤ n ∧ HasVanishingAdjointH1 ρ ∧ ((n : k) ≠ 0 ∧ Submodule.span k (repMatrixImage ρ) = ⊤)

/-- Any representation satisfying `ThorneAdequacy ρ` enjoys both direct-sum trace splitting and
scalar centralizer rigidity. -/
theorem thorneAdequacy_compl_and_centralizer {ρ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    (hρ : ThorneAdequacy ρ) :
    IsCompl (scalarSubmodule n k) (traceZeroSubmodule n k) ∧
      matrixCentralizer (repMatrixImage ρ) = scalarSubmodule n k :=
  ⟨isCompl_scalar_traceZero hρ.2.2.1, centralizer_submod_eq_scalars hρ.1 hρ.2.2.2⟩

end CentralizerAndAdequacy

/-- The `n × n` matrix of `σ ∈ S_{n+1}` in the standard Specht representation on `k^{n+1}`. -/
def spechtMatrix (n : ℕ) (k : Type*) [Field k] (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin n) (Fin n) k :=
  fun i j ↦
    (if σ j.castSucc = i.castSucc then 1 else 0) - (if σ (Fin.last n) = i.castSucc then 1 else 0)

/-- The identity permutation maps to `1` in `spechtMatrix`. -/
@[scoped simp]
theorem spechtMatrix_one (n : ℕ) (k : Type*) [Field k] : spechtMatrix n k 1 = 1 := by
  ext i j
  change (if j.castSucc = i.castSucc then (1 : k) else 0) -
      (if Fin.last n = i.castSucc then 1 else 0) = (1 : Matrix (Fin n) (Fin n) k) i j
  have hlast : ¬(Fin.last n = i.castSucc) := (Fin.castSucc_lt_last i).ne.symm
  by_cases hij : i = j
  · subst hij
    simp [hlast]
  · have hji : ¬(j = i) := fun h ↦ hij h.symm
    simp [hlast, hij, hji, Fin.castSucc_inj]

/-- Multiplicativity of `spechtMatrix` across `Equiv.Perm (Fin (n + 1))`. -/
theorem spechtMatrix_mul (n : ℕ) (k : Type*) [Field k] (σ τ : Equiv.Perm (Fin (n + 1))) :
    spechtMatrix n k (σ * τ) = spechtMatrix n k σ * spechtMatrix n k τ := by
  ext i j
  rw [Matrix.mul_apply]
  let extE (π : Equiv.Perm (Fin (n + 1))) (u v : Fin (n + 1)) : k :=
    (if π v = u then 1 else 0) - (if π (Fin.last n) = u then 1 else 0)
  have hlast : extE σ i.castSucc (Fin.last n) * extE τ (Fin.last n) j.castSucc = 0 := by
    dsimp [extE]
    rw [sub_self, zero_mul]
  have hsum : (∑ m : Fin n, spechtMatrix n k σ i m * spechtMatrix n k τ m j) =
      ∑ v : Fin (n + 1), extE σ i.castSucc v * extE τ v j.castSucc := by
    rw [Fin.sum_univ_castSucc, hlast, add_zero]
    rfl
  rw [hsum]
  dsimp only [extE]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ v : Fin (n + 1), ((if σ v = i.castSucc then (1 : k) else 0) -
        (if σ (Fin.last n) = i.castSucc then 1 else 0)) * (if τ j.castSucc = v then 1 else 0)) =
      (if σ (τ j.castSucc) = i.castSucc then 1 else 0) -
        (if σ (Fin.last n) = i.castSucc then 1 else 0) := by simp [mul_ite]
  have h2 : (∑ v : Fin (n + 1), ((if σ v = i.castSucc then (1 : k) else 0) -
        (if σ (Fin.last n) = i.castSucc then 1 else 0)) * (if τ (Fin.last n) = v then 1 else 0)) =
      (if σ (τ (Fin.last n)) = i.castSucc then 1 else 0) -
        (if σ (Fin.last n) = i.castSucc then 1 else 0) := by simp [mul_ite]
  rw [h1, h2]
  change (if σ (τ j.castSucc) = i.castSucc then (1 : k) else 0) -
      (if σ (τ (Fin.last n)) = i.castSucc then 1 else 0) = _ - _
  abel

/-- The standard `n`-dimensional Specht representation `S_{n+1} →* GL_n(k)`. -/
def spechtRep (n : ℕ) (k : Type*) [Field k] :
    Equiv.Perm (Fin (n + 1)) →* Matrix.GeneralLinearGroup (Fin n) k where
  toFun σ := { val := spechtMatrix n k σ, inv := spechtMatrix n k σ.symm
               val_inv := by rw [← spechtMatrix_mul, ← Equiv.Perm.inv_def, mul_inv_cancel,
                 spechtMatrix_one]
               inv_val := by rw [← spechtMatrix_mul, ← Equiv.Perm.inv_def, inv_mul_cancel,
                 spechtMatrix_one] }
  map_one' := Units.ext (spechtMatrix_one n k)
  map_mul' σ τ := Units.ext (spechtMatrix_mul n k σ τ)

private theorem one_sub_specht_swap_last {n : ℕ} {k : Type*} [Field k] (i : Fin n) :
    (1 : Matrix (Fin n) (Fin n) k) - spechtMatrix n k (Equiv.swap i.castSucc (Fin.last n)) =
      Matrix.single i i 1 + ∑ m : Fin n, Matrix.single i m 1 := by
  ext r s
  rw [Matrix.sub_apply, Matrix.one_apply, spechtMatrix,
    Equiv.swap_apply_right i.castSucc (Fin.last n), Matrix.add_apply, Matrix.single_apply,
    Matrix.sum_apply]
  have hsum : (∑ m : Fin n, Matrix.single i m (1 : k) r s) = if i = r then 1 else 0 := by
    rw [Finset.sum_eq_single s]
    · simp [Matrix.single_apply]
    · exact fun m _ hms ↦ by simp [hms]
    · exact fun hs ↦ False.elim (hs (Finset.mem_univ s))
  rw [hsum]
  by_cases hsi : s = i
  · subst hsi
    rw [Equiv.swap_apply_left]
    have hlast : ¬(Fin.last n = r.castSucc) := (Fin.castSucc_lt_last r).ne.symm
    by_cases hrs : s = r
    · subst hrs
      simp [hlast]
    · have hsr : ¬(r = s) := Ne.symm hrs
      simp [hlast, hrs, hsr, Fin.castSucc_inj]
  · have his : ¬(i = s) := Ne.symm hsi
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.castSucc_inj] using hsi)
      (Fin.castSucc_lt_last s).ne]
    by_cases hrs : r = s
    · subst hrs
      simp [his, Fin.castSucc_inj]
    · have hsr : ¬(s = r) := Ne.symm hrs
      simp [his, hrs, hsr, Fin.castSucc_inj]

private theorem single_mul_specht_swap {n : ℕ} {k : Type*} [Field k] (i j m : Fin n) :
    Matrix.single i j (1 : k) * spechtMatrix n k (Equiv.swap i.castSucc m.castSucc) =
      Matrix.single i (Equiv.swap i m j) 1 := by
  ext r s
  rw [entry_mul_single_left]
  have hswap_last : Equiv.swap i.castSucc m.castSucc (Fin.last n) = Fin.last n :=
    Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne.symm (Fin.castSucc_lt_last m).ne.symm
  have hswap_cast : Equiv.swap i.castSucc m.castSucc s.castSucc = (Equiv.swap i m s).castSucc := by
    by_cases hsi : s = i
    · subst hsi
      simp
    · by_cases hsm : s = m
      · subst hsm
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne hsi hsm, Equiv.swap_apply_of_ne_of_ne]
        · simpa [Fin.castSucc_inj] using hsi
        · simpa [Fin.castSucc_inj] using hsm
  dsimp only [spechtMatrix]
  rw [hswap_last, hswap_cast, Matrix.single_apply]
  have hne_last : ¬(Fin.last n = j.castSucc) := (Fin.castSucc_lt_last j).ne.symm
  by_cases hri : r = i
  · subst hri
    by_cases hcond : Equiv.swap r m j = s
    · have hcond' : Equiv.swap r m s = j := by rw [← hcond, Equiv.swap_apply_self]
      simp [hne_last, hcond, hcond']
    · have hcond' : ¬(Equiv.swap r m s = j) := fun h ↦ hcond (by rw [← h, Equiv.swap_apply_self])
      simp [hne_last, hcond, hcond', Fin.castSucc_inj]
  · have hir : ¬(i = r) := Ne.symm hri
    simp [hri, hir]

/-- Whenever `((n + 1 : ℕ) : k) ≠ 0`, `spechtRep n k` spans `Matrix (Fin n) (Fin n) k`. -/
theorem span_spechtRep_eq_top {n : ℕ} {k : Type*} [Field k] (hsucc : ((n + 1 : ℕ) : k) ≠ 0) :
    Submodule.span k (repMatrixImage (spechtRep n k)) = ⊤ := by
  rw [eq_top_iff]
  let S := Submodule.span k (repMatrixImage (spechtRep n k))
  have himg_mem : ∀ σ : Equiv.Perm (Fin (n + 1)), spechtMatrix n k σ ∈ S :=
    fun σ ↦ Submodule.subset_span ⟨σ, rfl⟩
  have hmul_mem : ∀ {A : Matrix (Fin n) (Fin n) k}, A ∈ S →
      ∀ σ : Equiv.Perm (Fin (n + 1)), A * spechtMatrix n k σ ∈ S := by
    intro A hA σ
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨τ, rfl⟩
      exact spechtMatrix_mul n k τ σ ▸ himg_mem (τ * σ)
    | zero => exact (zero_mul (spechtMatrix n k σ)).symm ▸ Submodule.zero_mem S
    | add x y _ _ ihx ihy => exact (add_mul x y _).symm ▸ Submodule.add_mem S ihx ihy
    | smul c x _ ihx => exact (Matrix.smul_mul c x _).symm ▸ Submodule.smul_mem S c ihx
  have hone_mem : (1 : Matrix (Fin n) (Fin n) k) ∈ S := spechtMatrix_one n k ▸ himg_mem 1
  have hsingle_mem : ∀ i j : Fin n, Matrix.single i j (1 : k) ∈ S := by
    intro i j
    let R_i : Matrix (Fin n) (Fin n) k :=
      1 - spechtMatrix n k (Equiv.swap i.castSucc (Fin.last n))
    have hRi_mem : R_i ∈ S := Submodule.sub_mem S hone_mem (himg_mem _)
    have hdiff_mem : ∀ m : Fin n, Matrix.single i i (1 : k) - Matrix.single i m (1 : k) ∈ S := by
      intro m
      have hmem : R_i - R_i * spechtMatrix n k (Equiv.swap i.castSucc m.castSucc) ∈ S :=
        Submodule.sub_mem S hRi_mem (hmul_mem hRi_mem _)
      have hcalc : R_i - R_i * spechtMatrix n k (Equiv.swap i.castSucc m.castSucc) =
          Matrix.single i i 1 - Matrix.single i m 1 := by
        change (1 - spechtMatrix n k (Equiv.swap i.castSucc (Fin.last n))) -
            (1 - spechtMatrix n k (Equiv.swap i.castSucc (Fin.last n))) *
              spechtMatrix n k (Equiv.swap i.castSucc m.castSucc) = _
        rw [one_sub_specht_swap_last i, add_mul, single_mul_specht_swap, Equiv.swap_apply_left,
          Finset.sum_mul]
        have hsum_perm : (∑ r : Fin n, Matrix.single i r (1 : k) *
              spechtMatrix n k (Equiv.swap i.castSucc m.castSucc)) =
            ∑ r : Fin n, Matrix.single i r (1 : k) := by
          simp_rw [single_mul_specht_swap]
          exact Equiv.sum_comp (Equiv.swap i m) (fun r ↦ Matrix.single i r (1 : k))
        rw [hsum_perm]
        abel
      rwa [← hcalc]
    have hdiag_mem : Matrix.single i i (1 : k) ∈ S := by
      have hsum_mem : R_i + (∑ m : Fin n, (Matrix.single i i 1 - Matrix.single i m 1)) ∈ S :=
        Submodule.add_mem S hRi_mem (Submodule.sum_mem S fun m _ ↦ hdiff_mem m)
      have hsum_eq : R_i + (∑ m : Fin n, (Matrix.single i i 1 - Matrix.single i m 1)) =
          ((n + 1 : ℕ) : k) • Matrix.single i i 1 := by
        change (1 - spechtMatrix n k (Equiv.swap i.castSucc (Fin.last n))) + _ = _
        rw [one_sub_specht_swap_last i, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, Nat.cast_add,
          Nat.cast_one, add_smul, one_smul]
        abel
      let u : kˣ := Units.mk0 ((n + 1 : ℕ) : k) hsucc
      have hunit := Submodule.smul_mem S ((u⁻¹ : kˣ) : k) (hsum_eq ▸ hsum_mem)
      have hmul : ((u⁻¹ : kˣ) : k) * ((n + 1 : ℕ) : k) = 1 := Units.inv_mul u
      rwa [← mul_smul, hmul, one_smul] at hunit
    have heq : Matrix.single i j (1 : k) =
        Matrix.single i i 1 - (Matrix.single i i 1 - Matrix.single i j 1) := by abel
    exact heq ▸ Submodule.sub_mem S hdiag_mem (hdiff_mem j)
  intro X _
  have hX : X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : k) := by
    ext r s
    rw [Matrix.sum_apply, Finset.sum_eq_single r]
    · rw [Matrix.sum_apply, Finset.sum_eq_single s]
      · simp
      · intro j _ hjs
        rw [Matrix.smul_apply, Matrix.single_apply]
        split_ifs with h
        · exact False.elim (hjs h.2)
        · exact smul_zero _
      · exact fun hs ↦ False.elim (hs (Finset.mem_univ s))
    · intro i _ hir
      rw [Matrix.sum_apply, Finset.sum_eq_zero]
      intro j _
      rw [Matrix.smul_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hir h.1)
      · exact smul_zero _
    · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))
  exact hX ▸ Submodule.sum_mem S fun i _ ↦
    Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S (X i j) (hsingle_mem i j)

/-- Uniform Thorne adequacy theorem for `spechtRep n (ZMod l)` over `2 ≤ n` and `l > 2(n + 1)`. -/
theorem thorneAdequacy_spechtRep_of_bound {l n : ℕ} [Fact l.Prime]
    (hn : 2 ≤ n) (hl : 2 * (n + 1) < l) : ThorneAdequacy (spechtRep n (ZMod l)) := by
  refine ⟨hn, ?_, degree_cast_ne_zero_of_thorne_bound hn hl, ?_⟩
  · apply vanishingAdjointH1_of_card_ne_zero
    rw [Fintype.card_perm, Fintype.card_fin]
    exact factorial_cast_ne_zero_of_thorne_bound hl
  · exact span_spechtRep_eq_top (succ_cast_ne_zero_of_thorne_bound hl)

/-! ### Section 3: Concrete Diamond Power-Series Algebra and Taylor-Wiles Prime Packets -/

/-- The diamond augmentation ideal `(y_1, ..., y_q)` inside `MvPowerSeries (Fin q) R`. -/
noncomputable def diamondAugIdeal (q : ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPowerSeries (Fin q) R) :=
  RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin q) R →+* R)

/-- Surjectivity of `MvPowerSeries.constantCoeff` onto `R`. -/
theorem constantCoeff_surjective (q : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (MvPowerSeries.constantCoeff : MvPowerSeries (Fin q) R →+* R) :=
  fun r ↦ ⟨MvPowerSeries.C r, MvPowerSeries.constantCoeff_C r⟩

/-- Canonical quotient isomorphism `(R[[y_1, ..., y_q]] ⧸ diamondAugIdeal q R) ≃+* R`. -/
noncomputable def diamondAugQuotEquiv (q : ℕ) (R : Type*) [CommRing R] :
    (MvPowerSeries (Fin q) R ⧸ diamondAugIdeal q R) ≃+* R :=
  RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective q R)

section DiamondSeriesAPI

variable {q : ℕ} {R : Type*} [CommRing R]

/-- Membership in `diamondAugIdeal q R` holds iff `MvPowerSeries.constantCoeff φ = 0`. -/
@[scoped simp]
theorem mem_diamondAugIdeal {φ : MvPowerSeries (Fin q) R} :
    φ ∈ diamondAugIdeal q R ↔ MvPowerSeries.constantCoeff φ = 0 := Iff.rfl

/-- Every diamond indeterminate `MvPowerSeries.X i` lies in `diamondAugIdeal q R`. -/
theorem variable_mem_diamondAugIdeal (i : Fin q) :
    (MvPowerSeries.X i : MvPowerSeries (Fin q) R) ∈ diamondAugIdeal q R := by
  rw [mem_diamondAugIdeal, MvPowerSeries.constantCoeff_X]

/-- Scalar constants map back to themselves under `MvPowerSeries.constantCoeff`. -/
@[scoped simp]
theorem constantCoeff_scalar_eq (r : R) :
    MvPowerSeries.constantCoeff ((MvPowerSeries.C : R →+* MvPowerSeries (Fin q) R) r) = r :=
  MvPowerSeries.constantCoeff_C r

/-- `diamondAugQuotEquiv` evaluates on residue classes by extracting `constantCoeff`. -/
@[scoped simp]
theorem diamondAugQuotEquiv_mk (φ : MvPowerSeries (Fin q) R) :
    diamondAugQuotEquiv q R (Ideal.Quotient.mk (diamondAugIdeal q R) φ) =
      MvPowerSeries.constantCoeff φ := rfl

/-- The inverse of `diamondAugQuotEquiv` embeds `r : R` as the class of `MvPowerSeries.C r`. -/
@[scoped simp]
theorem diamondAugQuotEquiv_symm_apply (r : R) :
    (diamondAugQuotEquiv q R).symm r =
      Ideal.Quotient.mk (diamondAugIdeal q R) (MvPowerSeries.C r) := by
  apply (diamondAugQuotEquiv q R).injective
  rw [RingEquiv.apply_symm_apply, diamondAugQuotEquiv_mk, MvPowerSeries.constantCoeff_C]

private noncomputable def truncLowVars (s : ℕ) (φ : MvPowerSeries (Fin q) R) :
    MvPowerSeries (Fin q) R :=
  fun m ↦ if ∀ i : Fin q, i.val < s → m i = 0 then MvPowerSeries.coeff m φ else 0

private theorem coeff_truncLowVars (s : ℕ) (φ : MvPowerSeries (Fin q) R) (m : Fin q →₀ ℕ) :
    MvPowerSeries.coeff m (truncLowVars s φ) =
      if ∀ i : Fin q, i.val < s → m i = 0 then MvPowerSeries.coeff m φ else 0 := rfl

/-- Distinctness and nontriviality of diamond variables when `2 ≤ q` and `[Nontrivial R]`. -/
theorem diamond_vars_ne_and_augIdeal_ne_bot [Nontrivial R] (hq : 2 ≤ q) :
    (MvPowerSeries.X (⟨0, by omega⟩ : Fin q) : MvPowerSeries (Fin q) R) ≠
      MvPowerSeries.X (⟨1, by omega⟩ : Fin q) ∧ diamondAugIdeal q R ≠ ⊥ := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hval : (0 : ℕ) = 1 := congr_arg Fin.val ((MvPowerSeries.X_inj (R := R)).mp heq)
    omega
  · intro hbot
    have hmem : (MvPowerSeries.X (⟨0, by omega⟩ : Fin q) : MvPowerSeries (Fin q) R) ∈
        diamondAugIdeal q R := variable_mem_diamondAugIdeal ⟨0, by omega⟩
    rw [hbot, Ideal.mem_bot] at hmem
    have h1 := congr_arg (MvPowerSeries.coeff (Finsupp.single (⟨0, by omega⟩ : Fin q) 1)) hmem
    simp [MvPowerSeries.coeff_X] at h1

end DiamondSeriesAPI

/-- Generator theorem: `diamondAugIdeal q R` equals the ideal spanned by `MvPowerSeries.X`. -/
theorem diamondAugIdeal_eq_span_vars (q : ℕ) (R : Type*) [CommRing R] :
    diamondAugIdeal q R =
      Ideal.span (Set.range (MvPowerSeries.X : Fin q → MvPowerSeries (Fin q) R)) := by
  apply le_antisymm
  · intro φ hφ
    rw [mem_diamondAugIdeal] at hφ
    let J : Ideal (MvPowerSeries (Fin q) R) :=
      Ideal.span (Set.range (MvPowerSeries.X : Fin q → MvPowerSeries (Fin q) R))
    have hstep : ∀ s : ℕ, s ≤ q → φ - truncLowVars s φ ∈ J := by
      intro s hs
      induction s with
      | zero =>
        have h0 : truncLowVars 0 φ = φ := MvPowerSeries.ext fun m ↦ by simp [coeff_truncLowVars]
        rw [h0, sub_self]
        exact Ideal.zero_mem J
      | succ s ih =>
        have hprev : φ - truncLowVars s φ ∈ J := ih (Nat.le_of_lt hs)
        let idx : Fin q := ⟨s, hs⟩
        have hdvd : (MvPowerSeries.X idx : MvPowerSeries (Fin q) R) ∣
            (truncLowVars s φ - truncLowVars (s + 1) φ) := by
          rw [MvPowerSeries.X_dvd_iff]
          intro m hm
          rw [map_sub, coeff_truncLowVars, coeff_truncLowVars]
          have hiff : (∀ i : Fin q, i.val < s → m i = 0) ↔
              (∀ i : Fin q, i.val < s + 1 → m i = 0) := by
            refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact h i hlt
            · have hi_eq : i = idx := Fin.ext heq
              exact hi_eq ▸ hm
          split_ifs with h1 h2 h2
          · exact sub_self _
          · exact False.elim (h2 (hiff.mp h1))
          · exact False.elim (h1 (hiff.mpr h2))
          · exact sub_zero 0
        rcases hdvd with ⟨ψ, hψ⟩
        have hdiff_mem : truncLowVars s φ - truncLowVars (s + 1) φ ∈ J :=
          hψ ▸ Ideal.mul_mem_right ψ J (Ideal.subset_span ⟨idx, rfl⟩)
        have htel : φ - truncLowVars (s + 1) φ =
            (φ - truncLowVars s φ) + (truncLowVars s φ - truncLowVars (s + 1) φ) := by abel
        exact htel ▸ Ideal.add_mem J hprev hdiff_mem
    have hq_zero : truncLowVars q φ = 0 := by
      ext m
      rw [coeff_truncLowVars, map_zero]
      split_ifs with hall
      · have hm0 : m = 0 := Finsupp.ext fun i ↦ hall i i.isLt
        rw [hm0, MvPowerSeries.coeff_zero_eq_constantCoeff, hφ]
      · rfl
    have hmem := hstep q le_rfl
    rwa [hq_zero, sub_zero] at hmem
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact variable_mem_diamondAugIdeal i

/-- Pushing `diamondAugIdeal q R` along `MvPowerSeries.map f` gives `diamondAugIdeal q S`. -/
theorem map_diamondAugIdeal_eq (q : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Ideal.map (MvPowerSeries.map f) (diamondAugIdeal q R) = diamondAugIdeal q S := by
  rw [diamondAugIdeal_eq_span_vars q R, diamondAugIdeal_eq_span_vars q S, Ideal.map_span]
  congr 1
  ext ψ
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (MvPowerSeries.map_X f i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPowerSeries.X i, ⟨i, rfl⟩, MvPowerSeries.map_X f i⟩

/-- Operational data for a Taylor-Wiles auxiliary prime set at congruence level `l ^ N`. -/
structure TaylorWilesPrimePacket (k : Type u) [Field k] where
  /-- Residue characteristic prime `l`. -/
  resPrime : ℕ
  /-- Congruence level exponent `N ≥ 1`. -/
  levelExp : ℕ
  /-- Degree `n ≥ 2` of the residual Galois representation. -/
  degree : ℕ
  /-- Number `q` of Taylor-Wiles auxiliary places. -/
  numPrimes : ℕ
  /-- Number `g` of framed power-series generators in `R_∞`. -/
  galoisGenCount : ℕ
  /-- Norm `q_v = N(v)` at each auxiliary Taylor-Wiles place `v`. -/
  normCard : Fin numPrimes → ℕ
  /-- Residual Frobenius eigenvalues `α_{v, 1}, ..., α_{v, n} ∈ k` at each auxiliary place `v`. -/
  frobEigen : Fin numPrimes → Fin degree → k

section TaylorWilesPacketAPI

variable {k : Type u} [Field k]

/-- Congruence divisibility condition `l ^ N ∣ (q_v - 1)` with explicit guard `2 ≤ q_v`. -/
def HasTaylorWilesCongruence (P : TaylorWilesPrimePacket k) : Prop :=
  Nat.Prime P.resPrime ∧ 1 ≤ P.levelExp ∧
    ∀ v : Fin P.numPrimes, 2 ≤ P.normCard v ∧ P.resPrime ^ P.levelExp ∣ (P.normCard v - 1)

/-- Regularity condition requiring `2 ≤ degree`, `2 ≤ numPrimes`, and distinct Frobenius roots. -/
def HasRegularFrobEigen (P : TaylorWilesPrimePacket k) : Prop :=
  2 ≤ P.degree ∧ 2 ≤ P.numPrimes ∧ ∀ v : Fin P.numPrimes, Function.Injective (P.frobEigen v)

/-- Balanced Taylor-Wiles packet predicate with `g = q`. -/
def IsTaylorWilesPrimePacket (P : TaylorWilesPrimePacket k) : Prop :=
  HasTaylorWilesCongruence P ∧ HasRegularFrobEigen P ∧ P.galoisGenCount = P.numPrimes

/-- Every auxiliary norm `q_v` in a Taylor-Wiles packet satisfies `l ∣ (q_v - 1)` and `l < q_v`. -/
theorem taylorWiles_prime_dvd_and_lt_norm {P : TaylorWilesPrimePacket k}
    (hP : HasTaylorWilesCongruence P) (v : Fin P.numPrimes) :
    2 ≤ P.normCard v ∧ P.resPrime ∣ (P.normCard v - 1) ∧ P.resPrime < P.normCard v := by
  rcases hP with ⟨hprime, hexp, hv⟩
  rcases hv v with ⟨hqv, hdvd⟩
  have hdvd1 : P.resPrime ∣ (P.normCard v - 1) :=
    dvd_trans (dvd_pow_self P.resPrime (by omega)) hdvd
  have hle : P.resPrime ≤ P.normCard v - 1 := Nat.le_of_dvd (by omega) hdvd1
  have hp_ge : 2 ≤ P.resPrime := hprime.two_le
  exact ⟨hqv, hdvd1, by omega⟩

/-- Distinct residual Frobenius eigenvalues at each place have invertible differences in `k`. -/
theorem taylorWiles_frob_diff_isUnit {P : TaylorWilesPrimePacket k} (hP : HasRegularFrobEigen P)
    (v : Fin P.numPrimes) {i j : Fin P.degree} (hij : i ≠ j) :
    IsUnit (P.frobEigen v i - P.frobEigen v j) :=
  Ne.isUnit (sub_ne_zero.mpr fun h ↦ hij (hP.2.2 v h))

/-- Balanced power-series ring equivalence `R[[x_1, ..., x_g]] ≃+* R[[y_1, ..., y_q]]` (`g = q`). -/
noncomputable def balancedDiamondEquiv (R : Type v) [CommRing R]
    {P : TaylorWilesPrimePacket k} (hP : IsTaylorWilesPrimePacket P) :
    MvPowerSeries (Fin P.galoisGenCount) R ≃+* MvPowerSeries (Fin P.numPrimes) R :=
  Eq.rec (motive := fun m _ ↦ MvPowerSeries (Fin P.galoisGenCount) R ≃+* MvPowerSeries (Fin m) R)
    (RingEquiv.refl _) hP.2.2

/-- `balancedDiamondEquiv` preserves constant coefficients of formal power series. -/
theorem balancedDiamondEquiv_constantCoeff (R : Type v) [CommRing R]
    {P : TaylorWilesPrimePacket k} (hP : IsTaylorWilesPrimePacket P)
    (φ : MvPowerSeries (Fin P.galoisGenCount) R) :
    MvPowerSeries.constantCoeff (balancedDiamondEquiv R hP φ) = MvPowerSeries.constantCoeff φ := by
  have hgen : ∀ {a b : ℕ} (hab : a = b) (ψ : MvPowerSeries (Fin a) R),
      MvPowerSeries.constantCoeff
        (Eq.rec (motive := fun m _ ↦ MvPowerSeries (Fin a) R ≃+* MvPowerSeries (Fin m) R)
          (RingEquiv.refl _) hab ψ) = MvPowerSeries.constantCoeff ψ := by
    rintro a _ rfl ψ
    rfl
  exact hgen hP.2.2 φ

end TaylorWilesPacketAPI

/-- Submodule of classes annihilated by a family of local Taylor-Wiles evaluation maps. -/
def auxKilledSelmer {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {q : ℕ}
    (locEval : Fin q → (V →ₗ[k] k)) : Submodule k V where
  carrier := {w : V | ∀ v : Fin q, locEval v w = 0}
  add_mem' ha hb v := by rw [map_add, ha v, hb v, add_zero]
  zero_mem' v := map_zero (locEval v)
  smul_mem' c _ hx v := by rw [map_smul, hx v, smul_zero]

/-- Separating Taylor-Wiles local evaluations annihilate the dual Selmer submodule `W`. -/
theorem dualSelmer_inf_auxKilled_eq_bot {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {q : ℕ} (W : Submodule k V) (locEval : Fin q → (V →ₗ[k] k))
    (hsep : ∀ w ∈ W, (∀ v : Fin q, locEval v w = 0) → w = 0) :
    W ⊓ auxKilledSelmer locEval = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rcases Submodule.mem_inf.mp hw with ⟨hwW, hwK⟩
  rw [hsep w hwW hwK, Submodule.mem_bot]

/-! ### Section 4: Coinvariant Specialization, Reduced `R = T`, and Minimal Automorphy Lifting -/

/-- Commutative-ring homomorphism tower `S_∞ →+* R_∞ →+* R_univ →+* T_Hecke` for ultrapatching. -/
structure PatchedHeckeTower (q : ℕ) (R RInfty RUniv THecke : Type*)
    [CommRing R] [CommRing RInfty] [CommRing RUniv] [CommRing THecke] where
  /-- Diamond power-series structural morphism `S_∞ = R[[y_1, ..., y_q]] →+* R_∞`. -/
  sToRInfty : MvPowerSeries (Fin q) R →+* RInfty
  /-- Patched coinvariant specialization morphism `R_∞ →+* R_univ`. -/
  rInftyToUniv : RInfty →+* RUniv
  /-- Universal deformation-to-Hecke morphism `R_univ →+* T_Hecke`. -/
  univToHecke : RUniv →+* THecke

section PatchedTowerAPI

variable {q : ℕ} {R RInfty RUniv THecke : Type*}
  [CommRing R] [CommRing RInfty] [CommRing RUniv] [CommRing THecke]

/-- Composite ring homomorphism `S_∞ →+* R_univ` through the patched ring `R_∞`. -/
noncomputable def diamondToUniv (T : PatchedHeckeTower q R RInfty RUniv THecke) :
    MvPowerSeries (Fin q) R →+* RUniv := T.rInftyToUniv.comp T.sToRInfty

/-- Predicate asserting that `diamondAugIdeal q R` maps to zero in `RUniv`. -/
def KillsDiamondAugIdeal (T : PatchedHeckeTower q R RInfty RUniv THecke) : Prop :=
  diamondAugIdeal q R ≤ RingHom.ker (diamondToUniv T)

/-- Equivalence between `KillsDiamondAugIdeal T` and pushed-forward kernel containment in `R_∞`. -/
theorem killsDiamondAugIdeal_iff_map_le_ker (T : PatchedHeckeTower q R RInfty RUniv THecke) :
    KillsDiamondAugIdeal T ↔
      Ideal.map T.sToRInfty (diamondAugIdeal q R) ≤ RingHom.ker T.rInftyToUniv := by
  rw [Ideal.map_le_iff_le_comap]
  rfl

/-- Induced quotient homomorphism `(S_∞ ⧸ diamondAugIdeal q R) →+* RUniv`. -/
noncomputable def augQuotToUniv (T : PatchedHeckeTower q R RInfty RUniv THecke)
    (h : KillsDiamondAugIdeal T) : (MvPowerSeries (Fin q) R ⧸ diamondAugIdeal q R) →+* RUniv :=
  Ideal.Quotient.lift (diamondAugIdeal q R) (diamondToUniv T) h

/-- Evaluation of `augQuotToUniv` on residue classes modulo `diamondAugIdeal q R`. -/
@[scoped simp]
theorem augQuotToUniv_mk (T : PatchedHeckeTower q R RInfty RUniv THecke)
    (h : KillsDiamondAugIdeal T) (φ : MvPowerSeries (Fin q) R) :
    augQuotToUniv T h (Ideal.Quotient.mk (diamondAugIdeal q R) φ) = diamondToUniv T φ := rfl

/-- Evaluation of `augQuotToUniv` along `(diamondAugQuotEquiv q R).symm`. -/
theorem augQuotToUniv_symm_scalar (T : PatchedHeckeTower q R RInfty RUniv THecke)
    (h : KillsDiamondAugIdeal T) (r : R) :
    augQuotToUniv T h ((diamondAugQuotEquiv q R).symm r) = diamondToUniv T (MvPowerSeries.C r) := by
  rw [diamondAugQuotEquiv_symm_apply, augQuotToUniv_mk]

/-- Every diamond variable `MvPowerSeries.X i` maps to zero under `diamondToUniv`. -/
theorem diamond_vars_killed_in_univ {T : PatchedHeckeTower q R RInfty RUniv THecke}
    (h : KillsDiamondAugIdeal T) (i : Fin q) : diamondToUniv T (MvPowerSeries.X i) = 0 :=
  h (variable_mem_diamondAugIdeal i)

/-- Coinvariant specialization predicate: `rInftyToUniv` is surjective with kernel equal to
`Ideal.map T.sToRInfty (diamondAugIdeal q R)`. -/
def IsCoinvariantIsoTower (T : PatchedHeckeTower q R RInfty RUniv THecke) : Prop :=
  Function.Surjective T.rInftyToUniv ∧
    RingHom.ker T.rInftyToUniv = Ideal.map T.sToRInfty (diamondAugIdeal q R)

/-- Every `IsCoinvariantIsoTower` kills `diamondAugIdeal q R` in `RUniv`. -/
theorem killsDiamondAugIdeal_of_coinvariant {T : PatchedHeckeTower q R RInfty RUniv THecke}
    (h : IsCoinvariantIsoTower T) : KillsDiamondAugIdeal T := by
  rw [killsDiamondAugIdeal_iff_map_le_ker, h.2]

/-- Explicit Taylor-Wiles-Kisin patching isomorphism `(R_∞ ⧸ (y_1, ..., y_q) R_∞) ≃+* R_univ`. -/
noncomputable def patchedCoinvariantEquiv (T : PatchedHeckeTower q R RInfty RUniv THecke)
    (h : IsCoinvariantIsoTower T) :
    (RInfty ⧸ Ideal.map T.sToRInfty (diamondAugIdeal q R)) ≃+* RUniv :=
  (Ideal.quotEquivOfEq h.2.symm).trans (RingHom.quotientKerEquivOfSurjective h.1)

/-- `patchedCoinvariantEquiv` evaluates on residue classes via `T.rInftyToUniv`. -/
@[scoped simp]
theorem patchedCoinvariantEquiv_mk (T : PatchedHeckeTower q R RInfty RUniv THecke)
    (h : IsCoinvariantIsoTower T) (x : RInfty) :
    patchedCoinvariantEquiv T h
      (Ideal.Quotient.mk (Ideal.map T.sToRInfty (diamondAugIdeal q R)) x) =
      T.rInftyToUniv x := rfl

/-- Inverse evaluation of `patchedCoinvariantEquiv` on `T.rInftyToUniv x`. -/
theorem patchedCoinvariantEquiv_symm_apply (T : PatchedHeckeTower q R RInfty RUniv THecke)
    (h : IsCoinvariantIsoTower T) (x : RInfty) :
    (patchedCoinvariantEquiv T h).symm (T.rInftyToUniv x) =
      Ideal.Quotient.mk (Ideal.map T.sToRInfty (diamondAugIdeal q R)) x :=
  (patchedCoinvariantEquiv T h).injective
    (by rw [RingEquiv.apply_symm_apply, patchedCoinvariantEquiv_mk])

/-- Full patched Hecke tower predicate combining coinvariant presentation of `RUniv`, surjectivity
of `univToHecke`, and nilpotence of `RingHom.ker T.univToHecke`. -/
def IsPatchedHeckeTower (T : PatchedHeckeTower q R RInfty RUniv THecke) : Prop :=
  IsCoinvariantIsoTower T ∧ Function.Surjective T.univToHecke ∧
    RingHom.ker T.univToHecke ≤ nilradical RUniv

end PatchedTowerAPI

section ReducedHeckeAndLifting

variable {RUniv THecke E : Type*} [CommRing RUniv] [CommRing THecke] [CommRing E]

/-- Every element in `RingHom.ker f` is nilpotent whenever `RingHom.ker f ≤ nilradical RUniv`. -/
theorem isNilpotent_of_mem_ker_hecke {f : RUniv →+* THecke}
    (hker : RingHom.ker f ≤ nilradical RUniv) {x : RUniv} (hx : x ∈ RingHom.ker f) :
    IsNilpotent x := mem_nilradical.mp (hker hx)

/-- Every ring homomorphism into a reduced commutative ring `E` annihilates `nilradical RUniv`. -/
theorem nilradical_le_ker_of_isReduced [IsReduced E] (lam : RUniv →+* E) :
    nilradical RUniv ≤ RingHom.ker lam :=
  fun _ hx ↦ let ⟨m, hm⟩ := mem_nilradical.mp hx
    RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨m, by rw [← map_pow, hm, map_zero]⟩)

/-- Exact kernel-nilradical identification onto reduced `THecke`. -/
theorem ker_eq_nilradical_of_le_of_isReduced [IsReduced THecke] {f : RUniv →+* THecke}
    (hker : RingHom.ker f ≤ nilradical RUniv) : RingHom.ker f = nilradical RUniv :=
  le_antisymm hker (nilradical_le_ker_of_isReduced f)

/-- Canonical reduced `R = T` ring isomorphism `(RUniv ⧸ nilradical RUniv) ≃+* THecke`. -/
noncomputable def univRedEquivHecke [IsReduced THecke] (f : RUniv →+* THecke)
    (hsurj : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical RUniv) :
    (RUniv ⧸ nilradical RUniv) ≃+* THecke :=
  (Ideal.quotEquivOfEq (ker_eq_nilradical_of_le_of_isReduced hker).symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Evaluation of `univRedEquivHecke` on residue classes modulo `nilradical RUniv`. -/
@[scoped simp]
theorem univRedEquivHecke_mk [IsReduced THecke] (f : RUniv →+* THecke)
    (hsurj : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical RUniv) (x : RUniv) :
    univRedEquivHecke f hsurj hker (Ideal.Quotient.mk (nilradical RUniv) x) = f x := rfl

/-- Inverse evaluation of `univRedEquivHecke` on `f x`. -/
theorem univRedEquivHecke_symm_apply [IsReduced THecke] (f : RUniv →+* THecke)
    (hsurj : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical RUniv) (x : RUniv) :
    (univRedEquivHecke f hsurj hker).symm (f x) = Ideal.Quotient.mk (nilradical RUniv) x :=
  (univRedEquivHecke f hsurj hker).injective
    (by rw [RingEquiv.apply_symm_apply, univRedEquivHecke_mk])

/-- Unquotiented `R ≃+* T` isomorphism when `RUniv` itself is reduced (`[IsReduced RUniv]`). -/
noncomputable def univEquivHeckeOfReduced [IsReduced RUniv] [IsReduced THecke]
    (f : RUniv →+* THecke) (hsurj : Function.Surjective f)
    (hker : RingHom.ker f ≤ nilradical RUniv) : RUniv ≃+* THecke := by
  have hbot : RingHom.ker f = ⊥ := by
    rw [ker_eq_nilradical_of_le_of_isReduced hker, nilradical_eq_bot_iff.mpr inferInstance]
  refine RingEquiv.ofBijective f ⟨fun x y hxy ↦ sub_eq_zero.mp ?_, hsurj⟩
  have hsub : x - y ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, hxy, sub_self]
  exact Ideal.mem_bot.mp (hbot ▸ hsub)

/-- Inverse evaluation of `univEquivHeckeOfReduced` on `f x`. -/
theorem univEquivHeckeOfReduced_symm [IsReduced RUniv] [IsReduced THecke]
    (f : RUniv →+* THecke) (hsurj : Function.Surjective f)
    (hker : RingHom.ker f ≤ nilradical RUniv) (x : RUniv) :
    (univEquivHeckeOfReduced f hsurj hker).symm (f x) = x :=
  (univEquivHeckeOfReduced f hsurj hker).injective
    (RingEquiv.apply_symm_apply (univEquivHeckeOfReduced f hsurj hker) (f x))

/-- Minimal automorphy lifting factorization: every specialization `lam : RUniv →+* E` into a
reduced commutative ring `E` factors uniquely through a Hecke eigensystem `g : THecke →+* E`. -/
theorem minimal_automorphy_lift_factors [IsReduced THecke] [IsReduced E]
    (f : RUniv →+* THecke) (hsurj : Function.Surjective f)
    (hker : RingHom.ker f ≤ nilradical RUniv) (lam : RUniv →+* E) :
    ∃! g : THecke →+* E, g.comp f = lam := by
  let redToE := Ideal.Quotient.lift (nilradical RUniv) lam (nilradical_le_ker_of_isReduced lam)
  let g₀ : THecke →+* E := redToE.comp (univRedEquivHecke f hsurj hker).symm.toRingHom
  have hg0 : ∀ x : RUniv, g₀ (f x) = lam x := fun x ↦ by
    change redToE ((univRedEquivHecke f hsurj hker).symm (f x)) = lam x
    rw [univRedEquivHecke_symm_apply]
    rfl
  refine ⟨g₀, RingHom.ext hg0, fun g hg ↦ RingHom.ext fun t ↦ ?_⟩
  rcases hsurj t with ⟨x, rfl⟩
  have hgx : g (f x) = lam x := RingHom.congr_fun hg x
  rw [hgx, hg0 x]

end ReducedHeckeAndLifting

/-- Clozel-Harris-Taylor and Thorne automorphy lifting synthesis combining residual adequacy,
balanced Taylor-Wiles prime packets, coinvariant patching, and Hecke eigensystem factorization. -/
theorem cht_thorne_automorphy_lifting
    {G : Type*} [Group G] {n q : ℕ} {k R RInfty RUniv THecke E : Type*}
    [Field k] [CommRing R] [CommRing RInfty] [CommRing RUniv]
    [CommRing THecke] [IsReduced THecke] [CommRing E] [IsReduced E]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) k} (hρ : ThorneAdequacy ρ)
    {P : TaylorWilesPrimePacket k} (hP : IsTaylorWilesPrimePacket P)
    {T : PatchedHeckeTower q R RInfty RUniv THecke} (hT : IsPatchedHeckeTower T) :
    matrixCentralizer (repMatrixImage ρ) = scalarSubmodule n k ∧
      P.galoisGenCount = P.numPrimes ∧ RingHom.ker T.univToHecke = nilradical RUniv ∧
      ∀ lam : RUniv →+* E, ∃! g : THecke →+* E, g.comp T.univToHecke = lam :=
  ⟨(thorneAdequacy_compl_and_centralizer hρ).2, hP.2.2,
    ker_eq_nilradical_of_le_of_isReduced hT.2.2,
    fun lam ↦ minimal_automorphy_lift_factors T.univToHecke hT.2.1 hT.2.2 lam⟩

/-! ### Section 5: Closed Concrete Ground Realizations -/

/-- Ground certification of `ThorneAdequacy` and scalar centralizer for `spechtRep 2 (ZMod 7)`. -/
theorem thorneAdequacy_gl2_zmod7 :
    ThorneAdequacy (spechtRep 2 (ZMod 7)) ∧
      matrixCentralizer (repMatrixImage (spechtRep 2 (ZMod 7))) = scalarSubmodule 2 (ZMod 7) :=
  let hadq := thorneAdequacy_spechtRep_of_bound (l := 7) (n := 2) (by decide) (by decide)
  ⟨hadq, (thorneAdequacy_compl_and_centralizer hadq).2⟩

/-- Ground certification of `ThorneAdequacy` and scalar centralizer for `spechtRep 3 (ZMod 11)`. -/
theorem thorneAdequacy_gl3_zmod11 :
    ThorneAdequacy (spechtRep 3 (ZMod 11)) ∧
      matrixCentralizer (repMatrixImage (spechtRep 3 (ZMod 11))) = scalarSubmodule 3 (ZMod 11) :=
  let hadq := thorneAdequacy_spechtRep_of_bound (l := 11) (n := 3) (by decide) (by decide)
  ⟨hadq, (thorneAdequacy_compl_and_centralizer hadq).2⟩

/-- Closed rank-two Taylor-Wiles packet over `ZMod 7` at primes `29, 43` with `g = q = 2`. -/
def twPacketZMod7Rank2 : TaylorWilesPrimePacket (ZMod 7) :=
  { resPrime := 7, levelExp := 1, degree := 2, numPrimes := 2, galoisGenCount := 2
    normCard := ![29, 43], frobEigen := fun v ↦ if v.val = 0 then ![1, 2] else ![3, 5] }

/-- Ground verification of `IsTaylorWilesPrimePacket` for `twPacketZMod7Rank2`. -/
theorem isTaylorWilesPacket_zmod7 :
    HasTaylorWilesCongruence twPacketZMod7Rank2 ∧
      HasRegularFrobEigen twPacketZMod7Rank2 ∧ IsTaylorWilesPrimePacket twPacketZMod7Rank2 := by
  have hcong : HasTaylorWilesCongruence twPacketZMod7Rank2 := ⟨by decide, by decide, by decide⟩
  have hreg : HasRegularFrobEigen twPacketZMod7Rank2 :=
    ⟨by decide, by decide, by decide⟩
  exact ⟨hcong, hreg, ⟨hcong, hreg, rfl⟩⟩

/-- Closed rank-three Taylor-Wiles packet over `ZMod 11` at `727, 1453, 2179` (`g = q = 3`). -/
def twPacketZMod11Rank3 : TaylorWilesPrimePacket (ZMod 11) :=
  { resPrime := 11, levelExp := 2, degree := 3, numPrimes := 3, galoisGenCount := 3
    normCard := ![727, 1453, 2179]
    frobEigen := fun v ↦
      if v.val = 0 then ![1, 2, 4] else if v.val = 1 then ![2, 5, 9] else ![3, 6, 10] }

/-- Ground verification of `IsTaylorWilesPrimePacket` for `twPacketZMod11Rank3`. -/
theorem isTaylorWilesPacket_zmod11 : IsTaylorWilesPrimePacket twPacketZMod11Rank3 :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, rfl⟩

/-- Closed integral 3-variable patched Hecke tower `ℤ[[y_0, y_1, y_2]] →+* ℤ →+* ℤ`. -/
noncomputable def intRank3PatchedTower :
    PatchedHeckeTower 3 ℤ (MvPowerSeries (Fin 3) ℤ) ℤ ℤ :=
  { sToRInfty := RingHom.id (MvPowerSeries (Fin 3) ℤ)
    rInftyToUniv := MvPowerSeries.constantCoeff, univToHecke := RingHom.id ℤ }

/-- Ground verification that `intRank3PatchedTower` satisfies `IsPatchedHeckeTower`. -/
theorem isPatchedHeckeTower_intRank3 :
    KillsDiamondAugIdeal intRank3PatchedTower ∧
      IsCoinvariantIsoTower intRank3PatchedTower ∧ IsPatchedHeckeTower intRank3PatchedTower := by
  have hcoinv : IsCoinvariantIsoTower intRank3PatchedTower :=
    ⟨constantCoeff_surjective 3 ℤ, (Ideal.map_id (diamondAugIdeal 3 ℤ)).symm⟩
  refine ⟨killsDiamondAugIdeal_of_coinvariant hcoinv, hcoinv,
    ⟨hcoinv, Function.surjective_id, fun x hx ↦ ?_⟩⟩
  change x = 0 at hx
  exact hx ▸ Ideal.zero_mem _

/-- Closed non-reduced dual-number patched Hecke tower `ℚ[[y_0, y_1]] →+* ℚ[ε][[y_0, y_1]] →+*
ℚ[ε] →+* ℚ` quotienting non-trivial nilradical cleanly to reduced `T_Hecke = ℚ`. -/
noncomputable def dualRatPatchedTower :
    PatchedHeckeTower 2 ℚ (MvPowerSeries (Fin 2) (DualNumber ℚ)) (DualNumber ℚ) ℚ :=
  { sToRInfty := MvPowerSeries.map (TrivSqZeroExt.inlHom ℚ ℚ)
    rInftyToUniv := MvPowerSeries.constantCoeff
    univToHecke := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom }

/-- Ground verification of `IsPatchedHeckeTower` for `dualRatPatchedTower` with nonzero nilpotents.
-/
theorem isPatchedHeckeTower_dualRat :
    IsPatchedHeckeTower dualRatPatchedTower ∧ nilradical (DualNumber ℚ) ≠ ⊥ ∧
      dualRatPatchedTower.univToHecke DualNumber.eps = 0 ∧ (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
  have hcoinv : IsCoinvariantIsoTower dualRatPatchedTower :=
    ⟨constantCoeff_surjective 2 (DualNumber ℚ),
      (map_diamondAugIdeal_eq 2 (TrivSqZeroExt.inlHom ℚ ℚ)).symm⟩
  have hker : RingHom.ker dualRatPatchedTower.univToHecke ≤ nilradical (DualNumber ℚ) := by
    intro x hx
    have hfst : x.fst = 0 := hx
    refine mem_nilradical.mpr ⟨2, ?_⟩
    ext
    · rw [TrivSqZeroExt.fst_pow, hfst, zero_pow (by decide), TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_pow, Nat.pred_succ, pow_one, hfst, zero_smul, smul_zero,
        TrivSqZeroExt.snd_zero]
  have heps_ne : (DualNumber.eps : DualNumber ℚ) ≠ 0 :=
    fun h0 ↦ by simpa using congr_arg TrivSqZeroExt.snd h0
  have hnil_ne : nilradical (DualNumber ℚ) ≠ ⊥ := fun hbot ↦
    heps_ne (Ideal.mem_bot.mp (hbot ▸ mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩))
  exact ⟨⟨hcoinv, fun q ↦ ⟨TrivSqZeroExt.inl q, rfl⟩, hker⟩, hnil_ne, rfl, heps_ne⟩

/-! ### Section 6: Sharpness Counterexamples -/

/-- Sharpness (a1): in characteristic `l = 2 ≤ 2 * (2 + 1)`, `I_2 ∈ M_2(ZMod 2)` has zero trace so
direct-sum complement splitting fails. -/
theorem not_isCompl_scalar_traceZero_zmod2 :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
        scalarSubmodule 2 (ZMod 2) ⊓ traceZeroSubmodule 2 (ZMod 2) ∧
      ¬ Disjoint (scalarSubmodule 2 (ZMod 2)) (traceZeroSubmodule 2 (ZMod 2)) ∧
      ¬ IsCompl (scalarSubmodule 2 (ZMod 2)) (traceZeroSubmodule 2 (ZMod 2)) := by
  have hmem1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ scalarSubmodule 2 (ZMod 2) := by
    simpa using smul_one_mem_scalarSubmodule (n := 2) (1 : ZMod 2)
  have hmem2 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ traceZeroSubmodule 2 (ZMod 2) := by
    rw [mem_traceZeroSubmodule, Matrix.trace_one, Fintype.card_fin]
    decide
  have hinf := Submodule.mem_inf.mpr ⟨hmem1, hmem2⟩
  have hndisj : ¬ Disjoint (scalarSubmodule 2 (ZMod 2)) (traceZeroSubmodule 2 (ZMod 2)) := by
    intro hdisj
    have hinf' := hinf
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hinf'
    simpa using congr_fun (congr_fun hinf' 0) 0
  exact ⟨hinf, hndisj, fun hc ↦ hndisj hc.disjoint⟩

/-- Trivial rank-two representation of `Multiplicative (ZMod 2)` over `ZMod 2`. -/
def trivModTwoRep : Multiplicative (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := 1

/-- Nonzero additive 1-cocycle on `Multiplicative (ZMod 2)` valued in `M_2(ZMod 2)`. -/
def charTwoAddCocycle (g : Multiplicative (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  if g = 1 then 0 else 1

/-- `charTwoAddCocycle` is an adjoint 1-cocycle for `trivModTwoRep`. -/
theorem isAdjointCocycle_charTwoAddCocycle : IsAdjointCocycle trivModTwoRep charTwoAddCocycle := by
  intro g h
  rw [show glConjLinear (trivModTwoRep g) (charTwoAddCocycle h) = charTwoAddCocycle h by
    simp [trivModTwoRep, glConjLinear]]
  fin_cases g
  all_goals fin_cases h
  all_goals decide

/-- Sharpness (a2): when `(Fintype.card G : k) = 0`, `HasVanishingAdjointH1` fails. -/
theorem not_vanishingH1_trivModTwoRep : ¬ HasVanishingAdjointH1 trivModTwoRep := by
  intro hvan
  rcases hvan charTwoAddCocycle isAdjointCocycle_charTwoAddCocycle with ⟨Y, hY⟩
  have heval := hY (Multiplicative.ofAdd 1)
  rw [show glConjLinear (trivModTwoRep (Multiplicative.ofAdd 1)) Y - Y = 0 by
    simp [trivModTwoRep, glConjLinear]] at heval
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 at heval
  simpa using congr_fun (congr_fun heval 0) 0

/-- Reducible upper-triangular matrix pair `{I_2, I_2 + E_{0, 1}}` in `M_2(ZMod 7)`. -/
def unipUpperSetZMod7 : Set (Matrix (Fin 2) (Fin 2) (ZMod 7)) := {1, 1 + Matrix.single 0 1 1}

/-- Positive certification that `E_{0, 1}` centralizes `unipUpperSetZMod7`. -/
theorem mem_and_comm_unipUpperSetZMod7 :
    Matrix.single 0 1 (1 : ZMod 7) ∈ matrixCentralizer unipUpperSetZMod7 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ unipUpperSetZMod7 := by
  refine ⟨mem_matrixCentralizer.mpr fun A hA ↦ ?_, Set.mem_insert 1 _⟩
  rcases hA with rfl | hA
  · rw [one_mul, mul_one]
  · rw [Set.mem_singleton_iff.mp hA]
    decide

/-- Sharpness (b): the reducible subset `unipUpperSetZMod7` in `M_2(ZMod 7)` fails to span `⊤` and
admits the non-scalar centralizer `E_{0, 1}`. -/
theorem unipUpper_not_span_nonscalar_cent :
    Submodule.span (ZMod 7) unipUpperSetZMod7 ≠ ⊤ ∧
      Matrix.single 0 1 (1 : ZMod 7) ∉ scalarSubmodule 2 (ZMod 7) ∧
      matrixCentralizer unipUpperSetZMod7 ≠ scalarSubmodule 2 (ZMod 7) := by
  have hnot_span : Submodule.span (ZMod 7) unipUpperSetZMod7 ≠ ⊤ := by
    intro htop
    have hlow : ∀ B ∈ Submodule.span (ZMod 7) unipUpperSetZMod7, B 1 0 = 0 := by
      intro B hB
      induction hB using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · decide
        · rw [Set.mem_singleton_iff.mp hx]
          decide
      | zero => rfl
      | add x y _ _ ihx ihy => rw [Matrix.add_apply, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [Matrix.smul_apply, ihx, smul_zero]
    have hzero := hlow (Matrix.single 1 0 1) (htop ▸ Submodule.mem_top)
    simp at hzero
  have hnonscal : Matrix.single 0 1 (1 : ZMod 7) ∉ scalarSubmodule 2 (ZMod 7) := by
    intro hscal
    rcases mem_scalarSubmodule_iff.mp hscal with ⟨c, hc⟩
    have h00 := congr_fun (congr_fun hc 0) 0
    have h01 := congr_fun (congr_fun hc 0) 1
    simp at h00 h01
  exact ⟨hnot_span, hnonscal, fun heq ↦ hnonscal (heq ▸ mem_and_comm_unipUpperSetZMod7.1)⟩

/-- Disconnected two-component tower `ℚ[[y_0, y_1]] →+* (ℚ × ℚ)[[y_0, y_1]] →+* ℚ × ℚ →+* ℚ`. -/
noncomputable def prodSplitTower :
    PatchedHeckeTower 2 ℚ (MvPowerSeries (Fin 2) (ℚ × ℚ)) (ℚ × ℚ) ℚ :=
  { sToRInfty := MvPowerSeries.map (algebraMap ℚ (ℚ × ℚ))
    rInftyToUniv := MvPowerSeries.constantCoeff, univToHecke := RingHom.fst ℚ ℚ }

/-- Certification that `prodSplitTower` satisfies `IsCoinvariantIsoTower` and surjectivity. -/
theorem isCoinvariantIsoTower_prodSplit :
    IsCoinvariantIsoTower prodSplitTower ∧ Function.Surjective prodSplitTower.univToHecke :=
  ⟨⟨constantCoeff_surjective 2 (ℚ × ℚ),
    (map_diamondAugIdeal_eq 2 (algebraMap ℚ (ℚ × ℚ))).symm⟩, fun q ↦ ⟨(q, 0), rfl⟩⟩

/-- Sharpness (c): `prodSplitTower.univToHecke = RingHom.fst ℚ ℚ` has non-nilpotent kernel `(0, 1)`,
so `ker ≠ nilradical` and `RingHom.snd ℚ ℚ` fails to factor through `THecke = ℚ`. -/
theorem prodSplit_ker_not_nilp_and_no_lift :
    (0, 1) ∈ RingHom.ker prodSplitTower.univToHecke ∧
      ¬ IsNilpotent ((0, 1) : ℚ × ℚ) ∧
      RingHom.ker prodSplitTower.univToHecke ≠ nilradical (ℚ × ℚ) ∧
      ¬ ∃ f : ℚ →+* ℚ, f.comp prodSplitTower.univToHecke = RingHom.snd ℚ ℚ := by
  have hker01 : ((0, 1) : ℚ × ℚ) ∈ RingHom.ker prodSplitTower.univToHecke := rfl
  have hnot_nilp : ¬ IsNilpotent ((0, 1) : ℚ × ℚ) :=
    fun ⟨m, hm⟩ ↦ by simpa using congr_arg Prod.snd hm
  have hno_lift : ¬ ∃ f : ℚ →+* ℚ, f.comp prodSplitTower.univToHecke = RingHom.snd ℚ ℚ := by
    rintro ⟨f, hf⟩
    have heval := RingHom.congr_fun hf (0, 1)
    change f 0 = 1 at heval
    exact zero_ne_one (map_zero f ▸ heval)
  exact ⟨hker01, hnot_nilp, fun heq ↦ hnot_nilp (mem_nilradical.mp (heq ▸ hker01)), hno_lift⟩

/-! ## Section 7: Polarized Tangent Balance and Automorphy Patching Synthesis -/

open NumberTheory.GaloisDeformation.PolarizedGroupScheme

/-- Global polarized archimedean skew-invariant tangent dimension across `d` infinite places. -/
noncomputable def polarizedGlobalTangentDim (n d : ℕ) (K : Type*) [Field K] : ℕ :=
  d * Module.finrank K (chtPlusSubmodule n K)

/-- Alignment predicate coupling a nonvanishing CHT multiplier in `G_n(R)`, a Fontaine-Laffaille
admissible filtration of rank `n`, and a balanced Taylor-Wiles packet of matching degree `n`. -/
def IsPolarizedPatchAligned {n : ℕ} {k R : Type*} [Field k] [CommRing R]
    (g : PolarizedGroupGn n R) (F : LaffailleFiltration n)
    (P : TaylorWilesPrimePacket k) (hn : 2 ≤ n) : Prop :=
  (chtMultiplier n R g : R) ≠ 0 ∧
    IsFontaineLaffaille F hn ∧
    IsTaylorWilesPrimePacket P ∧
    P.degree = n

/-- Under Fontaine-Laffaille admissibility (`2 ≤ n`, `[CharZero K]`), the global odd-multiplier
skew-invariant tangent dimension matches `d` copies of the Hodge-Tate flag dimension. -/
theorem polarizedGlobalTangentDim_eq_hodge {n : ℕ} (d : ℕ) (hn : 2 ≤ n)
    (K : Type*) [Field K] [CharZero K]
    {F : LaffailleFiltration n} (hFL : IsFontaineLaffaille F hn) :
    polarizedGlobalTangentDim n d K = d * Module.finrank K (hodgeTangent F.weights K) ∧
      polarizedGlobalTangentDim n d K = d * (n * (n - 1) / 2) := by
  have hplus := finrank_chtPlusSubmodule K hn
  have hhod := finrank_hodgeTangent_of_regular K hFL.2.2.1 hn
  exact ⟨congr_arg (d * ·) (hplus.trans hhod.symm), congr_arg (d * ·) hplus⟩

/-- Unified Clozel-Harris-Taylor and Thorne synthesis: aligned polarized local-global tangent
balance together with Thorne adequacy and a patched Hecke tower forces scalar centralizer,
balanced power-series generator equality, and `ker(R_univ → T_Hecke) = nilradical(R_univ)`. -/
theorem polarized_cht_thorne_synthesis
    {G : Type*} [Group G] {n : ℕ} (d : ℕ) (hn : 2 ≤ n)
    {k K R RInfty RUniv THecke : Type*}
    [Field k] [Field K] [CharZero K] [CommRing R] [CommRing RInfty]
    [CommRing RUniv] [CommRing THecke] [IsReduced THecke]
    {g : PolarizedGroupGn n R} {F : LaffailleFiltration n} {P : TaylorWilesPrimePacket k}
    (hA : IsPolarizedPatchAligned g F P hn)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) k} (hρ : ThorneAdequacy ρ)
    {T : PatchedHeckeTower P.numPrimes R RInfty RUniv THecke}
    (hT : IsPatchedHeckeTower T) :
    polarizedGlobalTangentDim n d K = d * Module.finrank K (hodgeTangent F.weights K) ∧
      matrixCentralizer (repMatrixImage ρ) = scalarSubmodule n k ∧
      P.galoisGenCount = P.numPrimes ∧
      RingHom.ker T.univToHecke = nilradical RUniv :=
  ⟨(polarizedGlobalTangentDim_eq_hodge d hn K hA.2.1).1,
    (thorneAdequacy_compl_and_centralizer hρ).2,
    hA.2.2.1.2.2,
    ker_eq_nilradical_of_le_of_isReduced hT.2.2⟩

/-- Standalone producer witness that `(gnInvolution 2 ℚ, ellipticFl2At5, twPacketZMod7Rank2)`
satisfies `IsPolarizedPatchAligned`. -/
theorem isPolarizedPatchAligned_rank2_zmod7 :
    IsPolarizedPatchAligned (gnInvolution 2 ℚ) ellipticFl2At5 twPacketZMod7Rank2 (by decide) := by
  have hmul_ne : (chtMultiplier 2 ℚ (gnInvolution 2 ℚ) : ℚ) ≠ 0 := by
    rw [chtMultiplier_gnInvolution]
    norm_num
  exact ⟨hmul_ne, ellipticFl2At5_admissible, isTaylorWilesPacket_zmod7.2.2, rfl⟩

/-- Standalone producer witness that `(diagonalGn3Rat, rankThreeFl3At7, twPacketZMod11Rank3)`
satisfies `IsPolarizedPatchAligned`. -/
theorem isPolarizedPatchAligned_rank3_zmod11 :
    IsPolarizedPatchAligned diagonalGn3Rat rankThreeFl3At7 twPacketZMod11Rank3 (by decide) := by
  have hmul_ne : (chtMultiplier 3 ℚ diagonalGn3Rat : ℚ) ≠ 0 := by
    rw [diagonalGn3Rat_ground.2.2.2]
    norm_num
  exact ⟨hmul_ne, rankThreeFl3At7_ground.1, isTaylorWilesPacket_zmod11, rfl⟩

/-- Ground certification in rank `2` over `(ZMod 7, ℚ)` evaluating the signed multiplier,
global tangent dimension, and generator count. -/
theorem polarizedPatch_rank2_zmod7_cert :
    (chtMultiplier 2 ℚ (gnInvolution 2 ℚ) : ℚ) = -1 ∧
      polarizedGlobalTangentDim 2 1 ℚ = 1 ∧
      twPacketZMod7Rank2.galoisGenCount = 2 := by
  have hmul : (chtMultiplier 2 ℚ (gnInvolution 2 ℚ) : ℚ) = -1 := by
    rw [chtMultiplier_gnInvolution]
    norm_num
  have hdim := (polarizedGlobalTangentDim_eq_hodge 1 (by decide) ℚ ellipticFl2At5_admissible).2
  exact ⟨hmul, hdim, rfl⟩

/-- Ground certification in rank `3` over `(ZMod 11, ℚ)` evaluating the signed multiplier,
global tangent dimension, and local degree. -/
theorem polarizedPatch_rank3_zmod11_cert :
    (chtMultiplier 3 ℚ diagonalGn3Rat : ℚ) = -3 ∧
      polarizedGlobalTangentDim 3 2 ℚ = 6 ∧
      rankThreeFl3At7.localDeg = 2 := by
  have hdim := (polarizedGlobalTangentDim_eq_hodge 2 (by decide) ℚ rankThreeFl3At7_ground.1).2
  exact ⟨diagonalGn3Rat_ground.2.2.2, hdim, rankThreeFl3At7_ground.2.1⟩

end NumberTheory.GaloisDeformation.AdequatePatchingIso
