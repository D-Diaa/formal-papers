module

public import PaperLib.Computability.Complexity.BlumShubSmale.Basic
public import PaperLib.Computability.Complexity.BlumShubSmale.Simulation
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

import PaperLib.Computability.Complexity.BlumShubSmale.Closure
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.ModelTheory.Order

/-!
# Blum–Shub–Smale Decidability of Semialgebraic and First-Order Ordered-Ring Sets

This module connects Blum–Shub–Smale (BSS) computability over ordered commutative rings with
real algebraic geometry and first-order model theory of ordered rings from `TauCeti`:

- **Straight-line polynomial compilation**: `exists_compilePolyOps` and `compilePolyOps` compile
  any multivariate polynomial `p : MvPolynomial (Fin N) R` into a straight-line list of `BSSOp R`
  instructions evaluating `p` into a chosen scratch register `base ≥ N` while preserving all cells
  strictly below `base`, yielding `isBSSComputable_mvPolynomial_eval`.
- **Atomic polynomial decision procedures**: `isBSSDecidable_eval_eq_zero` and
  `isBSSDecidable_eval_pos` decide polynomial zero sets `{x | p(x) = 0}` and positivity sets
  `{x | 0 < p(x)}` by prefixing a 4-node sign-branching graph with `compilePolyOps`.
- **Coordinate-free Boolean closure and semialgebraic decidability**: closure of
  `IsBSSDecidableOn` and `IsBSSSemidecidableOn` on `ι → R` (`[Fintype ι]`), together with
  `PaperLib.IsSemialgebraic.isBSSDecidable`, `PaperLib.IsSemialgebraic.isBSSSemidecidable`,
  `PaperLib.IsSemialgebraic.isBSSDecidableOn`, and
  `PaperLib.IsSemialgebraic.isBSSSemidecidableOn`.
- **First-order ordered-ring decidability**: combining quantifier elimination from
  `TauCeti.HasSemialgebraicProjections` (and CAD over `ℝ`) with semialgebraic BSS-decidability
  gives `isBSSDecidableOn_setOf_realize_orderRing`, `isBSSDecidableOn_of_definable_orderRing`,
  `isBSSDecidableOn_setOf_realize_real`, `isBSSDecidable_setOf_realize_real`, and the concrete
  planar witness `isBSSDecidable_unitDisk_fin_two`.

## Main definitions

- `PaperLib.Computability.compilePolyOps`: straight-line polynomial compilation into a scratch
  register.

## Main results

- `PaperLib.Computability.exists_compilePolyOps`,
  `PaperLib.Computability.compilePolyOps_dst_ge`,
  `PaperLib.Computability.foldOps_compilePolyOps_of_lt`,
  `PaperLib.Computability.foldOps_compilePolyOps_eval`,
  `PaperLib.Computability.foldOps_compilePolyOps_initTape`,
  `PaperLib.Computability.isBSSComputable_mvPolynomial_eval`: straight-line polynomial compilation.
- `PaperLib.Computability.isBSSDecidable_eval_eq_zero`,
  `PaperLib.Computability.isBSSDecidable_eval_pos`: BSS-decidability of atomic polynomial zero and
  positivity sets.
- `PaperLib.Computability.isBSSDecidableOn_fin_iff`,
  `PaperLib.Computability.isBSSSemidecidableOn_fin_iff`,
  `PaperLib.Computability.IsBSSDecidableOn.compl`,
  `PaperLib.Computability.IsBSSDecidableOn.union`, `PaperLib.Computability.IsBSSDecidableOn.inter`,
  `PaperLib.Computability.IsBSSDecidableOn.isBSSSemidecidableOn`,
  `PaperLib.Computability.IsBSSDecidableOn.of_semidecidableOn_and_compl`,
  `PaperLib.Computability.IsBSSSemidecidableOn.union`,
  `PaperLib.Computability.IsBSSSemidecidableOn.inter`: coordinate-free Boolean closure on `ι → R`.
- `PaperLib.IsSemialgebraic.isBSSDecidable`, `PaperLib.IsSemialgebraic.isBSSSemidecidable`,
  `PaperLib.IsSemialgebraic.isBSSDecidableOn`, `PaperLib.IsSemialgebraic.isBSSSemidecidableOn`:
  every semialgebraic set over an ordered commutative ring is BSS-decidable.
- `PaperLib.Computability.isBSSDecidableOn_setOf_realize_orderRing`,
  `PaperLib.Computability.isBSSDecidableOn_of_definable_orderRing`,
  `PaperLib.Computability.isBSSDecidableOn_setOf_realize_real`,
  `PaperLib.Computability.isBSSDecidable_setOf_realize_real`,
  `PaperLib.Computability.isBSSDecidable_unitDisk_fin_two`: first-order ordered-ring decidability
  and concrete real witness.

## References

- L. Blum, M. Shub, and S. Smale, *On a theory of computation and complexity over the real
  numbers: NP-completeness, recursive functions and universal machines*, Bulletin of the American
  Mathematical Society 21 (1989), no. 1, 1–46, doi:10.1090/s0273-0979-1989-15750-9.
- L. Blum, F. Cucker, M. Shub, and S. Smale, *Complexity and Real Computation*, Springer-Verlag,
  1998, ISBN 978-0-387-98281-6, doi:10.1007/978-1-4612-0701-6.
- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  ISBN 978-3-540-64663-1, doi:10.1007/978-3-662-03718-8.
- A. Tarski, *A Decision Method for Elementary Algebra and Geometry*, University of California
  Press, 1951, doi:10.1525/9780520348097.
- G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, in *Automata Theory and Formal Languages*, Springer, 1975,
  doi:10.1007/3-540-07407-4_17.
-/

public section

namespace PaperLib.Computability

section PolynomialCompilation

private lemma foldOps_eq_of_forall_lt_dst {R : Type*} [Ring R] {ops : List (BSSOp R)}
    {t : ℤ → R} {i : ℤ} (h : ∀ op ∈ ops, i < op.dst) :
    foldOps 0 ops t i = t i := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    rw [foldOps_cons, ih (fun o ho ↦ h o (List.mem_cons_of_mem op ho)),
      BSSOp.apply_of_ne 0 op t (by rw [zero_add]; exact ne_of_lt (h op List.mem_cons_self))]

/-- Every multivariate polynomial `p : MvPolynomial (Fin N) R` admits a straight-line BSS
operation list writing only to cells `≥ base` that stores `MvPolynomial.eval x p` into cell `base`
whenever `(N : ℤ) ≤ base` and cells `0, ..., N - 1` hold the coordinates of `x`. -/
theorem exists_compilePolyOps {R : Type*} [CommRing R] (N : ℕ)
    (p : MvPolynomial (Fin N) R) (base : ℤ) :
    ∃ ops : List (BSSOp R),
      (∀ op ∈ ops, base ≤ op.dst) ∧
      (∀ (x : Fin N → R) (t : ℤ → R), (N : ℤ) ≤ base →
        (∀ j : Fin N, t (j.1 : ℤ) = x j) →
        foldOps 0 ops t base = MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on generalizing base with
  | C c =>
    refine ⟨[BSSOp.const base c], by simp, fun x t _ _ ↦ ?_⟩
    rw [foldOps_cons, foldOps_nil]
    simpa only [BSSOp.dst_const, BSSOp.value_const, MvPolynomial.eval_C] using
      BSSOp.apply_zero_self (BSSOp.const base c) t
  | add p q ihp ihq =>
    obtain ⟨ops₁, hdst₁, heval₁⟩ := ihp base
    obtain ⟨ops₂, hdst₂, heval₂⟩ := ihq (base + 1)
    refine ⟨ops₁ ++ ops₂ ++ [BSSOp.add base base (base + 1)], ?_, fun x t hbase ht ↦ ?_⟩
    · intro op hop
      simp only [List.mem_append, List.mem_singleton] at hop
      rcases hop with (h | h) | rfl
      · exact hdst₁ op h
      · have := hdst₂ op h; omega
      · simp
    · let t₁ := foldOps 0 ops₁ t
      let t₂ := foldOps 0 ops₂ t₁
      have ht₁_in : ∀ j : Fin N, t₁ (j.1 : ℤ) = x j := fun j ↦ by
        have hlt : (j.1 : ℤ) < base := by have := j.2; omega
        rw [show t₁ (j.1 : ℤ) = t (j.1 : ℤ) from
          foldOps_eq_of_forall_lt_dst (fun op hop ↦ lt_of_lt_of_le hlt (hdst₁ op hop)), ht j]
      have ht₁_base : t₁ base = MvPolynomial.eval x p := heval₁ x t hbase ht
      have ht₂_base : t₂ base = t₁ base :=
        foldOps_eq_of_forall_lt_dst (fun op hop ↦ by have := hdst₂ op hop; omega)
      have ht₂_next : t₂ (base + 1) = MvPolynomial.eval x q :=
        heval₂ x t₁ (by omega) ht₁_in
      rw [foldOps_append, foldOps_append, foldOps_cons, foldOps_nil]
      have hadd := BSSOp.apply_zero_self (BSSOp.add base base (base + 1) : BSSOp R) t₂
      simp only [BSSOp.dst_add, BSSOp.value_add, zero_add] at hadd
      change ((BSSOp.add base base (base + 1) : BSSOp R).apply 0 t₂) base = _
      rw [hadd, ht₂_base, ht₁_base, ht₂_next, map_add]
  | mul_X p j ihp =>
    obtain ⟨ops₁, hdst₁, heval₁⟩ := ihp base
    refine ⟨ops₁ ++ [BSSOp.mul base base (j.1 : ℤ)], ?_, fun x t hbase ht ↦ ?_⟩
    · intro op hop
      simp only [List.mem_append, List.mem_singleton] at hop
      rcases hop with h | rfl
      · exact hdst₁ op h
      · simp
    · let t₁ := foldOps 0 ops₁ t
      have ht₁_base : t₁ base = MvPolynomial.eval x p := heval₁ x t hbase ht
      have ht₁_j : t₁ (j.1 : ℤ) = x j := by
        have hlt : (j.1 : ℤ) < base := by have := j.2; omega
        rw [show t₁ (j.1 : ℤ) = t (j.1 : ℤ) from
          foldOps_eq_of_forall_lt_dst (fun op hop ↦ lt_of_lt_of_le hlt (hdst₁ op hop)), ht j]
      rw [foldOps_append, foldOps_cons, foldOps_nil]
      have hmul := BSSOp.apply_zero_self (BSSOp.mul base base (j.1 : ℤ) : BSSOp R) t₁
      simp only [BSSOp.dst_mul, BSSOp.value_mul, zero_add] at hmul
      change ((BSSOp.mul base base (j.1 : ℤ) : BSSOp R).apply 0 t₁) base = _
      rw [hmul, ht₁_base, ht₁_j, map_mul, MvPolynomial.eval_X]

/-- Straight-line list of `BSSOp R` operations compiling `p : MvPolynomial (Fin N) R` into tape
cell `base`, writing only to cells at indices `≥ base`. -/
@[expose] noncomputable def compilePolyOps {R : Type*} [CommRing R] (N : ℕ)
    (p : MvPolynomial (Fin N) R) (base : ℤ) : List (BSSOp R) :=
  (exists_compilePolyOps N p base).choose

/-- Definitional unfolding lemma for `compilePolyOps`. -/
lemma compilePolyOps_def {R : Type*} [CommRing R] (N : ℕ)
    (p : MvPolynomial (Fin N) R) (base : ℤ) :
    compilePolyOps N p base = (exists_compilePolyOps N p base).choose := rfl

/-- Every operation in `compilePolyOps N p base` writes to a destination cell `≥ base`. -/
theorem compilePolyOps_dst_ge {R : Type*} [CommRing R] (N : ℕ)
    (p : MvPolynomial (Fin N) R) (base : ℤ) :
    ∀ op ∈ compilePolyOps N p base, base ≤ op.dst :=
  (exists_compilePolyOps N p base).choose_spec.1

/-- Executing `compilePolyOps N p base` from head `0` leaves every cell strictly below `base`
unchanged. -/
theorem foldOps_compilePolyOps_of_lt {R : Type*} [CommRing R] (N : ℕ)
    (p : MvPolynomial (Fin N) R) (base : ℤ) (t : ℤ → R) {i : ℤ} (hi : i < base) :
    foldOps 0 (compilePolyOps N p base) t i = t i :=
  foldOps_eq_of_forall_lt_dst fun op hop ↦
    lt_of_lt_of_le hi (compilePolyOps_dst_ge N p base op hop)

/-- Executing `compilePolyOps N p base` from head `0` stores `MvPolynomial.eval x p` into cell
`base` whenever `(N : ℤ) ≤ base` and cells `0, ..., N - 1` store `x`. -/
theorem foldOps_compilePolyOps_eval {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) {base : ℤ} (hbase : (N : ℤ) ≤ base)
    (x : Fin N → R) (t : ℤ → R) (ht : ∀ j : Fin N, t (j.1 : ℤ) = x j) :
    foldOps 0 (compilePolyOps N p base) t base = MvPolynomial.eval x p :=
  (exists_compilePolyOps N p base).choose_spec.2 x t hbase ht

/-- Executing `compilePolyOps N p base` on `initTape x` stores `MvPolynomial.eval x p` into cell
`base` whenever `(N : ℤ) ≤ base`. -/
theorem foldOps_compilePolyOps_initTape {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) {base : ℤ} (hbase : (N : ℤ) ≤ base) (x : Fin N → R) :
    foldOps 0 (compilePolyOps N p base) (initTape x) base = MvPolynomial.eval x p :=
  foldOps_compilePolyOps_eval p hbase x (initTape x) (initTape_coe_fin x)

/-- Evaluation of any multivariate polynomial `p : MvPolynomial (Fin N) R` is BSS-computable. -/
theorem isBSSComputable_mvPolynomial_eval {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) :
    IsBSSComputable (fun x : Fin N → R ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x p) := by
  let ops : List (BSSOp R) := compilePolyOps N p (N : ℤ) ++ [BSSOp.copy 0 (N : ℤ)]
  have hfn : (fun x : Fin N → R ↦ fun j : Fin 1 ↦
        ops.foldl (fun t op ↦ op.apply 0 t) (initTape x) (j.1 : ℤ)) =
      (fun x : Fin N → R ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x p) := by
    funext x j; fin_cases j
    change foldOps 0 ops (initTape x) 0 = MvPolynomial.eval x p
    dsimp only [ops]
    rw [foldOps_append, foldOps_cons, foldOps_nil]
    have hcopy := BSSOp.apply_zero_self (BSSOp.copy 0 (N : ℤ) : BSSOp R)
      (foldOps 0 (compilePolyOps N p (N : ℤ)) (initTape x))
    simp only [BSSOp.dst_copy, BSSOp.value_copy, zero_add] at hcopy
    rw [hcopy, foldOps_compilePolyOps_initTape p (le_refl _)]
  rw [← hfn]
  exact IsBSSComputable.ofOps N 1 ops

end PolynomialCompilation

section AtomicPolynomialSets

private def polySignBody {R : Type*} [Ring R] (N : ℕ) (accLt accEq accGt : Bool) :
    Fin 4 → GraphNode R (Fin 4)
  | ⟨0, _⟩ => .branch (N : ℤ) (if accLt then 1 else 2) (if accEq then 1 else 2)
      (if accGt then 1 else 2)
  | ⟨1, _⟩ => .compute (.const 0 1) 3
  | ⟨2, _⟩ => .compute (.const 0 0) 3
  | ⟨3, _⟩ => .output

private lemma isBSSDecidable_polySign {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) (accLt accEq accGt : Bool) :
    IsBSSDecidable {x : Fin N → R |
      (MvPolynomial.eval x p < 0 ∧ accLt = true) ∨
      (MvPolynomial.eval x p = 0 ∧ accEq = true) ∨
      (0 < MvPolynomial.eval x p ∧ accGt = true)} := by
  let ops := compilePolyOps N p (N : ℤ)
  let body := polySignBody (R := R) N accLt accEq accGt
  let M : BSSMachine R N 1 :=
    mkGraphMachine (.inl ⟨0, Nat.zero_lt_succ _⟩) (prefixNode ops (0 : Fin 4) body)
  have hfinish : ∀ (b : Bool) (t : ℤ → R),
      M.runFrom 2 (mkGraphConfig (σ := PrefixState ops.length (Fin 4))
        (.inr (if b then (1 : Fin 4) else 2)) 0 t) =
      some (fun _ : Fin 1 ↦ if b then (1 : R) else 0) := by
    intro b t; cases b
    · have h1 := step_mkGraphMachine_of_compute (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        (s := .inr 2) (h := 0) (t := t) (by simp [body, polySignBody]; constructor <;> rfl)
      have h2 := step_mkGraphMachine_of_output (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        (s := .inr 3) (h := 0) (t := (BSSOp.const 0 (0 : R)).apply 0 t)
        (by simp [body, polySignBody])
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [M]
      rw [BSSMachine.runFrom_succ_of_step_inr _ 1 h1, BSSMachine.runFrom_succ_of_step_inl _ 0 h2]
      congr 1; ext j; fin_cases j
      simpa using BSSOp.apply_zero_self (BSSOp.const 0 (0 : R)) t
    · have h1 := step_mkGraphMachine_of_compute (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        (s := .inr 1) (h := 0) (t := t) (by simp [body, polySignBody]; constructor <;> rfl)
      have h2 := step_mkGraphMachine_of_output (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        (s := .inr 3) (h := 0) (t := (BSSOp.const 0 (1 : R)).apply 0 t)
        (by simp [body, polySignBody])
      simp only [↓reduceIte]
      dsimp only [M]
      rw [BSSMachine.runFrom_succ_of_step_inr _ 1 h1, BSSMachine.runFrom_succ_of_step_inl _ 0 h2]
      congr 1; ext j; fin_cases j
      simpa using BSSOp.apply_zero_self (BSSOp.const 0 (1 : R)) t
  have hrun : ∀ (x : Fin N → R),
      let b := if MvPolynomial.eval x p < 0 then accLt
        else if MvPolynomial.eval x p = 0 then accEq else accGt
      M.runSteps (ops.length + 1 + 3) x = some (fun _ : Fin 1 ↦ if b then (1 : R) else 0) := by
    intro x; dsimp only
    have hpre : BSSReachesIn M (ops.length + 1) (M.initConfig x)
        (mkGraphConfig (σ := PrefixState ops.length (Fin 4)) (.inr 0) 0
          (foldOps 0 ops (initTape x))) := by
      dsimp only [M]; rw [mkGraphMachine_initConfig]
      exact prefix_run_reaches ops (0 : Fin 4) body (initTape x)
    have hval : foldOps 0 ops (initTape x) (0 + (N : ℤ)) = MvPolynomial.eval x p := by
      rw [zero_add]; exact foldOps_compilePolyOps_initTape p (le_refl _) x
    have hbr : prefixNode ops (0 : Fin 4) body (.inr 0) =
        .branch (N : ℤ) (.inr (if accLt then 1 else 2)) (.inr (if accEq then 1 else 2))
          (.inr (if accGt then 1 else 2)) := by
      simp [body, polySignBody]
    rw [BSSMachine.runSteps_def, reachesIn_runFrom_add M hpre 3]
    rcases lt_trichotomy (MvPolynomial.eval x p) 0 with hlt | heq | hgt
    · rw [ite_eq_left hlt]
      have hs := step_mkGraphMachine_of_branch_lt (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        hbr (hval.symm ▸ hlt)
      rw [M.runFrom_succ_of_step_inr 2 hs, hfinish accLt]
    · rw [ite_eq_right (not_lt.mpr (le_of_eq heq.symm)), ite_eq_left heq]
      have hs := step_mkGraphMachine_of_branch_eq (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        hbr (hval.symm ▸ heq)
      rw [M.runFrom_succ_of_step_inr 2 hs, hfinish accEq]
    · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), ite_eq_right (ne_of_gt hgt)]
      have hs := step_mkGraphMachine_of_branch_gt (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops (0 : Fin 4) body)
        hbr (hval.symm ▸ hgt)
      rw [M.runFrom_succ_of_step_inr 2 hs, hfinish accGt]
  rw [isBSSDecidable_iff_exists_eval]
  refine ⟨M, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hb : (if MvPolynomial.eval x p < 0 then accLt
        else if MvPolynomial.eval x p = 0 then accEq else accGt) = true := by
      rcases hx with ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩
      · simp [h, hb]
      · simp [h, hb]
      · simp [not_lt.mpr (le_of_lt h), ne_of_gt h, hb]
    have hr := hrun x; simp only [hb, ↓reduceIte] at hr
    exact (M.mem_eval_iff x _).mpr ⟨ops.length + 1 + 3, hr⟩
  · have hb : (if MvPolynomial.eval x p < 0 then accLt
        else if MvPolynomial.eval x p = 0 then accEq else accGt) = false := by
      rcases lt_trichotomy (MvPolynomial.eval x p) 0 with hlt | heq | hgt
      · have hne : accLt ≠ true := fun h ↦ hx (Or.inl ⟨hlt, h⟩)
        rw [ite_eq_left hlt]; exact Bool.eq_false_iff.mpr hne
      · have hne : accEq ≠ true := fun h ↦ hx (Or.inr (Or.inl ⟨heq, h⟩))
        rw [ite_eq_right (not_lt.mpr (le_of_eq heq.symm)), ite_eq_left heq]
        exact Bool.eq_false_iff.mpr hne
      · have hne : accGt ≠ true := fun h ↦ hx (Or.inr (Or.inr ⟨hgt, h⟩))
        rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), ite_eq_right (ne_of_gt hgt)]
        exact Bool.eq_false_iff.mpr hne
    have hr := hrun x; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr
    exact (M.mem_eval_iff x _).mpr ⟨ops.length + 1 + 3, hr⟩

/-- The zero set `{x : Fin N → R | MvPolynomial.eval x p = 0}` of any multivariate polynomial is
BSS-decidable. -/
theorem isBSSDecidable_eval_eq_zero {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) :
    IsBSSDecidable {x : Fin N → R | MvPolynomial.eval x p = 0} := by
  simpa using isBSSDecidable_polySign p false true false

/-- The positivity set `{x : Fin N → R | 0 < MvPolynomial.eval x p}` of any multivariate
polynomial is BSS-decidable. -/
theorem isBSSDecidable_eval_pos {R : Type*} [CommRing R] [LinearOrder R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) :
    IsBSSDecidable {x : Fin N → R | 0 < MvPolynomial.eval x p} := by
  simpa using isBSSDecidable_polySign p false false true

end AtomicPolynomialSets

section CoordinateFreeClosure

/-- On `Fin N → R`, coordinate-free BSS-decidability coincides with `IsBSSDecidable`. -/
theorem isBSSDecidableOn_fin_iff {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) : IsBSSDecidableOn A ↔ IsBSSDecidable A := by
  simpa [Function.comp_id] using isBSSDecidableOn_iff_equiv (Equiv.refl (Fin N)) A

/-- On `Fin N → R`, coordinate-free BSS-semidecidability coincides with `IsBSSSemidecidable`. -/
theorem isBSSSemidecidableOn_fin_iff {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) : IsBSSSemidecidableOn A ↔ IsBSSSemidecidable A := by
  simpa [Function.comp_id] using isBSSSemidecidableOn_iff_equiv (Equiv.refl (Fin N)) A

/-- The empty subset of `ι → R` is BSS-decidable. -/
theorem isBSSDecidableOn_empty {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι] :
    IsBSSDecidableOn (∅ : Set (ι → R)) := by
  rw [isBSSDecidableOn_iff, Set.preimage_empty]
  exact isBSSDecidable_empty

/-- The universal subset of `ι → R` is BSS-decidable. -/
theorem isBSSDecidableOn_univ {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι] :
    IsBSSDecidableOn (Set.univ : Set (ι → R)) := by
  rw [isBSSDecidableOn_iff, Set.preimage_univ]
  exact isBSSDecidable_univ

/-- The complement of a BSS-decidable subset of `ι → R` is BSS-decidable. -/
theorem IsBSSDecidableOn.compl {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι]
    {A : Set (ι → R)} (hA : IsBSSDecidableOn A) : IsBSSDecidableOn Aᶜ := by
  rw [isBSSDecidableOn_iff, Set.preimage_compl]
  exact IsBSSDecidable.compl hA

/-- The union of two BSS-decidable subsets of `ι → R` is BSS-decidable. -/
theorem IsBSSDecidableOn.union {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι]
    {A B : Set (ι → R)} (hA : IsBSSDecidableOn A) (hB : IsBSSDecidableOn B) :
    IsBSSDecidableOn (A ∪ B) := by
  rw [isBSSDecidableOn_iff, Set.preimage_union]
  exact IsBSSDecidable.union hA hB

/-- The intersection of two BSS-decidable subsets of `ι → R` is BSS-decidable. -/
theorem IsBSSDecidableOn.inter {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι]
    {A B : Set (ι → R)} (hA : IsBSSDecidableOn A) (hB : IsBSSDecidableOn B) :
    IsBSSDecidableOn (A ∩ B) := by
  rw [isBSSDecidableOn_iff, Set.preimage_inter]
  exact IsBSSDecidable.inter hA hB

/-- Every BSS-decidable subset of `ι → R` is BSS-semidecidable. -/
theorem IsBSSDecidableOn.isBSSSemidecidableOn {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι]
    {A : Set (ι → R)} (hA : IsBSSDecidableOn A) : IsBSSSemidecidableOn A :=
  IsBSSDecidable.isBSSSemidecidable hA

/-- The union of two BSS-semidecidable subsets of `ι → R` is BSS-semidecidable. -/
theorem IsBSSSemidecidableOn.union {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι]
    {A B : Set (ι → R)} (hA : IsBSSSemidecidableOn A) (hB : IsBSSSemidecidableOn B) :
    IsBSSSemidecidableOn (A ∪ B) := by
  rw [isBSSSemidecidableOn_iff, Set.preimage_union]
  exact IsBSSSemidecidable.union hA hB

/-- The intersection of two BSS-semidecidable subsets of `ι → R` is BSS-semidecidable. -/
theorem IsBSSSemidecidableOn.inter {R ι : Type*} [Ring R] [LinearOrder R] [Fintype ι]
    {A B : Set (ι → R)} (hA : IsBSSSemidecidableOn A) (hB : IsBSSSemidecidableOn B) :
    IsBSSSemidecidableOn (A ∩ B) := by
  rw [isBSSSemidecidableOn_iff, Set.preimage_inter]
  exact IsBSSSemidecidable.inter hA hB

/-- Post's theorem on `ι → R`: if both `A` and `Aᶜ` are BSS-semidecidable, then `A` is
BSS-decidable. -/
theorem IsBSSDecidableOn.of_semidecidableOn_and_compl {R ι : Type*} [Ring R] [LinearOrder R]
    [Fintype ι] {A : Set (ι → R)} (hA : IsBSSSemidecidableOn A)
    (hAc : IsBSSSemidecidableOn Aᶜ) : IsBSSDecidableOn A := by
  rw [isBSSSemidecidableOn_iff, Set.preimage_compl] at hAc
  exact IsBSSDecidable.of_semidecidable_and_compl hA hAc

end CoordinateFreeClosure

end PaperLib.Computability

namespace PaperLib.IsSemialgebraic

open PaperLib.Computability

/-- Every semialgebraic subset of `Fin N → R` over an ordered commutative ring `R` is
BSS-decidable. -/
theorem isBSSDecidable {R : Type*} [CommRing R] [LinearOrder R]
    {N : ℕ} {s : Set (Fin N → R)} (hs : TauCeti.IsSemialgebraic s) : IsBSSDecidable s :=
  hs.induction isBSSDecidable_eval_eq_zero isBSSDecidable_eval_pos
    (fun _ _ h ↦ h.compl) (fun _ _ _ _ h₁ h₂ ↦ h₁.union h₂)

/-- Every semialgebraic subset of `Fin N → R` over an ordered commutative ring `R` is
BSS-semidecidable. -/
theorem isBSSSemidecidable {R : Type*} [CommRing R] [LinearOrder R]
    {N : ℕ} {s : Set (Fin N → R)} (hs : TauCeti.IsSemialgebraic s) : IsBSSSemidecidable s :=
  (isBSSDecidable hs).isBSSSemidecidable

/-- Every semialgebraic subset of `ι → R` (`[Fintype ι]`) over an ordered commutative ring `R` is
BSS-decidable. -/
theorem isBSSDecidableOn {R ι : Type*} [CommRing R] [LinearOrder R]
    [Fintype ι] {s : Set (ι → R)} (hs : TauCeti.IsSemialgebraic s) : IsBSSDecidableOn s :=
  isBSSDecidable (hs.preimage_comp (Fintype.equivFin ι))

/-- Every semialgebraic subset of `ι → R` (`[Fintype ι]`) over an ordered commutative ring `R` is
BSS-semidecidable. -/
theorem isBSSSemidecidableOn {R ι : Type*} [CommRing R]
    [LinearOrder R] [Fintype ι] {s : Set (ι → R)} (hs : TauCeti.IsSemialgebraic s) :
    IsBSSSemidecidableOn s :=
  (isBSSDecidableOn hs).isBSSSemidecidableOn

end PaperLib.IsSemialgebraic

namespace PaperLib.Computability

section SemialgebraicAndFirstOrder

/-- Over any ordered commutative ring `R` with semialgebraic projections, every subset of `ι → R`
defined by a first-order formula in the language of ordered rings with parameters `f : A → R` is
BSS-decidable. -/
theorem isBSSDecidableOn_setOf_realize_orderRing (R : Type*) {A ι : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] [FirstOrder.Language.order.Structure R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    [(FirstOrder.Language.ring.sum FirstOrder.Language.order).OrderedStructure R]
    [TauCeti.HasSemialgebraicProjections R] [Fintype ι]
    (φ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).Formula (A ⊕ ι))
    (f : A → R) :
    IsBSSDecidableOn {v : ι → R | φ.Realize (Sum.elim f v)} :=
  PaperLib.IsSemialgebraic.isBSSDecidableOn (φ.isSemialgebraic_setOf_realize_sumElim f)

/-- Over any ordered commutative ring `R` with semialgebraic projections, every subset of `ι → R`
definable with parameters from `A ⊆ R` in the first-order language of ordered rings is
BSS-decidable. -/
theorem isBSSDecidableOn_of_definable_orderRing (R : Type*) {ι : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] [FirstOrder.Language.order.Structure R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    [(FirstOrder.Language.ring.sum FirstOrder.Language.order).OrderedStructure R]
    [TauCeti.HasSemialgebraicProjections R] [Fintype ι]
    {A : Set R} {s : Set (ι → R)}
    (hs : A.Definable (FirstOrder.Language.ring.sum FirstOrder.Language.order) s) :
    IsBSSDecidableOn s :=
  PaperLib.IsSemialgebraic.isBSSDecidableOn hs.isSemialgebraic

/-- Over `ℝ`, every subset of `ι → ℝ` defined by a first-order formula in the language of ordered
rings with real parameters `f : A → ℝ` is BSS-decidable. -/
theorem isBSSDecidableOn_setOf_realize_real {A ι : Type*} [Fintype ι]
    (φ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).Formula (A ⊕ ι))
    (f : A → ℝ) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := FirstOrder.Language.orderStructure ℝ
    IsBSSDecidableOn {v : ι → ℝ | φ.Realize (Sum.elim f v)} := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  exact isBSSDecidableOn_setOf_realize_orderRing ℝ φ f

/-- Over `ℝ`, every subset of `Fin N → ℝ` defined by a first-order formula in the language of
ordered rings with real parameters `f : A → ℝ` is BSS-decidable. -/
theorem isBSSDecidable_setOf_realize_real {A : Type*} {N : ℕ}
    (φ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).Formula (A ⊕ Fin N))
    (f : A → ℝ) :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := FirstOrder.Language.orderStructure ℝ
    IsBSSDecidable {v : Fin N → ℝ | φ.Realize (Sum.elim f v)} := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  exact (isBSSDecidableOn_fin_iff _).mp (isBSSDecidableOn_setOf_realize_real φ f)

/-- The closed unit disk `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1}` in `ℝ²` is BSS-decidable. -/
theorem isBSSDecidable_unitDisk_fin_two :
    IsBSSDecidable {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  have hset : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} =
      {x : Fin 2 → ℝ | MvPolynomial.eval x p ≤ 0} := by
    ext x; simp [p]
  rw [hset]
  exact PaperLib.IsSemialgebraic.isBSSDecidable (TauCeti.isSemialgebraic_eval_nonpos p)

end SemialgebraicAndFirstOrder

end PaperLib.Computability
