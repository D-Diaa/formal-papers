module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.TaylorRouquierPseudotrace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation
import TauCeti.RingTheory.Semisimple.Wedderburn.Split
/-! # Taylor--Rouquier Pseudotrace Reconstruction and Congruence-Limit Gluing

Develops representation constructors, formal characteristic polynomials, trace-kernel quotients,
and monoid-algebra pushforwards for `PolynomialLaw.TaylorRouquierPseudotrace`, proves the
Taylor--Rouquier--Chenevier reconstruction theorem over an algebraically closed field of
characteristic `0` with automatic continuity, and establishes the congruence-limit reconstruction
theorem for `ϖ`-adically complete rings under standard Lean axioms.

## Main definitions

* `pseudotraceComap`, `pseudotraceOfMatrixAlgHom`, `pseudotraceOfRepresentation`,
  `mapMonoidAlgebraPseudotrace`: pullback, representation constructors, and pushforward for
  `PolynomialLaw.TaylorRouquierPseudotrace`.
* `pseudotraceCharpoly`: formal characteristic polynomial of an algebra element under a
  degree-`n` pseudotrace over a field.
* `IsNondegeneratePseudotrace`, `pseudotraceKer`, `pseudotraceQuotient`: nondegeneracy, trace
  kernel, and nondegenerate quotient of a Taylor--Rouquier pseudotrace.

## Main results

* `aeval_pseudotraceCharpoly_eq_zero`: Cayley--Hamilton identity for nondegenerate pseudotraces
  in characteristic `0`.
* `taylor_reconstruction`: Taylor--Rouquier--Chenevier reconstruction over an algebraically closed
  field of characteristic `0`.
* `taylor_reconstruction_continuous`: automatic continuity of reconstruction for topological group
  algebras.
* `taylor_congruence_limit` and `taylor_congruence_limit_reconstruction`: uniform `ϖ`-adic limit
  and continuous semisimple reconstruction of compatible congruence families.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), 281-332.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*,
  J. Algebra 180 (1996), 571-586.
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, in *Automorphic Forms and Galois Representations*,
  Cambridge Univ. Press (2014), 221-285.
-/
public section
noncomputable section
namespace PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
open scoped Polynomial
open PolynomialLaw (DeterminantLaw symmTrace symmTraceMultilinearMap TaylorRouquierPseudotrace
  symmTrace_zero symmTrace_succ symmTrace_one symmTrace_two symmTrace_comp_equiv symmTrace_map
  symmTraceMultilinearMap_apply)
open Function (update update_self update_of_ne update_eq_self)
open Polynomial (C X aeval coeff_one coeff_C_mul coeff_X_pow aeval_C aeval_X)
open MonoidAlgebra (of of_apply)
open Fin (last snoc snoc_last snoc_castSucc)
open Matrix (single trace_one trace_mul_comm)
open Ideal.Quotient (mk mkₐ mk_surjective)
open Module (finrank)
open Fintype (card_fin sum_prod_type sum_sigma)
open LinearMap (comp_apply)
open AlgHom (toLinearMap_apply)
open Finset (univ range sum_congr sum_eq_zero mem_univ sum_eq_single_of_mem sum_const card_univ
  mul_sum sum_mul sum_add_distrib sum_sub_distrib sum_neg_distrib prod_range_succ prod_eq_zero
  mem_range)
universe u v w w'

/-! ### Part 1: Constructors and Characteristic Polynomials for Taylor--Rouquier Pseudotraces -/

private def finBasis (R : Type*) (V : Type*) [CommRing R] [StrongRankCondition R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V] :
    Module.Basis (Fin (finrank R V)) R V := (Module.Free.chooseBasis R V).reindex
  (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex]))

private theorem matrix_single_mul_single {R : Type u} [CommRing R] {n : ℕ} (a b c d : Fin n) :
    single a b (1 : R) * single c d 1 = if b = c then single a d 1 else 0 := by
  ext p q; rw [Matrix.mul_apply, sum_eq_single_of_mem b (mem_univ _) fun _ _ hr => by
    simp [single, hr.symm]]
  by_cases hbc : b = c <;> by_cases hap : a = p <;> by_cases hdq : d = q <;>
    simp [single, hbc, hap, hdq, eq_comm]

private theorem matrix_eq_sum_single {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M = ∑ pq : Fin n × Fin n, M pq.1 pq.2 • single pq.1 pq.2 (1 : R) := by
  ext x y; rw [Matrix.sum_apply, sum_prod_type,
    sum_eq_single_of_mem x (mem_univ _) fun _ _ ha => sum_eq_zero fun _ _ => by simp [single, ha],
    sum_eq_single_of_mem y (mem_univ _) fun _ _ hb => by simp [single, hb]]; simp [single]

private theorem symmTrace_pi_sum_smul {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (T : A →ₗ[R] R) {m : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin m → ι → R) (f : Fin m → ι → A) :
    symmTrace T m (fun r => ∑ x : ι, c r x • f r x) =
      ∑ φ : Fin m → ι, (∏ r : Fin m, c r (φ r)) * symmTrace T m (fun r => f r (φ r)) := by
  simpa [symmTraceMultilinearMap_apply, MultilinearMap.map_smul_univ, smul_eq_mul] using
    (symmTraceMultilinearMap T m).map_sum (fun r x => c r x • f r x)

section RingOps
variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] {n : ℕ}

/-- Pullback of a Taylor--Rouquier pseudotrace along an `R`-algebra homomorphism. -/
def pseudotraceComap (T : TaylorRouquierPseudotrace R B n) (φ : A →ₐ[R] B) :
    TaylorRouquierPseudotrace R A n where
  toLinearMap := T.toLinearMap.comp φ.toLinearMap
  map_one := by simpa only [comp_apply, toLinearMap_apply, map_one] using T.map_one
  map_mul_comm a b := by
    simpa only [comp_apply, toLinearMap_apply, map_mul] using T.map_mul_comm (φ a) (φ b)
  symmTrace_succ_eq_zero a := by
    have h := symmTrace_map (T.toLinearMap.comp φ.toLinearMap) T.toLinearMap
      (RingHom.id R) φ.toRingHom (fun _ => rfl) (n + 1) a
    rw [RingHom.id_apply] at h
    exact h.symm.trans (T.symmTrace_succ_eq_zero _)

theorem pseudotraceComap_apply (T : TaylorRouquierPseudotrace R B n) (φ : A →ₐ[R] B) (a : A) :
    pseudotraceComap T φ a = T (φ a) := by rfl

/-- Degree-`n` Taylor--Rouquier pseudotrace attached to `ρ : A →ₐ[R] Matrix (Fin n) (Fin n) R`. -/
def pseudotraceOfMatrixAlgHom (ρ : A →ₐ[R] Matrix (Fin n) (Fin n) R) :
    TaylorRouquierPseudotrace R A n :=
  (DeterminantLaw.ofMatrixRep ρ).toPseudotrace

@[simp] theorem pseudotraceOfMatrixAlgHom_apply (ρ : A →ₐ[R] Matrix (Fin n) (Fin n) R) (a : A) :
    pseudotraceOfMatrixAlgHom ρ a = (ρ a).trace := by
  rw [pseudotraceOfMatrixAlgHom, DeterminantLaw.toPseudotrace_apply,
    DeterminantLaw.trace_ofMatrixRep]

/-- The Taylor--Rouquier pseudotrace attached to `ρ : A →ₐ[R] Module.End R V`. -/
def pseudotraceOfRepresentation (V : Type*) [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] (ρ : A →ₐ[R] Module.End R V) :
    TaylorRouquierPseudotrace R A (finrank R V) where
  toLinearMap := (LinearMap.trace R V).comp ρ.toLinearMap
  map_one := by
    rcases subsingleton_or_nontrivial R with _ | _ <;> [exact Subsingleton.elim _ _; simp]
  map_mul_comm a b := by
    simp only [comp_apply, toLinearMap_apply, map_mul]
    exact LinearMap.trace_mul_comm R (ρ a) (ρ b)
  symmTrace_succ_eq_zero a := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · let b := finBasis R V
      let ρM : A →ₐ[R] Matrix (Fin (finrank R V)) (Fin (finrank R V)) R :=
        (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ
      have hlin : (LinearMap.trace R V).comp ρ.toLinearMap =
          (DeterminantLaw.ofMatrixRep ρM).trace := LinearMap.ext fun x => by
        rw [DeterminantLaw.trace_ofMatrixRep]
        simp only [comp_apply, toLinearMap_apply, ρM, AlgHom.comp_apply]
        exact LinearMap.trace_eq_matrix_trace R b (ρ x)
      rw [hlin]
      exact (DeterminantLaw.ofMatrixRep ρM).symmTrace_trace_succ_eq_zero a

theorem pseudotraceOfRepresentation_apply (V : Type*) [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (ρ : A →ₐ[R] Module.End R V) (a : A) :
    pseudotraceOfRepresentation V ρ a = LinearMap.trace R V (ρ a) := by rfl

end RingOps

section CharpolyOps
variable {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A] {n : ℕ}

/-- The formal characteristic polynomial of `a : A` under `T : TaylorRouquierPseudotrace K A n`. -/
def pseudotraceCharpoly (T : TaylorRouquierPseudotrace K A n) (a : A) : K[X] :=
  ∑ k ∈ range (n + 1),
    C (((-1 : K) ^ k / (k.factorial : K)) * symmTrace T.toLinearMap k (fun _ => a)) * X ^ (n - k)

theorem pseudotraceCharpoly_coeff (T : TaylorRouquierPseudotrace K A n) (a : A) {k : ℕ}
    (hk : k ≤ n) :
    (pseudotraceCharpoly T a).coeff (n - k) =
      ((-1 : K) ^ k / (k.factorial : K)) * symmTrace T.toLinearMap k (fun _ => a) := by
  rw [pseudotraceCharpoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le hk)) fun j hj hjk => by
    have := Nat.lt_succ_iff.mp (mem_range.mp hj); simp [show n - k ≠ n - j by omega]]; simp

theorem pseudotraceCharpoly_coeff_gt (T : TaylorRouquierPseudotrace K A n) (a : A) {d : ℕ}
    (hd : n < d) : (pseudotraceCharpoly T a).coeff d = 0 := by
  rw [pseudotraceCharpoly, ← Polynomial.lcoeff_apply, map_sum]
  exact sum_eq_zero fun j _ => by
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]; simp [show d ≠ n - j by omega]

/-- `pseudotraceCharpoly T a` is monic of degree `n`. -/
theorem pseudotraceCharpoly_monic (T : TaylorRouquierPseudotrace K A n) (a : A) :
    (pseudotraceCharpoly T a).Monic ∧ (pseudotraceCharpoly T a).natDegree = n := by
  have hlead : (pseudotraceCharpoly T a).coeff n = 1 := by
    simpa using pseudotraceCharpoly_coeff T a (Nat.zero_le n)
  have hdeg : (pseudotraceCharpoly T a).natDegree = n := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd => pseudotraceCharpoly_coeff_gt T a hd)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hlead], hdeg⟩

end CharpolyOps

private theorem symmTrace_snoc_const_rec {K : Type u} {B : Type v}
    [Field K] [CharZero K] [Ring B] [Algebra K B]
    (T : B →ₗ[K] K) (hT : ∀ x y, T (x * y) = T (y * x)) (a : B) : ∀ (m : ℕ) (y : B),
      (1 / (m.factorial : K)) * symmTrace T (m + 1) (snoc (α := fun _ => B) (fun _ => a) y) =
        ∑ k ∈ range (m + 1), ((-1 : K) ^ k / ((m - k).factorial : K)) *
          symmTrace T (m - k) (fun _ => a) * T (a ^ k * y)
  | 0, y => by simpa [symmTrace_succ] using congrArg T (snoc_last (n := 0) (α := fun _ => B) y _)
  | m + 1, y => by
    let S := snoc (n := m) (α := fun _ => B) (fun _ => a)
    rw [symmTrace_succ]
    have hcomp : (snoc (α := fun _ => B) (fun _ : Fin (m + 1) => a) y) ∘ Fin.castSucc =
        fun _ : Fin (m + 1) => a := funext fun i => snoc_castSucc (α := fun _ => B) y (fun _ => a) i
    simp_rw [hcomp, snoc_last (α := fun _ => B) y (fun _ => a),
      fun i : Fin (m + 1) => snoc_castSucc (α := fun _ => B) y (fun _ => a) i,
      fun i : Fin (m + 1) => show symmTrace T (m + 1)
          (update (fun _ : Fin (m + 1) => a) i (a * y)) = symmTrace T (m + 1) (S (a * y)) by
        let σ := Equiv.swap i (last m)
        rw [show update (fun _ : Fin (m + 1) => a) i (a * y) = S (a * y) ∘ σ from funext fun j => by
          by_cases hj : j = i
          · subst hj; dsimp only [S, σ]; simp
          · rw [update_of_ne hj, Function.comp_apply]
            obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr
              (show σ j ≠ last m from fun h => hj (σ.injective (by rw [h, Equiv.swap_apply_left])))
            rw [← hk]; exact (snoc_castSucc (α := fun _ => B) (a * y) (fun _ => a) k).symm,
          symmTrace_comp_equiv T hT σ]]
    rw [sum_const, card_univ, card_fin, nsmul_eq_mul,
      show (1 / ((m + 1).factorial : K)) * (symmTrace T (m + 1) (fun _ => a) * T y -
          ((m + 1 : ℕ) : K) * symmTrace T (m + 1) (S (a * y))) =
        (1 / ((m + 1).factorial : K)) * symmTrace T (m + 1) (fun _ => a) * T y -
          (1 / (m.factorial : K)) * symmTrace T (m + 1) (S (a * y)) by
          rw [Nat.factorial_succ, Nat.cast_mul]; field_simp,
      symmTrace_snoc_const_rec T hT a m (a * y)]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    simp only [pow_zero, Nat.sub_zero, one_mul]; congr 1; refine sum_congr rfl fun k _ => ?_
    rw [Nat.succ_sub_succ_eq_sub m k, pow_succ (a := a), mul_assoc (a ^ k) a y, pow_succ]; ring

@[simp] theorem pseudotraceCharpoly_ofMatrixAlgHom {K : Type u} {A : Type v}
    [Field K] [CharZero K] [Ring A] [Algebra K A] {n : ℕ}
    (ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (a : A) :
    pseudotraceCharpoly (pseudotraceOfMatrixAlgHom ρ) a = (ρ a).charpoly := by
  let tr := Matrix.traceLinearMap (Fin n) K K; let M := ρ a
  have hrev : ∀ k : ℕ, ((-1 : K) ^ k / (k.factorial : K)) * symmTrace tr k (fun _ => M) =
      M.charpolyRev.coeff k := fun k => by
    induction k using Nat.strongRecOn with
    | ind k ih => cases k with
      | zero => simp [Matrix.coeff_charpolyRev_zero]
      | succ m =>
        refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) ?_
        rw [Matrix.mul_coeff_charpolyRev_eq_neg_sum M (m + 1)]
        have hrec := symmTrace_snoc_const_rec tr (fun X Y => trace_mul_comm X Y) M m M
        rw [show snoc (n := m) (α := fun _ => Matrix (Fin n) (Fin n) K) (fun _ => M) M =
            fun _ => M from funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i] at hrec
        rw [show ((m + 1 : ℕ) : K) * (((-1 : K) ^ (m + 1) / ((m + 1).factorial : K)) *
              symmTrace tr (m + 1) (fun _ => M)) =
            (-1 : K) ^ (m + 1) * ((1 / (m.factorial : K)) * symmTrace tr (m + 1) (fun _ => M)) by
              rw [Nat.factorial_succ, Nat.cast_mul]; field_simp,
          hrec, mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [Nat.succ_sub_succ_eq_sub m j, ← ih (m - j) (by omega), ← pow_succ]
        have hsign : (-1 : K) ^ (m + 1) * (-1 : K) ^ j = - ((-1 : K) ^ (m - j)) := by
          rw [← pow_add, show m + 1 + j = (m - j) + 2 * j + 1 by omega, pow_add, pow_add, pow_one,
            Even.neg_one_pow (n := 2 * j) ⟨j, by ring⟩]; ring
        change (-1 : K) ^ (m + 1) * (((-1 : K) ^ j / ((m - j).factorial : K)) *
          symmTrace tr (m - j) (fun _ => M) * (M ^ (j + 1)).trace) = _
        linear_combination (symmTrace tr (m - j) (fun _ => M) * (M ^ (j + 1)).trace /
          ((m - j).factorial : K)) * hsign
  ext d; by_cases hdn : d ≤ n
  · have hc := pseudotraceCharpoly_coeff (pseudotraceOfMatrixAlgHom ρ) a (k :=
    n - d) (Nat.sub_le n d)
    rw [Nat.sub_sub_self hdn] at hc
    have hmap := symmTrace_map (pseudotraceOfMatrixAlgHom ρ).toLinearMap tr (RingHom.id K)
      ρ.toRingHom (fun r => by
        rw [RingHom.id_apply, TaylorRouquierPseudotrace.coe_toLinearMap,
          pseudotraceOfMatrixAlgHom_apply]; rfl) (n - d) (fun _ => a)
    rw [RingHom.id_apply] at hmap
    rw [hc, ← hmap, show ρ.toRingHom ∘ (fun _ : Fin (n - d) => a) = fun _ => M from rfl,
      hrev (n - d), Matrix.coeff_charpolyRev, ← Matrix.charpoly_coeff_eq_sum_minors M (n - d)
      (by simp)]
    simp only [card_fin, Nat.sub_sub_self hdn]; rfl
  · rw [pseudotraceCharpoly_coeff_gt (pseudotraceOfMatrixAlgHom ρ) a (not_le.mp hdn),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Matrix.charpoly_natDegree_eq_dim]; simpa using not_le.mp hdn)]

@[simp] theorem pseudotraceCharpoly_ofRepresentation {K : Type u} {A : Type v}
    [Field K] [CharZero K] [Ring A] [Algebra K A]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : A →ₐ[K] Module.End K V) (a : A) :
    pseudotraceCharpoly (pseudotraceOfRepresentation V ρ) a = (ρ a).charpoly := by
  let b := finBasis K V
  rw [show pseudotraceOfRepresentation V ρ =
      pseudotraceOfMatrixAlgHom ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ) by
        ext x; rw [TaylorRouquierPseudotrace.coe_toLinearMap,
          TaylorRouquierPseudotrace.coe_toLinearMap, pseudotraceOfRepresentation_apply,
          pseudotraceOfMatrixAlgHom_apply]
        exact LinearMap.trace_eq_matrix_trace K b (ρ x),
    pseudotraceCharpoly_ofMatrixAlgHom]
  exact LinearMap.charpoly_toMatrix (f := ρ a) b

/-! ### Part 2: Taylor--Rouquier--Chenevier Reconstruction Theorem -/

section Step1
variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}

/-- A Taylor--Rouquier pseudotrace is nondegenerate if `∀ y, T (x * y) = 0` implies `x = 0`. -/
def IsNondegeneratePseudotrace (T : TaylorRouquierPseudotrace R A n) : Prop :=
  ∀ x : A, (∀ y : A, T (x * y) = 0) → x = 0

theorem isNondegeneratePseudotrace_iff (T : TaylorRouquierPseudotrace R A n) :
    IsNondegeneratePseudotrace T ↔ ∀ x : A, (∀ y : A, T (x * y) = 0) → x = 0 := Iff.rfl

/-- The trace kernel `I_T = {x ∈ A | ∀ y, T (x * y) = 0}` of a Taylor--Rouquier pseudotrace. -/
def pseudotraceKer (T : TaylorRouquierPseudotrace R A n) : Ideal A :=
  { carrier := {x : A | ∀ y : A, T (x * y) = 0}
    add_mem' := fun hx hy z => by rw [add_mul, T.apply_add, hx z, hy z, add_zero]
    zero_mem' := fun z => by rw [zero_mul, T.apply_zero]
    smul_mem' := fun a x hx z => by
      change T.toLinearMap (a * x * z) = 0
      rw [mul_assoc, T.map_mul_comm a (x * z), mul_assoc]
      exact hx (z * a) }

theorem mem_pseudotraceKer_iff (T : TaylorRouquierPseudotrace R A n) {x : A} :
    x ∈ pseudotraceKer T ↔ ∀ y : A, T (x * y) = 0 := Iff.rfl

instance pseudotraceKer_isTwoSided (T : TaylorRouquierPseudotrace R A n) :
    (pseudotraceKer T).IsTwoSided :=
  ⟨fun a hx y => by
    have hx' : ∀ z, T (_ * z) = 0 := hx
    change T (_ * a * y) = 0; rw [mul_assoc]; exact hx' _⟩

private def pseudotraceQuotientLinearMap (T : TaylorRouquierPseudotrace R A n) :
    (A ⧸ pseudotraceKer T) →ₗ[R] R :=
  ⟨⟨Quotient.lift (s := Submodule.quotientRel (pseudotraceKer T)) T.toLinearMap fun a b hab => by
      have h0 : T ((a - b) * 1) = 0 := (Ideal.Quotient.eq.mp (Quotient.sound hab)) 1
      change T.toLinearMap ((a - b) * 1) = 0 at h0
      rw [mul_one, map_sub] at h0; exact sub_eq_zero.mp h0,
    fun x y => by
      obtain ⟨a, rfl⟩ := mk_surjective x; obtain ⟨b, rfl⟩ := mk_surjective y
      exact map_add _ a b⟩,
    fun r x => by obtain ⟨a, rfl⟩ := mk_surjective x; exact map_smul T.toLinearMap r a⟩

/-- Descent of `T : TaylorRouquierPseudotrace R A n` to the quotient `A ⧸ pseudotraceKer T`. -/
def pseudotraceQuotient (T : TaylorRouquierPseudotrace R A n) :
    TaylorRouquierPseudotrace R (A ⧸ pseudotraceKer T) n where
  toLinearMap := pseudotraceQuotientLinearMap T
  map_one := T.map_one
  map_mul_comm a b := by
    obtain ⟨a, rfl⟩ := mk_surjective a; obtain ⟨b, rfl⟩ := mk_surjective b
    exact T.map_mul_comm a b
  symmTrace_succ_eq_zero a := by
    choose f hf using fun i => mk_surjective (I := pseudotraceKer T) (a i)
    have ha : a = (mkₐ R (pseudotraceKer T)).toRingHom ∘ f := funext fun i => (hf i).symm
    rw [ha, symmTrace_map T.toLinearMap (pseudotraceQuotientLinearMap T) (RingHom.id R)
      (mkₐ R (pseudotraceKer T)).toRingHom (fun _ => rfl)]
    exact T.symmTrace_succ_eq_zero f

theorem pseudotraceQuotient_mk (T : TaylorRouquierPseudotrace R A n) (a : A) :
    pseudotraceQuotient T (mkₐ R (pseudotraceKer T) a) = T a := by rfl

theorem pseudotraceQuotient_isNondegenerate (T : TaylorRouquierPseudotrace R A n) :
    IsNondegeneratePseudotrace (pseudotraceQuotient T) := fun x hx => by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr fun b => hx (Ideal.Quotient.mk (pseudotraceKer T) b)

/-- For an idempotent `e`, `symmTrace T m (fun _ => e) = ∏ j ∈ range m, (T e - j)`. -/
theorem symmTrace_const_idempotent (T : A →ₗ[R] R) {e : A} (he : e * e = e) :
    ∀ m : ℕ, symmTrace T m (fun _ => e) = ∏ j ∈ range m, (T e - (j : R))
  | 0 => by simp
  | m + 1 => by
    rw [symmTrace_succ, prod_range_succ,
      show (fun _ : Fin (m + 1) => e) ∘ Fin.castSucc = fun _ : Fin m => e from rfl,
      ← symmTrace_const_idempotent T he m]
    simp_rw [fun i : Fin m => show update (fun _ : Fin m => e) i (e * e) = fun _ => e by
      rw [he, update_eq_self], sum_const, card_univ, card_fin, nsmul_eq_mul]; ring

end Step1

private def peirceSub {K : Type u} {B : Type v} [Field K] [Ring B] [Algebra K B] (u v : B) :
    Submodule K B where
  carrier := {w : B | u * w = w ∧ w * v = w}; zero_mem' := ⟨mul_zero u, zero_mul v⟩
  add_mem' hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

private def Corner (K : Type u) {B : Type v} [Field K] [Ring B] [Algebra K B]
    (e : B) (_ : e * e = e) : Type v := ↥(peirceSub (K := K) e e)

section Step2To5
variable {K : Type u} {B : Type v} [Field K] [Ring B] [Algebra K B]

private theorem symmTrace_pow_of_higher_zero (T : B →ₗ[K] K) {y : B}
    (hy : ∀ j : ℕ, 2 ≤ j → T (y ^ j) = 0) : ∀ (m : ℕ) (c : Fin m → ℕ),
      (∀ i, 1 ≤ c i) → symmTrace T m (fun i => y ^ c i) = ∏ i : Fin m, T (y ^ c i)
  | 0, _, _ => by simp
  | m + 1, c, hc => by
    rw [symmTrace_succ]
    have hcomp : (fun i : Fin (m + 1) => y ^ c i) ∘ Fin.castSucc = fun i => y ^ c i.castSucc := rfl
    rw [hcomp, symmTrace_pow_of_higher_zero T hy m _ fun i => hc i.castSucc,
      sum_eq_zero fun i _ => by
        let c' := update (fun j => c j.castSucc) i (c i.castSucc + c (last m))
        rw [show update (fun j => y ^ c j.castSucc) i (y ^ c i.castSucc * y ^ c (last m)) =
              fun j => y ^ c' j from funext fun j => by
            by_cases hj : j = i <;> [exact (by subst hj; simp [c', pow_add]); simp [c', hj]],
          symmTrace_pow_of_higher_zero T hy m c' fun j => by
            if hj : j = i then subst hj; simp only [c', update_self]; have := hc j.castSucc; omega
            else simp [c', hj, hc j.castSucc]]
        exact prod_eq_zero (mem_univ i) (by
          simp only [c', update_self]; have := hc i.castSucc; have := hc (last m)
          exact hy _ (by omega)), sub_zero, Fin.prod_univ_castSucc]

/-- Every nilpotent element has vanishing trace under a pseudotrace over a field. -/
theorem map_pow_eq_zero_of_isNilpotent {n : ℕ} (T : TaylorRouquierPseudotrace K B n)
    {x : B} (hx : IsNilpotent x) : ∀ k : ℕ, 1 ≤ k → T (x ^ k) = 0 := by
  obtain ⟨r, hr⟩ := hx
  have hdesc : ∀ d k : ℕ, 1 ≤ k → r ≤ k + d → T (x ^ k) = 0 := fun d => by
    induction d with
    | zero =>
      intro k _ hle
      rw [show x ^ k = 0 by rw [show k = r + (k - r) by omega, pow_add, hr, zero_mul],
        T.apply_zero]
    | succ d ih =>
      intro k hk hle
      have h := symmTrace_pow_of_higher_zero T.toLinearMap (y := x ^ k)
        (fun j hj => by rw [← pow_mul]; exact ih (k * j) (by nlinarith) (by nlinarith))
        (n + 1) (fun _ => 1) fun _ => le_rfl
      simp only [pow_one, Finset.prod_const, card_univ, card_fin] at h
      exact eq_zero_of_pow_eq_zero (h.symm.trans (T.symmTrace_succ_eq_zero _))
  exact fun k hk => hdesc r k hk (by omega)

/-- Cayley--Hamilton for a nondegenerate Taylor--Rouquier pseudotrace in characteristic `0`. -/
theorem aeval_pseudotraceCharpoly_eq_zero [CharZero K] {n : ℕ}
    (T : TaylorRouquierPseudotrace K B n) (hnd : IsNondegeneratePseudotrace T) (a : B) :
    aeval a (pseudotraceCharpoly T a) = 0 := by
  refine hnd _ fun y => ?_
  have hrec := symmTrace_snoc_const_rec T.toLinearMap T.map_mul_comm a n y
  rw [T.symmTrace_succ_eq_zero, mul_zero] at hrec
  rw [show T (aeval a (pseudotraceCharpoly T a) * y) = (-1 : K) ^ n * ∑ k ∈ range (n + 1),
        ((-1 : K) ^ k / ((n - k).factorial : K)) * symmTrace T.toLinearMap (n - k) (fun _ => a) *
          T.toLinearMap (a ^ k * y) by
    change T.toLinearMap _ = _
    rw [pseudotraceCharpoly, map_sum, sum_mul, map_sum, ← Finset.sum_range_reflect, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    simp only [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul,
      show symmTrace T.toLinearMap (n + 1 - 1 - k) (fun _ => a) =
        symmTrace T.toLinearMap (n - k) (fun _ => a) by rw [hsub1], hsub1, Nat.sub_sub_self hkn]
    rw [show (-1 : K) ^ (n - k) = (-1 : K) ^ n * (-1 : K) ^ k by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add,
        Even.neg_one_pow (n := 2 * k) ⟨k, by ring⟩, mul_one]]
    change _ = (-1 : K) ^ n * (((-1 : K) ^ k / ((n - k).factorial : K)) *
      symmTrace T.toLinearMap (n - k) (fun _ => a) * T.toLinearMap (a ^ k * y)); ring,
    ← hrec, mul_zero]

/-- The trace of any idempotent under a degree-`n` pseudotrace lies in `{0, ..., n}`. -/
theorem exists_nat_eq_idempotent_of_pseudotrace {n : ℕ} (T : TaylorRouquierPseudotrace K B n)
    {e : B} (he : e * e = e) : ∃ d : ℕ, d ≤ n ∧ T e = (d : K) := by
  have h := T.symmTrace_succ_eq_zero (fun _ => e)
  rw [symmTrace_const_idempotent T.toLinearMap he (n + 1), Finset.prod_eq_zero_iff] at h
  obtain ⟨d, hd, hde⟩ := h
  exact ⟨d, Nat.lt_succ_iff.mp (mem_range.mp hd), sub_eq_zero.mp hde⟩

/-- A nonzero idempotent has nonzero trace under a nondegenerate char-`0` pseudotrace. -/
theorem map_idempotent_ne_zero_of_pseudotrace [CharZero K] {n : ℕ}
    (T : TaylorRouquierPseudotrace K B n) (hnd : IsNondegeneratePseudotrace T)
    {e : B} (he : e * e = e) (hne : e ≠ 0) : T e ≠ 0 := fun hTe => by
  have hcp : pseudotraceCharpoly T e = X ^ n := by
    ext d; by_cases hdn : d ≤ n
    · have := pseudotraceCharpoly_coeff T e (k := n - d) (Nat.sub_le n d)
      rw [Nat.sub_sub_self hdn] at this; rw [this, coeff_X_pow]; by_cases hdeq : d = n
      · subst hdeq; rw [symmTrace_const_idempotent T.toLinearMap he]; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hdeq,
          symmTrace_const_idempotent T.toLinearMap he (n - d),
          prod_eq_zero (i := 0) (mem_range.mpr (by omega)) (by simpa using hTe), mul_zero]
    · rw [pseudotraceCharpoly_coeff_gt T e (not_le.mp hdn), coeff_X_pow,
        ite_eq_right_iff.mpr fun h => absurd (le_of_eq h) hdn]
  have h0 : e ^ n = 0 := by
    have := aeval_pseudotraceCharpoly_eq_zero T hnd e; rwa [hcp, map_pow, aeval_X] at this
  cases n with
  | zero => exact hne (by simpa [show (1 : B) = 0 by simpa using h0] using (mul_one e).symm)
  | succ m =>
    have hepow : ∀ k : ℕ, e ^ (k + 1) = e := fun k => by
      induction k with | zero => simp | succ k ih => rw [pow_succ, ih, he]
    exact hne (by rwa [hepow m] at h0)

private instance Corner.instRing {e : B} {he : e * e = e} : Ring (Corner K e he) :=
  { (peirceSub (K := K) e e).addCommGroup with
    mul := fun x y => ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2]⟩
    one := ⟨e, he, he⟩, mul_assoc := fun _ _ _ => Subtype.ext (mul_assoc _ _ _)
    one_mul := fun x => Subtype.ext x.2.1, mul_one := fun x => Subtype.ext x.2.2
    left_distrib := fun _ _ _ => Subtype.ext (left_distrib _ _ _)
    right_distrib := fun _ _ _ => Subtype.ext (right_distrib _ _ _)
    zero_mul := fun _ => Subtype.ext (zero_mul _), mul_zero := fun _ => Subtype.ext (mul_zero _) }

private instance Corner.instAlgebra {e : B} {he : e * e = e} : Algebra K (Corner K e he) :=
  let _ : Module K (Corner K e he) := (peirceSub (K := K) e e).module
  Algebra.ofModule (fun c x y => Subtype.ext (smul_mul_assoc c x.1 y.1))
    (fun c x y => Subtype.ext (mul_smul_comm c x.1 y.1))

private theorem symmTrace_append_orth_idempotent (T : B →ₗ[K] K) {f : B} (hf : f * f = f)
    {m : ℕ} (x : Fin m → B) (hx : ∀ i, x i * f = 0) :
    ∀ k : ℕ, symmTrace T (m + k) (Fin.append x (fun _ : Fin k => f)) =
      symmTrace T m x * ∏ j ∈ range k, (T f - (j : K))
  | 0 => by
    simp only [Nat.add_zero, Finset.range_zero, Finset.prod_empty, mul_one]; congr 1; ext i
    change Fin.addCases x (fun _ : Fin 0 => f) i = x i
    simp only [Fin.addCases, Nat.lt_of_lt_of_eq i.2 (Nat.add_zero m), ↓reduceDIte]; rfl
  | k + 1 => by
    let g : Fin ((m + k) + 1) → B := fun i => Fin.append x (fun _ : Fin (k + 1) => f) i
    change symmTrace T ((m + k) + 1) g = _; rw [symmTrace_succ]
    have hlast : g (last (m + k)) = f := by simp [g, Fin.append, Fin.addCases, last]
    have hca : g ∘ Fin.castSucc = Fin.append x (fun _ : Fin k => f) := funext fun i => by
      by_cases h : i.1 < m
      · simp only [Function.comp_apply, g, Fin.append, Fin.addCases, Fin.val_castSucc, h,
          ↓reduceDIte]; rfl
      · simp [g, Fin.append, Fin.addCases, h]
    have hca_i (i : Fin (m + k)) : g i.castSucc = Fin.append x (fun _ : Fin k => f) i :=
      congrFun hca i
    simp only [hlast, hca, hca_i]; rw [Fin.sum_univ_add,
      sum_eq_zero fun i _ => by
        rw [Fin.append_left, hx i, ← symmTraceMultilinearMap_apply,
          MultilinearMap.map_update_zero], zero_add]
    simp_rw [fun j : Fin k => show update (Fin.append x (fun _ : Fin k => f)) (Fin.natAdd m j)
        (Fin.append x (fun _ : Fin k => f) (Fin.natAdd m j) * f) =
        Fin.append x (fun _ : Fin k => f) by
      rw [Fin.append_right, hf]; exact Function.update_eq_self_iff.mpr (by simp [Fin.append_right])]
    rw [sum_const, card_univ, card_fin, nsmul_eq_mul,
      symmTrace_append_orth_idempotent T hf x hx k, prod_range_succ]; ring

private def restrictCorner [CharZero K] {n d : ℕ} (T : TaylorRouquierPseudotrace K B n) {e : B}
    (he : e * e = e) (hd : T e = (d : K)) (hdn : d ≤ n) :
    TaylorRouquierPseudotrace K (Corner K e he) d :=
  let Tc : Corner K e he →ₗ[K] K :=
    { toFun := fun x => T x.1, map_add' := fun _ _ => T.toLinearMap.map_add _ _,
      map_smul' := fun c _ => T.toLinearMap.map_smul c _ }
  { toLinearMap := Tc, map_one := hd, map_mul_comm := fun x y => T.map_mul_comm x.1 y.1
    symmTrace_succ_eq_zero := fun x => by
      have hcompat : ∀ (m : ℕ) (z : Fin m → Corner K e he),
          symmTrace Tc m z = symmTrace T.toLinearMap m (fun i => (z i).1) := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro z; rw [symmTrace_succ, symmTrace_succ, ih]; congr 1
          refine sum_congr rfl fun i _ => ?_; rw [ih]; congr 1; ext j
          by_cases hj : j = i <;> [exact (by subst hj; simp only [update_self]; rfl); simp [hj]]
      rw [hcompat]
      have hf : (1 - e) * (1 - e) = 1 - e := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, he]; abel
      have happ := symmTrace_append_orth_idempotent T.toLinearMap hf (fun i => (x i).1)
        (fun i => by rw [mul_sub, mul_one, (x i).2.2, sub_self]) (n - d)
      have hcast : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (f : Fin k₁ → B),
          symmTrace T.toLinearMap k₁ f = symmTrace T.toLinearMap k₂ fun i => f (i.cast h.symm) := by
        rintro k₁ _ rfl f; rfl
      rw [hcast (by omega : d + 1 + (n - d) = n + 1), T.symmTrace_succ_eq_zero] at happ
      have hTf : T.toLinearMap (1 - e) = ((n - d : ℕ) : K) := by
        rw [map_sub, T.map_one, show T.toLinearMap e = (d : K) from hd, Nat.cast_sub hdn]
      exact (mul_eq_zero.mp happ.symm).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj => by
        rw [hTf, sub_ne_zero]
        exact fun h => Nat.ne_of_gt (mem_range.mp hj) (Nat.cast_injective h)) }

private theorem restrictCorner_isNondegenerate [CharZero K] {n d : ℕ}
    (T : TaylorRouquierPseudotrace K B n) (hnd : IsNondegeneratePseudotrace T) {e : B}
    (he : e * e = e) (hd : T e = (d : K)) (hdn : d ≤ n) :
    IsNondegeneratePseudotrace (restrictCorner T he hd hdn) := fun x hx => Subtype.ext <|
  hnd x.1 fun z => by
    let zc : Corner K e he :=
      ⟨e * z * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩
    calc T (x.1 * z) = T (e * (x.1 * (e * z))) := by rw [← mul_assoc, x.2.1, ← mul_assoc, x.2.2]
      _ = T ((x.1 * (e * z)) * e) := T.map_mul_comm _ _
      _ = T (x.1 * zc.1) := by simp only [zc, mul_assoc]
      _ = 0 := hx zc

private theorem exists_sub_algebraMap_isNilpotent [IsAlgClosed K]
    (hno : ∀ e : B, e * e = e → e = 0 ∨ e = 1) (a : B) :
    ∀ (d : ℕ) (Q : K[X]), Q.natDegree ≤ d → Q ≠ 0 → aeval a Q = 0 →
      ∃ α : K, IsNilpotent (a - algebraMap K B α)
  | 0, Q, hdeg, hQ0, haQ => by
    have hQ := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : Q.coeff 0 ≠ 0 := fun h => hQ0 (by rw [hQ, h, map_zero]); rw [hQ, aeval_C] at haQ
    have h10 : (1 : B) = 0 := by
      simpa [← map_mul, inv_mul_cancel₀ hc0] using congrArg (algebraMap K B (Q.coeff 0)⁻¹ * ·) haQ
    exact ⟨0, 1, by simp [show a = 0 by simpa [h10] using (mul_one a).symm]⟩
  | d + 1, Q, hdeg, hQ0, haQ => by
    by_cases hdeg0 : Q.natDegree = 0
    · exact exists_sub_algebraMap_isNilpotent hno a d Q (by omega) hQ0 haQ
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q fun h =>
        hdeg0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
      let m := Q.rootMultiplicity α
      have hm : 0 < m := (Polynomial.rootMultiplicity_pos hQ0).mpr hα
      obtain ⟨R, hQR⟩ := Polynomial.pow_rootMultiplicity_dvd Q α
      have hR0 : R ≠ 0 := fun h => hQ0 (by rw [hQR, h, mul_zero])
      obtain ⟨U, V, hUV⟩ : IsCoprime ((X - C α) ^ m) R :=
        ((Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr fun ⟨S, hRS⟩ => by
          have := (Polynomial.le_rootMultiplicity_iff hQ0).mpr ⟨S, by rw [hQR, hRS, pow_succ]; ring⟩
          omega).pow_left
      let e := aeval a (U * (X - C α) ^ m); let f := aeval a (V * R)
      have hef1 : e + f = 1 := by change aeval a _ + _ = 1; rw [← map_add, hUV, map_one]
      have hef0 : e * f = 0 := by
        change aeval a _ * _ = 0; rw [← map_mul, show U * (X - C α) ^ m * (V * R) = U * V * Q by
          rw [hQR]; ring, map_mul, haQ, mul_zero]
      rcases hno e (by
          have := congrArg (e * ·) hef1; rwa [mul_add, hef0, add_zero, mul_one] at this)
        with he0 | he1
      · refine ⟨α, m, ?_⟩; have hf1 : f = 1 := by rwa [he0, zero_add] at hef1
        rw [← mul_one ((a - algebraMap K B α) ^ m), ← hf1, show (a - algebraMap K B α) ^ m * f =
            aeval a ((X - C α) ^ m * (V * R)) by simp [f, map_mul, map_pow, map_sub],
          show (X - C α) ^ m * (V * R) = V * Q by rw [hQR]; ring, map_mul, haQ, mul_zero]
      · have : Q.natDegree = m + R.natDegree := by
          rw [hQR, Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero α)) hR0,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        exact exists_sub_algebraMap_isNilpotent hno a d R (by omega) hR0 (by
          rw [← one_mul (aeval a R), ← he1, show e * aeval a R = aeval a (U * Q) by
            simp only [e, ← map_mul]; congr 1; rw [hQR]; ring, map_mul, haQ, mul_zero])

private theorem peirce_finiteDimensional [CharZero K] {n : ℕ}
    (T : TaylorRouquierPseudotrace K B n) (hnd : IsNondegeneratePseudotrace T) {p q : B}
    (hp : p * p = p) (hq : q * q = q) (hp0 : p ≠ 0)
    (hp1 : ∀ x : B, ∃ c : K, p * x * p = c • p) (hq1 : ∀ x : B, ∃ c : K, q * x * q = c • q) :
    FiniteDimensional K (peirceSub (K := K) p q) := by
  let M := peirceSub (K := K) p q
  have hTp : T p ≠ 0 := map_idempotent_ne_zero_of_pseudotrace T hnd hp hp0
  have hrel (u₁ u₂ : B) (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M) (v₁ v₂ : B)
      (hv₁ : q * v₁ = v₁ ∧ v₁ * p = v₁) (hv₂ : q * v₂ = v₂ ∧ v₂ * p = v₂) :
      T q * T (u₁ * v₁) * T (u₂ * v₂) = T p * T (u₂ * v₁) * T (u₁ * v₂) := by
    have hm {x y a : B} {c : K} (h1 : a * x = x) (h2 : y * a = y) (hc : a * (x * y) * a = c • a) :
        x * y = c • a := by rw [← hc, ← mul_assoc, h1, mul_assoc, h2]
    obtain ⟨c₁₁, hc₁₁⟩ := hp1 (u₁ * v₁); obtain ⟨c₂₂, hc₂₂⟩ := hp1 (u₂ * v₂)
    obtain ⟨c₁₂, hc₁₂⟩ := hp1 (u₁ * v₂); obtain ⟨d, hd⟩ := hq1 (v₁ * u₂)
    have h11 := hm hu₁.1 hv₁.2 hc₁₁; have h22 := hm hu₂.1 hv₂.2 hc₂₂
    have h12 := hm hu₁.1 hv₂.2 hc₁₂; have h21 := hm hv₁.1 hu₂.2 hd
    have hTa : c₁₁ * c₂₂ * T p = d * c₁₂ * T p := by
      simpa [map_smul, smul_eq_mul] using congrArg T.toLinearMap (calc
        (c₁₁ * c₂₂) • p = (u₁ * v₁) * (u₂ * v₂) := by rw [h11, h22, smul_mul_smul_comm, hp]
        _ = u₁ * (d • q) * v₂ := by rw [← h21]; simp only [mul_assoc]
        _ = (d * c₁₂) • p := by rw [mul_smul_comm, hu₁.2, smul_mul_assoc, h12, smul_smul])
    rw [show T (u₁ * v₁) = c₁₁ * T p by rw [h11, T.apply_smul],
      show T (u₂ * v₂) = c₂₂ * T p by rw [h22, T.apply_smul],
      show T (u₁ * v₂) = c₁₂ * T p by rw [h12, T.apply_smul],
      show T (u₂ * v₁) = d * T q by
        change T.toLinearMap (u₂ * v₁) = _; rw [T.map_mul_comm, h21]; simp]
    linear_combination (T p * T q) * hTa
  by_cases hM0 : ∀ u : M, u = 0
  · have : Subsingleton M := subsingleton_iff.mpr fun x y => by rw [hM0 x, hM0 y]
    exact inferInstance
  · push Not at hM0; obtain ⟨u₁, hu₁ne⟩ := hM0
    obtain ⟨z, hz⟩ : ∃ z : B, T (u₁.1 * z) ≠ 0 := by
      by_contra hall; push Not at hall; exact hu₁ne (Subtype.ext (hnd u₁.1 hall))
    let v₁ := q * z * p
    have hv (y : B) : q * (q * y * p) = q * y * p ∧ (q * y * p) * p = q * y * p :=
      ⟨by simp only [← mul_assoc, hq], by simp only [mul_assoc, hp]⟩
    have hconj (w : M) (y : B) : T (w.1 * y) = T (w.1 * (q * y * p)) := by
      change T.toLinearMap (w.1 * y) = T.toLinearMap _
      rw [show w.1 * y = p * (w.1 * q * y) by rw [← mul_assoc, ← mul_assoc, w.2.1, w.2.2],
        T.map_mul_comm]; simp only [mul_assoc]
    have huv1 : T (u₁.1 * v₁) ≠ 0 := by rwa [← hconj u₁ z]
    have hTpTq : T q = T p := mul_right_cancel₀ (mul_ne_zero huv1 huv1)
      (by have h := hrel u₁.1 u₁.1 u₁.2 u₁.2 v₁ v₁ (hv z) (hv z); rwa [mul_assoc, mul_assoc] at h)
    exact Module.Finite.of_surjective (LinearMap.toSpanSingleton K M u₁) fun u =>
      ⟨T (u.1 * v₁) / T (u₁.1 * v₁), Subtype.ext <| Eq.symm <| sub_eq_zero.mp <| hnd _ fun y => by
        have hrel' := hrel u₁.1 u.1 u₁.2 u.2 v₁ (q * y * p) (hv z) (hv y); rw [hTpTq] at hrel'
        have hprod := mul_left_cancel₀ hTp (by simpa only [mul_assoc] using hrel')
        change T.toLinearMap ((u.1 - (T (u.1 * v₁) / T (u₁.1 * v₁)) • u₁.1) * y) = 0
        rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul]
        change T (u.1 * y) - (T (u.1 * v₁) / T (u₁.1 * v₁)) * T (u₁.1 * y) = 0
        rw [hconj u y, hconj u₁ y, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff huv1, mul_comm]
        simpa only [mul_assoc] using hprod⟩

private theorem matrix_single_mul_mul_single {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    single a a (1 : R) * M * single b b 1 = M a b • single a b 1 := by
  ext r s; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_eq_single_of_mem b (mem_univ _) fun _ _ hk => by simp [single, hk.symm],
    sum_eq_single_of_mem a (mem_univ _) fun _ _ hk => by simp [single, hk.symm]]
  by_cases hr : a = r <;> by_cases hs : b = s <;> simp [single, hr, hs]

end Step2To5

private theorem finiteDimensional_and_isSemisimpleRing_of_nondegenerate {K : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] :
    ∀ (n : ℕ) (B : Type v) [Ring B] [Algebra K B] (T : TaylorRouquierPseudotrace K B n),
      IsNondegeneratePseudotrace T → FiniteDimensional K B ∧ IsSemisimpleRing B := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B _ _ T hnd
    have hfinish : FiniteDimensional K B → FiniteDimensional K B ∧ IsSemisimpleRing B := fun h => by
      have : FiniteDimensional K B := h
      have : IsArtinianRing B := isArtinian_of_tower K (S := B) (M := B) inferInstance
      obtain ⟨r, hr⟩ := IsArtinianRing.isNilpotent_jacobson B
      refine ⟨h, IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr <|
        eq_bot_iff.mpr fun x hx => hnd x fun y => ?_⟩
      change T.toLinearMap (x * y) = 0
      rw [T.map_mul_comm]
      simpa using map_pow_eq_zero_of_isNilpotent T ⟨r, by
        have hm := Ideal.pow_mem_pow ((Ring.jacobson B).mul_mem_left y hx) r
        rwa [hr, Ideal.zero_eq_bot, Submodule.mem_bot] at hm⟩ 1 le_rfl
    cases n with
    | zero =>
      have : Subsingleton B := subsingleton_iff.mpr fun x y => sub_eq_zero.mp <| hnd _ fun z => by
        simpa using T.symmTrace_succ_eq_zero (fun _ => (x - y) * z)
      exact hfinish inferInstance
    | succ m =>
      by_cases hIdem : ∃ e : B, e * e = e ∧ e ≠ 0 ∧ e ≠ 1
      · obtain ⟨e, he, he0, he1⟩ := hIdem
        obtain ⟨d, hdn, hTe⟩ := exists_nat_eq_idempotent_of_pseudotrace T he
        have hf : (1 - e) * (1 - e) = 1 - e := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, he]; abel
        have hTf : T (1 - e) = ((m + 1 - d : ℕ) : K) := by
          change T.toLinearMap (1 - e) = _
          rw [map_sub, T.map_one, show T.toLinearMap e = (d : K) from hTe, Nat.cast_sub hdn]
        have hd_lt : d < m + 1 := by
          by_contra hge
          exact map_idempotent_ne_zero_of_pseudotrace T hnd hf (sub_ne_zero.mpr (Ne.symm he1))
            (by rw [hTf, show m + 1 - d = 0 by omega, Nat.cast_zero])
        obtain ⟨hfdE, hssE⟩ := ih d hd_lt (Corner K e he) (restrictCorner T he hTe hdn)
          (restrictCorner_isNondegenerate T hnd he hTe hdn)
        obtain ⟨hfdF, hssF⟩ := ih (m + 1 - d) (by
            have : 1 ≤ d := Nat.pos_of_ne_zero fun h =>
              map_idempotent_ne_zero_of_pseudotrace T hnd he he0 (by rw [hTe, h, Nat.cast_zero])
            omega)
          (Corner K (1 - e) hf) (restrictCorner T hf hTf (Nat.sub_le (m + 1) d))
          (restrictCorner_isNondegenerate T hnd hf hTf (Nat.sub_le (m + 1) d))
        have extractPrim (e0 : B) (he0 : e0 * e0 = e0)
            (_ : FiniteDimensional K (Corner K e0 he0)) (_ : IsSemisimpleRing (Corner K e0 he0)) :
            ∃ (ι : Type) (_ : Fintype ι) (p : ι → B), (∑ a, p a) = e0 ∧
              (∀ a, p a * p a = p a ∧ p a ≠ 0 ∧ ∀ x : B, ∃ c : K, p a * x * p a = c • p a) := by
          let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation K (Corner K e0 he0)
          let idx := Σ i : Fin P.blockCount, Fin (P.degree i)
          let p0 (ab : idx) : Corner K e0 he0 := P.equiv.symm (Pi.single ab.1 (single ab.2 ab.2 1))
          refine ⟨idx, inferInstance, fun ab => (p0 ab).1, ?_, fun ab => ⟨?_, ?_, ?_⟩⟩
          · have h1 : (∑ ab : idx, p0 ab) = (1 : Corner K e0 he0) := P.equiv.injective <| by
              rw [map_sum, map_one]; ext i r s
              simp only [p0, AlgEquiv.apply_symm_apply, Finset.sum_apply, Pi.one_apply,
                Matrix.one_apply]
              rw [Matrix.sum_apply, sum_sigma, sum_eq_single_of_mem i (mem_univ _) fun _ _ hj =>
                sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne (Ne.symm hj)]]
              simp only [Pi.single_eq_same]
              rw [sum_eq_single_of_mem r (mem_univ _) fun _ _ hb => by simp [single, hb]]
              by_cases hrs : r = s <;> simp [single, hrs]
            let valHom : Corner K e0 he0 →+ B := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
            exact (map_sum valHom p0 univ).symm.trans (congrArg Subtype.val h1)
          · exact congrArg Subtype.val (show p0 ab * p0 ab = p0 ab from P.equiv.injective <| by
              simp [p0, ← Pi.single_mul])
          · intro h0
            have := congrArg (fun x => P.equiv x ab.1 ab.2 ab.2)
              (Subtype.ext (a1 := p0 ab) (a2 := (0 : Corner K e0 he0)) h0)
            simp [p0, single] at this
          · intro x; let xc : Corner K e0 he0 :=
              ⟨e0 * x * e0, by rw [← mul_assoc, ← mul_assoc, he0], by rw [mul_assoc, he0]⟩
            refine ⟨P.equiv xc ab.1 ab.2 ab.2, ?_⟩
            have hval := congrArg Subtype.val (show p0 ab * xc * p0 ab =
              (P.equiv xc ab.1 ab.2 ab.2) • p0 ab from P.equiv.injective <| by
                rw [map_mul, map_mul, map_smul]; dsimp only [p0]; rw [AlgEquiv.apply_symm_apply]
                ext i r s; by_cases hi : i = ab.1 <;>
                  [exact (by subst hi; simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same,
                    matrix_single_mul_mul_single]); simp [Pi.single_eq_of_ne hi]])
            change (p0 ab).1 * (e0 * x * e0) * (p0 ab).1 = _ at hval
            rwa [show (p0 ab).1 * (e0 * x * e0) * (p0 ab).1 = (p0 ab).1 * x * (p0 ab).1 by
              simp only [mul_assoc, (p0 ab).2.1]; rw [← mul_assoc, (p0 ab).2.2]] at hval
        obtain ⟨ιE, _, pE, hsumE, hpE⟩ := extractPrim e he hfdE hssE
        obtain ⟨ιF, _, pF, hsumF, hpF⟩ := extractPrim (1 - e) hf hfdF hssF
        let p : ιE ⊕ ιF → B := Sum.elim pE pF
        have hsumP : ∑ c : ιE ⊕ ιF, p c = 1 := by rw [Fintype.sum_sum_type]; simp [p, hsumE, hsumF]
        have hpP : ∀ c, p c * p c = p c ∧ p c ≠ 0 ∧ ∀ x : B, ∃ α : K, p c * x * p c = α • p c :=
          Sum.rec hpE hpF
        have : ∀ c₁ c₂, FiniteDimensional K (peirceSub (K := K) (p c₁) (p c₂)) := fun c₁ c₂ =>
          peirce_finiteDimensional T hnd (hpP c₁).1 (hpP c₂).1 (hpP c₁).2.1
            (hpP c₁).2.2 (hpP c₂).2.2
        let Φ : (∀ c₁ c₂ : ιE ⊕ ιF, peirceSub (K := K) (p c₁) (p c₂)) →ₗ[K] B :=
          { toFun := fun q => ∑ c₁, ∑ c₂, (q c₁ c₂).1
            map_add' := fun _ _ => by simp [sum_add_distrib]
            map_smul' := fun _ _ => by simp [Finset.smul_sum] }
        exact hfinish <| Module.Finite.of_surjective Φ fun z =>
          ⟨fun c₁ c₂ => ⟨p c₁ * z * p c₂, by rw [← mul_assoc, ← mul_assoc, (hpP c₁).1],
            by rw [mul_assoc, (hpP c₂).1]⟩, by
            change ∑ c₁, ∑ c₂, p c₁ * z * p c₂ = z
            simp_rw [← mul_sum, ← sum_mul, hsumP, one_mul, mul_one]⟩
      · push Not at hIdem
        have hsc (b : B) : ∃ α : K, IsNilpotent (b - algebraMap K B α) :=
          have ⟨hmon, hdeg⟩ := pseudotraceCharpoly_monic T b
          exists_sub_algebraMap_isNilpotent (fun e he => by
            by_cases h0 : e = 0 <;> [exact Or.inl h0; exact Or.inr (hIdem e he h0)])
            b (m + 1) (pseudotraceCharpoly T b) (le_of_eq hdeg) hmon.ne_zero
            (aeval_pseudotraceCharpoly_eq_zero T hnd b)
        exact hfinish <| Module.Finite.of_surjective (Algebra.linearMap K B) fun a => by
          obtain ⟨α, hnil⟩ := hsc a; refine ⟨α, Eq.symm <| sub_eq_zero.mp <| hnd _ fun y => ?_⟩
          let x := a - algebraMap K B α; obtain ⟨β, hnil2⟩ := hsc (x * y)
          have hβ0 : β = 0 := by
            by_contra hβ; obtain ⟨k, hk⟩ := hnil2
            have hu : IsNilpotent (algebraMap K B β⁻¹ * (x * y - algebraMap K B β)) :=
              ⟨k, by rw [Commute.mul_pow (Algebra.commutes β⁻¹ _), hk, mul_zero]⟩
            have hunit : IsUnit (x * y) := by
              rw [show x * y = algebraMap K B β *
                  (1 + algebraMap K B β⁻¹ * (x * y - algebraMap K B β)) by
                simp only [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ,
                  map_one, one_mul, add_sub_cancel]]
              exact (IsUnit.map (algebraMap K B) (IsUnit.mk0 β hβ)).mul hu.isUnit_one_add
            obtain ⟨w, hw⟩ := hunit.exists_right_inv; obtain ⟨r, hr⟩ := hnil
            have h1eq : x ^ r * (y * w) ^ r = 1 := by
              have hinv : x * (y * w) = 1 := by rwa [← mul_assoc]
              clear hr; induction r with
              | zero => simp
              | succ r ihr => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x, hinv, one_mul, ihr]
            rw [hr, zero_mul] at h1eq; have hT1 := T.map_one; rw [← h1eq, map_zero] at hT1
            exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) hT1.symm
          rw [hβ0, map_zero, sub_zero] at hnil2
          simpa using map_pow_eq_zero_of_isNilpotent T hnil2 1 le_rfl

section Step6
variable {K : Type u} [Field K]

private abbrev MatBlock (K : Type u) {r : ℕ} (d : Fin r → ℕ) :=
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K

private abbrev WMod (K : Type u) {r : ℕ} (m d : Fin r → ℕ) :=
  ∀ i : Fin r, Fin (m i) → (Fin (d i) → K)

private theorem central_linearMap_matrix_eq_smul_trace {d : ℕ}
    (φ : Matrix (Fin d) (Fin d) K →ₗ[K] K) (hφ : ∀ X Y, φ (X * Y) = φ (Y * X)) :
    ∃ c : K, (∀ M, φ M = c * M.trace) ∧ (∀ h : 0 < d, c = φ (single ⟨0, h⟩ ⟨0, h⟩ 1)) := by
  cases d with
  | zero =>
    exact ⟨0, fun M => by rw [Subsingleton.elim M 0]; simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ d' =>
    let z0 : Fin (d' + 1) := 0; refine ⟨φ (single z0 z0 1), fun M => ?_, fun _ => rfl⟩
    have hsingle (a b : Fin (d' + 1)) :
        φ (single a b (1 : K)) = if a = b then φ (single z0 z0 1) else 0 := by
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left_iff.mpr fun h => absurd rfl h, show single a a (1 : K) =
          single a z0 1 * single z0 a 1 by rw [matrix_single_mul_single]; simp, hφ,
          matrix_single_mul_single]; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hab, show single a b (1 : K) =
          single a a 1 * single a b 1 by rw [matrix_single_mul_single]; simp, hφ,
          matrix_single_mul_single]; simp [Ne.symm hab]
    conv_lhs => rw [matrix_eq_sum_single M]
    rw [map_sum, sum_prod_type, Matrix.trace, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hji => by
        rw [map_smul, smul_eq_mul, hsingle, ite_eq_right_iff.mpr fun h => absurd h.symm hji,
          mul_zero],
      map_smul, smul_eq_mul, hsingle, ite_eq_left_iff.mpr fun h => absurd rfl h, mul_comm]; rfl

private theorem isSemisimpleModule_of_orderIso {A : Type v} {B : Type w} {V : Type u} {W : Type*}
    [Ring A] [Ring B] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]
    (e : Submodule A V ≃o Submodule B W) [IsSemisimpleModule B W] : IsSemisimpleModule A V := by
  rw [isSemisimpleModule_iff]
  have : ComplementedLattice (Submodule B W) := (isSemisimpleModule_iff B W).mp inferInstance
  exact ⟨fun U => let ⟨U', hU'⟩ := exists_isCompl (e U); ⟨e.symm U',
    ⟨by rw [disjoint_iff, ← e.symm_apply_apply U, ← e.symm.map_inf, hU'.disjoint.eq_bot]; simp,
     by rw [codisjoint_iff, ← e.symm_apply_apply U, ← e.symm.map_sup, hU'.codisjoint.eq_top]
        simp⟩⟩⟩

private theorem wedderburn_extraction {A : Type v} [CharZero K] [IsAlgClosed K] [Ring A]
    [Algebra K A] {n : ℕ} (T : TaylorRouquierPseudotrace K A n) :
    ∃ (r : ℕ) (m d : Fin r → ℕ) (ρB : (A ⧸ pseudotraceKer T) →ₐ[K] MatBlock K d),
      FiniteDimensional K (A ⧸ pseudotraceKer T) ∧ IsSemisimpleRing (A ⧸ pseudotraceKer T) ∧
      (∑ i : Fin r, m i * d i) = n ∧
      (∀ x : A ⧸ pseudotraceKer T,
        pseudotraceQuotient T x = ∑ i : Fin r, (m i : K) * (ρB x i).trace) := by
  let B := A ⧸ pseudotraceKer T
  obtain ⟨hfd, hss⟩ := finiteDimensional_and_isSemisimpleRing_of_nondegenerate n B
    (pseudotraceQuotient T) (pseudotraceQuotient_isNondegenerate T)
  let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation K B
  let r := P.blockCount; let d := P.degree
  have hmult (i : Fin r) : ∃ mi : ℕ, ∀ M : Matrix (Fin (d i)) (Fin (d i)) K,
      pseudotraceQuotient T (P.equiv.symm (Pi.single i M)) = (mi : K) * M.trace := by
    let φ : Matrix (Fin (d i)) (Fin (d i)) K →ₗ[K] K :=
      { toFun := fun M => pseudotraceQuotient T (P.equiv.symm (Pi.single i M))
        map_add' := fun _ _ => by rw [Pi.single_add, map_add, (pseudotraceQuotient T).apply_add]
        map_smul' := fun _ _ => by
          rw [Pi.single_smul, map_smul, (pseudotraceQuotient T).apply_smul]; rfl }
    obtain ⟨c, hc, hc0⟩ := central_linearMap_matrix_eq_smul_trace φ fun X Y => by
      change (pseudotraceQuotient T).toLinearMap (P.equiv.symm (Pi.single i (X * Y))) = _
      rw [Pi.single_mul, map_mul, (pseudotraceQuotient T).map_mul_comm, ← map_mul, ← Pi.single_mul]
      rfl
    by_cases hdi : 0 < d i
    · let E : B := P.equiv.symm (Pi.single i (single ⟨0, hdi⟩ ⟨0, hdi⟩ 1))
      obtain ⟨mi, _, hmi⟩ := exists_nat_eq_idempotent_of_pseudotrace (pseudotraceQuotient T)
        (e := E) (P.equiv.injective <| by simp [E, ← Pi.single_mul])
      exact ⟨mi, fun M => by change φ M = _; rw [hc M, hc0 hdi]; exact congrArg (· * M.trace) hmi⟩
    · exact ⟨0, fun M => by
        rw [show M = 0 from Matrix.ext fun p _ => Fin.elim0 ((Nat.eq_zero_of_not_pos hdi) ▸ p)]
        simp⟩
  choose m hm using hmult
  have htr (x : B) : pseudotraceQuotient T x = ∑ i : Fin r, (m i : K) * (P.equiv x i).trace := by
    have hdec : P.equiv x = ∑ i : Fin r, Pi.single i (P.equiv x i) := by
      ext i p q; rw [Finset.sum_apply, Matrix.sum_apply, sum_eq_single_of_mem i (mem_univ _)
        fun _ _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)]]; simp
    conv_lhs =>
      rw [← AlgEquiv.symm_apply_apply P.equiv x, hdec, map_sum,
        ← TaylorRouquierPseudotrace.coe_toLinearMap, map_sum]
    exact sum_congr rfl fun i _ => hm i _
  exact ⟨r, m, d, P.equiv.toAlgHom, hfd, hss, Nat.cast_injective (R := K) (by
    have h1 := htr 1
    rw [← TaylorRouquierPseudotrace.coe_toLinearMap, (pseudotraceQuotient T).map_one] at h1
    simp only [map_one, Pi.one_apply, trace_one, card_fin] at h1; push_cast; exact h1.symm), htr⟩

private def wedderburnAct {B : Type v} [Ring B] [Algebra K B] {r : ℕ} (m : Fin r → ℕ)
    {d : Fin r → ℕ} (ρB : B →ₐ[K] MatBlock K d) : B →ₐ[K] Module.End K (WMod K m d) :=
  ⟨⟨⟨⟨fun b => ⟨⟨fun v i j => (ρB b i).mulVec (v i j),
      fun _ _ => funext fun _ => funext fun _ => Matrix.mulVec_add _ _ _⟩,
      fun c _ => funext fun i => funext fun j => Matrix.mulVec_smul (ρB b i) c _⟩,
    (by ext v i j l; simp)⟩, fun _ _ => by ext v i j l; simp [Matrix.mulVec_mulVec]⟩,
    (by ext v i j l; simp), fun _ _ => by ext v i j l; simp [Matrix.add_mulVec]⟩,
    fun _ => by ext v i j l; simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]⟩

private theorem wedderburnAct_trace {B : Type v} [Ring B] [Algebra K B] {r : ℕ} (m : Fin r → ℕ)
    {d : Fin r → ℕ} (ρB : B →ₐ[K] MatBlock K d) (b : B) :
    LinearMap.trace K (WMod K m d) (wedderburnAct m ρB b) =
      ∑ i : Fin r, (m i : K) * (ρB b i).trace := by
  let idx := Σ i : Fin r, Fin (m i) × Fin (d i)
  let bV := Module.Basis.ofEquivFun (⟨⟨⟨fun v t => v t.1 t.2.1 t.2.2, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩, fun f i j l => f ⟨i, j, l⟩, fun _ => rfl, fun _ => rfl⟩ :
      WMod K m d ≃ₗ[K] (idx → K))
  rw [LinearMap.trace_eq_matrix_trace K bV, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  rw [sum_sigma]; refine sum_congr rfl fun i _ => ?_; rw [sum_prod_type]
  simp_rw [fun (j : Fin (m i)) (l : Fin (d i)) => show
      bV.repr (wedderburnAct m ρB b (bV ⟨i, j, l⟩)) ⟨i, j, l⟩ = ρB b i l l by
    change (ρB b i).mulVec ((bV ⟨i, j, l⟩) i j) l = ρB b i l l
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_eq_single_of_mem l (mem_univ _) fun l' _ hl' => by
      rw [show (bV ⟨i, j, l⟩) i j l' = 0 by
        change (bV.repr (bV ⟨i, j, l⟩)) ⟨i, j, l'⟩ = 0
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]; intro h; cases h; exact hl' rfl,
        mul_zero],
      show (bV ⟨i, j, l⟩) i j l = 1 by change (bV.repr (bV ⟨i, j, l⟩)) ⟨i, j, l⟩ = 1; simp,
      mul_one]]
  rw [sum_const, card_univ, card_fin, nsmul_eq_mul]; rfl

private theorem wedderburnAct_semisimple {A : Type v} [Ring A] [Algebra K A] {n : ℕ}
    (T : TaylorRouquierPseudotrace K A n) [IsSemisimpleRing (A ⧸ pseudotraceKer T)] {r : ℕ}
    (m : Fin r → ℕ) {d : Fin r → ℕ} (ρB : (A ⧸ pseudotraceKer T) →ₐ[K] MatBlock K d) :
    let _ : Module A (WMod K m d) :=
      Module.compHom (WMod K m d) ((wedderburnAct m ρB).comp (mkₐ K (pseudotraceKer T))).toRingHom
    IsSemisimpleModule A (WMod K m d) := by
  intro _; let π := mkₐ K (pseudotraceKer T)
  let _ : Module (A ⧸ pseudotraceKer T) (WMod K m d) :=
    Module.compHom _ (wedderburnAct m ρB).toRingHom
  have : IsSemisimpleModule (A ⧸ pseudotraceKer T) (WMod K m d) :=
    IsSemisimpleRing.isSemisimpleModule
  have : RingHomSurjective π.toRingHom := ⟨Ideal.Quotient.mkₐ_surjective K _⟩
  exact isSemisimpleModule_of_orderIso (Submodule.orderIsoMapComapOfBijective
    (⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : WMod K m d →ₛₗ[π.toRingHom] WMod K m d)
    Function.bijective_id)

private theorem wedderburn_finrank {r : ℕ} (m d : Fin r → ℕ) :
    finrank K (WMod K m d) = ∑ i : Fin r, m i * d i := by simp [Module.finrank_pi_fintype]

private theorem charpoly_eq_of_repTrace_eq {A : Type v} {V : Type w} [CharZero K] [Ring A]
    [Algebra K A] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (T : TaylorRouquierPseudotrace K A n) (ρ : A →ₐ[K] Module.End K V) (hdim : finrank K V = n)
    (htr : ∀ a : A, LinearMap.trace K V (ρ a) = T a) (a : A) :
    (ρ a).charpoly = pseudotraceCharpoly T a := by
  subst hdim
  have heq : pseudotraceOfRepresentation V ρ = T := by
    ext x; exact htr x
  rw [← pseudotraceCharpoly_ofRepresentation V ρ a, heq]

/-- **Taylor--Rouquier--Chenevier Reconstruction Theorem (characteristic `0`)**: every degree-`n`
Taylor--Rouquier pseudotrace arises as the trace of a unique semisimple `n`-dimensional module. -/
theorem taylor_reconstruction {A : Type v} [CharZero K] [IsAlgClosed K] [Ring A] [Algebra K A]
    {n : ℕ} (T : TaylorRouquierPseudotrace K A n) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : Module A V)
      (_ : IsScalarTower K A V) (_ : FiniteDimensional K V),
      finrank K V = n ∧ IsSemisimpleModule A V ∧
      (∀ a : A, LinearMap.trace K V (Algebra.lsmul K K V a) = T a) ∧
      (∀ a : A, (Algebra.lsmul K K V a).charpoly = pseudotraceCharpoly T a) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W]
        [FiniteDimensional K W] [IsSemisimpleModule A W],
        (∀ a : A, LinearMap.trace K W (Algebra.lsmul K K W a) = T a) → Nonempty (V ≃ₗ[A] W)) := by
  obtain ⟨r, m, d, ρB, _, _, hsum, htr⟩ := wedderburn_extraction T
  let V := WMod K m d; let actA := (wedderburnAct m ρB).comp (mkₐ K (pseudotraceKer T))
  let modA : Module A V := Module.compHom V actA.toRingHom
  have hst : IsScalarTower K A V := ⟨fun _ _ _ => by change actA _ _ = _; rw [map_smul]; rfl⟩
  have hdim : finrank K V = n := (wedderburn_finrank (K := K) m d).trans hsum
  have hrepTr (a : A) : LinearMap.trace K V (Algebra.lsmul K K V a) = T a := by
    change LinearMap.trace K V (wedderburnAct m ρB (mkₐ K (pseudotraceKer T) a)) = T a
    rw [wedderburnAct_trace, ← htr]; exact pseudotraceQuotient_mk T a
  have hssV : IsSemisimpleModule A V := wedderburnAct_semisimple T m ρB
  exact ⟨V, inferInstance, inferInstance, modA, hst, inferInstance, hdim, hssV, hrepTr,
    charpoly_eq_of_repTrace_eq T (Algebra.lsmul K K V) hdim hrepTr,
    fun W _ _ _ _ _ _ hW => IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := K) (A := A)
      V W fun a => (hrepTr a).trans (hW a).symm⟩

private theorem single_eq_smul_of {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (g : G) (c : R) : MonoidAlgebra.single g c = c • of R G g := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem cont_sum {X : Type*} {Y : Type*} {ι : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) (f : ι → X → Y) :
    (∀ i ∈ s, Continuous (f i)) → Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using continuous_const
  | insert a t ha ih => intro hf; simp_rw [Finset.sum_insert ha]; exact
      (hf a (Finset.mem_insert_self a t)).add (ih fun i h => hf i (Finset.mem_insert_of_mem h))

private theorem wedderburnAct_continuous_of_trace {G : Type v}
    [TopologicalSpace K] [IsTopologicalRing K] [Group G] [TopologicalSpace G] [ContinuousMul G]
    {n : ℕ} (T : TaylorRouquierPseudotrace K (MonoidAlgebra K G) n)
    (hcont : Continuous fun g : G => T (of K G g)) {r : ℕ} (m : Fin r → ℕ) {d : Fin r → ℕ}
    (hfdB : FiniteDimensional K (MonoidAlgebra K G ⧸ pseudotraceKer T))
    (ρB : (MonoidAlgebra K G ⧸ pseudotraceKer T) →ₐ[K] MatBlock K d) :
    Continuous fun p : G × WMod K m d =>
      wedderburnAct m ρB (mkₐ K (pseudotraceKer T) (of K G p.1)) p.2 := by
  let B := MonoidAlgebra K G ⧸ pseudotraceKer T; let π := mkₐ K (pseudotraceKer T)
  let bB := finBasis K B
  let pair : B →ₗ[K] Module.Dual K B :=
    { toFun := fun x => { toFun := fun y => pseudotraceQuotient T (x * y)
                          map_add' := fun _ _ => by
                            rw [mul_add, (pseudotraceQuotient T).apply_add]
                          map_smul' := fun _ _ => by
                            rw [mul_smul_comm, (pseudotraceQuotient T).apply_smul]; rfl }
      map_add' := fun _ _ => LinearMap.ext fun _ => by
        simp [add_mul, (pseudotraceQuotient T).apply_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by
        simp [(pseudotraceQuotient T).apply_smul] }
  have hsurj : Function.Surjective pair :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      fun x₁ x₂ h => sub_eq_zero.mp <| pseudotraceQuotient_isNondegenerate T (x₁ - x₂) fun y => by
        change (pseudotraceQuotient T).toLinearMap ((x₁ - x₂) * y) = 0
        rw [sub_mul, map_sub, show (pseudotraceQuotient T).toLinearMap (x₁ * y) =
          (pseudotraceQuotient T).toLinearMap (x₂ * y) from congrArg (fun f => f y) h, sub_self]
  choose bdual hbdual using fun j => hsurj (bB.dualBasis j)
  choose alift halift using fun j => Ideal.Quotient.mkₐ_surjective K (pseudotraceKer T) (bdual j)
  have hdec (g : G) : π (of K G g) = ∑ j, T (of K G g * alift j) • bB j := by
    conv_lhs => rw [← bB.sum_repr (π (of K G g))]
    refine sum_congr rfl fun j _ => congrArg (· • bB j) ?_
    rw [show bB.repr (π (of K G g)) j = (pseudotraceQuotient T).toLinearMap (bdual j * π (of K G g))
        by rw [← bB.dualBasis_apply, ← hbdual j]; rfl,
      (pseudotraceQuotient T).map_mul_comm, ← halift j, ← map_mul π]
    exact pseudotraceQuotient_mk T _
  have hcc j : Continuous fun g : G => T (of K G g * alift j) := by
    simp_rw [fun g : G => show T (of K G g * alift j) =
        ∑ h ∈ (alift j).coeff.support, (alift j).coeff h * T (of K G (g * h)) by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (alift j)]
      rw [Finsupp.sum, mul_sum, ← TaylorRouquierPseudotrace.coe_toLinearMap, map_sum]
      exact sum_congr rfl fun h _ => by
        rw [single_eq_smul_of, mul_smul_comm, map_smul, smul_eq_mul, ← map_mul]]
    exact cont_sum _ _ fun _ _ =>
      continuous_const.mul (hcont.comp (continuous_id.mul continuous_const))
  refine continuous_pi fun i => continuous_pi fun k => continuous_pi fun l => ?_
  change Continuous fun p : G × WMod K m d => wedderburnAct m ρB (π (of K G p.1)) p.2 i k l
  simp_rw [fun p : G × WMod K m d => show wedderburnAct m ρB (π (of K G p.1)) p.2 i k l =
      ∑ j, T (of K G p.1 * alift j) * ∑ l', ρB (bB j) i l l' * p.2 i k l' by
    rw [hdec p.1, map_sum]; simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl]
  exact cont_sum _ _ fun j _ => ((hcc j).comp continuous_fst).mul <| cont_sum _ _ fun l' _ =>
    continuous_const.mul ((continuous_apply l').comp
      ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd)))

private theorem trace_lsmul_asModule_of {G : Type v} {M : Type*} [Group G] [AddCommGroup M]
    [Module K M] (τ : Representation K G M) (g : G) :
    LinearMap.trace K τ.asModule (Algebra.lsmul K K τ.asModule (of K G g)) =
      LinearMap.trace K M (τ g) := by
  rw [show Algebra.lsmul K K τ.asModule (of K G g) =
      τ.asModuleEquiv.symm.conj (τ g) from LinearMap.ext fun x => by
    simpa [LinearEquiv.conj_apply] using
      (Representation.asModuleEquiv_symm_map_rho τ g (τ.asModuleEquiv x)).symm,
    LinearMap.trace_conj']

/-- **Automatic Continuity of Taylor--Rouquier--Chenevier Reconstruction**: a continuous degree-`n`
Taylor--Rouquier pseudotrace lifts uniquely to a continuous semisimple `TauCeti.ContinuousRep`. -/
theorem taylor_reconstruction_continuous {G : Type v}
    [CharZero K] [IsAlgClosed K] [TopologicalSpace K] [IsTopologicalRing K]
    [Group G] [TopologicalSpace G] [ContinuousMul G] {n : ℕ}
    (T : TaylorRouquierPseudotrace K (MonoidAlgebra K G) n)
    (hcont : Continuous fun g : G => T (of K G g)) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : TopologicalSpace V) (_ : IsModuleTopology K V) (ρ : TauCeti.ContinuousRep G K V),
      finrank K V = n ∧ IsSemisimpleModule (MonoidAlgebra K G) ρ.toRepresentation.asModule ∧
      (∀ g : G, LinearMap.trace K V (ρ g) = T (of K G g)) ∧
      (∀ g : G, (ρ g).charpoly = pseudotraceCharpoly T (of K G g)) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        [TopologicalSpace W] [IsModuleTopology K W] (σ : TauCeti.ContinuousRep G K W),
        IsSemisimpleModule (MonoidAlgebra K G) σ.toRepresentation.asModule →
        (∀ g : G, LinearMap.trace K W (σ g) = T (of K G g)) → Nonempty (ρ.Iso σ)) := by
  let A := MonoidAlgebra K G; let π := mkₐ K (pseudotraceKer T)
  obtain ⟨r, m, d, ρB, hfdB, _, hsum, htr⟩ := wedderburn_extraction T
  let V := WMod K m d; let actA := (wedderburnAct m ρB).comp π
  let ρ : TauCeti.ContinuousRep G K V :=
    ⟨actA.toMonoidHom.comp (of K G), wedderburnAct_continuous_of_trace T hcont m hfdB ρB⟩
  let rρ := ρ.toRepresentation; have hdim : finrank K V = n := (wedderburn_finrank m d).trans hsum
  let _ : Module A V := Module.compHom V actA.toRingHom
  have hssV : IsSemisimpleModule A V := wedderburnAct_semisimple T m ρB
  have hAlgHom : rρ.asAlgebraHom = actA := MonoidAlgebra.algHom_ext
    (fun g => by rw [Representation.asAlgebraHom_single_one]; exact congrArg actA (of_apply K G g))
    (AlgHom.ext fun c => by simp only [AlgHom.comp_apply, MonoidAlgebra.singleOneAlgHom_apply,
      single_eq_smul_of, _root_.map_one (of K G), map_smul, map_one])
  let eMod : rρ.asModule ≃ₗ[A] V :=
    { rρ.asModuleEquiv with
      map_smul' := fun a x => by
        change rρ.asModuleEquiv (a • x) = actA a (rρ.asModuleEquiv x)
        rw [← hAlgHom]; exact Representation.asModuleEquiv_map_smul rρ a x }
  have hss_asMod : IsSemisimpleModule A rρ.asModule := isSemisimpleModule_of_orderIso
    (Submodule.orderIsoMapComapOfBijective eMod.toLinearMap eMod.bijective)
  have htrA (a : A) : LinearMap.trace K V (actA a) = T a := by
    change LinearMap.trace K V (wedderburnAct m ρB (π a)) = T a
    rw [wedderburnAct_trace, ← htr]; exact pseudotraceQuotient_mk T a
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hdim,
    hss_asMod, fun g => htrA (of K G g), fun g => charpoly_eq_of_repTrace_eq T actA hdim htrA _,
    fun W _ _ _ _ _ σ hssW htrW => ?_⟩
  let rσ := σ.toRepresentation
  have hrepEq (a : A) : LinearMap.trace K rρ.asModule (Algebra.lsmul K K rρ.asModule a) =
      LinearMap.trace K rσ.asModule (Algebra.lsmul K K rσ.asModule a) := by
    have hlin : (LinearMap.trace K rρ.asModule).comp
        (Algebra.lsmul K K rρ.asModule (A := A)).toLinearMap =
        (LinearMap.trace K rσ.asModule).comp
          (Algebra.lsmul K K rσ.asModule (A := A)).toLinearMap := by
      apply MonoidAlgebra.lhom_ext'; intro g; ext
      simp only [comp_apply, toLinearMap_apply, MonoidAlgebra.lsingle_apply]
      rw [← of_apply K G g, trace_lsmul_asModule_of rρ g, trace_lsmul_asModule_of rσ g]
      exact (htrA (of K G g)).trans (htrW g).symm
    exact LinearMap.congr_fun hlin a
  have : FiniteDimensional K rρ.asModule := Module.Finite.equiv rρ.asModuleEquiv.symm
  have : FiniteDimensional K rσ.asModule := Module.Finite.equiv rσ.asModuleEquiv.symm
  obtain ⟨eA⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := K) (A := A)
    rρ.asModule rσ.asModule hrepEq
  let fLin : V ≃ₗ[K] W :=
    rρ.asModuleEquiv.symm.trans ((eA.restrictScalars K).trans rσ.asModuleEquiv)
  exact ⟨TauCeti.ContinuousRep.Iso.ofEquiv <| Representation.Equiv.mk'
    { toLinearMap := fLin.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun v => by
        simp only [comp_apply, LinearEquiv.coe_toLinearMap, fLin, LinearEquiv.trans_apply,
          LinearEquiv.restrictScalars_apply]
        rw [Representation.asModuleEquiv_symm_map_rho, map_smul]
        simpa using (congrArg σ.toRepresentation.asModuleEquiv
          (Representation.asModuleEquiv_symm_map_rho σ.toRepresentation g
            (σ.toRepresentation.asModuleEquiv (eA (rρ.asModuleEquiv.symm v))))).symm }
    fLin.symm fLin.left_inv fLin.right_inv⟩

end Step6

/-! ### Part 3: Taylor--Wiles--Chenevier--Harris Congruence-Limit Theorem -/

private theorem symmTrace_sub_mem_ideal {O : Type u} {A : Type v} [CommRing O] [Ring A]
    [Algebra O A] (I : Ideal O) (T₁ T₂ : A →ₗ[O] O) (h : ∀ a : A, T₁ a - T₂ a ∈ I) :
    ∀ (m : ℕ) (a : Fin m → A), symmTrace T₁ m a - symmTrace T₂ m a ∈ I
  | 0, _ => by simp
  | m + 1, a => by
    rw [symmTrace_succ, symmTrace_succ, sub_sub_sub_comm]
    refine I.sub_mem ?_ (by rw [← sum_sub_distrib]; exact I.sum_mem fun _ _ =>
      symmTrace_sub_mem_ideal I T₁ T₂ h m _)
    simpa [sub_mul, mul_sub] using I.add_mem
      (I.mul_mem_right (T₁ (a (last m)))
        (symmTrace_sub_mem_ideal I T₁ T₂ h m (a ∘ Fin.castSucc)))
      (I.mul_mem_left (symmTrace T₂ m (a ∘ Fin.castSucc)) (h (a (last m))))

private def monoidAlgebraLin {R : Type u} {G : Type v} [CommRing R] (f : G → R) :
    MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.linearCombination R f).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem monoidAlgebraLin_of {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (f : G → R) (g : G) : monoidAlgebraLin f (of R G g) = f g := by
  simp [monoidAlgebraLin, of_apply]

private def monoidAlgebraMapRingHom {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] (φ : O →+* K) :
    MonoidAlgebra O G →+* MonoidAlgebra K G :=
  MonoidAlgebra.liftNCRingHom ((algebraMap K (MonoidAlgebra K G)).comp φ) (of K G)
    fun c g => by
      change Commute (algebraMap K (MonoidAlgebra K G) (φ c)) (of K G g)
      exact Algebra.commutes (φ c) (of K G g)

private theorem monoidAlgebraMapRingHom_single {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] (φ : O →+* K) (g : G) (c : O) :
    monoidAlgebraMapRingHom φ (MonoidAlgebra.single g c) = (φ c) • of K G g := by
  simp [monoidAlgebraMapRingHom, Algebra.smul_def]

private theorem monoidAlgebraMapRingHom_of {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] (φ : O →+* K) (g : G) :
    monoidAlgebraMapRingHom φ (of O G g) = of K G g := by
  rw [of_apply, monoidAlgebraMapRingHom_single, map_one, one_smul]

private theorem monoidAlgebraLin_mapRingHom {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] (φ : O →+* K) (T : MonoidAlgebra O G →ₗ[O] O)
    (a : MonoidAlgebra O G) :
    monoidAlgebraLin (fun x => φ (T (of O G x))) (monoidAlgebraMapRingHom φ a) = φ (T a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single g c =>
    rw [monoidAlgebraMapRingHom_single, map_smul, smul_eq_mul, monoidAlgebraLin_of,
      single_eq_smul_of, map_smul, smul_eq_mul, map_mul]

/-- Pushforward of a Taylor--Rouquier pseudotrace of `MonoidAlgebra O G` along `φ : O →+* K`. -/
def mapMonoidAlgebraPseudotrace {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] {n : ℕ} (φ : O →+* K)
    (T : TaylorRouquierPseudotrace O (MonoidAlgebra O G) n) :
    TaylorRouquierPseudotrace K (MonoidAlgebra K G) n where
  toLinearMap := monoidAlgebraLin fun g => φ (T (of O G g))
  map_one := by
    rw [← _root_.map_one (of K G), monoidAlgebraLin_of, _root_.map_one (of O G),
      ← TaylorRouquierPseudotrace.coe_toLinearMap, T.map_one]
    exact map_natCast φ n
  map_mul_comm a b := by
    let L := monoidAlgebraLin fun x => φ (T (of O G x)); change L (a * b) = L (b * a)
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a, ← MonoidAlgebra.sum_coeff_single b]
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single a, ← MonoidAlgebra.sum_coeff_single b]
    simp only [Finsupp.sum, sum_mul, mul_sum, map_sum]; rw [Finset.sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by
      simp only [single_eq_smul_of, smul_mul_smul_comm, map_smul, ← map_mul (of K G), L,
        monoidAlgebraLin_of]
      rw [mul_comm (a.coeff g), map_mul (of O G), map_mul (of O G),
        ← TaylorRouquierPseudotrace.coe_toLinearMap, T.map_mul_comm]
  symmTrace_succ_eq_zero a := by
    classical
    let S : Finset G := univ.biUnion fun r : Fin (n + 1) => (a r).coeff.support
    rw [show a = fun r => ∑ g : S, (a r).coeff g.1 • of K G g.1 from funext fun r => by
      rw [Finset.sum_coe_sort S (fun g => (a r).coeff g • of K G g)]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (a r), Finsupp.sum]
      exact (Finset.sum_subset (Finset.subset_biUnion_of_mem
        (fun r' : Fin (n + 1) => (a r').coeff.support) (mem_univ r)) fun g _ hg => by
        simp [Finsupp.notMem_support_iff.mp hg]).trans (sum_congr rfl fun g _ =>
          single_eq_smul_of g _), symmTrace_pi_sum_smul]
    exact sum_eq_zero fun ψ _ => by
      have hmap := symmTrace_map T.toLinearMap (monoidAlgebraLin fun x => φ (T (of O G x))) φ
        (monoidAlgebraMapRingHom φ) (monoidAlgebraLin_mapRingHom φ T.toLinearMap) (n + 1)
        (fun r => of O G (ψ r).1)
      rw [show monoidAlgebraMapRingHom φ ∘ (fun r => of O G (ψ r).1) =
          fun r => of K G (ψ r).1 from funext fun r => monoidAlgebraMapRingHom_of φ (ψ r).1] at hmap
      rw [hmap, T.symmTrace_succ_eq_zero, map_zero, mul_zero]

theorem mapMonoidAlgebraPseudotrace_of {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] {n : ℕ} (φ : O →+* K)
    (T : TaylorRouquierPseudotrace O (MonoidAlgebra O G) n) (g : G) :
    mapMonoidAlgebraPseudotrace φ T (of K G g) = φ (T (of O G g)) := monoidAlgebraLin_of _ g

theorem symmTrace_mapMonoidAlgebraPseudotrace_of {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [CommRing K] [Monoid G] {n : ℕ} (φ : O →+* K)
    (T : TaylorRouquierPseudotrace O (MonoidAlgebra O G) n) (m : ℕ) (g : Fin m → G) :
    symmTrace (mapMonoidAlgebraPseudotrace φ T).toLinearMap m (fun r => of K G (g r)) =
      φ (symmTrace T.toLinearMap m (fun r => of O G (g r))) := by
  have hmap := symmTrace_map T.toLinearMap (mapMonoidAlgebraPseudotrace φ T).toLinearMap φ
    (monoidAlgebraMapRingHom φ) (monoidAlgebraLin_mapRingHom φ T.toLinearMap) m
    (fun r => of O G (g r))
  rwa [show monoidAlgebraMapRingHom φ ∘ (fun r => of O G (g r)) =
    fun r => of K G (g r) from funext fun r => monoidAlgebraMapRingHom_of φ (g r)] at hmap

/-- Uniform `ϖ`-adic Cauchy limit of compatible mod-`ϖ ^ m` continuous pseudotraces. -/
theorem taylor_congruence_limit {O : Type u} {G : Type v} [CommRing O] [Group G]
    [TopologicalSpace G] (ϖ : O) [IsAdicComplete (Ideal.span {ϖ}) O] {S : Set G} (hS : Dense S)
    {n : ℕ} (P : G → O[X]) (Tm : ℕ → TaylorRouquierPseudotrace O (MonoidAlgebra O G) n)
    (hcont_mod : ∀ m : ℕ, let _ : TopologicalSpace (O ⧸ Ideal.span {ϖ ^ m}) := ⊥
      Continuous fun g : G => mk (Ideal.span {ϖ ^ m}) (Tm m (of O G g)))
    (hcong : ∀ (m : ℕ) (g : G), g ∈ S → ∀ k : ℕ, k ≤ n →
      symmTrace (Tm m).toLinearMap k (fun _ => of O G g) -
        (-1 : O) ^ k * (k.factorial : O) * (P g).coeff (n - k) ∈ Ideal.span {ϖ ^ m}) :
    ∃ T : TaylorRouquierPseudotrace O (MonoidAlgebra O G) n,
      (∀ (m : ℕ) (g : G), T (of O G g) - Tm m (of O G g) ∈ Ideal.span {ϖ ^ m}) ∧
      (∀ (g : G), g ∈ S → ∀ k : ℕ, k ≤ n → symmTrace T.toLinearMap k (fun _ => of O G g) =
          (-1 : O) ^ k * (k.factorial : O) * (P g).coeff (n - k)) := by
  let I : Ideal O := Ideal.span {ϖ}; let Im (m : ℕ) : Ideal O := Ideal.span {ϖ ^ m}
  have hSmul m : (I ^ m • ⊤ : Submodule O O) = Im m := by
    rw [Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top]
  have hcauchy m m' (hle : m ≤ m') (g : G) : Tm m (of O G g) - Tm m' (of O G g) ∈ Im m := by
    cases n with
    | zero =>
      have h0 k : Tm k (of O G g) = 0 := by
        simpa using (Tm k).symmTrace_succ_eq_zero (fun _ => of O G g)
      rw [h0 m, h0 m', sub_self]; exact (Im m).zero_mem
    | succ n' =>
      let _ : TopologicalSpace (O ⧸ Im m) := ⊥; have : DiscreteTopology (O ⧸ Im m) := ⟨rfl⟩
      let _ : TopologicalSpace (O ⧸ Im m') := ⊥; have : DiscreteTopology (O ⧸ Im m') := ⟨rfl⟩
      have hsub : Im m' ≤ Im m := by
        simp only [Im, ← Ideal.span_singleton_pow]; exact Ideal.pow_le_pow_right hle
      exact Ideal.Quotient.eq.mp <| congrFun (Continuous.ext_on hS (hcont_mod m)
        ((continuous_of_discreteTopology (f := Ideal.Quotient.factor hsub)).comp (hcont_mod m'))
        fun g hg => Ideal.Quotient.eq.mpr <| by
          simpa using (Im m).sub_mem (hcong m g hg 1 (Nat.succ_le_succ (Nat.zero_le n')))
            (hsub (hcong m' g hg 1 (Nat.succ_le_succ (Nat.zero_le n'))))) g
  have hex (g : G) : ∃ L : O, ∀ m : ℕ, L - Tm m (of O G g) ∈ Im m := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (R := O) (I := I) (M := O) inferInstance
      (f := fun m => Tm m (of O G g)) fun {m m'} hle => by
        rw [SModEq.sub_mem, hSmul m]; exact hcauchy m m' hle g
    exact ⟨L, fun m => by
      have hm := hL m; rw [SModEq.sub_mem, hSmul m] at hm; simpa using (Im m).neg_mem hm⟩
  choose L hL using hex; let Tlin : MonoidAlgebra O G →ₗ[O] O := monoidAlgebraLin L
  have hTdiff m (a : MonoidAlgebra O G) : Tlin a - Tm m a ∈ Im m := by
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, map_sum,
      ← TaylorRouquierPseudotrace.coe_toLinearMap, map_sum, ← sum_sub_distrib]
    exact (Im m).sum_mem fun g _ => by
      rw [single_eq_smul_of, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
      exact (Im m).mul_mem_left _ (by rw [monoidAlgebraLin_of]; exact hL g m)
  have hhaus (x : O) (hx : ∀ m : ℕ, x ∈ Im m) : x = 0 :=
    IsHausdorff.haus (R := O) (I := I) (M := O) inferInstance x fun m => by
      rw [SModEq.zero, hSmul m]; exact hx m
  let T : TaylorRouquierPseudotrace O (MonoidAlgebra O G) n :=
    { toLinearMap := Tlin
      map_one := sub_eq_zero.mp (hhaus _ fun m => by rw [← (Tm m).map_one]; exact hTdiff m 1)
      map_mul_comm := fun a b => sub_eq_zero.mp (hhaus _ fun m => by
        have h1 := hTdiff m (a * b); change Tlin (a * b) - (Tm m).toLinearMap (a * b) ∈ Im m at h1
        rw [(Tm m).map_mul_comm a b] at h1
        simpa using (Im m).sub_mem h1 (hTdiff m (b * a)))
      symmTrace_succ_eq_zero := fun a => hhaus _ fun m => by
        simpa [(Tm m).symmTrace_succ_eq_zero a] using
          symmTrace_sub_mem_ideal (Im m) Tlin (Tm m).toLinearMap (hTdiff m) (n + 1) a }
  exact ⟨T, fun m g => hTdiff m (of O G g), fun g hg k hk => sub_eq_zero.mp <| hhaus _ fun m => by
    simpa using (Im m).add_mem (symmTrace_sub_mem_ideal (Im m) T.toLinearMap (Tm m).toLinearMap
      (hTdiff m) k (fun _ => of O G g)) (hcong m g hg k hk)⟩

/-- **Taylor--Wiles--Chenevier--Harris Congruence-Limit Reconstruction Theorem**:
pushing the `ϖ`-adic limit along a `ϖ`-adically continuous `φ : O →+* K` gives a unique continuous
semisimple `n`-dimensional representation with `(ρ g).charpoly = (P g).map φ` on `S`. -/
theorem taylor_congruence_limit_reconstruction {O : Type u} {K : Type w} {G : Type v}
    [CommRing O] [Field K] [CharZero K] [IsAlgClosed K] [TopologicalSpace K] [IsTopologicalRing K]
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    (ϖ : O) [IsAdicComplete (Ideal.span {ϖ}) O] (φ : O →+* K)
    (hφ : ∀ U ∈ nhds (0 : K), ∃ m : ℕ, ∀ x ∈ Ideal.span {ϖ ^ m}, φ x ∈ U)
    {S : Set G} (hS : Dense S) {n : ℕ} (P : G → O[X])
    (hP : ∀ g ∈ S, (P g).Monic ∧ (P g).natDegree = n)
    (Tm : ℕ → TaylorRouquierPseudotrace O (MonoidAlgebra O G) n)
    (hcont_mod : ∀ m : ℕ, let _ : TopologicalSpace (O ⧸ Ideal.span {ϖ ^ m}) := ⊥
      Continuous fun g : G => mk (Ideal.span {ϖ ^ m}) (Tm m (of O G g)))
    (hcong : ∀ (m : ℕ) (g : G), g ∈ S → ∀ k : ℕ, k ≤ n →
      symmTrace (Tm m).toLinearMap k (fun _ => of O G g) -
        (-1 : O) ^ k * (k.factorial : O) * (P g).coeff (n - k) ∈ Ideal.span {ϖ ^ m}) :
    ∃ (T : TaylorRouquierPseudotrace O (MonoidAlgebra O G) n)
      (V : Type w) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : TopologicalSpace V) (_ : IsModuleTopology K V) (ρ : TauCeti.ContinuousRep G K V),
      (∀ (m : ℕ) (g : G), T (of O G g) - Tm m (of O G g) ∈ Ideal.span {ϖ ^ m}) ∧
      finrank K V = n ∧ IsSemisimpleModule (MonoidAlgebra K G) ρ.toRepresentation.asModule ∧
      (∀ g : G, LinearMap.trace K V (ρ g) = φ (T (of O G g))) ∧
      (∀ g ∈ S, (ρ g).charpoly = (P g).map φ) ∧
      (∀ (W : Type w') [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        [TopologicalSpace W] [IsModuleTopology K W] (σ : TauCeti.ContinuousRep G K W),
        IsSemisimpleModule (MonoidAlgebra K G) σ.toRepresentation.asModule →
        (∀ g : G, LinearMap.trace K W (σ g) = φ (T (of O G g))) → Nonempty (ρ.Iso σ)) := by
  obtain ⟨T, hTmod, hTalt⟩ := taylor_congruence_limit ϖ hS P Tm hcont_mod hcong
  let TK := mapMonoidAlgebraPseudotrace φ T
  have hcontK : Continuous fun g : G => TK (of K G g) := continuous_iff_continuousAt.mpr fun g₀ =>
    tendsto_nhds.mpr fun W hWo hWg₀ => by
      have hWnhd : W ∈ nhds (φ (T (of O G g₀)) + 0) := by
        rw [add_zero, ← mapMonoidAlgebraPseudotrace_of φ T g₀]; exact hWo.mem_nhds hWg₀
      obtain ⟨m, hm⟩ := hφ _
        ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hWnhd)
      let _ : TopologicalSpace (O ⧸ Ideal.span {ϖ ^ m}) := ⊥
      have : DiscreteTopology (O ⧸ Ideal.span {ϖ ^ m}) := ⟨rfl⟩
      refine Filter.mem_of_superset (((isOpen_discrete
        {mk (Ideal.span {ϖ ^ m}) (Tm m (of O G g₀))}).preimage (hcont_mod m)).mem_nhds rfl)
        fun g hg => ?_
      have hmem : φ (T (of O G g₀)) + φ (T (of O G g) - T (of O G g₀)) ∈ W := hm _ (by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          (Ideal.span {ϖ ^ m}).sub_mem ((Ideal.span {ϖ ^ m}).add_mem (hTmod m g)
            (Ideal.Quotient.eq.mp hg)) (hTmod m g₀))
      rwa [map_sub, add_sub_cancel, ← mapMonoidAlgebraPseudotrace_of φ T g] at hmem
  obtain ⟨V, _, _, _, _, _, ρ, hdim, hss, htr, hcp, huniq⟩ :=
    taylor_reconstruction_continuous.{w, v, w'} TK hcontK
  refine ⟨T, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ,
    hTmod, hdim, hss, fun g => (htr g).trans (mapMonoidAlgebraPseudotrace_of φ T g),
    fun g hg => ?_, fun W _ _ _ _ _ σ hssW htrW =>
      huniq W σ hssW fun g => (htrW g).trans (mapMonoidAlgebraPseudotrace_of φ T g).symm⟩
  rw [hcp g]; ext d; by_cases hdn : d ≤ n
  · have hc := pseudotraceCharpoly_coeff TK (of K G g) (k := n - d) (Nat.sub_le n d)
    rw [Nat.sub_sub_self hdn] at hc
    rw [hc, Polynomial.coeff_map, symmTrace_mapMonoidAlgebraPseudotrace_of,
      hTalt g hg _ (Nat.sub_le n d)]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, Nat.sub_sub_self hdn]
    have hfac : ((n - d).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq : (-1 : K) ^ (n - d) * (-1 : K) ^ (n - d) = 1 :=
      (pow_add _ _ _).symm.trans (Even.neg_one_pow ⟨n - d, rfl⟩)
    field_simp [hfac]; linear_combination φ ((P g).coeff d) * hsq
  · rw [pseudotraceCharpoly_coeff_gt TK _ (not_le.mp hdn), Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hP g hg).2]; exact not_le.mp hdn), map_zero]

/-! ### Part 4: Instantiated Non-Vacuity Witnesses -/

/-- Non-vacuity witness 1: reconstruction on non-abelian `M₂(AlgebraicClosure ℚ)`. -/
private theorem taylor_reconstruction_matrix_two_witness :
    let K := AlgebraicClosure ℚ; let A := Matrix (Fin 2) (Fin 2) K
    let T : TaylorRouquierPseudotrace K A 2 := pseudotraceOfMatrixAlgHom (AlgHom.id K A)
    (∃ x y : A, x * y ≠ y * x) ∧ T 1 = 2 ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : Module A V)
      (_ : IsScalarTower K A V) (_ : FiniteDimensional K V), finrank K V = 2 ∧
      IsSemisimpleModule A V ∧ ∀ a : A, LinearMap.trace K V (Algebra.lsmul K K V a) = T a := by
  intro K A T
  obtain ⟨V, _, _, _, _, _, hdim, hss, htr, _, _⟩ := taylor_reconstruction.{0, 0, 0} T
  exact ⟨⟨single 0 1 1, single 1 0 1, fun h => by
    rw [matrix_single_mul_single, matrix_single_mul_single] at h
    simpa [single] using congrArg (fun M : A => M 0 0) h⟩, by simpa using T.map_one, V,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hdim, hss, htr⟩

/-- Non-vacuity witness 2: `3`-adic congruence limit over `ℤ_[3]` reconstructed over `ℚ_[3]̄`. -/
private theorem taylor_congruence_limit_padic_witness :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; let L := AlgebraicClosure ℚ_[3]
    let AG := MonoidAlgebra L ℤˣ; let O := ℤ_[3]
    ∃ (ρm : ℕ → MonoidAlgebra O ℤˣ →ₐ[O] Matrix (Fin 2) (Fin 2) O)
      (Tm : ℕ → TaylorRouquierPseudotrace O (MonoidAlgebra O ℤˣ) 2)
      (T : TaylorRouquierPseudotrace O (MonoidAlgebra O ℤˣ) 2) (V : Type) (_ : AddCommGroup V)
      (_ : Module L V) (_ : Module AG V) (_ : IsScalarTower L AG V) (_ : FiniteDimensional L V),
      (∀ m, ρm m (of O ℤˣ (-1)) = ![![1, (3 : O) ^ m], ![0, -1]]) ∧
      (∀ m, Tm m = pseudotraceOfMatrixAlgHom (ρm m)) ∧
      (∀ m g, T (of O ℤˣ g) - Tm m (of O ℤˣ g) ∈ Ideal.span {(3 : O) ^ m}) ∧ finrank L V = 2 ∧
      IsSemisimpleModule AG V ∧ T (of O ℤˣ (-1)) = 0 ∧
      ∀ a : AG, LinearMap.trace L V (Algebra.lsmul L L V a) = (mapMonoidAlgebraPseudotrace
        ((algebraMap ℚ_[3] L).comp (algebraMap O ℚ_[3])) T) a := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : TopologicalSpace ℤˣ := ⊥; have : DiscreteTopology ℤˣ := ⟨rfl⟩
  have : IsAdicComplete (Ideal.span {(3 : ℤ_[3])}) ℤ_[3] :=
    (show IsAdic (Ideal.span {(3 : ℤ_[3])}) by
      change IsAdic (Ideal.span {((3 : ℕ) : ℤ_[3])}); rw [← PadicInt.maximalIdeal_eq_span_p]
      exact TauCeti.Huber.PadicInt.isAdic_maximalIdeal).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  let M (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ_[3] := ![![1, (3 : ℤ_[3]) ^ m], ![0, -1]]
  have hM2 m : M m * M m = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M]
  let ρm (m : ℕ) : MonoidAlgebra ℤ_[3] ℤˣ →ₐ[ℤ_[3]] Matrix (Fin 2) (Fin 2) ℤ_[3] :=
    MonoidAlgebra.liftNCAlgHom (Algebra.ofId ℤ_[3] _)
      ⟨⟨fun g => if g = 1 then 1 else M m, by simp⟩, fun g₁ g₂ => by
        rcases Int.units_eq_one_or g₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or g₂ with rfl | rfl <;> simp [hM2 m]⟩ fun c _ => by
      exact Algebra.commutes c _
  let P (g : ℤˣ) : (ℤ_[3])[X] := if g = 1 then X ^ 2 - C 2 * X + 1 else X ^ 2 - 1
  obtain ⟨T, hTmod, hTalt⟩ := taylor_congruence_limit (3 : ℤ_[3]) dense_univ P
    (fun m => pseudotraceOfMatrixAlgHom (ρm m)) (fun m => by
      let _ : TopologicalSpace (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3]) ^ m}) := ⊥
      exact continuous_of_discreteTopology) fun m g _ k hk => by
    suffices h0 : symmTrace (pseudotraceOfMatrixAlgHom (ρm m)).toLinearMap k
        (fun _ => of ℤ_[3] ℤˣ g) - (-1 : ℤ_[3]) ^ k * (k.factorial : ℤ_[3]) *
        (P g).coeff (2 - k) = 0 by rw [h0]; exact (Ideal.span _).zero_mem
    have hmap := symmTrace_map (pseudotraceOfMatrixAlgHom (ρm m)).toLinearMap
      (Matrix.traceLinearMap (Fin 2) ℤ_[3] ℤ_[3]) (RingHom.id ℤ_[3]) (ρm m).toRingHom
      (fun r => by
        rw [RingHom.id_apply, TaylorRouquierPseudotrace.coe_toLinearMap,
          pseudotraceOfMatrixAlgHom_apply]; rfl) k (fun _ => of ℤ_[3] ℤˣ g)
    rw [RingHom.id_apply] at hmap
    rw [← hmap, show (ρm m).toRingHom ∘ (fun _ : Fin k => of ℤ_[3] ℤˣ g) =
        fun _ => if g = 1 then 1 else M m from funext fun _ => by
      simp [ρm, MonoidAlgebra.of_apply, MonoidAlgebra.liftNCAlgHom]]
    have htrM : (M m).trace = 0 := by simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [↓reduceIte, P]; interval_cases k <;> [simp [coeff_one];
        simp [trace_one, coeff_one]; (simp [symmTrace_two, trace_one]; ring)]
    · simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, P]; interval_cases k <;>
        [simp [coeff_one]; simp [htrM, coeff_one];
         simp [symmTrace_two, htrM, hM2 m, trace_one]]
  obtain ⟨V, _, _, _, _, _, hdim, hss, htr, _, _⟩ := taylor_reconstruction.{0, 0, 0}
    (mapMonoidAlgebraPseudotrace
      ((algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])).comp (algebraMap ℤ_[3] ℚ_[3])) T)
  exact ⟨ρm, fun m => pseudotraceOfMatrixAlgHom (ρm m), T, V, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun m => by
      simpa [ρm, M, MonoidAlgebra.of_apply, MonoidAlgebra.liftNCAlgHom] using Matrix.one_mul (M m),
    fun _ => rfl, hTmod, hdim, hss, by simpa [P, show (-1 : ℤˣ) ≠ 1 by decide, coeff_one] using
      (hTalt (-1) (Set.mem_univ _) 1 (by omega)), htr⟩

end PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
