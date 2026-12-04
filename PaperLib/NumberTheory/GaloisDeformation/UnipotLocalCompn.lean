module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unipotent and Tamely Ramified Local Lifting Components at Taylor--Wiles Places

At a finite place $v \nmid \ell$ with $q_v = N(v) \equiv 1 \pmod{\ell}$, local Ihara-avoidance
arguments compare the unipotent lifting locus ($\chi = 1$, $(\Sigma - I_n)^n = 0$) with a twisted
tamely ramified locus attached to $\chi = (\chi_0, \dots, \chi_{n-1})$ congruent to $1$ mod
$\varpi$ and pairwise distinct on the generic fiber (`TameMonodromy`, `unipotentIdeal`,
`twistedIdeal`, `spectralIdem`, `superdiagMat`, `flagMult`, `SpecialFiberCycle`, `IsBalancedCycle`).

## References
* R. Taylor, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, Section 3, Prop. 3.1.
* J. Thorne, J. Inst. Math. Jussieu **11** (2012), 855--920, Section 4.3.
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.UnipotLocalCompn
/-! ### 1. Tame Local Monodromy Frames and Characteristic Equations -/
section TameFrames

/-- Framed tame local monodromy tuple of rank `n` over `R`. -/
structure TameMonodromy (n : ℕ) (R : Type*) where
  /-- Matrix representing the arithmetic Frobenius lift $\Phi_v$. -/
  frob : Matrix (Fin n) (Fin n) R
  /-- Matrix representing the topological tame inertia generator $\Sigma_v$. -/
  inert : Matrix (Fin n) (Fin n) R
  /-- Residue field cardinality $q_v = N(v)$ governing the tame relation. -/
  normExp : ℕ
/-- Extensionality for `TameMonodromy`. -/
@[scoped ext] theorem tameMonodromy_ext {n : ℕ} {R : Type*} {M₁ M₂ : TameMonodromy n R}
    (hf : M₁.frob = M₂.frob) (hi : M₁.inert = M₂.inert) (hq : M₁.normExp = M₂.normExp) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
/-- Default inhabited instance on `TameMonodromy n R`, given by `(1, 1, 1)`. -/
scoped instance instInhabitedTame {n : ℕ} {R : Type*} [Zero R] [One R] :
    Inhabited (TameMonodromy n R) := ⟨⟨1, 1, 1⟩⟩
/-- Push a `TameMonodromy n R` forward entrywise along `f : R →+* S`. -/
def mapTameMonodromy {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (M : TameMonodromy n R) : TameMonodromy n S :=
  ⟨M.frob.map f, M.inert.map f, M.normExp⟩
/-- Mapping a `TameMonodromy` along `RingHom.id R` fixes it. -/
@[scoped simp] theorem mapTameMonodromy_id {n : ℕ} {R : Type*} [Semiring R]
    (M : TameMonodromy n R) : mapTameMonodromy (RingHom.id R) M = M :=
  tameMonodromy_ext (Matrix.ext fun _ _ ↦ rfl) (Matrix.ext fun _ _ ↦ rfl) rfl
/-- The unipotent characteristic polynomial $(X - 1)^n \in R[X]$ of rank `n`. -/
noncomputable def unipotentPoly (n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  (Polynomial.X - 1) ^ n
/-- Evaluating `unipotentPoly n R` at `x : R` yields `(x - 1) ^ n`. -/
@[scoped simp] theorem eval_unipotentPoly (n : ℕ) {R : Type*} [CommRing R] (x : R) :
    Polynomial.eval x (unipotentPoly n R) = (x - 1) ^ n := by simp [unipotentPoly]
/-- Base change of `unipotentPoly n R` along `f : R →+* S` yields `unipotentPoly n S`. -/
@[scoped simp] theorem map_unipotentPoly (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : Polynomial.map f (unipotentPoly n R) = unipotentPoly n S := by
  simp [unipotentPoly]
/-- Twisted tame characteristic polynomial $\prod_{i : \mathrm{Fin}\, n} (X - \chi_i)$. -/
noncomputable def tamePoly {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) : Polynomial R :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (χ i))
/-- Evaluating `tamePoly χ` at `x : R` gives $\prod_i (x - \chi_i)$. -/
@[scoped simp] theorem eval_tamePoly {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) (x : R) :
    Polynomial.eval x (tamePoly χ) = ∏ i : Fin n, (x - χ i) := by
  simp [tamePoly, Polynomial.eval_prod]
/-- Mapping `tamePoly χ` along `f : R →+* S` yields `tamePoly (f ∘ χ)`. -/
@[scoped simp] theorem map_tamePoly {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : Fin n → R) : Polynomial.map f (tamePoly χ) = tamePoly (fun i ↦ f (χ i)) := by
  simp [tamePoly, Polynomial.map_prod]
/-- When every eigenvalue equals `1`, `tamePoly` coincides with `unipotentPoly`. -/
@[scoped simp] theorem tamePoly_const_one (n : ℕ) (R : Type*) [CommRing R] :
    tamePoly (fun _ : Fin n ↦ (1 : R)) = unipotentPoly n R := by simp [tamePoly, unipotentPoly]
/-- Matrix polynomial evaluation $P_\chi(B) = \prod_i (B - \chi_i I_n)$ of `tamePoly χ`. -/
noncomputable def tameEval {n : ℕ} {R : Type*} [CommRing R]
    (χ : Fin n → R) (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Polynomial.aeval B (tamePoly χ)
/-- At the trivial character tuple `χ = 1`, `tameEval` reduces to `(B - 1) ^ n`. -/
@[scoped simp] theorem tameEval_const_one {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) : tameEval (fun _ : Fin n ↦ (1 : R)) B = (B - 1) ^ n := by
  simp [tameEval, tamePoly_const_one, unipotentPoly]
/-- Ring-homomorphism compatibility for `tameEval`. -/
theorem map_tameEval {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : Fin n → R) (B : Matrix (Fin n) (Fin n) R) :
    (tameEval χ B).map f = tameEval (fun i ↦ f (χ i)) (B.map f) := by
  change f.mapMatrix (Polynomial.aeval B (tamePoly χ)) =
    Polynomial.aeval (f.mapMatrix B) (tamePoly (fun i ↦ f (χ i)))
  rw [← map_tamePoly]
  induction tamePoly χ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial d a =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
      split_ifs
      · exact rfl
      · exact map_zero f
/-- Characteristic polynomial of any upper-triangular matrix equals `tamePoly` of its diagonal. -/
theorem charpoly_of_isUpperTriangular {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) (hB : B.IsUpperTriangular) :
    B.charpoly = tamePoly (fun i ↦ B i i) := by
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular, tamePoly]
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp [Matrix.charmatrix_apply_eq]
  · intro i j hij
    rw [Matrix.charmatrix_apply_ne B i j (ne_of_gt (show j < i from hij)), hB hij, map_zero,
      neg_zero]
/-- By Cayley--Hamilton, any matrix with `B.charpoly = tamePoly χ` satisfies `tameEval χ B = 0`. -/
theorem tameEval_eq_zero_of_charpoly_eq {n : ℕ} {R : Type*} [CommRing R]
    {χ : Fin n → R} {B : Matrix (Fin n) (Fin n) R} (hchar : B.charpoly = tamePoly χ) :
    tameEval χ B = 0 := by
  rw [tameEval, ← hchar]
  exact Matrix.aeval_self_charpoly B
/-- `tameEval χ (Matrix.diagonal χ)` vanishes identically over any commutative ring. -/
@[scoped simp] theorem tameEval_diagonal {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) :
    tameEval χ (Matrix.diagonal χ) = 0 :=
  tameEval_eq_zero_of_charpoly_eq (by rw [Matrix.charpoly_diagonal, tamePoly])
/-- Tame monodromy predicate: invertible `frob`, `inert` and $\Phi \Sigma = \Sigma^{q_v}\Phi$. -/
def IsTameMonodromy {n : ℕ} {R : Type*} [CommRing R] (M : TameMonodromy n R) : Prop :=
  IsUnit M.frob.det ∧ IsUnit M.inert.det ∧ M.frob * M.inert = M.inert ^ M.normExp * M.frob
/-- Conjugate form $\Phi \Sigma \Phi^{-1} = \Sigma^{q_v}$ guarded by `IsTameMonodromy M`. -/
theorem frob_mul_inert_mul_inv_eq_pow {n : ℕ} {R : Type*} [CommRing R]
    {M : TameMonodromy n R} (hM : IsTameMonodromy M) :
    M.frob * M.inert * M.frob⁻¹ = M.inert ^ M.normExp := by
  rw [hM.2.2, mul_assoc, Matrix.mul_nonsing_inv M.frob hM.1, mul_one]
/-- Pushing a tame monodromy tuple along any ring homomorphism preserves `IsTameMonodromy`. -/
theorem isTameMonodromy_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {M : TameMonodromy n R} (hM : IsTameMonodromy M) :
    IsTameMonodromy (mapTameMonodromy f M) := by
  refine ⟨(RingHom.map_det f M.frob) ▸ hM.1.map f, (RingHom.map_det f M.inert) ▸ hM.2.1.map f, ?_⟩
  change f.mapMatrix M.frob * f.mapMatrix M.inert =
    (f.mapMatrix M.inert) ^ M.normExp * f.mapMatrix M.frob
  rw [← map_pow, ← map_mul, ← map_mul, hM.2.2]
/-- Unipotent local lifting predicate ($\chi = 1$). -/
def IsUnipotentLift {n : ℕ} {R : Type*} [CommRing R] (M : TameMonodromy n R) : Prop :=
  IsTameMonodromy M ∧ M.inert.charpoly = unipotentPoly n R ∧ (M.inert - 1) ^ n = 0
/-- Twisted $\chi$-tame local lifting predicate. -/
def IsTwistedLift {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) (M : TameMonodromy n R) : Prop :=
  IsTameMonodromy M ∧ M.inert.charpoly = tamePoly χ ∧ tameEval χ M.inert = 0
/-- At `χ = 1`, `IsTwistedLift` coincides with `IsUnipotentLift`. -/
theorem isTwistedLift_const_one_iff {n : ℕ} {R : Type*} [CommRing R] (M : TameMonodromy n R) :
    IsTwistedLift (fun _ : Fin n ↦ (1 : R)) M ↔ IsUnipotentLift M := by
  simp only [IsTwistedLift, IsUnipotentLift, tamePoly_const_one, tameEval_const_one]
/-- Base change of `IsTwistedLift` along `f : R →+* S`. -/
theorem isTwistedLift_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {χ : Fin n → R} {M : TameMonodromy n R} (hM : IsTwistedLift χ M) :
    IsTwistedLift (fun i ↦ f (χ i)) (mapTameMonodromy f M) := by
  refine ⟨isTameMonodromy_map f hM.1, ?_, ?_⟩
  · change (M.inert.map f).charpoly = tamePoly (fun i ↦ f (χ i))
    rw [Matrix.charpoly_map, hM.2.1, map_tamePoly]
  · change tameEval (fun i ↦ f (χ i)) (M.inert.map f) = 0
    rw [← map_tameEval, hM.2.2]
    exact Matrix.ext fun _ _ ↦ map_zero f
/-- Base change of `IsUnipotentLift` along `f : R →+* S`. -/
theorem isUnipotentLift_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {M : TameMonodromy n R} (hM : IsUnipotentLift M) :
    IsUnipotentLift (mapTameMonodromy f M) := by
  have hp := isTwistedLift_map f ((isTwistedLift_const_one_iff M).mpr hM)
  rwa [show (fun _ : Fin n ↦ f 1) = fun _ ↦ 1 from funext fun _ ↦ map_one f,
    isTwistedLift_const_one_iff] at hp
/-- Diagonal constructor for `IsTwistedLift` when `χ i` are units satisfying `χ i ^ q = χ i`. -/
theorem isTwistedLift_diagonal {n : ℕ} {R : Type*} [CommRing R]
    {χ : Fin n → R} (hunit : ∀ i : Fin n, IsUnit (χ i)) {q : ℕ} (hq : ∀ i : Fin n, χ i ^ q = χ i) :
    IsTwistedLift χ ⟨1, Matrix.diagonal χ, q⟩ := by
  have hd1 : (1 : Matrix (Fin n) (Fin n) R).det = 1 := Matrix.det_one
  refine ⟨⟨hd1.symm ▸ isUnit_one, ?_, ?_⟩,
    by rw [Matrix.charpoly_diagonal, tamePoly], tameEval_diagonal χ⟩
  · dsimp only
    rw [Matrix.det_diagonal]
    exact Finset.prod_induction χ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ hunit i
  · dsimp only
    rw [one_mul, mul_one, Matrix.diagonal_pow]
    exact congrArg Matrix.diagonal (funext fun i ↦ (hq i).symm)
end TameFrames

/-! ### 2. Mod-$\varpi$ Reduction Coincidence and Ideal / Minimal-Prime Equality -/

section ModReductionCoincidence

private theorem quotient_comp_eq_const_one {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) :
    (fun i ↦ Ideal.Quotient.mk I (χ i)) = fun _ : Fin n ↦ (1 : R ⧸ I) := by
  funext i
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact hχ i
/-- Whenever `∀ i, χ i - 1 ∈ I`, `tamePoly χ` reduces modulo `I` to `unipotentPoly n (R ⧸ I)`. -/
theorem tamePoly_mod_eq_unipotentPoly {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) :
    Polynomial.map (Ideal.Quotient.mk I) (tamePoly χ) = unipotentPoly n (R ⧸ I) := by
  rw [map_tamePoly, quotient_comp_eq_const_one I hχ, tamePoly_const_one]
private theorem coeff_tamePoly_sub_mem {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) (d : ℕ) :
    (tamePoly χ - unipotentPoly n R).coeff d ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, Polynomial.map_sub,
    tamePoly_mod_eq_unipotentPoly I hχ, map_unipotentPoly, sub_self, Polynomial.coeff_zero]
/-- Whenever `∀ i, χ i - 1 ∈ I`, `tameEval χ B` agrees modulo `I` with `(B - 1) ^ n`. -/
theorem tameEval_mod_eq_unipotent_pow {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) (B : Matrix (Fin n) (Fin n) R) :
    (tameEval χ B).map (Ideal.Quotient.mk I) = ((B - 1) ^ n).map (Ideal.Quotient.mk I) := by
  rw [map_tameEval, quotient_comp_eq_const_one I hχ, tameEval_const_one]
  change (B.map (Ideal.Quotient.mk I) - 1) ^ n = (Ideal.Quotient.mk I).mapMatrix ((B - 1) ^ n)
  rw [map_pow, map_sub, map_one]
  rfl
private theorem entry_tameEval_sub_pow_mem {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I)
    (B : Matrix (Fin n) (Fin n) R) (a b : Fin n) : (tameEval χ B - (B - 1) ^ n) a b ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
  have hm := congrArg (fun X ↦ X a b) (tameEval_mod_eq_unipotent_pow I hχ B)
  simpa only [Matrix.map_apply] using hm
/-- Mod-`I` coincidence of the twisted and unipotent tame local lifting predicates. -/
theorem isTwistedLift_mod_iff_isUnipotentLift_mod {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) (M : TameMonodromy n R) :
    IsTwistedLift (fun i ↦ Ideal.Quotient.mk I (χ i)) (mapTameMonodromy (Ideal.Quotient.mk I) M) ↔
      IsUnipotentLift (mapTameMonodromy (Ideal.Quotient.mk I) M) := by
  rw [quotient_comp_eq_const_one I hχ, isTwistedLift_const_one_iff]
/-- Over `ZMod (l ^ ν)` (`1 ≤ ν`), twisted tame liftings with `χ i ≡ 1 (mod l)` reduce mod `l` to
`IsUnipotentLift`. -/
theorem isUnipotentLift_zmod_of_twisted {n l ν : ℕ} (hν : 1 ≤ ν) {χ : Fin n → ZMod (l ^ ν)}
    (hχ : ∀ i : Fin n, ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hν)) (ZMod l) (χ i) = 1)
    {M : TameMonodromy n (ZMod (l ^ ν))} (hM : IsTwistedLift χ M) :
    IsUnipotentLift (mapTameMonodromy (ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hν)) (ZMod l))
      M) := by
  have hpush := isTwistedLift_map (ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hν)) (ZMod l)) hM
  rwa [funext hχ, isTwistedLift_const_one_iff] at hpush
/-- Ideal of `R` cutting out the unipotent inertia equations of `B ∈ M_n(R)`. -/
noncomputable def unipotentIdeal {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) : Ideal R :=
  Ideal.span (Set.range (fun d : ℕ ↦ (B.charpoly - unipotentPoly n R).coeff d) ∪
    Set.range (fun p : Fin n × Fin n ↦ ((B - 1) ^ n) p.1 p.2))
/-- Ideal of `R` cutting out the twisted $\chi$-inertia equations of `B ∈ M_n(R)`. -/
noncomputable def twistedIdeal {n : ℕ} {R : Type*} [CommRing R]
    (χ : Fin n → R) (B : Matrix (Fin n) (Fin n) R) : Ideal R :=
  Ideal.span (Set.range (fun d : ℕ ↦ (B.charpoly - tamePoly χ).coeff d) ∪
    Set.range (fun p : Fin n × Fin n ↦ (tameEval χ B) p.1 p.2))
/-- Special-fiber ideal equality `unipotentIdeal B ⊔ I = twistedIdeal χ B ⊔ I` (`χ i - 1 ∈ I`). -/
theorem unipotentIdeal_sup_eq_twistedIdeal_sup {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) (B : Matrix (Fin n) (Fin n) R) :
    unipotentIdeal B ⊔ I = twistedIdeal χ B ⊔ I := by
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
    rintro x (⟨d, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · change (B.charpoly - unipotentPoly n R).coeff d ∈ twistedIdeal χ B ⊔ I
      rw [show (B.charpoly - unipotentPoly n R).coeff d =
        (B.charpoly - tamePoly χ).coeff d + (tamePoly χ - unipotentPoly n R).coeff d by
        rw [← Polynomial.coeff_add, sub_add_sub_cancel]]
      exact add_mem (Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨d, rfl⟩)))
        (Ideal.mem_sup_right (coeff_tamePoly_sub_mem I hχ d))
    · change ((B - 1) ^ n) a b ∈ twistedIdeal χ B ⊔ I
      rw [show ((B - 1) ^ n) a b = (tameEval χ B) a b - (tameEval χ B - (B - 1) ^ n) a b by
        simp [Matrix.sub_apply]]
      exact sub_mem (Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨(a, b), rfl⟩)))
        (Ideal.mem_sup_right (entry_tameEval_sub_pow_mem I hχ B a b))
  · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
    rintro x (⟨d, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · change (B.charpoly - tamePoly χ).coeff d ∈ unipotentIdeal B ⊔ I
      rw [show (B.charpoly - tamePoly χ).coeff d =
        (B.charpoly - unipotentPoly n R).coeff d - (tamePoly χ - unipotentPoly n R).coeff d by
        rw [← Polynomial.coeff_sub, sub_sub_sub_cancel_right]]
      exact sub_mem (Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨d, rfl⟩)))
        (Ideal.mem_sup_right (coeff_tamePoly_sub_mem I hχ d))
    · change (tameEval χ B) a b ∈ unipotentIdeal B ⊔ I
      rw [show (tameEval χ B) a b = ((B - 1) ^ n) a b + (tameEval χ B - (B - 1) ^ n) a b by
        simp [Matrix.sub_apply]]
      exact add_mem (Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨(a, b), rfl⟩)))
        (Ideal.mem_sup_right (entry_tameEval_sub_pow_mem I hχ B a b))
/-- Minimal-prime coincidence on the special fiber whenever `∀ i, χ i - 1 ∈ I`. -/
theorem minimalPrimes_unipotent_sup_eq_twisted_sup {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) (B : Matrix (Fin n) (Fin n) R) :
    (unipotentIdeal B ⊔ I).minimalPrimes = (twistedIdeal χ B ⊔ I).minimalPrimes :=
  congrArg Ideal.minimalPrimes (unipotentIdeal_sup_eq_twistedIdeal_sup I hχ B)
end ModReductionCoincidence

/-! ### 3. Generic-Fiber Étale Spectral Projectors and Single-Orbit Diagonalizability -/

section GenericFiberSpectral

/-- The Lagrange denominator $\prod_{j \ne i} (\chi_i - \chi_j)$ attached to index `i : Fin n`. -/
def spectralDenom {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → R) (i : Fin n) : R :=
  ∏ j ∈ Finset.univ.erase i, (χ i - χ j)
/-- Over an integral domain, pairwise distinct character values have `spectralDenom χ i ≠ 0`. -/
theorem spectralDenom_ne_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {χ : Fin n → R}
    (hχ : Function.Injective χ) (i : Fin n) : spectralDenom χ i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj ↦ sub_ne_zero.mpr fun heq ↦
    (Finset.mem_erase.mp hj).1 (hχ heq).symm
/-- Lagrange spectral projector polynomial guarded explicitly by `hden : spectralDenom χ i ≠ 0`. -/
noncomputable def spectralPoly {n : ℕ} {K : Type*} [Field K]
    (χ : Fin n → K) (i : Fin n) (hden : spectralDenom χ i ≠ 0) : Polynomial K :=
  Polynomial.C (↑(Units.mk0 (spectralDenom χ i) hden)⁻¹ : K) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (χ j))
/-- Evaluating `spectralPoly χ i hden` at its own node `χ i` yields `1`. -/
@[scoped simp] theorem eval_spectralPoly_self {n : ℕ} {K : Type*} [Field K]
    (χ : Fin n → K) (i : Fin n) (hden : spectralDenom χ i ≠ 0) :
    Polynomial.eval (χ i) (spectralPoly χ i hden) = 1 := by
  rw [spectralPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ j ∈ Finset.univ.erase i,
      Polynomial.eval (χ i) (Polynomial.X - Polynomial.C (χ j))) = spectralDenom χ i :=
    Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hprod, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact inv_mul_cancel₀ hden
/-- Evaluating `spectralPoly χ i hden` at any other node `χ k` (`i ≠ k`) yields `0`. -/
theorem eval_spectralPoly_of_ne {n : ℕ} {K : Type*} [Field K]
    (χ : Fin n → K) {i k : Fin n} (hden : spectralDenom χ i ≠ 0) (hik : i ≠ k) :
    Polynomial.eval (χ k) (spectralPoly χ i hden) = 0 := by
  rw [spectralPoly, Polynomial.eval_mul, Polynomial.eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (by simp), mul_zero]
private theorem natDegree_spectralPoly_lt {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    (χ : Fin n → K) (i : Fin n) (hden : spectralDenom χ i ≠ 0) :
    (spectralPoly χ i hden).natDegree < n := by
  calc (spectralPoly χ i hden).natDegree
      ≤ (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (χ j))).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (χ j)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = (Finset.univ.erase i).card := by
        rw [Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C (χ j),
          Finset.sum_const, smul_eq_mul, mul_one]
    _ < n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
/-- Lagrange partition of unity `∑ i, spectralPoly χ i (hden i) = 1` (`1 ≤ n`, injective `χ`). -/
theorem sum_spectralPoly {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    {χ : Fin n → K} (hχ : Function.Injective χ) (hden : ∀ i : Fin n, spectralDenom χ i ≠ 0) :
    ∑ i : Fin n, spectralPoly χ i (hden i) = 1 := by
  classical
  by_contra hne
  set P : Polynomial K := (∑ i : Fin n, spectralPoly χ i (hden i)) - 1
  have hP0 : P ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : P.natDegree < n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      exact ⟨hn, fun i _ ↦ natDegree_spectralPoly_lt hn χ i (hden i)⟩
    · rw [Polynomial.natDegree_one]
      omega
  have hsub : Finset.image χ Finset.univ ⊆ P.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    change Polynomial.evalRingHom (χ k) P = 0
    rw [map_sub, map_one, map_sum, Finset.sum_eq_single k]
    · change Polynomial.eval (χ k) (spectralPoly χ k (hden k)) - 1 = 0
      rw [eval_spectralPoly_self χ k (hden k), sub_self]
    · exact fun i _ hik ↦ eval_spectralPoly_of_ne χ (hden i) hik
    · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
  have h1 : n = (Finset.image χ Finset.univ).card := by
    rw [Finset.card_image_of_injective _ hχ, Finset.card_fin]
  have h2 := Finset.card_le_card hsub
  have h3 := Multiset.toFinset_card_le P.roots
  have h4 := Polynomial.card_roots' P
  omega
/-- Spectral projector matrix $E_i(B) = \mathrm{aeval}_B(E_i)$ onto the $\chi_i$-eigenspace. -/
noncomputable def spectralIdem {n : ℕ} {K : Type*} [Field K]
    (χ : Fin n → K) (i : Fin n) (hden : spectralDenom χ i ≠ 0)
    (B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Polynomial.aeval B (spectralPoly χ i hden)
private theorem mul_linear_spectralPoly {n : ℕ} {K : Type*} [Field K]
    (χ : Fin n → K) (i : Fin n) (hden : spectralDenom χ i ≠ 0) :
    (Polynomial.X - Polynomial.C (χ i)) * spectralPoly χ i hden =
      Polynomial.C (↑(Units.mk0 (spectralDenom χ i) hden)⁻¹ : K) * tamePoly χ := by
  rw [spectralPoly, tamePoly, ← mul_assoc, mul_comm (Polynomial.X - Polynomial.C (χ i)), mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (χ j))
      (Finset.mem_univ i)]
/-- Left eigenspace action $B E_i(B) = \chi_i E_i(B)$ whenever `tameEval χ B = 0`. -/
theorem mul_spectralIdem {n : ℕ} {K : Type*} [Field K]
    {χ : Fin n → K} {B : Matrix (Fin n) (Fin n) K} (hB : tameEval χ B = 0)
    (i : Fin n) (hden : spectralDenom χ i ≠ 0) :
    B * spectralIdem χ i hden B = χ i • spectralIdem χ i hden B := by
  have hvan : Polynomial.aeval B
      ((Polynomial.X - Polynomial.C (χ i)) * spectralPoly χ i hden) = 0 := by
    rw [mul_linear_spectralPoly, map_mul]
    change Polynomial.aeval B (Polynomial.C _) * tameEval χ B = 0
    rw [hB, mul_zero]
  rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at hvan
  change (B - χ i • 1) * spectralIdem χ i hden B = 0 at hvan
  rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hvan
private theorem spectralIdem_mul_right {n : ℕ} {K : Type*} [Field K] {χ : Fin n → K}
    {B : Matrix (Fin n) (Fin n) K} (hB : tameEval χ B = 0) (i : Fin n)
    (hden : spectralDenom χ i ≠ 0) : spectralIdem χ i hden B * B = χ i • spectralIdem χ i hden B :=
  calc spectralIdem χ i hden B * B = Polynomial.aeval B (spectralPoly χ i hden) *
        Polynomial.aeval B (Polynomial.X : Polynomial K) := by rw [spectralIdem, Polynomial.aeval_X]
    _ = Polynomial.aeval B (Polynomial.X * spectralPoly χ i hden) := by rw [← map_mul, mul_comm]
    _ = B * spectralIdem χ i hden B := by rw [map_mul, Polynomial.aeval_X, spectralIdem]
    _ = χ i • spectralIdem χ i hden B := mul_spectralIdem hB i hden
/-- Pairwise orthogonality $E_i(B) E_j(B) = 0$ for `i ≠ j` when `tameEval χ B = 0`. -/
theorem spectralIdem_mul_of_ne {n : ℕ} {K : Type*} [Field K]
    {χ : Fin n → K} {B : Matrix (Fin n) (Fin n) K} (hB : tameEval χ B = 0) {i j : Fin n}
    (hij : i ≠ j) (hden_i : spectralDenom χ i ≠ 0) (hden_j : spectralDenom χ j ≠ 0) :
    spectralIdem χ i hden_i B * spectralIdem χ j hden_j B = 0 := by
  rw [spectralIdem, spectralIdem, ← map_mul]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hsplit := (Finset.mul_prod_erase (Finset.univ.erase j)
    (fun k ↦ Polynomial.X - Polynomial.C (χ k)) hi_mem).symm
  have hpoly : spectralPoly χ i hden_i * spectralPoly χ j hden_j =
      (Polynomial.C (↑(Units.mk0 (spectralDenom χ j) hden_j)⁻¹ : K) *
        ∏ k ∈ (Finset.univ.erase j).erase i, (Polynomial.X - Polynomial.C (χ k))) *
      ((Polynomial.X - Polynomial.C (χ i)) * spectralPoly χ i hden_i) := by
    simp only [spectralPoly]
    rw [hsplit]
    ring
  have hvan : Polynomial.aeval B (tamePoly χ) = 0 := hB
  simp only [hpoly, mul_linear_spectralPoly, map_mul, hvan, mul_zero]
/-- Completeness $\sum_{i : \mathrm{Fin}\, n} E_i(B) = I_n$ for `1 ≤ n` and injective `χ`. -/
theorem sum_spectralIdem {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    {χ : Fin n → K} (hχ : Function.Injective χ)
    (hden : ∀ i : Fin n, spectralDenom χ i ≠ 0) (B : Matrix (Fin n) (Fin n) K) :
    ∑ i : Fin n, spectralIdem χ i (hden i) B = 1 := by
  simp only [spectralIdem]
  rw [← map_sum, sum_spectralPoly hn hχ hden, map_one]
/-- Idempotency $E_i(B)^2 = E_i(B)$ for `1 ≤ n`, injective `χ`, and `tameEval χ B = 0`. -/
theorem spectralIdem_mul_self {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    {χ : Fin n → K} (hχ : Function.Injective χ) (hden : ∀ i : Fin n, spectralDenom χ i ≠ 0)
    {B : Matrix (Fin n) (Fin n) K} (hB : tameEval χ B = 0) (i : Fin n) :
    spectralIdem χ i (hden i) B * spectralIdem χ i (hden i) B = spectralIdem χ i (hden i) B := by
  conv_rhs => rw [← mul_one (spectralIdem χ i (hden i) B), ← sum_spectralIdem hn hχ hden B]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
  exact spectralIdem_mul_of_ne hB hji.symm (hden i) (hden j)
/-- Spectral power formula $B^m = \sum_{i : \mathrm{Fin}\, n} \chi_i^m E_i(B)$ for all `m : ℕ`. -/
theorem pow_eq_sum_smul_spectralIdem {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    {χ : Fin n → K} (hχ : Function.Injective χ) (hden : ∀ i : Fin n, spectralDenom χ i ≠ 0)
    {B : Matrix (Fin n) (Fin n) K} (hB : tameEval χ B = 0) (m : ℕ) :
    B ^ m = ∑ i : Fin n, (χ i ^ m) • spectralIdem χ i (hden i) B := by
  induction m with
  | zero =>
      simp only [pow_zero, one_smul]
      exact (sum_spectralIdem hn hχ hden B).symm
  | succ m ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, spectralIdem_mul_right hB i (hden i), smul_smul, pow_succ]
/-- Generic-fiber tame inertia order collapse: if $\chi_i^{q_v} = \chi_i$, then $B^{q_v} = B$. -/
theorem inert_pow_eq_self_of_tame_roots {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    {χ : Fin n → K} (hχ : Function.Injective χ) {B : Matrix (Fin n) (Fin n) K}
    (hB : tameEval χ B = 0) {q : ℕ} (hq : ∀ i : Fin n, χ i ^ q = χ i) : B ^ q = B := by
  have hden := spectralDenom_ne_zero hχ
  have h1 := pow_eq_sum_smul_spectralIdem hn hχ hden hB 1
  rw [pow_one] at h1
  rw [pow_eq_sum_smul_spectralIdem hn hχ hden hB q]
  conv_rhs => rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i, pow_one]
/-- On a diagonalized twisted $\chi$-tame lifting over a domain with $\chi_k^q = \chi_k$, the
Frobenius matrix `Φ` vanishes at every off-diagonal entry with `χ i ≠ χ j`. -/
theorem frob_offDiag_eq_zero_of_diagonal {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {χ : Fin n → R} {Φ : Matrix (Fin n) (Fin n) R} {q : ℕ}
    (hM : IsTwistedLift χ ⟨Φ, Matrix.diagonal χ, q⟩)
    (hq : ∀ k : Fin n, χ k ^ q = χ k) {i j : Fin n} (hij : χ i ≠ χ j) : Φ i j = 0 := by
  have hrel : Φ * Matrix.diagonal χ = (Matrix.diagonal χ) ^ q * Φ := hM.1.2.2
  have hpow : χ ^ q = χ := funext hq
  rw [Matrix.diagonal_pow, hpow] at hrel
  have hent := congrArg (fun X ↦ X i j) hrel
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
  have hsub : (χ j - χ i) * Φ i j = 0 := by
    calc (χ j - χ i) * Φ i j = Φ i j * χ j - χ i * Φ i j := by ring
      _ = 0 := sub_eq_zero.mpr hent
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij.symm)
private theorem aeval_mulVec_of_eigenvector {n : ℕ} {K : Type*} [Field K]
    {B : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {c : K}
    (hv : B.mulVec v = c • v) (p : Polynomial K) :
    (Polynomial.aeval B p).mulVec v = (Polynomial.eval c p) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial d a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.smul_mulVec]
      have hpow : ∀ m : ℕ, (B ^ m).mulVec v = (c ^ m) • v := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv,
              smul_smul, ← pow_succ]
      rw [hpow d, smul_smul]
private theorem spectralIdem_ne_zero_of_eigenvector {n : ℕ} {K : Type*} [Field K]
    {χ : Fin n → K} {i : Fin n} (hden : spectralDenom χ i ≠ 0)
    {B : Matrix (Fin n) (Fin n) K} {v : Fin n → K} (hv0 : v ≠ 0)
    (hv : B.mulVec v = χ i • v) : spectralIdem χ i hden B ≠ 0 := by
  intro hz
  have happ := aeval_mulVec_of_eigenvector hv (spectralPoly χ i hden)
  rw [← spectralIdem, hz, Matrix.zero_mulVec, eval_spectralPoly_self χ i hden, one_smul] at happ
  exact hv0 happ.symm
/-- Single-component generic-fiber diagonalizability: over a field `K`, if `tameEval χ B = 0` and
every `spectralIdem χ i (hden i) B ≠ 0`, then `B` is `GL (Fin n) K`-conjugate to
`Matrix.diagonal χ`. -/
theorem exists_gl_conj_diagonal {n : ℕ} {K : Type*} [Field K]
    {χ : Fin n → K} (hden : ∀ i : Fin n, spectralDenom χ i ≠ 0) {B : Matrix (Fin n) (Fin n) K}
    (hB : tameEval χ B = 0) (hne : ∀ i : Fin n, spectralIdem χ i (hden i) B ≠ 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) K, (P⁻¹).val * B * P.val = Matrix.diagonal χ := by
  have hex_col : ∀ i : Fin n, ∃ v : Fin n → K, v ≠ 0 ∧ B.mulVec v = χ i • v := fun i ↦ by
    have hnotall : ¬ ∀ r c : Fin n, spectralIdem χ i (hden i) B r c = 0 := fun hall ↦
      hne i (Matrix.ext fun r c ↦ hall r c)
    push Not at hnotall
    rcases hnotall with ⟨r₀, c₀, hrc⟩
    refine ⟨fun r ↦ spectralIdem χ i (hden i) B r c₀, fun hv0 ↦ hrc (congrFun hv0 r₀), ?_⟩
    ext r
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply]
      using congrArg (fun X ↦ X r c₀) (mul_spectralIdem hB i (hden i))
  choose v hv_ne hv_eig using hex_col
  let Pmat : Matrix (Fin n) (Fin n) K := Matrix.of fun r i ↦ v i r
  have hinj : Function.Injective Pmat.mulVec := fun c₁ c₂ hc ↦ by
    have hdiff : Pmat.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
    have hsum : ∑ i : Fin n, (c₁ - c₂) i • v i = 0 := by
      ext r
      simpa only [Pmat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using congrFun hdiff r
    ext j
    have happ : (spectralIdem χ j (hden j) B).mulVec (∑ i : Fin n, (c₁ - c₂) i • v i) = 0 := by
      rw [hsum, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at happ
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (spectralIdem χ j (hden j) B).mulVec ((c₁ - c₂) i • v i) =
          ((c₁ - c₂) i * Polynomial.eval (χ i) (spectralPoly χ j (hden j))) • v i := fun i _ ↦ by
      rw [Matrix.mulVec_smul, spectralIdem, aeval_mulVec_of_eigenvector (hv_eig i), smul_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j] at happ
    · rw [eval_spectralPoly_self χ j (hden j), mul_one] at happ
      exact sub_eq_zero.mp ((smul_eq_zero.mp happ).resolve_right (hv_ne j))
    · exact fun i _ hij ↦ by rw [eval_spectralPoly_of_ne χ (hden j) hij.symm, mul_zero, zero_smul]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hPdet : IsUnit Pmat.det :=
    (Matrix.isUnit_iff_isUnit_det Pmat).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  let P : Matrix.GeneralLinearGroup (Fin n) K := Matrix.GeneralLinearGroup.mk'' Pmat hPdet
  have hrel : B * Pmat = Pmat * Matrix.diagonal χ := by
    ext r i
    rw [Matrix.mul_diagonal]
    have hri := congrFun (hv_eig i) r
    simp only [Pmat, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul] at hri ⊢
    rw [hri, mul_comm]
  refine ⟨P, ?_⟩
  have hPval : P.val = Pmat := Matrix.GeneralLinearGroup.val_mk'' Pmat hPdet
  rw [hPval, mul_assoc, hrel, ← mul_assoc, show (P⁻¹).val * Pmat = 1 from hPval ▸ Units.inv_mul P,
    one_mul]
/-- Unique trace and determinant formulas on the generic $\chi$-component. -/
theorem trace_and_det_of_spectralIdem_ne_zero {n : ℕ} {K : Type*} [Field K]
    {χ : Fin n → K} (hden : ∀ i : Fin n, spectralDenom χ i ≠ 0) {B : Matrix (Fin n) (Fin n) K}
    (hB : tameEval χ B = 0) (hne : ∀ i : Fin n, spectralIdem χ i (hden i) B ≠ 0) :
    B.trace = ∑ i : Fin n, χ i ∧ B.det = ∏ i : Fin n, χ i := by
  rcases exists_gl_conj_diagonal hden hB hne with ⟨P, hP⟩
  refine ⟨?_, ?_⟩
  · have htr := congrArg Matrix.trace hP
    rwa [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv P, one_mul, Matrix.trace_diagonal] at htr
  · have hdet := congrArg Matrix.det hP
    rwa [Matrix.det_mul, Matrix.det_mul, mul_comm (P⁻¹).val.det, mul_assoc, ← Matrix.det_mul,
      Units.inv_mul P, Matrix.det_one, mul_one, Matrix.det_diagonal] at hdet
end GenericFiberSpectral

/-! ### 4. Unipotent Jordan Partitions, Flag Multiplicities, and Cycle Multiplicity Conservation -/

section UnipotentJordanCycles

/-- Canonical size-`m` superdiagonal Jordan nilpotent matrix inside `M_n(R)`. -/
def superdiagMat (n : ℕ) (R : Type*) [Zero R] [One R] (m : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ if i.1 + 1 = j.1 ∧ j.1 < m then 1 else 0
/-- Exact entry formula for powers `(superdiagMat n R m) ^ k` (`1 ≤ k`). -/
theorem superdiagMat_pow_apply {n : ℕ} {R : Type*} [Semiring R] (m : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (i j : Fin n) :
    ((superdiagMat n R m) ^ k) i j = if i.1 + k = j.1 ∧ j.1 < m then 1 else 0 := by
  induction k, hk using Nat.le_induction generalizing i j with
  | base =>
      rw [pow_one]
      rfl
  | succ k _ ih =>
      rw [pow_succ, Matrix.mul_apply]
      split_ifs with hcond
      · have hj_lt : j.1 < n := j.2
        let mid : Fin n := ⟨i.1 + k, by omega⟩
        rw [Finset.sum_eq_single mid]
        · rw [ih i mid, superdiagMat, Matrix.of_apply]
          have hm1 : i.1 + k < m := by omega
          have hc1 : i.1 + k = mid.1 ∧ mid.1 < m := ⟨rfl, hm1⟩
          have hc2 : mid.1 + 1 = j.1 ∧ j.1 < m := ⟨hcond.1, hcond.2⟩
          simp only [hc1, hc2, and_self, ↓reduceIte, mul_one]
        · intro t _ ht
          rw [ih i t]
          split_ifs with h1
          · exact False.elim (ht (Fin.ext h1.1.symm))
          · exact zero_mul _
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ mid))
      · refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [ih i t, superdiagMat, Matrix.of_apply]
        split_ifs with h1 h2
        exacts [False.elim (hcond ⟨by omega, h2.2⟩), mul_zero _, zero_mul _, zero_mul _]
/-- `(superdiagMat n R m) ^ m = 0` for every `1 ≤ m`. -/
theorem superdiagMat_pow_eq_zero {n : ℕ} {R : Type*} [Semiring R] {m : ℕ} (hm : 1 ≤ m) :
    (superdiagMat n R m) ^ m = 0 := by
  ext i j
  rw [superdiagMat_pow_apply m hm i j, Matrix.zero_apply]
  split_ifs with hc
  · omega
  · rfl
private theorem isUpperTriangular_one_add_superdiagMat (n : ℕ) (R : Type*) [Semiring R] (m : ℕ) :
    (1 + superdiagMat n R m).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt (show j < i from hij)), zero_add,
    superdiagMat, Matrix.of_apply]
  split_ifs with hc
  · have hlt : j.1 < i.1 := hij
    omega
  · rfl
private theorem det_one_add_superdiagMat (n : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    (1 + superdiagMat n R m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_one_add_superdiagMat n R m)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.one_apply_eq, superdiagMat, Matrix.of_apply]
  split_ifs with hc
  · omega
  · exact add_zero 1
/-- Characteristic polynomial of `1 + superdiagMat n R m` equals `unipotentPoly n R`. -/
@[scoped simp] theorem charpoly_one_add_superdiagMat (n : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    (1 + superdiagMat n R m).charpoly = unipotentPoly n R := by
  rw [charpoly_of_isUpperTriangular _ (isUpperTriangular_one_add_superdiagMat n R m),
    ← tamePoly_const_one]
  congr 1
  funext i
  simp only [Matrix.add_apply, Matrix.one_apply_eq, superdiagMat, Matrix.of_apply]
  split_ifs with hc
  · omega
  · exact add_zero 1
private theorem isUnipotentLift_one_add_superdiagMat {n m q : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) {Φ : Matrix (Fin n) (Fin n) R} (hΦ : IsUnit Φ.det)
    (htame : Φ * (1 + superdiagMat n R m) = (1 + superdiagMat n R m) ^ q * Φ) :
    IsUnipotentLift ⟨Φ, 1 + superdiagMat n R m, q⟩ := by
  have hu : IsUnit (1 + superdiagMat n R m).det :=
    (det_one_add_superdiagMat n R m).symm ▸ isUnit_one
  refine ⟨⟨hΦ, hu, htame⟩, charpoly_one_add_superdiagMat n R m, ?_⟩
  dsimp only
  rw [add_sub_cancel_left]
  ext i j
  rw [superdiagMat_pow_apply m hn i j, Matrix.zero_apply]
  split_ifs with hc
  · have hj : j.1 < n := j.2
    omega
  · rfl
/-- Exact unipotent nilpotency index predicate on `U ∈ M_n(R)`. -/
def HasNilpotencyIdx {n : ℕ} {R : Type*} [Ring R] (U : Matrix (Fin n) (Fin n) R) (d : ℕ) : Prop :=
  (U - 1) ^ d = 0 ∧ ∀ k : ℕ, k < d → (U - 1) ^ k ≠ 0
/-- Over a nontrivial ring `R` (`1 ≤ m ≤ n`), `1 + superdiagMat n R m` has nilpotency index `m`. -/
theorem hasNilpotencyIdx_one_add_superdiagMat {n m : ℕ} (R : Type*) [Ring R] [Nontrivial R]
    (hm1 : 1 ≤ m) (hmn : m ≤ n) : HasNilpotencyIdx (1 + superdiagMat n R m) m := by
  have hsub : (1 : Matrix (Fin n) (Fin n) R) + superdiagMat n R m - 1 = superdiagMat n R m :=
    add_sub_cancel_left 1 _
  refine ⟨hsub.symm ▸ superdiagMat_pow_eq_zero hm1, fun k hkm hpow0 ↦ ?_⟩
  rw [hsub] at hpow0
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le k) hkm) hmn⟩
  let ik : Fin n := ⟨k, lt_of_lt_of_le hkm hmn⟩
  have hent := congrArg (fun X ↦ X i0 ik) hpow0
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [pow_zero, i0, ik, Matrix.one_apply_eq, Matrix.zero_apply] at hent
    exact one_ne_zero hent
  · rw [superdiagMat_pow_apply m hkpos i0 ik, Matrix.zero_apply] at hent
    have hc : i0.1 + k = ik.1 ∧ ik.1 < m := ⟨Nat.zero_add k, hkm⟩
    simp only [hc, and_self, ↓reduceIte] at hent
    exact one_ne_zero hent
/-- Conjugation by any `P : GL (Fin n) R` preserves `HasNilpotencyIdx`. -/
theorem hasNilpotencyIdx_conj_gl {n : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin n) (Fin n) R} {d : ℕ} (hU : HasNilpotencyIdx U d)
    (P : Matrix.GeneralLinearGroup (Fin n) R) : HasNilpotencyIdx ((P⁻¹).val * U * P.val) d := by
  have hconj_pow : ∀ r : ℕ,
      ((P⁻¹).val * U * P.val - 1) ^ r = (P⁻¹).val * (U - 1) ^ r * P.val := fun r ↦ by
    rw [show (P⁻¹).val * U * P.val - 1 = (P⁻¹).val * (U - 1) * P.val by
      rw [mul_sub, mul_one, sub_mul, Units.inv_mul P]]
    induction r with
    | zero =>
        simp only [pow_zero, mul_one]
        exact (Units.inv_mul P).symm
    | succ r ihr =>
        calc ((P⁻¹).val * (U - 1) * P.val) ^ (r + 1)
            = (P⁻¹).val * ((U - 1) ^ r * (P.val * (P⁻¹).val) * (U - 1)) * P.val := by
              rw [pow_succ, ihr]
              simp only [mul_assoc]
          _ = (P⁻¹).val * (U - 1) ^ (r + 1) * P.val := by rw [Units.mul_inv P, mul_one, ← pow_succ]
  refine ⟨by rw [hconj_pow d, hU.1, mul_zero, zero_mul], fun k hkd hzero ↦ hU.2 k hkd ?_⟩
  rw [hconj_pow k] at hzero
  calc (U - 1) ^ k = P.val * ((P⁻¹).val * (U - 1) ^ k * P.val) * (P⁻¹).val := by
        simp only [← mul_assoc, Units.mul_inv P, one_mul]
        rw [mul_assoc, Units.mul_inv P, mul_one]
    _ = 0 := by rw [hzero, mul_zero, zero_mul]
/-- Two unipotent matrices of distinct nilpotency indices are never `GL (Fin n) R`-conjugate. -/
theorem not_gl_conj_of_hasNilpotencyIdx_ne {n : ℕ} {R : Type*} [CommRing R]
    {U₁ U₂ : Matrix (Fin n) (Fin n) R} {d₁ d₂ : ℕ}
    (h₁ : HasNilpotencyIdx U₁ d₁) (h₂ : HasNilpotencyIdx U₂ d₂) (hne : d₁ ≠ d₂)
    (P : Matrix.GeneralLinearGroup (Fin n) R) : (P⁻¹).val * U₁ * P.val ≠ U₂ := by
  intro hconj
  have h₁' : HasNilpotencyIdx U₂ d₁ := hconj ▸ hasNilpotencyIdx_conj_gl h₁ P
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  exacts [h₂.2 d₁ hlt h₁'.1, hne heq, h₁'.2 d₂ hgt h₂.1]
/-- Predicate stating that `p : List ℕ` is a valid Jordan partition of `n`. -/
def IsJordanPart (n : ℕ) (p : List ℕ) : Prop :=
  p.sum = n ∧ (∀ x ∈ p, 1 ≤ x) ∧ p.Pairwise (· ≥ ·)
/-- Canonical Jordan partitions: regular `[n]` (`1 ≤ n`), trivial `List.replicate n 1`, and
subregular `[2, 1]` of `3`. -/
theorem isJordanPart_canonical {n : ℕ} (hn : 1 ≤ n) :
    IsJordanPart n [n] ∧ IsJordanPart n (List.replicate n 1) ∧ IsJordanPart 3 [2, 1] := by
  refine ⟨⟨by simp, fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hn, List.pairwise_singleton _ n⟩,
    ⟨by simp, fun x hx ↦ by rw [List.eq_of_mem_replicate hx], ?_⟩,
    ⟨by norm_num, fun x hx ↦ ?_, by simp⟩⟩
  · clear hn
    induction n with
    | zero => exact List.Pairwise.nil
    | succ m ihm =>
        rw [List.replicate_succ, List.pairwise_cons]
        exact ⟨fun y hy ↦ by rw [List.eq_of_mem_replicate hy], ihm⟩
  · rcases List.mem_cons.mp hx with rfl | hx1
    · omega
    · exact (List.mem_singleton.mp hx1) ▸ le_rfl
/-- Recursive multinomial / Springer flag-fiber multiplicity $m(p) = (\sum p_k)! / \prod p_k!$. -/
def flagMult : List ℕ → ℕ | [] => 1 | a :: ps => Nat.choose (a + ps.sum) a * flagMult ps
/-- Factorial clearing identity `flagMult p * (p.map Nat.factorial).prod = p.sum.factorial`. -/
theorem flagMult_mul_prod_factorial (p : List ℕ) :
    flagMult p * (p.map Nat.factorial).prod = p.sum.factorial := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
      simp only [flagMult, List.map_cons, List.prod_cons, List.sum_cons]
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a ps.sum)
      rw [Nat.add_sub_cancel_left] at hch
      calc (Nat.choose (a + ps.sum) a * flagMult ps) * (a.factorial * (ps.map Nat.factorial).prod)
          = Nat.choose (a + ps.sum) a * a.factorial * (flagMult ps * (ps.map Nat.factorial).prod) :=
            by ring
        _ = (a + ps.sum).factorial := by rw [ih, hch]
/-- Positivity `1 ≤ flagMult p` on every partition list `p : List ℕ`. -/
theorem one_le_flagMult (p : List ℕ) : 1 ≤ flagMult p := by
  induction p with
  | nil => exact le_rfl
  | cons a ps ih => exact Nat.mul_pos (Nat.choose_pos (Nat.le_add_right a ps.sum)) ih
/-- The trivial partition `List.replicate n 1` has flag multiplicity `n.factorial`. -/
theorem flagMult_replicate_one (n : ℕ) : flagMult (List.replicate n 1) = n.factorial := by
  have hprod : ((List.replicate n 1).map Nat.factorial).prod = 1 := by
    induction n with
    | zero => rfl
    | succ m ihm =>
        rw [List.replicate_succ, List.map_cons, List.prod_cons, ihm]
        rfl
  have h := flagMult_mul_prod_factorial (List.replicate n 1)
  rwa [hprod, mul_one, List.sum_replicate, smul_eq_mul, mul_one] at h
/-- Explicit small-rank flag multiplicities: `(1, 2)` in rank `2` and `(1, 3)` on `[3], [2, 1]`. -/
theorem flagMult_small_ranks :
    flagMult [2] = 1 ∧ flagMult [1, 1] = 2 ∧ flagMult [3] = 1 ∧ flagMult [2, 1] = 3 := by
  norm_num [flagMult]
/-- Special-fiber cycle tuple of rank `n` on `I.minimalPrimes` over an ideal `I` of `R`. -/
structure SpecialFiberCycle (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) where
  /-- Ordered list of active Jordan partitions $p \vdash n$ indexing components of $R^\square_1$. -/
  strata : List (List ℕ)
  /-- Special-fiber Hilbert--Samuel multiplicity $\mu_p(\mathfrak{p})$ of component $p$. -/
  compMult : List ℕ → I.minimalPrimes → ℕ
  /-- Special-fiber multiplicity $\mu_\chi(\mathfrak{p})$ of $R^\square_\chi / I$. -/
  tameMult : I.minimalPrimes → ℕ
  /-- Generic-fiber multiplicity $m_\chi$ of $R^\square_\chi$. -/
  tameGenericMult : ℕ
/-- Extensionality for `SpecialFiberCycle`. -/
@[scoped ext] theorem specialFiberCycle_ext {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {C₁ C₂ : SpecialFiberCycle n R I} (hs : C₁.strata = C₂.strata)
    (hc : C₁.compMult = C₂.compMult) (ht : C₁.tameMult = C₂.tameMult)
    (hg : C₁.tameGenericMult = C₂.tameGenericMult) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
/-- Default inhabited instance on `SpecialFiberCycle n R I`. -/
scoped instance instInhabitedCycle {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R} :
    Inhabited (SpecialFiberCycle n R I) := ⟨⟨[], fun _ _ ↦ 0, fun _ ↦ 0, 1⟩⟩
/-- Cycle-multiplicity conservation predicate (Taylor Prop. 3.1 / Thorne Sec. 4.3). -/
def IsBalancedCycle {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    (C : SpecialFiberCycle n R I) : Prop :=
  C.strata.Nodup ∧ (∀ p ∈ C.strata, IsJordanPart n p) ∧ 1 ≤ C.tameGenericMult ∧
    ∀ q : I.minimalPrimes,
      (C.strata.map fun p ↦ flagMult p * C.compMult p q).sum = C.tameGenericMult * C.tameMult q
private theorem list_term_le_sum {α : Type*} (f : α → ℕ) {p : α} {L : List α} (hp : p ∈ L) :
    f p ≤ (L.map f).sum := by
  induction L with
  | nil => cases hp
  | cons a ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · omega
      · have hle := ih hmem
        omega
/-- Upper bound `flagMult p * C.compMult p q ≤ C.tameMult q` when `C.tameGenericMult = 1`. -/
theorem compMult_le_tameMult_of_mem {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {C : SpecialFiberCycle n R I} (hC : IsBalancedCycle C)
    (hgen : C.tameGenericMult = 1) {p : List ℕ} (hp : p ∈ C.strata) (q : I.minimalPrimes) :
    flagMult p * C.compMult p q ≤ C.tameMult q ∧ C.compMult p q ≤ C.tameMult q := by
  have hsum := hC.2.2.2 q
  rw [hgen, one_mul] at hsum
  have hle : flagMult p * C.compMult p q ≤ C.tameMult q :=
    hsum ▸ list_term_le_sum (fun r ↦ flagMult r * C.compMult r q) hp
  exact ⟨hle, le_trans (by simpa using Nat.mul_le_mul_right (C.compMult p q) (one_le_flagMult p))
    hle⟩
/-- Minimal-prime support equivalence: `0 < C.tameMult q` iff `0 < C.compMult p q` on `C.strata`. -/
theorem tameMult_pos_iff_exists_stratum_pos {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {C : SpecialFiberCycle n R I} (hC : IsBalancedCycle C) (q : I.minimalPrimes) :
    0 < C.tameMult q ↔ ∃ p ∈ C.strata, 0 < C.compMult p q := by
  refine ⟨fun htpos ↦ ?_, fun ⟨p, hp, hcpos⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have hzero : (C.strata.map fun p ↦ flagMult p * C.compMult p q).sum = 0 :=
      List.sum_eq_zero_iff.mpr fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        rw [Nat.le_zero.mp (hall p hp), mul_zero]
    have hbal := hC.2.2.2 q
    have hrhs : 0 < C.tameGenericMult * C.tameMult q := Nat.mul_pos hC.2.2.1 htpos
    omega
  · have hterm_pos : 0 < flagMult p * C.compMult p q := Nat.mul_pos (one_le_flagMult p) hcpos
    have hle := list_term_le_sum (fun r ↦ flagMult r * C.compMult r q) hp
    have hbal := hC.2.2.2 q
    exact Nat.pos_of_mul_pos_left (a := C.tameGenericMult) (by omega)
/-- Explicit $\mathrm{GL}_2$ / $U(2)$ cycle identity with coefficients `(1, 2)`. -/
theorem rankTwo_tameMult_eq {R : Type*} [CommRing R] {I : Ideal R}
    {C : SpecialFiberCycle 2 R I} (hC : IsBalancedCycle C)
    (hs : C.strata = [[2], [1, 1]]) (hg : C.tameGenericMult = 1) (q : I.minimalPrimes) :
    C.tameMult q = C.compMult [2] q + 2 * C.compMult [1, 1] q := by
  have hbal := hC.2.2.2 q
  rw [hs, hg, one_mul] at hbal
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbal
  rw [flagMult_small_ranks.1, flagMult_small_ranks.2.1, one_mul] at hbal
  exact hbal.symm
/-- Explicit $\mathrm{GL}_3$ / $U(3)$ cycle identity with coefficients `(1, 3, 6)`. -/
theorem rankThree_tameMult_eq {R : Type*} [CommRing R] {I : Ideal R}
    {C : SpecialFiberCycle 3 R I} (hC : IsBalancedCycle C)
    (hs : C.strata = [[3], [2, 1], [1, 1, 1]]) (hg : C.tameGenericMult = 1) (q : I.minimalPrimes) :
    C.tameMult q = C.compMult [3] q + 3 * C.compMult [2, 1] q + 6 * C.compMult [1, 1, 1] q := by
  have hbal := hC.2.2.2 q
  rw [hs, hg, one_mul] at hbal
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbal
  have h6 : flagMult [1, 1, 1] = 6 := flagMult_replicate_one 3
  rw [flagMult_small_ranks.2.2.1, flagMult_small_ranks.2.2.2, h6, one_mul, ← add_assoc] at hbal
  exact hbal.symm
/-- Combined ideal + cycle minimal-prime transfer (Taylor Prop. 3.1). -/
theorem exists_stratum_on_twisted_minimalPrime {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hχ : ∀ i : Fin n, χ i - 1 ∈ I) (B : Matrix (Fin n) (Fin n) R)
    {C : SpecialFiberCycle n R (unipotentIdeal B ⊔ I)} (hC : IsBalancedCycle C)
    (hpos : ∀ q : (unipotentIdeal B ⊔ I).minimalPrimes, 0 < C.tameMult q)
    {P : Ideal R} (hP : P ∈ (twistedIdeal χ B ⊔ I).minimalPrimes) :
    ∃ hPu : P ∈ (unipotentIdeal B ⊔ I).minimalPrimes,
      ∃ p ∈ C.strata, 0 < C.compMult p ⟨P, hPu⟩ := by
  have hPu : P ∈ (unipotentIdeal B ⊔ I).minimalPrimes :=
    (minimalPrimes_unipotent_sup_eq_twisted_sup I hχ B).symm ▸ hP
  exact ⟨hPu, (tameMult_pos_iff_exists_stratum_pos hC ⟨P, hPu⟩).mp (hpos ⟨P, hPu⟩)⟩
end UnipotentJordanCycles

/-! ### 5. Sharpness Theorems: Necessity of Congruence and Multi-Component Reducibility -/

section SharpnessTheorems

private theorem eval_zero_charpoly {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) (Fin n) R) :
    Polynomial.eval 0 B.charpoly = (-1 : R) ^ n * B.det := by
  change Polynomial.evalRingHom (0 : R) (Matrix.charmatrix B).det = (-1 : R) ^ n * B.det
  rw [RingHom.map_det]
  have hmat : (Polynomial.evalRingHom (0 : R)).mapMatrix (Matrix.charmatrix B) = -B := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij]
  rw [hmat, Matrix.det_neg, Fintype.card_fin]
/-- Sharpness of $\chi_i \equiv 1 \pmod{I}$: whenever $\prod_i (-\chi_i) - (-1)^n \notin I$, the
mod-`I` reduction of `tamePoly χ` differs from `unipotentPoly n (R ⧸ I)`. -/
theorem tamePoly_mod_ne_unipotentPoly_of_prod {n : ℕ} {R : Type*} [CommRing R]
    (I : Ideal R) {χ : Fin n → R} (hnot : (∏ i : Fin n, (-χ i)) - (-1 : R) ^ n ∉ I) :
    Polynomial.map (Ideal.Quotient.mk I) (tamePoly χ) ≠ unipotentPoly n (R ⧸ I) := by
  intro heq
  apply hnot
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hev := congrArg (Polynomial.eval (0 : R ⧸ I)) heq
  rw [Polynomial.eval_map, ← map_zero (Ideal.Quotient.mk I), Polynomial.eval₂_at_apply,
    eval_tamePoly, map_zero, eval_unipotentPoly, zero_sub] at hev
  rw [Finset.prod_congr rfl fun _ _ ↦ zero_sub (χ _)] at hev
  rw [hev, map_pow, map_neg, map_one]
/-- Explicit rank-3 mod-$3$ sharpness (`ℓ = 3`): `tamePoly ![2, 1, 1] ≠ unipotentPoly 3 (ZMod 3)`
and `(B - 1) ^ 3 = 0` is disjoint from `B.charpoly = tamePoly ![2, 1, 1]` in `M_3(ZMod 3)`. -/
theorem disjoint_unipotent_and_twisted_modThree :
    tamePoly (![2, 1, 1] : Fin 3 → ZMod 3) ≠ unipotentPoly 3 (ZMod 3) ∧
      ∀ B : Matrix (Fin 3) (Fin 3) (ZMod 3),
        ¬ ((B - 1) ^ 3 = 0 ∧ B.charpoly = tamePoly (![2, 1, 1] : Fin 3 → ZMod 3)) := by
  refine ⟨fun heq ↦ ?_, fun B ⟨hunip, hchar⟩ ↦ ?_⟩
  · have hev := congrArg (Polynomial.eval (0 : ZMod 3)) heq
    rw [eval_tamePoly, eval_unipotentPoly] at hev
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hev
    exact nomatch hev
  · have h3 : (3 : ZMod 3) = 0 := rfl
    have hcub : (B - 1) ^ 3 = B ^ 3 - 1 := by
      calc (B - 1) ^ 3 = B * B * B - (B * B + B * B + B * B) + (B + B + B) - 1 := by
            rw [pow_succ, sq]
            simp only [sub_mul, mul_sub, mul_one, one_mul]
            abel
        _ = B ^ 3 - (3 : ZMod 3) • (B * B) + (3 : ZMod 3) • B - 1 := by
            rw [pow_succ, sq]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = B ^ 3 - 1 := by rw [h3, zero_smul, zero_smul, sub_zero, add_zero]
    rw [hcub, sub_eq_zero] at hunip
    have hdet3 : B.det ^ 3 = 1 := by rw [← Matrix.det_pow, hunip, Matrix.det_one]
    have hcube : ∀ x : ZMod 3, x ^ 3 = x := fun x ↦ by
      fin_cases x
      exacts [rfl, rfl, rfl]
    have hdet1 : B.det = 1 := (hcube B.det).symm.trans hdet3
    have hev := congrArg (Polynomial.eval (0 : ZMod 3)) hchar
    rw [eval_zero_charpoly, hdet1, eval_tamePoly] at hev
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hev
    exact nomatch hev
private theorem one_add_superdiag_two_pow {n : ℕ} {R : Type*} [CommRing R] (q : ℕ) :
    (1 + superdiagMat n R 2) ^ q = 1 + (q : R) • superdiagMat n R 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hsq : superdiagMat n R 2 * superdiagMat n R 2 = 0 :=
        sq (superdiagMat n R 2) ▸ superdiagMat_pow_eq_zero (by omega)
      rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hsq, smul_zero,
        add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
private theorem one_add_superdiag_three_pow {n : ℕ} {R : Type*} [CommRing R] (q : ℕ) :
    (1 + superdiagMat n R 3) ^ q =
      1 + (q : R) • superdiagMat n R 3 + (Nat.choose q 2 : R) • (superdiagMat n R 3 ^ 2) := by
  set N : Matrix (Fin n) (Fin n) R := superdiagMat n R 3
  have hcub : N ^ 2 * N = 0 := pow_succ N 2 ▸ superdiagMat_pow_eq_zero (by omega)
  induction q with
  | zero => simp
  | succ q ih =>
      rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_mul, add_mul, one_mul,
        mul_add, mul_one, mul_add, mul_one, smul_mul_assoc, smul_mul_assoc, hcub, smul_zero,
        add_zero, ← sq, Nat.cast_add, Nat.cast_one, add_smul, one_smul, Nat.cast_add, add_smul]
      abel
/-- Frobenius structural rigidity on nontrivial shear inertia (`2 ≤ n`). -/
theorem tame_shear_diag_scaling {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    {Φ : Matrix (Fin n) (Fin n) R} {q : ℕ}
    (htame : Φ * (1 + superdiagMat n R 2) = (1 + superdiagMat n R 2) ^ q * Φ) :
    Φ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = 0 ∧
      Φ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ =
        (q : R) * Φ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩
          ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ := by
  rw [one_add_superdiag_two_pow] at htame
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hcol : ∀ r : Fin n, ∑ k : Fin n, Φ r k * superdiagMat n R 2 k i1 = Φ r i0 := fun r ↦ by
    rw [Finset.sum_eq_single i0]
    · simp [superdiagMat, i0, i1]
    · intro k _ hk0
      simp only [superdiagMat, Matrix.of_apply]
      split_ifs with hcond
      exacts [False.elim (hk0 (Fin.ext (Nat.succ.inj hcond.1))), mul_zero _]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i0))
  refine ⟨?_, ?_⟩
  · have h11 := congrArg (fun X ↦ X i1 i1) htame
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      hcol i1] at h11
    have hrhs0 : ∑ k : Fin n, superdiagMat n R 2 i1 k * Φ k i1 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp only [superdiagMat, Matrix.of_apply]
        split_ifs with hcond
        · have hi1 : i1.1 = 1 := rfl
          omega
        · exact zero_mul _
    rw [hrhs0, smul_zero] at h11
    exact add_left_cancel h11
  · have h01 := congrArg (fun X ↦ X i0 i1) htame
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      hcol i0] at h01
    have hrhs1 : ∑ k : Fin n, superdiagMat n R 2 i0 k * Φ k i1 = Φ i1 i1 := by
      rw [Finset.sum_eq_single i1]
      · simp [superdiagMat, i0, i1]
      · intro k _ hk1
        simp only [superdiagMat, Matrix.of_apply]
        split_ifs with hcond
        exacts [False.elim (hk1 (Fin.ext hcond.1.symm)), zero_mul _]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i1))
    rw [hrhs1, smul_eq_mul] at h01
    exact add_left_cancel h01
/-- Residual scalar-Frobenius obstruction: `(q : R) - 1 ∈ I` on nontrivial shear inertia. -/
theorem norm_sub_one_mem_of_scalar_frob {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    (I : Ideal R) {Φ : Matrix (Fin n) (Fin n) R}
    (hdiag : Φ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ -
      Φ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ∈ I)
    (hunit : IsUnit (Ideal.Quotient.mk I
      (Φ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩)))
    {q : ℕ}
    (htame : Φ * (1 + superdiagMat n R 2) = (1 + superdiagMat n R 2) ^ q * Φ) :
    (q : R) - 1 ∈ I := by
  let π := Ideal.Quotient.mk I
  have hmap_shear : (superdiagMat n R 2).map π = superdiagMat n (R ⧸ I) 2 := by
    ext i j
    simp only [Matrix.map_apply, superdiagMat, Matrix.of_apply]
    split_ifs
    exacts [map_one π, map_zero π]
  have hm := congrArg (RingHom.mapMatrix π) htame
  simp only [map_mul, map_pow, map_add, map_one] at hm
  change Φ.map π * (1 + (superdiagMat n R 2).map π) =
    (1 + (superdiagMat n R 2).map π) ^ q * Φ.map π at hm
  rw [hmap_shear] at hm
  have hscale := (tame_shear_diag_scaling hn hm).2
  have hd_eq : (Φ.map π) ⟨0, by omega⟩ ⟨0, by omega⟩ = (Φ.map π) ⟨1, by omega⟩ ⟨1, by omega⟩ :=
    sub_eq_zero.mp (by
      change π (Φ ⟨0, by omega⟩ ⟨0, by omega⟩) - π (Φ ⟨1, by omega⟩ ⟨1, by omega⟩) = 0
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hdiag)
  rw [hd_eq] at hscale
  rcases hunit with ⟨u, hu⟩
  have hmul : ((q : R ⧸ I) - 1) * (u : R ⧸ I) = 0 := by
    rw [sub_mul, one_mul, hu]
    exact sub_eq_zero.mpr hscale.symm
  have hq1 : (q : R ⧸ I) - 1 = 0 := by
    simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using
      congrArg (· * (↑u⁻¹ : R ⧸ I)) hmul
  rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, map_one]
/-- Sharpness when $q_v \not\equiv 1 \pmod{\ell}$ (`ℓ = 5, q_v = 2`): no matrix in
$\mathrm{SL}_2(\mathbb{F}_5)$ satisfies the tame relation with `1 + superdiagMat 2 (ZMod 5) 2`. -/
theorem no_special_frob_shear_modFive : ¬ ∃ Φ : Matrix (Fin 2) (Fin 2) (ZMod 5), Φ.det = 1 ∧
        Φ * (1 + superdiagMat 2 (ZMod 5) 2) = (1 + superdiagMat 2 (ZMod 5) 2) ^ 2 * Φ := by
  rintro ⟨Φ, hdet, htame⟩
  rcases tame_shear_diag_scaling (by omega : 2 ≤ 2) htame with ⟨h10, hscale⟩
  change Φ 1 0 = 0 at h10
  change Φ 0 0 = (2 : ZMod 5) * Φ 1 1 at hscale
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, hscale] at hdet
  have hv := congrArg ZMod.val hdet
  rw [ZMod.val_mul, ZMod.val_mul] at hv
  change (2 * (Φ 1 1).val % 5 * (Φ 1 1).val) % 5 = 1 at hv
  have hd : (Φ 1 1).val < 5 := (Φ 1 1).2
  generalize (Φ 1 1).val = k at hv hd
  rcases k with _ | _ | _ | _ | _ | m
  exacts [by omega, by omega, by omega, by omega, by omega, by omega]
/-- Conversely, when $q_v = 6 \equiv 1 \pmod{5}$ over `ZMod 5`, `(1, 1 + E_{0,1}, 6)` is a valid
nontrivial unipotent tame lifting of nilpotency index `2`. -/
theorem isUnipotentLift_shear_modFive_qSix :
    IsUnipotentLift (⟨1, 1 + superdiagMat 3 (ZMod 5) 2, 6⟩ : TameMonodromy 3 (ZMod 5)) ∧
      HasNilpotencyIdx (1 + superdiagMat 3 (ZMod 5) 2) 2 := by
  have hd1 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)).det = 1 := Matrix.det_one
  refine ⟨isUnipotentLift_one_add_superdiagMat (by omega) (hd1.symm ▸ isUnit_one) ?_,
    @hasNilpotencyIdx_one_add_superdiagMat 3 2 (ZMod 5) _ ⟨⟨0, 1, fun h ↦ nomatch h⟩⟩
      (by omega) (by omega)⟩
  rw [one_mul, mul_one, one_add_superdiag_two_pow, show ((6 : ℕ) : ZMod 5) = 1 from rfl, one_smul]
end SharpnessTheorems

/-! ### 6. Closed Multi-Rank Ground Realizations ($n = 2, 3$ over `ZMod 9`, `ZMod 25`, `ℤ`, `ℚ`) -/

section GroundRealizations

/-- Closed rank-3 tame character tuple `![1, 4, 7] : Fin 3 → ZMod 9` ($\ell = 3, \nu = 2$). -/
def eigenNineThree : Fin 3 → ZMod 9 := ![1, 4, 7]
/-- Closed non-diagonal twisted rank-3 tame monodromy realization over `ZMod 9` at `q_v = 7`. -/
def tameNineThree : TameMonodromy 3 (ZMod 9) :=
  ⟨Matrix.of ![![2, 4, 2], ![0, 2, 4], ![0, 0, 2]],
    Matrix.of ![![1, 1, 0], ![0, 4, 1], ![0, 0, 7]], 7⟩
/-- Closed rank-2 tame character tuple `![6, 16] : Fin 2 → ZMod 25` ($\ell = 5, \nu = 2$). -/
def eigenFiveSq : Fin 2 → ZMod 25 := ![6, 16]
/-- Closed non-diagonal twisted rank-2 tame monodromy realization over `ZMod 25` at `q_v = 11`. -/
def tameFiveSq : TameMonodromy 2 (ZMod 25) :=
  ⟨Matrix.of ![![2, 2], ![0, 2]], Matrix.of ![![6, 1], ![0, 16]], 11⟩
/-- Closed regular unipotent (`[3]`) rank-3 tame monodromy tuple over `ℚ` at `q_v = 7`. -/
def unipotRatThree : TameMonodromy 3 ℚ :=
  ⟨Matrix.of ![![49, 21, 0], ![0, 7, 0], ![0, 0, 1]], 1 + superdiagMat 3 ℚ 3, 7⟩
/-- Closed subregular unipotent (`[2, 1]`) rank-3 tame monodromy tuple over `ℚ` at `q_v = 7`. -/
def subregRatThree : TameMonodromy 3 ℚ := ⟨Matrix.diagonal ![49, 7, 1], 1 + superdiagMat 3 ℚ 2, 7⟩
/-- Closed trivial unipotent (`[1, 1, 1]`) rank-3 tame monodromy tuple over `ℚ` at `q_v = 7`. -/
def trivRatThree : TameMonodromy 3 ℚ := ⟨Matrix.diagonal ![49, 7, 1], 1 + superdiagMat 3 ℚ 1, 7⟩
/-- Closed rank-3 generic-fiber character tuple `![1, 4, 7] : Fin 3 → ℚ`. -/
def eigenRatThree : Fin 3 → ℚ := ![1, 4, 7]
/-- Closed non-diagonal rank-3 upper-triangular twisted inertia matrix over `ℚ`. -/
def twistedMatRat : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 1, 0], ![0, 4, 1], ![0, 0, 7]]
private theorem matThree_eq_of_list {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h : [A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2] =
      [B 0 0, B 0 1, B 0 2, B 1 0, B 1 1, B 1 2, B 2 0, B 2 1, B 2 2]) : A = B := by
  simp only [List.cons.injEq, and_true] at h
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h.1, h.2.1, h.2.2.1]
  · fin_cases j
    exacts [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
  · fin_cases j
    exacts [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
private theorem matTwo_eq_of_list {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h : [A 0 0, A 0 1, A 1 0, A 1 1] = [B 0 0, B 0 1, B 1 0, B 1 1]) : A = B := by
  simp only [List.cons.injEq, and_true] at h
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h.1, h.2.1]
  · fin_cases j
    exacts [h.2.2.1, h.2.2.2]
private theorem isUpperTriangular_matThree {R : Type*} [Zero R] (a b c d e f : R) :
    (Matrix.of ![![a, b, c], ![0, d, e], ![0, 0, f]] :
      Matrix (Fin 3) (Fin 3) R).IsUpperTriangular := by
  intro i j hij
  fin_cases i
  · exact absurd hij (Nat.not_lt_zero j.1)
  · fin_cases j
    exacts [rfl, absurd hij (lt_irrefl _), absurd (Fin.lt_def.mp hij) (by norm_num)]
  · fin_cases j
    exacts [rfl, rfl, absurd hij (lt_irrefl _)]
private theorem isUpperTriangular_matTwo {R : Type*} [Zero R] (a b d : R) :
    (Matrix.of ![![a, b], ![0, d]] : Matrix (Fin 2) (Fin 2) R).IsUpperTriangular := by
  intro i j hij
  fin_cases i
  · exact absurd hij (Nat.not_lt_zero j.1)
  · fin_cases j
    exacts [rfl, absurd hij (lt_irrefl _)]
private theorem regFrobThree_tame_eq {R : Type*} [CommRing R] (q : ℕ) :
    (Matrix.of ![![(q : R) ^ 2, (Nat.choose q 2 : R), 0], ![0, (q : R), 0], ![0, 0, 1]] :
        Matrix (Fin 3) (Fin 3) R) * (1 + superdiagMat 3 R 3) = (1 + superdiagMat 3 R 3) ^ q *
        Matrix.of ![![(q : R) ^ 2, (Nat.choose q 2 : R), 0], ![0, (q : R), 0], ![0, 0, 1]] := by
  rw [one_add_superdiag_three_pow]
  have hN2 : (superdiagMat 3 R 3) ^ 2 = Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] :=
    matThree_eq_of_list (by simp [superdiagMat_pow_apply 3 (by omega : 1 ≤ 2)])
  rw [hN2]
  apply matThree_eq_of_list
  simp only [List.cons.injEq, and_true, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, superdiagMat, Matrix.of_apply]
  norm_num
  ring
private theorem mul_matThree_eq {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B C : Matrix (Fin 3) (Fin 3) R}
    (h : [A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0,
      A 0 0 * B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1,
      A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2,
      A 1 0 * B 0 0 + A 1 1 * B 1 0 + A 1 2 * B 2 0,
      A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1,
      A 1 0 * B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2,
      A 2 0 * B 0 0 + A 2 1 * B 1 0 + A 2 2 * B 2 0,
      A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1,
      A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2] =
      [C 0 0, C 0 1, C 0 2, C 1 0, C 1 1, C 1 2, C 2 0, C 2 1, C 2 2]) : A * B = C :=
  matThree_eq_of_list (by simpa only [Matrix.mul_apply, Fin.sum_univ_three] using h)
private theorem mul_matTwo_eq {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B C : Matrix (Fin 2) (Fin 2) R}
    (h : [A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1,
      A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1] =
      [C 0 0, C 0 1, C 1 0, C 1 1]) : A * B = C :=
  matTwo_eq_of_list (by simpa only [Matrix.mul_apply, Fin.sum_univ_two] using h)
/-- `tameNineThree` satisfies `IsTameMonodromy` and `IsTwistedLift eigenNineThree` with
non-commuting `frob` and `inert`. -/
theorem isTwistedLift_tameNineThree :
    IsTameMonodromy tameNineThree ∧ IsTwistedLift eigenNineThree tameNineThree ∧
      tameNineThree.frob * tameNineThree.inert ≠ tameNineThree.inert * tameNineThree.frob := by
  have hup_f : tameNineThree.frob.IsUpperTriangular := isUpperTriangular_matThree 2 4 2 2 4 2
  have hup_i : tameNineThree.inert.IsUpperTriangular := isUpperTriangular_matThree 1 1 0 4 1 7
  have hs2 : tameNineThree.inert ^ 2 = Matrix.of ![![1, 5, 1], ![0, 7, 2], ![0, 0, 4]] :=
    sq tameNineThree.inert ▸ mul_matThree_eq rfl
  have hs3 : tameNineThree.inert ^ 3 = Matrix.of ![![1, 3, 3], ![0, 1, 3], ![0, 0, 1]] := by
    rw [pow_succ, hs2]
    exact mul_matThree_eq rfl
  have hs4 : tameNineThree.inert ^ 4 = Matrix.of ![![1, 4, 6], ![0, 4, 4], ![0, 0, 7]] := by
    rw [show tameNineThree.inert ^ 4 = _ from pow_add _ 2 2, hs2]
    exact mul_matThree_eq rfl
  have hs7 : tameNineThree.inert ^ 7 = Matrix.of ![![1, 7, 3], ![0, 4, 7], ![0, 0, 7]] := by
    rw [show tameNineThree.inert ^ 7 = _ from pow_add _ 4 3, hs4, hs3]
    exact mul_matThree_eq rfl
  have hrel : tameNineThree.frob * tameNineThree.inert =
      tameNineThree.inert ^ tameNineThree.normExp * tameNineThree.frob := by
    change tameNineThree.frob * tameNineThree.inert = tameNineThree.inert ^ 7 * tameNineThree.frob
    rw [hs7, mul_matThree_eq (C := Matrix.of ![![2, 0, 0], ![0, 8, 3], ![0, 0, 5]]) rfl]
    exact (mul_matThree_eq rfl).symm
  have hdet_f : tameNineThree.frob.det = 8 := by
    rw [Matrix.det_of_isUpperTriangular hup_f, Fin.prod_univ_three]
    rfl
  have hdet_i : tameNineThree.inert.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hup_i, Fin.prod_univ_three]
    rfl
  have htame : IsTameMonodromy tameNineThree :=
    ⟨hdet_f.symm ▸ ⟨⟨8, 8, rfl, rfl⟩, rfl⟩, hdet_i.symm ▸ ⟨⟨1, 1, rfl, rfl⟩, rfl⟩, hrel⟩
  have hchar : tameNineThree.inert.charpoly = tamePoly eigenNineThree := by
    rw [charpoly_of_isUpperTriangular _ hup_i]
    congr 1
    funext k
    fin_cases k
    exacts [rfl, rfl, rfl]
  refine ⟨htame, ⟨htame, hchar, tameEval_eq_zero_of_charpoly_eq hchar⟩, fun hcomm ↦ ?_⟩
  have hent := congrArg (fun X ↦ X 0 1) hcomm
  simp only [tameNineThree, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hent
  exact nomatch hent
/-- Reducing `tameNineThree` along `ZMod 9 →+* ZMod 3` produces a regular unipotent rank-3 lifting
of exact nilpotency index `3`. -/
theorem tameNineThree_modThree_regular :
    IsUnipotentLift (mapTameMonodromy (ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)) tameNineThree) ∧
      HasNilpotencyIdx
        (mapTameMonodromy (ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)) tameNineThree).inert 3 ∧
      tameNineThree.normExp = 7 := by
  let π := ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)
  have hunip : IsUnipotentLift (mapTameMonodromy π tameNineThree) :=
    isUnipotentLift_zmod_of_twisted (n := 3) (l := 3) (ν := 2) (by omega)
      (fun i ↦ by
        fin_cases i
        exacts [rfl, rfl, rfl])
      isTwistedLift_tameNineThree.2.1
  have hinert_eq : (mapTameMonodromy π tameNineThree).inert = 1 + superdiagMat 3 (ZMod 3) 3 := by
    apply matThree_eq_of_list
    simp only [mapTameMonodromy, tameNineThree, Matrix.map_apply, Matrix.add_apply,
      Matrix.one_apply, superdiagMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rfl
  exact ⟨hunip, hinert_eq.symm ▸
    @hasNilpotencyIdx_one_add_superdiagMat 3 3 (ZMod 3) _ ⟨⟨0, 1, fun h ↦ nomatch h⟩⟩
      (by omega) (by omega), rfl⟩
/-- `tameFiveSq` satisfies `IsTwistedLift eigenFiveSq` over `ZMod 25` and reduces modulo `5`
to a rank-2 unipotent lifting. -/
theorem isTwistedLift_tameFiveSq : IsTwistedLift eigenFiveSq tameFiveSq ∧ IsUnipotentLift
        (mapTameMonodromy (ZMod.castHom (⟨5, rfl⟩ : 5 ∣ 25) (ZMod 5)) tameFiveSq) ∧
      tameFiveSq.normExp = 11 := by
  have hup_f : tameFiveSq.frob.IsUpperTriangular := isUpperTriangular_matTwo 2 2 2
  have hup_i : tameFiveSq.inert.IsUpperTriangular := isUpperTriangular_matTwo 6 1 16
  have hs2 : tameFiveSq.inert ^ 2 = Matrix.of ![![11, 22], ![0, 6]] :=
    sq tameFiveSq.inert ▸ mul_matTwo_eq rfl
  have hs4 : tameFiveSq.inert ^ 4 = Matrix.of ![![21, 24], ![0, 11]] := by
    rw [show tameFiveSq.inert ^ 4 = _ from pow_add _ 2 2, hs2]
    exact mul_matTwo_eq rfl
  have hs5 : tameFiveSq.inert ^ 5 = Matrix.of ![![1, 5], ![0, 1]] := by
    rw [pow_succ, hs4]
    exact mul_matTwo_eq rfl
  have hs10 : tameFiveSq.inert ^ 10 = Matrix.of ![![1, 10], ![0, 1]] := by
    rw [show tameFiveSq.inert ^ 10 = _ from pow_add _ 5 5, hs5]
    exact mul_matTwo_eq rfl
  have hs11 : tameFiveSq.inert ^ 11 = Matrix.of ![![6, 11], ![0, 16]] := by
    rw [pow_succ, hs10]
    exact mul_matTwo_eq rfl
  have hrel : tameFiveSq.frob * tameFiveSq.inert =
      tameFiveSq.inert ^ tameFiveSq.normExp * tameFiveSq.frob := by
    change tameFiveSq.frob * tameFiveSq.inert = tameFiveSq.inert ^ 11 * tameFiveSq.frob
    rw [hs11, mul_matTwo_eq (C := Matrix.of ![![12, 9], ![0, 7]]) rfl]
    exact (mul_matTwo_eq rfl).symm
  have hdet_f : tameFiveSq.frob.det = 4 := by
    rw [Matrix.det_of_isUpperTriangular hup_f, Fin.prod_univ_two]
    rfl
  have hdet_i : tameFiveSq.inert.det = 21 := by
    rw [Matrix.det_of_isUpperTriangular hup_i, Fin.prod_univ_two]
    rfl
  have htame : IsTameMonodromy tameFiveSq :=
    ⟨hdet_f.symm ▸ ⟨⟨4, 19, rfl, rfl⟩, rfl⟩, hdet_i.symm ▸ ⟨⟨21, 6, rfl, rfl⟩, rfl⟩, hrel⟩
  have hchar : tameFiveSq.inert.charpoly = tamePoly eigenFiveSq := by
    rw [charpoly_of_isUpperTriangular _ hup_i]
    congr 1
    funext k
    fin_cases k
    exacts [rfl, rfl]
  have htw : IsTwistedLift eigenFiveSq tameFiveSq :=
    ⟨htame, hchar, tameEval_eq_zero_of_charpoly_eq hchar⟩
  exact ⟨htw, isUnipotentLift_zmod_of_twisted (n := 2) (l := 5) (ν := 2) (by omega)
    (fun i ↦ by
      fin_cases i
      exacts [rfl, rfl]) htw, rfl⟩
/-- All three rank-3 rational tuples `unipotRatThree`, `subregRatThree`, and `trivRatThree`
satisfy `IsUnipotentLift` at `q_v = 7`. -/
theorem isUnipotentLift_ratThree_strata :
    IsUnipotentLift unipotRatThree ∧ IsUnipotentLift subregRatThree ∧
      IsUnipotentLift trivRatThree := by
  have hd_diag : IsUnit (Matrix.diagonal (![49, 7, 1] : Fin 3 → ℚ)).det := by
    simp only [Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hup_f : unipotRatThree.frob.IsUpperTriangular := isUpperTriangular_matThree 49 21 0 7 0 1
    have hf_det : IsUnit unipotRatThree.frob.det := by
      rw [Matrix.det_of_isUpperTriangular hup_f]
      simp only [Fin.prod_univ_three, unipotRatThree, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hf_eq : unipotRatThree.frob =
        Matrix.of ![![(7 : ℚ) ^ 2, (Nat.choose 7 2 : ℚ), 0], ![0, (7 : ℚ), 0], ![0, 0, 1]] :=
      matThree_eq_of_list (by norm_num [unipotRatThree, Nat.choose])
    exact isUnipotentLift_one_add_superdiagMat (by omega) hf_det
      (hf_eq.symm ▸ regFrobThree_tame_eq 7)
  · refine isUnipotentLift_one_add_superdiagMat (by omega) hd_diag ?_
    rw [one_add_superdiag_two_pow]
    exact matThree_eq_of_list (by
      simp only [List.cons.injEq, and_true, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        superdiagMat, Matrix.of_apply]
      norm_num)
  · refine isUnipotentLift_one_add_superdiagMat (by omega) hd_diag ?_
    have hz : superdiagMat 3 ℚ 1 = 0 := matThree_eq_of_list (by norm_num [superdiagMat])
    rw [hz, add_zero, one_pow, mul_one, one_mul]
/-- Sharpness (multi-component reducibility of $R^\square_1$ in rank $3$): the three unipotent
inertia matrices lie in pairwise disjoint `GL (Fin 3) ℚ`-conjugacy orbits. -/
theorem rankThree_unipotent_pairwise_nonConj (P : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    (P⁻¹).val * unipotRatThree.inert * P.val ≠ subregRatThree.inert ∧
      (P⁻¹).val * unipotRatThree.inert * P.val ≠ trivRatThree.inert ∧
      (P⁻¹).val * subregRatThree.inert * P.val ≠ trivRatThree.inert := by
  have h3 : HasNilpotencyIdx unipotRatThree.inert 3 :=
    hasNilpotencyIdx_one_add_superdiagMat ℚ (by omega) (by omega)
  have h2 : HasNilpotencyIdx subregRatThree.inert 2 :=
    hasNilpotencyIdx_one_add_superdiagMat ℚ (by omega) (by omega)
  have h1 : HasNilpotencyIdx trivRatThree.inert 1 :=
    hasNilpotencyIdx_one_add_superdiagMat ℚ (by omega) (by omega)
  exact ⟨not_gl_conj_of_hasNilpotencyIdx_ne h3 h2 (by omega) P,
    not_gl_conj_of_hasNilpotencyIdx_ne h3 h1 (by omega) P,
    not_gl_conj_of_hasNilpotencyIdx_ne h2 h1 (by omega) P⟩
/-- Explicit Lagrange denominators `(18, -9, 18)` of `eigenRatThree = ![1, 4, 7]`. -/
theorem spectralDenom_eigenRatThree :
    spectralDenom eigenRatThree 0 = 18 ∧ spectralDenom eigenRatThree 1 = -9 ∧
      spectralDenom eigenRatThree 2 = 18 := by
  have he : ∀ (i : Fin 3) (s : Finset (Fin 3)),
      (0 ∈ (Finset.univ.erase i) ↔ 0 ∈ s) → (1 ∈ (Finset.univ.erase i) ↔ 1 ∈ s) →
        (2 ∈ (Finset.univ.erase i) ↔ 2 ∈ s) → Finset.univ.erase i = s := fun i s h0 h1 h2 ↦ by
    ext x
    fin_cases x
    exacts [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralDenom, he 0 {1, 2} (by simp) (by simp) (by simp)]
    norm_num [eigenRatThree]
  · rw [spectralDenom, he 1 {0, 2} (by simp) (by simp) (by simp)]
    norm_num [eigenRatThree]
  · rw [spectralDenom, he 2 {0, 1} (by simp) (by simp) (by simp)]
    norm_num [eigenRatThree]
private theorem vecThree_eq_of_list {R : Type*} {u w : Fin 3 → R}
    (h : [u 0, u 1, u 2] = [w 0, w 1, w 2]) : u = w := by
  simp only [List.cons.injEq, and_true] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]
/-- Over `ℚ`, `twistedMatRat` is `GL (Fin 3) ℚ`-conjugate to `Matrix.diagonal eigenRatThree` and
has pinned trace `12` and determinant `28`. -/
theorem twistedMatRat_diagonalizable : (∀ i : Fin 3, spectralDenom eigenRatThree i ≠ 0) ∧
      (∃ P : Matrix.GeneralLinearGroup (Fin 3) ℚ,
        (P⁻¹).val * twistedMatRat * P.val = Matrix.diagonal eigenRatThree) ∧
      twistedMatRat.trace = 12 ∧ twistedMatRat.det = 28 := by
  have hv := spectralDenom_eigenRatThree
  have hden : ∀ i : Fin 3, spectralDenom eigenRatThree i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hv.1.symm ▸ by norm_num, hv.2.1.symm ▸ by norm_num, hv.2.2.symm ▸ by norm_num]
  have hup : twistedMatRat.IsUpperTriangular := isUpperTriangular_matThree 1 1 0 4 1 7
  have hchar : twistedMatRat.charpoly = tamePoly eigenRatThree := by
    rw [charpoly_of_isUpperTriangular _ hup]
    congr 1
    funext k
    fin_cases k
    exacts [rfl, rfl, rfl]
  have hB : tameEval eigenRatThree twistedMatRat = 0 := tameEval_eq_zero_of_charpoly_eq hchar
  let vecs : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![1, 3, 0], ![1, 6, 18]]
  have hne : ∀ i : Fin 3, spectralIdem eigenRatThree i (hden i) twistedMatRat ≠ 0 := fun i ↦ by
    refine spectralIdem_ne_zero_of_eigenvector (hden i) (v := vecs i) (fun hv0 ↦ ?_) ?_
    · have h0 := congrFun hv0 0
      fin_cases i
      exacts [by norm_num [vecs] at h0, by norm_num [vecs] at h0, by norm_num [vecs] at h0]
    · fin_cases i
      exacts [vecThree_eq_of_list (by norm_num [twistedMatRat, eigenRatThree, vecs, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]),
        vecThree_eq_of_list (by norm_num [twistedMatRat, eigenRatThree, vecs, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]),
        vecThree_eq_of_list (by norm_num [twistedMatRat, eigenRatThree, vecs, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three])]
  have htd := trace_and_det_of_spectralIdem_ne_zero hden hB hne
  exact ⟨hden, exists_gl_conj_diagonal hden hB hne,
    htd.1.trans (by norm_num [Fin.sum_univ_three, eigenRatThree]),
    htd.2.trans (by norm_num [Fin.prod_univ_three, eigenRatThree])⟩
/-- Closed non-degenerate rank-3 `SpecialFiberCycle` over `ℤ` at `Ideal.span {(15 : ℤ)}`. -/
noncomputable def cycleIntThree : SpecialFiberCycle 3 ℤ (Ideal.span {(15 : ℤ)}) where
  strata := [[3], [2, 1], [1, 1, 1]]
  compMult p q := @ite ℕ ((3 : ℤ) ∈ q.1) (Classical.propDecidable _)
    (if p = [3] then 2 else if p = [2, 1] then 1 else if p = [1, 1, 1] then 1 else 0)
    (if p = [3] then 1 else if p = [2, 1] then 2 else 0)
  tameMult q := @ite ℕ ((3 : ℤ) ∈ q.1) (Classical.propDecidable _) 11 7
  tameGenericMult := 1
/-- Closed non-degenerate rank-2 `SpecialFiberCycle` over `ℤ` at `Ideal.span {(35 : ℤ)}`. -/
noncomputable def cycleIntTwo : SpecialFiberCycle 2 ℤ (Ideal.span {(35 : ℤ)}) where
  strata := [[2], [1, 1]]
  compMult p q := @ite ℕ ((5 : ℤ) ∈ q.1) (Classical.propDecidable _)
    (if p = [2] then 1 else if p = [1, 1] then 2 else 0)
    (if p = [2] then 3 else 0)
  tameMult q := @ite ℕ ((5 : ℤ) ∈ q.1) (Classical.propDecidable _) 5 3
  tameGenericMult := 1
private theorem span_primes_pair {a b : ℤ} (ha : Prime a) (hb : Prime b)
    (hab : ¬ a ∣ b) (hba : ¬ b ∣ a) :
    Ideal.span {a} ∈ (Ideal.span {a * b}).minimalPrimes ∧
      Ideal.span {b} ∈ (Ideal.span {a * b}).minimalPrimes := by
  have h1 : ∀ {x y : ℤ}, Prime x → ¬ x ∣ y →
      Ideal.span {x} ∈ (Ideal.span {x * y}).minimalPrimes := fun hx hxy ↦
    ⟨⟨(Ideal.span_singleton_prime hx.ne_zero).mpr hx,
      Ideal.span_singleton_le_span_singleton.mpr ⟨_, rfl⟩⟩, fun J ⟨hJp, hJle⟩ hJa ↦
      (hJp.mem_or_mem (hJle (Ideal.subset_span rfl))).elim
        (fun hxJ ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ))
        (fun hyJ ↦ False.elim (hxy (Ideal.mem_span_singleton.mp (hJa hyJ))))⟩
  exact ⟨h1 ha hab, mul_comm b a ▸ h1 hb hba⟩
/-- `cycleIntThree` satisfies `IsBalancedCycle` with distinct positive multiplicities `11` and `7`
on the minimal primes `(3)` and `(5)` of `Ideal.span {(15 : ℤ)}`. -/
theorem isBalancedCycle_cycleIntThree :
    cycleIntThree.tameGenericMult = 1 ∧ IsBalancedCycle cycleIntThree ∧
      (∃ q₃ q₅ : (Ideal.span {(15 : ℤ)}).minimalPrimes,
        cycleIntThree.tameMult q₃ = 11 ∧ cycleIntThree.tameMult q₅ = 7) := by
  have hc := isJordanPart_canonical (n := 3) (by omega)
  have hbal : IsBalancedCycle cycleIntThree := ⟨by simp [cycleIntThree], fun p hp ↦ by
    simp only [cycleIntThree, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [hc.1, hc.2.2, hc.2.1], le_rfl, fun q ↦ by
    classical
    simp only [cycleIntThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, one_mul, flagMult_small_ranks.2.2.1, flagMult_small_ranks.2.2.2,
      show flagMult [1, 1, 1] = 6 from flagMult_replicate_one 3]
    by_cases h3 : (3 : ℤ) ∈ q.1
    exacts [by simp [h3], by simp [h3]]⟩
  have hm := span_primes_pair (Nat.prime_iff_prime_int.mp Nat.prime_three)
    (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 5)) (by norm_num) (by norm_num)
  norm_num at hm
  classical
  refine ⟨rfl, hbal, ⟨Ideal.span {(3 : ℤ)}, hm.1⟩, ⟨Ideal.span {(5 : ℤ)}, hm.2⟩,
    by simp [cycleIntThree], ?_⟩
  simp [cycleIntThree, show (3 : ℤ) ∉ Ideal.span {(5 : ℤ)} from fun h ↦
    absurd (Ideal.mem_span_singleton.mp h) (by norm_num)]
/-- `cycleIntTwo` satisfies `IsBalancedCycle` with strata `[[2], [1, 1]]` and positive component
and tame multiplicities on the minimal primes `(5)` and `(7)` of `Ideal.span {(35 : ℤ)}`. -/
theorem isBalancedCycle_cycleIntTwo :
    cycleIntTwo.strata = [[2], [1, 1]] ∧ IsBalancedCycle cycleIntTwo ∧
      (∃ q₅ q₇ : (Ideal.span {(35 : ℤ)}).minimalPrimes,
        cycleIntTwo.compMult [1, 1] q₅ = 2 ∧ cycleIntTwo.tameMult q₇ = 3) := by
  have hc := isJordanPart_canonical (n := 2) (by omega)
  have hbal : IsBalancedCycle cycleIntTwo := ⟨by simp [cycleIntTwo], fun p hp ↦ by
    simp only [cycleIntTwo, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [hc.1, hc.2.1], le_rfl, fun q ↦ by
    classical
    simp only [cycleIntTwo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, one_mul, flagMult_small_ranks.1, flagMult_small_ranks.2.1]
    by_cases h5 : (5 : ℤ) ∈ q.1
    exacts [by simp [h5], by simp [h5]]⟩
  have hm := span_primes_pair (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 5))
    (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 7)) (by norm_num) (by norm_num)
  norm_num at hm
  classical
  refine ⟨rfl, hbal, ⟨Ideal.span {(5 : ℤ)}, hm.1⟩, ⟨Ideal.span {(7 : ℤ)}, hm.2⟩,
    by simp [cycleIntTwo], ?_⟩
  simp [cycleIntTwo, show (5 : ℤ) ∉ Ideal.span {(7 : ℤ)} from fun h ↦
    absurd (Ideal.mem_span_singleton.mp h) (by norm_num)]
end GroundRealizations
end NumberTheory.GaloisDeformation.UnipotLocalCompn
