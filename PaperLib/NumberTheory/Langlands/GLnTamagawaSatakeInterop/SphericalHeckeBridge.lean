module

public import PaperLib.NumberTheory.LanglandsTrace.NgoSphericalHecke
public import TauCeti.NumberTheory.HeckeRing.GLn.CosetDecomposition
public import TauCeti.NumberTheory.HeckeRing.GLn.TransposeAntiInvolution
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.NumberTheory.HeckeRing.Commutativity
import TauCeti.NumberTheory.HeckeRing.GL2.Basic
import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
import TauCeti.NumberTheory.HeckeRing.GLn.CoprimeMul
import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.LeadingExponent
import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Presentation
import TauCeti.NumberTheory.HeckeRing.GLn.PrimeDecomposition
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum

/-!
# $\mathrm{GL}_n$ Double-Coset Hecke Rings and Spherical Hecke Algebras

Under standard Lean axioms, this module establishes an interoperability bridge linking the integral
double-coset Hecke ring of $\mathrm{GL}_n(\mathbb{Q})$ relative to $\mathrm{SL}_n(\mathbb{Z})$,
the classical level-one Hecke operators $T_n$ on modular forms of weight $k$, and the local
spherical Hecke convolution algebra $\mathcal{H}(G(F), K_G)$ of an unramified group scheme over the
ring of integers of a nonarchimedean local field $F$.

## Main definitions
- `IsGelfandAntiInvolution`: Gelfand anti-involution predicate on `LocalPoints F G` for the
  hyperspecial Haar measure and bi-$K_G$-invariant functions.

## Main results
- `glnDoubleCoset_uniqueElementaryDivisor`: Smith normal form uniqueness of the canonical diagonal
  elementary-divisor representative for every $\mathrm{SL}_n(\mathbb{Z})$ double coset in
  $\mathrm{GL}_n^+(\mathbb{Q}) \cap M_n(\mathbb{Z})$, together with determinant, upper-triangular
  right-coset distinctness, explicit upper-triangular cardinality, coprime diagonal
  multiplicativity, and $p$-local polynomial presentation bridges.
- `glnHeckeRing_commutative_transpose`: commutativity of the $\mathrm{GL}_n$ Hecke ring over any
  commutative semiring via Gelfand's transpose anti-involution, together with double-coset
  transpose invariance and integral specialization.
- `gl2HeckeCoset_levelOneHeckeT_compat`: $\mathrm{GL}_2$ specialization expressing
  `TauCeti.heckeSlashLevelOne` via upper-triangular and diagonal scale representatives over
  `Nat.divisorsAntidiagonal`, prime-index splitting into $p$ upper-triangular terms plus the
  diagonal scale term, and coprime multiplicativity of `TauCeti.heckeTLevelOne` via $q$-expansion
  injectivity.
- `sphericalHeckeConv_comm_assoc`: Gelfand anti-involution criterion and combined commutativity
  and associativity for `AutomorphicForm.sphericalHeckeConv` and
  `AutomorphicForm.SphericalHeckeAlgebra`, with unconditional specialization to cocommutative
  group schemes and concrete positive and negative non-vacuity witnesses.

## References
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Iwanami Shoten and
  Princeton University Press (1971), Chapter 3.
- P. Cartier, *Representations of $p$-adic groups: A survey*, Proc. Sympos. Pure Math. 33 (1979),
  Part 1, 111–155.
- B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), 1–169.
-/

public section

open AutomorphicForm HeckeRing HeckeRing.GLn HeckeRing.GL2 MeasureTheory TauCeti UpperHalfPlane
  ValuativeRel
open scoped BigOperators HeckeRing ModularForm UpperHalfPlane

namespace PaperLib.NumberTheory.LevelOnePeriodTauInterop

universe u

/-! ### 1. $\mathrm{GL}_n$ Double-Coset Smith Normal Form and Upper-Triangular Enumeration -/

section GLnDoubleCosets

/-- Every double coset $D \in \mathrm{SL}_n(\mathbb{Z}) \backslash \Delta_n /
\mathrm{SL}_n(\mathbb{Z})$ admits a unique canonical diagonal elementary-divisor representative
$a \in \mathrm{CanonicalDiagonal}(n)$ with $D = \mathrm{diagCoset}(a)$. -/
theorem glnDoubleCoset_uniqueElementaryDivisor (n : ℕ)
    (D : HeckeCoset (posDetInt n) (SLnZ n) (SLnZ n)) :
    ∃! a : CanonicalDiagonal n, D = diagCoset a.1 := by
  obtain ⟨a, ha_pos, ha_chain, hD⟩ := exists_diagonal_representative (n := n) D
  refine ⟨⟨a, ha_pos, ha_chain⟩, hD, ?_⟩
  rintro ⟨b, hb_pos, hb_chain⟩ hDb
  exact Subtype.ext (eq_of_diagCoset_eq hb_pos ha_pos hb_chain ha_chain (hDb.symm.trans hD))

/-- Two canonical diagonal vectors represent the same $\mathrm{SL}_n(\mathbb{Z})$ double coset if
and only if they are equal. -/
@[simp] theorem glnDoubleCoset_diagCoset_eq_iff (n : ℕ) (a b : CanonicalDiagonal n) :
    diagCoset a.1 = diagCoset b.1 ↔ a = b := by
  constructor
  · intro h
    exact Subtype.ext (eq_of_diagCoset_eq a.2.1 b.2.1 a.2.2 b.2.2 h)
  · rintro rfl
    rfl

/-- The determinant of any representative of a double coset `D = diagCoset a.1` equals the product
of its canonical elementary divisors. -/
theorem glnDoubleCoset_rep_det_eq_prod (n : ℕ)
    (D : HeckeCoset (posDetInt n) (SLnZ n) (SLnZ n))
    (a : CanonicalDiagonal n) (hD : D = diagCoset a.1) :
    (((D.rep : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)).det = ∏ i, (a.1 i : ℚ) := by
  subst hD
  exact diagCoset_rep_det a.1 a.2.1

/-- The determinant of the representative of any $\mathrm{SL}_n(\mathbb{Z})$ double coset is
strictly positive. -/
theorem glnDoubleCoset_rep_det_pos (n : ℕ)
    (D : HeckeCoset (posDetInt n) (SLnZ n) (SLnZ n)) :
    0 < (((D.rep : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)).det := by
  obtain ⟨a, hD, _⟩ := glnDoubleCoset_uniqueElementaryDivisor n D
  rw [glnDoubleCoset_rep_det_eq_prod n D a hD]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (a.2.1 i)

/-- Distinct upper-triangular parameters in `UpperTriEntries n a.1` yield distinct right
$\mathrm{SL}_n(\mathbb{Z})$ cosets inside `diagCoset a.1`. -/
theorem glnDoubleCoset_upperTri_rightCoset_eq_iff (n : ℕ) (a : CanonicalDiagonal n)
    (B₁ B₂ : UpperTriEntries n a.1) :
    upperTriGL B₁ * (upperTriGL B₂)⁻¹ ∈ SLnZ n ↔ B₁ = B₂ := by
  constructor
  · intro h
    exact eq_of_upperTriGL_mul_inv_mem_SLnZ h
  · rintro rfl
    rw [mul_inv_cancel]
    exact (SLnZ n).one_mem

/-- Every upper-triangular representative `upperTriGL B` belongs to the double coset of
`natDiagGL n a`. -/
theorem glnDoubleCoset_upperTriGL_mem (n : ℕ) (a : Fin n → ℕ) (B : UpperTriEntries n a) :
    upperTriGL B ∈ DoubleCoset.doubleCoset (natDiagGL n a) (SLnZ n) (SLnZ n) :=
  upperTriGL_mem_doubleCoset B

/-- Explicit cardinality of the upper-triangular right-coset parameter space `UpperTriEntries n a`:
it equals the product $\prod_{i < j} (a_j / a_i)$. -/
theorem glnDoubleCoset_card_upperTriEntries (n : ℕ) (a : Fin n → ℕ) :
    Fintype.card (UpperTriEntries n a) =
      ∏ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, (a ij.1.2 / a ij.1.1) := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun ij _ ↦ Fintype.card_fin _

/-- For every canonical elementary-divisor tuple `a`, the upper-triangular parameter space
`UpperTriEntries n a.1` has strictly positive cardinality. -/
theorem glnDoubleCoset_card_upperTriEntries_pos (n : ℕ) (a : CanonicalDiagonal n) :
    0 < Fintype.card (UpperTriEntries n a.1) := by
  rw [glnDoubleCoset_card_upperTriEntries]
  refine Finset.prod_pos fun ij _ ↦ ?_
  have hdvd : a.1 ij.1.1 ∣ a.1 ij.1.2 := isDvdChain_iff.mp a.2.2 ij.2.le
  exact Nat.div_pos (Nat.le_of_dvd (a.2.1 ij.1.2) hdvd) (a.2.1 ij.1.1)

/-- In dimension $n = 2$, the upper-triangular parameter space `UpperTriEntries 2 a` has
cardinality $a_1 / a_0$. -/
theorem glnDoubleCoset_card_upperTriEntries_two (a : Fin 2 → ℕ) :
    Fintype.card (UpperTriEntries 2 a) = a 1 / a 0 := by
  rw [Fintype.card_congr (upperTriEntriesEquiv a), Fintype.card_fin]

/-- Coprime multiplicativity of diagonal double-coset basis elements in the integral
$\mathrm{GL}_n$ Hecke ring. -/
theorem glnDoubleCoset_diagElem_mul_of_coprime (n : ℕ) (a b : Fin n → ℕ)
    (hcop : Nat.Coprime (∏ i, a i) (∏ i, b i)) :
    diagElem a * diagElem b = diagElem (a * b) :=
  diagElem_mul_of_coprime n a b hcop

/-- At every prime $p$, the $n$ fundamental $p$-local diagonal generators have leading
monomial coefficient $1$ on their dominant prime-power double coset, reflecting the
Satake–Tamagawa polynomial presentation $\mathbb{Z}[X_0, \dots, X_{n-1}] \simeq
\mathcal{H}_p(\mathrm{GL}_n)$. -/
theorem glnDoubleCoset_pLocal_leading_coeff_one (n p : ℕ) (hp : p.Prime) (e : Fin n → ℕ) :
    (((List.finRange n).map fun k : Fin n ↦
        diagElem (fun i : Fin n ↦ if (i : ℕ) < n - 1 - (k : ℕ) then 1 else p) ^ e k).prod)
      (diagCoset (fun i : Fin n ↦
        p ^ (∑ k : Fin n, if (i : ℕ) < n - 1 - (k : ℕ) then 0 else e k))) = 1 := by
  have hgen : ∀ k : Fin n,
      diagElem (fun i : Fin n ↦ if (i : ℕ) < n - 1 - (k : ℕ) then 1 else p) =
        heckeGen n p k := fun k ↦ by
    rw [heckeGen_def]
    congr 1
    funext i
    exact (heckeGenDiag_apply n p k i).symm
  have hdiag : (fun i : Fin n ↦
      p ^ (∑ k : Fin n, if (i : ℕ) < n - 1 - (k : ℕ) then 0 else e k)) =
      primePowDiag n p (leadingExponent e) := by
    funext i
    rw [primePowDiag_apply, leadingExponent_eq_sum_smul_heckeGenExponent, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, heckeGenExponent_apply]
    split_ifs <;> simp
  simp_rw [hgen]
  rw [hdiag]
  let _ : CommMonoid (IntegralHeckeRing n) :=
    { (inferInstance : Monoid (IntegralHeckeRing n)) with
      mul_comm := HeckeCosetModule.mul_comm_of_antiInvolution ℤ (transposeAntiInvolution n)
        (transposeAntiInvolution_onHeckeCoset_eq_self n) }
  have hprod := prod_heckeGen_pow_apply_diagCoset_leadingExponent (n := n) hp e
  rw [Fin.prod_univ_def] at hprod
  exact hprod

/-- At every prime $p$, the $n$ fundamental $p$-local diagonal generators are algebraically
independent over $\mathbb{Z}$: distinct exponent vectors produce distinct ordered products of
generator powers in the integral $\mathrm{GL}_n$ Hecke ring. -/
theorem glnDoubleCoset_pLocal_monomial_linearIndependent (n p : ℕ) (hp : p.Prime)
    {e₁ e₂ : Fin n → ℕ}
    (h : ((List.finRange n).map fun k : Fin n ↦
        diagElem (fun i : Fin n ↦ if (i : ℕ) < n - 1 - (k : ℕ) then 1 else p) ^ e₁ k).prod =
      ((List.finRange n).map fun k : Fin n ↦
        diagElem (fun i : Fin n ↦ if (i : ℕ) < n - 1 - (k : ℕ) then 1 else p) ^ e₂ k).prod) :
    e₁ = e₂ := by
  have hgen : ∀ k : Fin n,
      diagElem (fun i : Fin n ↦ if (i : ℕ) < n - 1 - (k : ℕ) then 1 else p) =
        heckeGen n p k := fun k ↦ by
    rw [heckeGen_def]
    congr 1
    funext i
    exact (heckeGenDiag_apply n p k i).symm
  simp_rw [hgen] at h
  let m₁ : MvPolynomial (Fin n) ℤ := ∏ k : Fin n, MvPolynomial.X k ^ e₁ k
  let m₂ : MvPolynomial (Fin n) ℤ := ∏ k : Fin n, MvPolynomial.X k ^ e₂ k
  have hev_list : ∀ e : Fin n → ℕ,
      evalHom n p (∏ k : Fin n, MvPolynomial.X k ^ e k) =
        ((List.finRange n).map fun k : Fin n ↦ heckeGen n p k ^ e k).prod := fun e ↦ by
    rw [Fin.prod_univ_def, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, map_pow, evalHom_X]
  have hev : evalHom n p m₁ = evalHom n p m₂ := by
    rw [hev_list e₁, hev_list e₂]
    exact h
  have hpoly : m₁ = m₂ := evalHom_injective n hp hev
  have hpoly' : (polynomialRingEquiv n hp).symm (polynomialRingEquiv n hp m₁) =
      (polynomialRingEquiv n hp).symm (polynomialRingEquiv n hp m₂) := by
    rw [hpoly]
  simp only [RingEquiv.symm_apply_apply] at hpoly'
  have hmon : ∀ e : Fin n → ℕ,
      (∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) ^ e k) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := fun e ↦ by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  rw [show m₁ = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e₁) 1 from hmon e₁,
      show m₂ = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e₂) 1 from hmon e₂] at hpoly'
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) ℤ ↦
    q.coeff (Finsupp.equivFunOnFinite.symm e₁)) hpoly'
  simp only [MvPolynomial.coeff_monomial, ite_true] at hcoeff
  by_contra hne
  have hfne : Finsupp.equivFunOnFinite.symm e₂ ≠ Finsupp.equivFunOnFinite.symm e₁ :=
    fun heq ↦ hne (Finsupp.equivFunOnFinite.symm.injective heq).symm
  rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hfne hc)] at hcoeff
  exact one_ne_zero hcoeff

end GLnDoubleCosets

/-! ### 2. Transpose Anti-Involution and Commutativity of the $\mathrm{GL}_n$ Hecke Ring -/

section GLnTransposeCommutativity

/-- Every double coset of a positive-determinant integral matrix $g \in \Delta_n$ is invariant
under matrix transposition. -/
theorem glnDoubleCoset_transpose_invariant (n : ℕ) {g : GL (Fin n) ℚ} (hg : g ∈ posDetInt n) :
    DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop (SLnZ n) (SLnZ n) =
      DoubleCoset.doubleCoset g (SLnZ n) (SLnZ n) := by
  have hfix := transposeAntiInvolution_onHeckeCoset_eq_self n
    (HeckeCoset.mk (SLnZ n) (SLnZ n) ⟨g, hg⟩)
  rw [HeckeAntiInvolution.onHeckeCoset_mk] at hfix
  have hset := congrArg HeckeCoset.toSet hfix
  simpa only [HeckeCoset.toSet_mk, transposeAntiInvolution_bar n hg] using hset

/-- The transpose of every positive-determinant integral matrix lies in its own
$\mathrm{SL}_n(\mathbb{Z})$ double coset. -/
theorem glnDoubleCoset_transpose_mem_self (n : ℕ) {g : GL (Fin n) ℚ} (hg : g ∈ posDetInt n) :
    (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop ∈
      DoubleCoset.doubleCoset g (SLnZ n) (SLnZ n) := by
  have h := HeckeAntiInvolution.bar_mem_doubleCoset_self (transposeAntiInvolution n)
    (transposeAntiInvolution_onHeckeCoset_eq_self n) ⟨g, hg⟩
  simpa only [transposeAntiInvolution_bar n hg] using h

/-- Commutativity of the $\mathrm{GL}_n$ double-coset Hecke ring over any commutative semiring
$R$, proved via Gelfand's transpose anti-involution. -/
theorem glnHeckeRing_commutative_transpose (n : ℕ) (R : Type*) [CommSemiring R]
    (x y : HeckeRing (posDetInt n) (SLnZ n) R) : x * y = y * x :=
  HeckeCosetModule.mul_comm_of_antiInvolution R (transposeAntiInvolution n)
    (transposeAntiInvolution_onHeckeCoset_eq_self n) x y

/-- Specialization of transpose commutativity to the integral $\mathrm{GL}_n$ Hecke ring. -/
theorem glnIntegralHeckeRing_mul_comm (n : ℕ) (x y : IntegralHeckeRing n) : x * y = y * x :=
  glnHeckeRing_commutative_transpose n ℤ x y

/-- Combined commutativity and associativity of the $\mathrm{GL}_n$ Hecke ring over any
commutative semiring $R$. -/
theorem glnHeckeRing_comm_assoc (n : ℕ) (R : Type*) [CommSemiring R]
    (x y z : HeckeRing (posDetInt n) (SLnZ n) R) :
    x * y = y * x ∧ (x * y) * z = x * (y * z) :=
  ⟨glnHeckeRing_commutative_transpose n R x y, mul_assoc x y z⟩

end GLnTransposeCommutativity

/-! ### 3. $\mathrm{GL}_2$ Coset Decomposition and Level-One Hecke Operator Compatibility -/

section GL2LevelOneCompatibility

private lemma sum_slash_apply {ι : Type*} (s : Finset ι) (k : ℤ) (g : ι → ℍ → ℂ)
    (A : GL (Fin 2) ℚ) :
    (∑ i ∈ s, g i) ∣[k] A = ∑ i ∈ s, g i ∣[k] A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext τ
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, SlashAction.add_slash, ih, Finset.sum_insert ha]

/-- Explicit decomposition of `TauCeti.heckeSlashLevelOne` in terms of `HeckeRing.GL2.upperTriRep`
and `HeckeRing.GL2.scaleRep` indexed by `n.divisorsAntidiagonal`. -/
theorem heckeSlashLevelOne_eq_sum_upperTriRep_scaleRep (k : ℤ) (n : ℕ) [NeZero n] (f : ℍ → ℂ) :
    heckeSlashLevelOne k n f =
      ∑ p ∈ n.divisorsAntidiagonal,
        ∑ b : Fin p.2, f ∣[k] (upperTriRep p.2 b * scaleRep p.1) := by
  rw [heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [heckeSlashUpperTri_def, ← scaleRep_def, sum_slash_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [SlashAction.slash_mul]

/-- Prime-index splitting of `TauCeti.heckeSlashLevelOne` into $p$ upper-triangular terms
`upperTriRep p b` plus the single diagonal scale term `scaleRep p`. -/
theorem heckeSlashLevelOne_prime_split (k : ℤ) (p : ℕ) (hp : p.Prime) [NeZero p] (f : ℍ → ℂ) :
    heckeSlashLevelOne k p f =
      (∑ b : Fin p, f ∣[k] upperTriRep p b) + f ∣[k] scaleRep p := by
  rw [heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash]
  have hda : p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
    ext ⟨a, d⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨had, _⟩
      have ha : a ∣ p := ⟨d, had.symm⟩
      rcases hp.eq_one_or_self_of_dvd a ha with ha1 | hap
      · left
        exact ⟨ha1, by simpa [ha1] using had⟩
      · right
        refine ⟨hap, ?_⟩
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hap] using had)
    · rintro (⟨ha1, hdp⟩ | ⟨hap, hd1⟩)
      · rw [ha1, hdp]
        exact ⟨one_mul p, hp.ne_zero⟩
      · rw [hap, hd1]
        exact ⟨mul_one p, hp.ne_zero⟩
  have hne : ((1, p) : ℕ × ℕ) ≠ (p, 1) := fun h ↦ hp.ne_one (congrArg Prod.fst h).symm
  rw [hda, Finset.sum_pair hne]
  have hscale1 : natDiagGL 2 ![1, 1] = 1 := by
    convert natDiagGL_one (n := 2) using 1
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hscale1, SlashAction.slash_one, heckeSlashUpperTri_def, heckeSlashUpperTri_one,
    ← scaleRep_def]

private lemma gcd_div_sq_eq_gcd_of_coprime {r m n d : ℕ} (hcop : m.Coprime n)
    (hd : d ∈ (r.gcd m).divisors) :
    (r * m / d ^ 2).gcd n = r.gcd n := by
  have hd_dvd : d ∣ r.gcd m := Nat.dvd_of_mem_divisors hd
  have hdr : d ∣ r := dvd_trans hd_dvd (Nat.gcd_dvd_left r m)
  have hdm : d ∣ m := dvd_trans hd_dvd (Nat.gcd_dvd_right r m)
  have hdsq_dvd : d ^ 2 ∣ r * m := by
    rw [sq]
    exact mul_dvd_mul hdr hdm
  have hcop_d2 : (d ^ 2).Coprime n := (hcop.coprime_dvd_left hdm).pow_left 2
  calc
    (r * m / d ^ 2).gcd n = (r * m / d ^ 2 * d ^ 2).gcd n :=
      (hcop_d2.gcd_mul_right_cancel (r * m / d ^ 2)).symm
    _ = (r * m).gcd n := by rw [Nat.div_mul_cancel hdsq_dvd]
    _ = r.gcd n := hcop.gcd_mul_right_cancel r

private lemma qExpansion_coeff_heckeTLevelOne_comp_coprime (k : ℤ) {m n : ℕ}
    [NeZero m] [NeZero n] (hcop : m.Coprime n)
    (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) (r : ℕ) :
    (qExpansion 1 (heckeTLevelOne k m (heckeTLevelOne k n f))).coeff r =
      (qExpansion 1 (heckeTLevelOne k (m * n) f)).coeff r := by
  rw [qExpansion_coeff_heckeTLevelOne, qExpansion_coeff_heckeTLevelOne]
  have hstep :
      ∑ d₁ ∈ (r.gcd m).divisors,
        (d₁ : ℂ) ^ (k - 1) * (qExpansion 1 (heckeTLevelOne k n f)).coeff (r * m / d₁ ^ 2) =
      ∑ d₁ ∈ (r.gcd m).divisors, ∑ d₂ ∈ (r.gcd n).divisors,
        ((d₁ * d₂ : ℕ) : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (r * (m * n) / (d₁ * d₂) ^ 2) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    rw [qExpansion_coeff_heckeTLevelOne, gcd_div_sq_eq_gcd_of_coprime hcop hd₁, Finset.mul_sum]
    have hd_dvd : d₁ ∣ r.gcd m := Nat.dvd_of_mem_divisors hd₁
    have hdsq : d₁ ^ 2 ∣ r * m := by
      rw [sq]
      exact mul_dvd_mul (dvd_trans hd_dvd (Nat.gcd_dvd_left r m))
        (dvd_trans hd_dvd (Nat.gcd_dvd_right r m))
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    have hidx : r * m / d₁ ^ 2 * n / d₂ ^ 2 = r * (m * n) / (d₁ * d₂) ^ 2 := by
      rw [Nat.div_mul_right_comm hdsq, Nat.div_div_eq_div_mul, mul_pow, mul_assoc]
    rw [hidx, Nat.cast_mul, mul_zpow, mul_assoc]
  rw [hstep, ← Finset.sum_product']
  have hgcd_mul : r.gcd (m * n) = r.gcd m * r.gcd n := hcop.gcd_mul r
  have hgcd_cop : (r.gcd m).Coprime (r.gcd n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right r m)).coprime_dvd_right (Nat.gcd_dvd_right r n)
  rw [hgcd_mul]
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨d₁, d₂⟩ hp
    rw [Finset.mem_product] at hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1)
      (Nat.dvd_of_mem_divisors hp.2),
      mul_ne_zero (Nat.mem_divisors.mp hp.1).2 (Nat.mem_divisors.mp hp.2).2⟩
  · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    rw [Finset.mem_product] at ha hb
    have h1 : a₁ ∣ r.gcd m := Nat.dvd_of_mem_divisors ha.1
    have h2 : a₂ ∣ r.gcd n := Nat.dvd_of_mem_divisors ha.2
    have h3 : b₁ ∣ r.gcd m := Nat.dvd_of_mem_divisors hb.1
    have h4 : b₂ ∣ r.gcd n := Nat.dvd_of_mem_divisors hb.2
    have ha1_dvd : a₁ ∣ b₁ :=
      ((hgcd_cop.coprime_dvd_left h1).coprime_dvd_right h4).dvd_of_dvd_mul_right ⟨a₂, heq.symm⟩
    have hb1_dvd : b₁ ∣ a₁ :=
      ((hgcd_cop.coprime_dvd_left h3).coprime_dvd_right h2).dvd_of_dvd_mul_right ⟨b₂, heq⟩
    have heq1 : a₁ = b₁ := Nat.dvd_antisymm ha1_dvd hb1_dvd
    have ha1_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha.1
    have heq2 : a₂ = b₂ := Nat.eq_of_mul_eq_mul_left ha1_pos (heq1 ▸ heq)
    exact Prod.ext heq1 heq2
  · intro d hd
    have hdmul : d ∣ r.gcd m * r.gcd n := Nat.dvd_of_mem_divisors hd
    have hne : r.gcd m * r.gcd n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hrm_ne : r.gcd m ≠ 0 := left_ne_zero_of_mul hne
    have hrn_ne : r.gcd n ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdmul
    refine ⟨(d₁, d₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd₁, hrm_ne⟩, Nat.mem_divisors.mpr ⟨hd₂, hrn_ne⟩⟩, rfl⟩
  · intro ⟨d₁, d₂⟩ _
    rfl

/-- Coprime multiplicativity of the classical level-one Hecke operators `TauCeti.heckeTLevelOne`
on modular forms of weight $k$, matching `HeckeRing.GL2.heckeT_mul_of_coprime`. -/
theorem heckeTLevelOne_mul_of_coprime (k : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) :
    heckeTLevelOne k m (heckeTLevelOne k n f) = heckeTLevelOne k (m * n) f := by
  have hper : (1 : ℝ) ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range.strictPeriods :=
    one_mem_strictPeriods_SL
  rw [← ModularForm.qExpansion_inj (h := 1) zero_lt_one hper]
  ext r
  exact qExpansion_coeff_heckeTLevelOne_comp_coprime k hcop f r

/-- Coprime commutativity of the classical level-one Hecke operators `TauCeti.heckeTLevelOne`. -/
theorem heckeTLevelOne_comm_of_coprime (k : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) :
    heckeTLevelOne k m (heckeTLevelOne k n f) = heckeTLevelOne k n (heckeTLevelOne k m f) := by
  rw [heckeTLevelOne_mul_of_coprime k m n hcop f, heckeTLevelOne_mul_of_coprime k n m hcop.symm f]
  have hper : (1 : ℝ) ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range.strictPeriods :=
    one_mem_strictPeriods_SL
  rw [← ModularForm.qExpansion_inj (h := 1) zero_lt_one hper]
  ext r
  simp only [qExpansion_coeff_heckeTLevelOne, mul_comm m n]

/-- Coprime multiplicativity of level-one Hecke operators restricted to cusp forms. -/
theorem heckeTCuspLevelOne_mul_of_coprime (k : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (f : CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) :
    heckeTCuspLevelOne k m (heckeTCuspLevelOne k n f) = heckeTCuspLevelOne k (m * n) f := by
  apply CuspForm.ext
  intro τ
  have h := congrArg
    (fun g : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k ↦ (g : ℍ → ℂ) τ)
    (heckeTLevelOne_mul_of_coprime k m n hcop
      (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k))
  simp only [heckeTLevelOne_coe_cuspForm] at h
  exact h

/-- At a prime $p$, the $\mathrm{GL}_2$ integral Hecke operator sum collapses to the single
diagonal double-coset basis element `diagElem ![1, p]`. -/
theorem gl2DoubleCoset_heckeSum_prime (p : ℕ) (hp : p.Prime) :
    (∑ a ∈ p.divisors,
        if 0 < a ∧ 0 < p / a ∧ a ∣ p / a then diagElem ![a, p / a] else 0) =
      diagElem ![1, p] := by
  have hsum : (∑ a ∈ p.divisors,
      if 0 < a ∧ 0 < p / a ∧ a ∣ p / a then diagElem ![a, p / a] else 0) = heckeT p := by
    rw [heckeT_def]
    exact Finset.sum_congr rfl fun a _ ↦ (heckeTDiag_def a (p / a)).symm
  rw [hsum, heckeT_prime p hp, heckeTDiag_eq_diagElem hp.pos (one_dvd p)]

/-- Coprime multiplicativity of the $\mathrm{GL}_2$ integral Hecke operator sums in
`IntegralHeckeRing 2`, directly paralleling `heckeTLevelOne_mul_of_coprime`. -/
theorem gl2DoubleCoset_heckeSum_mul_of_coprime (m n : ℕ) (hcop : m.Coprime n) :
    (∑ a ∈ m.divisors,
        if 0 < a ∧ 0 < m / a ∧ a ∣ m / a then diagElem ![a, m / a] else 0) *
      (∑ b ∈ n.divisors,
        if 0 < b ∧ 0 < n / b ∧ b ∣ n / b then diagElem ![b, n / b] else 0) =
    ∑ c ∈ (m * n).divisors,
      if 0 < c ∧ 0 < (m * n) / c ∧ c ∣ (m * n) / c then diagElem ![c, (m * n) / c] else 0 := by
  have hconv : ∀ k : ℕ, (∑ a ∈ k.divisors,
      if 0 < a ∧ 0 < k / a ∧ a ∣ k / a then diagElem ![a, k / a] else 0) = heckeT k := fun k ↦ by
    rw [heckeT_def]
    exact Finset.sum_congr rfl fun a _ ↦ (heckeTDiag_def a (k / a)).symm
  rw [hconv m, hconv n, hconv (m * n)]
  exact heckeT_mul_of_coprime m n hcop

/-- Combined $\mathrm{GL}_2$ coset and level-one Hecke operator compatibility theorem:
(1) `heckeSlashLevelOne` decomposes explicitly via `upperTriRep` and `scaleRep` over
`n.divisorsAntidiagonal`;
(2) for coprime positive indices $m, n$, `heckeTLevelOne k m ∘ heckeTLevelOne k n =
heckeTLevelOne k (m * n)`. -/
theorem gl2HeckeCoset_levelOneHeckeT_compat (k : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) :
    heckeSlashLevelOne k n f =
        ∑ p ∈ n.divisorsAntidiagonal,
          ∑ b : Fin p.2, (f : ℍ → ℂ) ∣[k] (upperTriRep p.2 b * scaleRep p.1) ∧
      heckeTLevelOne k m (heckeTLevelOne k n f) = heckeTLevelOne k (m * n) f :=
  ⟨heckeSlashLevelOne_eq_sum_upperTriRep_scaleRep k n f,
    heckeTLevelOne_mul_of_coprime k m n hcop f⟩

end GL2LevelOneCompatibility

/-! ### 4. Gelfand Anti-Involutions and Commutativity of Spherical Hecke Convolution -/

section SphericalHeckeGelfand

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])

/-- A map $\sigma : G(F) \to G(F)$ is a Gelfand anti-involution for $(G(F), K_G)$ if it is an
anti-multiplicative, measure-preserving involution of $G(F)$ (with respect to the normalized
hyperspecial Haar measure) that fixes every bi-$K_G$-invariant complex function. -/
@[expose] def IsGelfandAntiInvolution (σ : LocalPoints F G → LocalPoints F G) : Prop :=
  (∀ x y : LocalPoints F G, σ (x * y) = σ y * σ x) ∧
  (∀ x : LocalPoints F G, σ (σ x) = x) ∧
  @MeasurePreserving _ _ (borel _) (borel _) σ
    (hyperspecialHaarMeasure F G) (hyperspecialHaarMeasure F G) ∧
  (∀ f : LocalPoints F G → ℂ, IsBiHyperspecialInvariant F G f →
    ∀ g : LocalPoints F G, f (σ g) = f g)

/-- Defining formula for `IsGelfandAntiInvolution`. -/
theorem isGelfandAntiInvolution_def (σ : LocalPoints F G → LocalPoints F G) :
    IsGelfandAntiInvolution F G σ =
      ((∀ x y : LocalPoints F G, σ (x * y) = σ y * σ x) ∧
       (∀ x : LocalPoints F G, σ (σ x) = x) ∧
       @MeasurePreserving _ _ (borel _) (borel _) σ
         (hyperspecialHaarMeasure F G) (hyperspecialHaarMeasure F G) ∧
       (∀ f : LocalPoints F G → ℂ, IsBiHyperspecialInvariant F G f →
         ∀ g : LocalPoints F G, f (σ g) = f g)) := rfl

/-- Characterization of `IsGelfandAntiInvolution`. -/
@[grind =] lemma isGelfandAntiInvolution_iff (σ : LocalPoints F G → LocalPoints F G) :
    IsGelfandAntiInvolution F G σ ↔
      (∀ x y : LocalPoints F G, σ (x * y) = σ y * σ x) ∧
      (∀ x : LocalPoints F G, σ (σ x) = x) ∧
      @MeasurePreserving _ _ (borel _) (borel _) σ
        (hyperspecialHaarMeasure F G) (hyperspecialHaarMeasure F G) ∧
      (∀ f : LocalPoints F G → ℂ, IsBiHyperspecialInvariant F G f →
        ∀ g : LocalPoints F G, f (σ g) = f g) := Iff.rfl

variable {F G}

/-- Anti-multiplicativity of a Gelfand anti-involution. -/
theorem IsGelfandAntiInvolution.antiMul {σ : LocalPoints F G → LocalPoints F G}
    (hσ : IsGelfandAntiInvolution F G σ) (x y : LocalPoints F G) :
    σ (x * y) = σ y * σ x := hσ.1 x y

/-- Involutivity of a Gelfand anti-involution. -/
theorem IsGelfandAntiInvolution.involutive {σ : LocalPoints F G → LocalPoints F G}
    (hσ : IsGelfandAntiInvolution F G σ) (x : LocalPoints F G) :
    σ (σ x) = x := hσ.2.1 x

/-- Measure-preservation of a Gelfand anti-involution with respect to `hyperspecialHaarMeasure`. -/
theorem IsGelfandAntiInvolution.measurePreserving {σ : LocalPoints F G → LocalPoints F G}
    (hσ : IsGelfandAntiInvolution F G σ) :
    @MeasurePreserving _ _ (borel _) (borel _) σ
      (hyperspecialHaarMeasure F G) (hyperspecialHaarMeasure F G) := hσ.2.2.1

/-- Preservation of bi-$K_G$-invariant functions by a Gelfand anti-involution. -/
theorem IsGelfandAntiInvolution.preserves_biInvariant {σ : LocalPoints F G → LocalPoints F G}
    (hσ : IsGelfandAntiInvolution F G σ) {f : LocalPoints F G → ℂ}
    (hf : IsBiHyperspecialInvariant F G f) (g : LocalPoints F G) :
    f (σ g) = f g := hσ.2.2.2 f hf g

/-- Every Gelfand anti-involution fixes the identity element $1 \in G(F)$. -/
theorem IsGelfandAntiInvolution.map_one {σ : LocalPoints F G → LocalPoints F G}
    (hσ : IsGelfandAntiInvolution F G σ) : σ 1 = 1 := by
  have h := hσ.antiMul 1 1
  rw [mul_one] at h
  exact mul_left_cancel (a := σ 1) (by rw [mul_one]; exact h.symm)

/-- Every Gelfand anti-involution commutes with group inversion. -/
theorem IsGelfandAntiInvolution.map_inv {σ : LocalPoints F G → LocalPoints F G}
    (hσ : IsGelfandAntiInvolution F G σ) (x : LocalPoints F G) :
    σ x⁻¹ = (σ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← hσ.antiMul, inv_mul_cancel, hσ.map_one]

/-- On a cocommutative group scheme (e.g. a split torus), the identity map is a Gelfand
anti-involution. -/
theorem isGelfandAntiInvolution_id_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj] :
    IsGelfandAntiInvolution F G id := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  refine ⟨fun x y ↦ mul_comm x y, fun _ ↦ rfl, MeasurePreserving.id _, fun _ _ _ ↦ rfl⟩

/-- Gelfand's trick for unimodular locally compact groups: the existence of a Gelfand
anti-involution implies commutativity of `AutomorphicForm.sphericalHeckeConv` on
`IsSphericalHeckeFun`. -/
theorem sphericalHeckeConv_comm_of_isGelfandAntiInvolution
    (hR : @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
      (hyperspecialHaarMeasure F G))
    {σ : LocalPoints F G → LocalPoints F G} (hσ : IsGelfandAntiInvolution F G σ)
    {f₁ f₂ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂) :
    sphericalHeckeConv F G f₁ f₂ = sphericalHeckeConv F G f₂ f₁ := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  have _ := hR
  have _ : Measure.IsInvInvariant (hyperspecialHaarMeasure F G) :=
    isInvInvariant_hyperspecialHaarMeasure_of_isMulRightInvariant (F := F) (G := G)
  have hconv := isSphericalHeckeFun_sphericalHeckeConv h₁ h₂
  let e : LocalPoints F G ≃ᵐ LocalPoints F G :=
    { toFun := σ
      invFun := σ
      left_inv := hσ.involutive
      right_inv := hσ.involutive
      measurable_toFun := hσ.measurePreserving.measurable
      measurable_invFun := hσ.measurePreserving.measurable }
  ext g
  calc
    sphericalHeckeConv F G f₁ f₂ g
      = sphericalHeckeConv F G f₁ f₂ (σ g) := (hσ.preserves_biInvariant hconv.2 g).symm
    _ = ∫ y, f₁ y * f₂ (y⁻¹ * σ g) ∂(hyperspecialHaarMeasure F G) :=
        sphericalHeckeConv_apply F G f₁ f₂ (σ g)
    _ = ∫ y, f₁ (σ y) * f₂ (g * (σ y)⁻¹) ∂(hyperspecialHaarMeasure F G) := by
        congr 1; funext y
        rw [← hσ.preserves_biInvariant h₁.2 y, ← hσ.preserves_biInvariant h₂.2 (y⁻¹ * σ g),
          hσ.antiMul, hσ.involutive, hσ.map_inv]
    _ = ∫ u, f₁ u * f₂ (g * u⁻¹) ∂(hyperspecialHaarMeasure F G) :=
        MeasurePreserving.integral_comp' (f := e) hσ.measurePreserving
          (fun u ↦ f₁ u * f₂ (g * u⁻¹))
    _ = ∫ u, f₁ u⁻¹ * f₂ (g * u) ∂(hyperspecialHaarMeasure F G) := by
        rw [← integral_inv_eq_self (fun u ↦ f₁ u * f₂ (g * u⁻¹)) (hyperspecialHaarMeasure F G)]
        congr 1; funext u; rw [inv_inv]
    _ = ∫ v, f₁ (g⁻¹ * v)⁻¹ * f₂ (g * (g⁻¹ * v)) ∂(hyperspecialHaarMeasure F G) :=
        (integral_mul_left_eq_self (fun u ↦ f₁ u⁻¹ * f₂ (g * u)) g⁻¹).symm
    _ = ∫ v, f₂ v * f₁ (v⁻¹ * g) ∂(hyperspecialHaarMeasure F G) := by
        congr 1; funext v
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, mul_comm]
    _ = sphericalHeckeConv F G f₂ f₁ g := (sphericalHeckeConv_apply F G f₂ f₁ g).symm

/-- Combined commutativity and associativity of `AutomorphicForm.sphericalHeckeConv` for
unimodular group schemes admitting a Gelfand anti-involution. -/
theorem sphericalHeckeConv_comm_assoc
    (hR : @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
      (hyperspecialHaarMeasure F G))
    {σ : LocalPoints F G → LocalPoints F G} (hσ : IsGelfandAntiInvolution F G σ)
    {f₁ f₂ f₃ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂)
    (h₃ : IsSphericalHeckeFun F G f₃) :
    sphericalHeckeConv F G f₁ f₂ = sphericalHeckeConv F G f₂ f₁ ∧
      sphericalHeckeConv F G (sphericalHeckeConv F G f₁ f₂) f₃ =
        sphericalHeckeConv F G f₁ (sphericalHeckeConv F G f₂ f₃) :=
  ⟨sphericalHeckeConv_comm_of_isGelfandAntiInvolution hR hσ h₁ h₂,
    sphericalHeckeConv_assoc h₁ h₂ h₃⟩

/-- Lifted commutativity and associativity of multiplication in
`AutomorphicForm.SphericalHeckeAlgebra F G` under unimodularity and a Gelfand anti-involution. -/
theorem sphericalHeckeAlgebra_mul_comm_assoc
    (hR : @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
      (hyperspecialHaarMeasure F G))
    {σ : LocalPoints F G → LocalPoints F G} (hσ : IsGelfandAntiInvolution F G σ)
    (f g h : SphericalHeckeAlgebra F G) :
    f * g = g * f ∧ (f * g) * h = f * (g * h) := by
  have hca := sphericalHeckeConv_comm_assoc hR hσ f.isSphericalHeckeFun
    g.isSphericalHeckeFun h.isSphericalHeckeFun
  exact ⟨DFunLike.ext' hca.1, DFunLike.ext' hca.2⟩

/-- On any cocommutative group scheme, the normalized hyperspecial Haar measure is automatically
right-invariant. -/
theorem isMulRightInvariant_hyperspecialHaarMeasure_of_isCocomm
    [Coalgebra.IsCocomm 𝒪[F] G.obj] :
    @Measure.IsMulRightInvariant (LocalPoints F G) (borel _) _
      (hyperspecialHaarMeasure F G) := by
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure F G) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts F G)
  exact ⟨fun g ↦ by
    have hfun : (fun x : LocalPoints F G ↦ x * g) = (fun x : LocalPoints F G ↦ g * x) :=
      funext fun x ↦ mul_comm x g
    rw [hfun, map_mul_left_eq_self]⟩

/-- Unconditional commutativity and associativity of `AutomorphicForm.sphericalHeckeConv` on
cocommutative group schemes (such as split tori). -/
theorem sphericalHeckeConv_comm_assoc_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    {f₁ f₂ f₃ : LocalPoints F G → ℂ}
    (h₁ : IsSphericalHeckeFun F G f₁) (h₂ : IsSphericalHeckeFun F G f₂)
    (h₃ : IsSphericalHeckeFun F G f₃) :
    sphericalHeckeConv F G f₁ f₂ = sphericalHeckeConv F G f₂ f₁ ∧
      sphericalHeckeConv F G (sphericalHeckeConv F G f₁ f₂) f₃ =
        sphericalHeckeConv F G f₁ (sphericalHeckeConv F G f₂ f₃) :=
  sphericalHeckeConv_comm_assoc
    (isMulRightInvariant_hyperspecialHaarMeasure_of_isCocomm (F := F) (G := G))
    (isGelfandAntiInvolution_id_of_isCocomm (F := F) (G := G)) h₁ h₂ h₃

/-- Unconditional commutativity and associativity of `AutomorphicForm.SphericalHeckeAlgebra F G`
for every cocommutative group scheme $G$ over $\mathcal{O}_F$. -/
theorem sphericalHeckeAlgebra_mul_comm_assoc_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (f g h : SphericalHeckeAlgebra F G) :
    f * g = g * f ∧ (f * g) * h = f * (g * h) :=
  sphericalHeckeAlgebra_mul_comm_assoc
    (isMulRightInvariant_hyperspecialHaarMeasure_of_isCocomm (F := F) (G := G))
    (isGelfandAntiInvolution_id_of_isCocomm (F := F) (G := G)) f g h

end SphericalHeckeGelfand

/-! ### 5. Concrete Positive and Negative Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Positive witness for `IsGelfandAntiInvolution` on the split torus $\mathbb{G}_m$ over
$\mathcal{O}_{\mathbb{Q}_3}$: the identity map is a Gelfand anti-involution. -/
theorem isGelfandAntiInvolution_id_splitTorusGm :
    IsGelfandAntiInvolution ℚ_[3] splitTorusGm id :=
  isGelfandAntiInvolution_id_of_isCocomm (F := ℚ_[3]) (G := splitTorusGm)

/-- Concrete commutativity and associativity witness on
`SphericalHeckeAlgebra ℚ_[3] splitTorusGm`. -/
theorem sphericalHeckeAlgebra_mul_comm_assoc_splitTorusGm
    (f g h : SphericalHeckeAlgebra ℚ_[3] splitTorusGm) :
    f * g = g * f ∧ (f * g) * h = f * (g * h) :=
  sphericalHeckeAlgebra_mul_comm_assoc_of_isCocomm f g h

/-- Negative witness for `IsGelfandAntiInvolution` on $\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$:
the constant map $x \mapsto 1$ fails involutivity at $-1 \ne 1$. -/
theorem not_isGelfandAntiInvolution_const_one_splitTorusGm :
    ¬ IsGelfandAntiInvolution ℚ_[3] splitTorusGm (fun _ ↦ 1) := by
  intro hσ
  let negOneInt : WithConv (splitTorusGm.obj →ₐ[𝒪[ℚ_[3]]] 𝒪[ℚ_[3]]) :=
    (SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := 𝒪[ℚ_[3]]) (σ := Fin 1)).symm
      (fun _ ↦ (-1 : 𝒪[ℚ_[3]]ˣ))
  let negOne : LocalPoints ℚ_[3] splitTorusGm :=
    integralPointsInclusion ℚ_[3] splitTorusGm negOneInt
  have hne : negOne ≠ 1 := fun heq ↦ by
    have hc := congrArg
      (fun p ↦ (SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := ℚ_[3]) p 0 : ℚ_[3])) heq
    rw [show negOne = integralPointsInclusion ℚ_[3] splitTorusGm negOneInt from rfl,
      integralPointsInclusion_def, SplitTorus.pointsMulEquiv_mapValue, map_one] at hc
    simp only [negOneInt, MulEquiv.apply_symm_apply, Pi.one_apply, Units.coe_map,
      Units.val_neg, Units.val_one] at hc
    norm_num at hc
  exact hne (hσ.involutive negOne).symm

/-- Positive concrete `GL_3` divisibility-chain witness: $(1, 2, 6)$ satisfies `IsDvdChain`. -/
theorem isDvdChain_one_two_six : IsDvdChain (![1, 2, 6] : Fin 3 → ℕ) := by
  rw [isDvdChain_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Negative concrete `GL_2` divisibility-chain witness: $(2, 3)$ does not satisfy `IsDvdChain`. -/
theorem not_isDvdChain_two_three : ¬ IsDvdChain (![2, 3] : Fin 2 → ℕ) := by
  intro h
  have hdvd : (![2, 3] : Fin 2 → ℕ) 0 ∣ (![2, 3] : Fin 2 → ℕ) 1 :=
    isDvdChain_iff.mp h (by decide)
  norm_num at hdvd

/-- Concrete separation witness for `GL_2` diagonal double cosets:
`diagCoset ![1, 2] ≠ diagCoset ![1, 3]`. -/
theorem diagCoset_one_two_ne_one_three :
    diagCoset (![1, 2] : Fin 2 → ℕ) ≠ diagCoset (![1, 3] : Fin 2 → ℕ) := by
  intro heq
  have h12 : IsDvdChain (![1, 2] : Fin 2 → ℕ) := by
    rw [isDvdChain_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have h13 : IsDvdChain (![1, 3] : Fin 2 → ℕ) := by
    rw [isDvdChain_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hpos12 : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> simp
  have hpos13 : ∀ i : Fin 2, 0 < (![1, 3] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> simp
  have hvec := eq_of_diagCoset_eq hpos12 hpos13 h12 h13 heq
  have h1 := congrFun hvec 1
  norm_num at h1

/-- Concrete upper-triangular cardinality witness for $\mathrm{GL}_3$:
`UpperTriEntries 3 ![1, 2, 6]` has cardinality $36 = 2 \cdot 6 \cdot 3$. -/
theorem card_upperTriEntries_one_two_six :
    Fintype.card (UpperTriEntries 3 ![1, 2, 6]) = 36 := by
  rw [glnDoubleCoset_card_upperTriEntries]
  decide

/-- Concrete `GL_2` upper-triangular cardinality witness:
`UpperTriEntries 2 ![1, p]` has cardinality $p$. -/
theorem card_upperTriEntries_one_nat (p : ℕ) :
    Fintype.card (UpperTriEntries 2 ![1, p]) = p := by
  rw [glnDoubleCoset_card_upperTriEntries_two]
  simp

end ConcreteWitnesses

end PaperLib.NumberTheory.LevelOnePeriodTauInterop
