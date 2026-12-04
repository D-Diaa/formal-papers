module

public import PaperLib.Algebra.Group.SouleSerreClass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minkowski Principal Congruence Kernels and Finite-Subgroup Torsion Bounds over $\mathcal{O}_F$

Following H. Minkowski (*J. Reine Angew. Math.* **101** (1887), 196–202), I. Schur (*Sitzungsber.
Preuss. Akad. Wiss.* (1905), 406–432), J.-P. Serre (*Bounds for the orders of the finite subgroups
of $G(k)$*, 2007), and C. Soulé (*Invent. Math.* **55** (1979), 251–295; *J. Reine Angew. Math.*
**517** (1999), 199–209), this module establishes unconditional torsion-freeness of odd principal
congruence kernels and explicit finite-subgroup and $\ell$-primary torsion caps on
$\mathrm{GL}_N(\mathcal{O}_F)$ over the ring of integers $\mathcal{O}_F$ of any number field $F$:

1. **Principal congruence homomorphisms and quotient norms**: `congruenceMap`, `congruenceKer`,
   `natScaleIdeal` ($(q) = (q : \mathcal{O}_F) \cdot \top$), exact quotient cardinality
   $|\mathcal{O}_F / (q \mathcal{O}_F)| = q^{[F:\mathbb{Q}]}$, and upper bounds on
   $|\mathrm{GL}_N(\mathcal{O}_F / I)|$ and subgroup index.
2. **Faithful $\mathbb{Z}$-restriction representation and mod-$q \mathcal{O}_F$ torsion-freeness**:
   `intBasis`, `vecBasis`, `intMatHom`, `intRestrictHom`, unconditional torsion-freeness of
   `congruenceKer F N (natScaleIdeal F q)` (including `(3 : 𝓞 F) • ⊤`) for all odd primes
   $q \ge 3$, and dyadic sharpness via `negOneGL` at $q = 2$.
3. **Unramified odd prime ideal congruence kernels**: `eq_one_of_mem_congruenceKer_primeIdeal`
   proving torsion-freeness of
   $\ker(\mathrm{GL}_N(\mathcal{O}_F) \to \mathrm{GL}_N(\mathcal{O}_F / \mathfrak{q}))$ whenever
   $\mathfrak{q}$ is an odd prime ideal unramified over $q \ge 3$ ($q \notin \mathfrak{q}^2$).
4. **Finite-subgroup order, $\ell$-primary torsion, cyclotomic threshold, and Soulé Serre class**:
   `natCard_finiteSubgroup_le_three_pow`, `primePart`, `primePart_card_dvd_and_le`,
   `coprime_natCard_finiteSubgroup_of_gt`, `isInSouleSerreClass_of_natCard_annihilator`,
   `natCard_finiteSubgroup_le_exp`, and exact threshold sharpness via `hexSubgroup` at $\ell = 3$.

## Main declarations

* `congruenceMap`, `congruenceKer`, `natScaleIdeal`, `intRestrictHom`: congruence reductions and
  faithful $\mathbb{Z}$-linear restriction of $\mathrm{GL}_N(\mathcal{O}_F)$.
* `eq_one_of_mem_congruenceKer_oddPrime`, `eq_one_of_isOfFinOrder_mem_congruenceKer_three`,
  `eq_one_of_mem_congruenceKer_primeIdeal`: odd congruence-kernel and unramified prime-ideal
  torsion-freeness on $\mathrm{GL}_N(\mathcal{O}_F)$.
* `natCard_finiteSubgroup_le_three_pow`, `coprime_natCard_finiteSubgroup_of_gt`,
  `isUnit_natCard_padicInt_of_gt`, `isInSouleSerreClass_of_natCard_annihilator`,
  `natCard_finiteSubgroup_le_exp`: explicit finite-subgroup order, $\ell$-adic unit, Serre-class,
  and discriminant bounds.
-/

public section

noncomputable section

open IsDedekindDomain Matrix Module NumberField Polynomial
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open scoped BigOperators Matrix NumberField Pointwise

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap

universe u

/-! ### 1. Principal Congruence Subgroups and Quotient Cardinalities over $\mathcal{O}_F$ -/

/-- Principal congruence reduction homomorphism
$\mathrm{GL}_N(\mathcal{O}_F) \to \mathrm{GL}_N(\mathcal{O}_F / I)$ modulo an ideal
$I \trianglelefteq \mathcal{O}_F$. -/
@[expose]
def congruenceMap (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F)) :
    GL (Fin N) (𝓞 F) →* GL (Fin N) (𝓞 F ⧸ I) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)

/-- Principal congruence subgroup $\Gamma_N(I) = \ker(\mathrm{GL}_N(\mathcal{O}_F) \to
\mathrm{GL}_N(\mathcal{O}_F / I))$ of level $I \trianglelefteq \mathcal{O}_F$. -/
@[expose]
def congruenceKer (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F)) :
    Subgroup (GL (Fin N) (𝓞 F)) :=
  (congruenceMap F N I).ker

/-- Principal scalar ideal $(q) = (q : \mathcal{O}_F) \cdot \top \trianglelefteq \mathcal{O}_F$
generated by a natural number $q \in \mathbb{N}$. -/
@[expose]
def natScaleIdeal (F : Type u) [Field F] (q : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(q : 𝓞 F)}

/-- Definitional unfolding of `congruenceMap`. -/
theorem congruenceMap_def (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F)) :
    congruenceMap F N I = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) :=
  rfl

/-- Definitional unfolding of `congruenceKer`. -/
theorem congruenceKer_def (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F)) :
    congruenceKer F N I = (congruenceMap F N I).ker :=
  rfl

/-- Definitional unfolding of `natScaleIdeal`. -/
theorem natScaleIdeal_def (F : Type u) [Field F] (q : ℕ) :
    natScaleIdeal F q = Ideal.span {(q : 𝓞 F)} :=
  rfl

/-- Entrywise evaluation of `congruenceMap F N I` on a general linear matrix. -/
@[scoped simp]
theorem congruenceMap_val_apply (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F))
    (g : GL (Fin N) (𝓞 F)) (i j : Fin N) :
    (congruenceMap F N I g).val i j = Ideal.Quotient.mk I (g.val i j) :=
  rfl

/-- Pointwise ring-of-integers scaling `(q : 𝓞 F) • (⊤ : Ideal (𝓞 F))` coincides with
`natScaleIdeal F q`. -/
@[scoped simp]
theorem coe_smul_top_eq_natScaleIdeal (F : Type u) [Field F] (q : ℕ) :
    (q : 𝓞 F) • (⊤ : Ideal (𝓞 F)) = natScaleIdeal F q := by
  apply le_antisymm
  · rintro x hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩
  · rw [natScaleIdeal, Submodule.span_singleton_le_iff_mem]
    have hmem := Submodule.smul_mem_pointwise_smul (1 : 𝓞 F) (q : 𝓞 F) (⊤ : Ideal (𝓞 F))
      Submodule.mem_top
    simpa using hmem

/-- Membership in `congruenceKer F N I` holds if and only if every entry of `g.val - 1` lies in
the ideal `I`. -/
theorem mem_congruenceKer_iff (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F))
    (g : GL (Fin N) (𝓞 F)) :
    g ∈ congruenceKer F N I ↔ ∀ i j : Fin N, (g.val - 1) i j ∈ I := by
  rw [congruenceKer, MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hone : (1 : GL (Fin N) (𝓞 F ⧸ I)).val i j =
      Ideal.Quotient.mk I ((1 : Matrix (Fin N) (Fin N) (𝓞 F)) i j) := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  rw [congruenceMap_val_apply, hone, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- Membership in `congruenceKer F N (natScaleIdeal F q)` holds if and only if
`g.val - 1 = q • C` for some integral matrix `C`. -/
theorem mem_congruenceKer_natScaleIdeal_iff (F : Type u) [Field F] (N q : ℕ)
    (g : GL (Fin N) (𝓞 F)) :
    g ∈ congruenceKer F N (natScaleIdeal F q) ↔
      ∃ C : Matrix (Fin N) (Fin N) (𝓞 F), g.val - 1 = q • C := by
  rw [mem_congruenceKer_iff, natScaleIdeal]
  constructor
  · intro h
    have hex : ∀ i j : Fin N, ∃ c : 𝓞 F, (g.val - 1) i j = (q : 𝓞 F) * c :=
      fun i j ↦ Ideal.mem_span_singleton.mp (h i j)
    refine ⟨Matrix.of fun i j ↦ (hex i j).choose, Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul]
    exact (hex i j).choose_spec
  · rintro ⟨C, hC⟩ i j
    refine Ideal.mem_span_singleton.mpr ⟨C i j, ?_⟩
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) (𝓞 F) ↦ M i j) hC
    simpa [nsmul_eq_mul] using hij

/-- Every principal congruence subgroup `congruenceKer F N I` is normal in `GL (Fin N) (𝓞 F)`. -/
scoped instance instNormalCongruenceKer (F : Type u) [Field F] (N : ℕ) (I : Ideal (𝓞 F)) :
    (congruenceKer F N I).Normal :=
  MonoidHom.normal_ker (congruenceMap F N I)

/-- Absolute ideal norm of `natScaleIdeal F q` over any number field $F$ equals
$q^{[F : \mathbb{Q}]}$. -/
@[scoped simp]
theorem absNorm_natScaleIdeal (F : Type u) [Field F] [NumberField F] (q : ℕ) :
    Ideal.absNorm (natScaleIdeal F q) = q ^ Module.finrank ℚ F := by
  rw [natScaleIdeal, Ideal.absNorm_span_singleton]
  have hcast : (q : 𝓞 F) = algebraMap ℤ (𝓞 F) (q : ℤ) := by simp
  rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank F, Int.natAbs_pow,
    Int.natAbs_natCast]

/-- For every $1 \le q$, the quotient ring $\mathcal{O}_F / (q \mathcal{O}_F)$ is finite of exact
cardinality $q^{[F : \mathbb{Q}]}$. -/
theorem natCard_quotient_natScaleIdeal (F : Type u) [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) :
    Finite (𝓞 F ⧸ natScaleIdeal F q) ∧
      Nat.card (𝓞 F ⧸ natScaleIdeal F q) = q ^ Module.finrank ℚ F := by
  have hcard : Nat.card (𝓞 F ⧸ natScaleIdeal F q) = q ^ Module.finrank ℚ F := by
    rw [← Ideal.absNorm_eq_natCard, absNorm_natScaleIdeal]
  have hpos : 0 < q ^ Module.finrank ℚ F := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hfin : Finite (𝓞 F ⧸ natScaleIdeal F q) :=
    Nat.finite_of_card_ne_zero (hcard ▸ hpos.ne')
  exact ⟨hfin, hcard⟩

/-- For every nonzero ideal $I \trianglelefteq \mathcal{O}_F$, $\mathrm{GL}_N(\mathcal{O}_F / I)$
is finite of cardinality at most $(\mathrm{N}(I))^{N^2}$. -/
theorem natCard_gl_quotient_le_absNorm (F : Type u) [Field F] [NumberField F] (N : ℕ)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    Finite (GL (Fin N) (𝓞 F ⧸ I)) ∧
      Nat.card (GL (Fin N) (𝓞 F ⧸ I)) ≤ (Ideal.absNorm I) ^ (N ^ 2) := by
  have hnorm_pos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hq_card : Nat.card (𝓞 F ⧸ I) = Ideal.absNorm I := (Ideal.absNorm_eq_natCard I).symm
  have hq_fin : Finite (𝓞 F ⧸ I) := Nat.finite_of_card_ne_zero (hq_card ▸ hnorm_pos.ne')
  have hmat_fin : Finite (Matrix (Fin N) (Fin N) (𝓞 F ⧸ I)) := inferInstance
  have hgl_fin : Finite (GL (Fin N) (𝓞 F ⧸ I)) := Finite.of_injective Units.val Units.val_injective
  refine ⟨hgl_fin, ?_⟩
  calc Nat.card (GL (Fin N) (𝓞 F ⧸ I))
      ≤ Nat.card (Matrix (Fin N) (Fin N) (𝓞 F ⧸ I)) :=
        Nat.card_le_card_of_injective Units.val Units.val_injective
    _ = (Ideal.absNorm I) ^ (N ^ 2) := by
        let e : Matrix (Fin N) (Fin N) (𝓞 F ⧸ I) ≃ (Fin N × Fin N → (𝓞 F ⧸ I)) :=
          Matrix.of.symm.trans (Equiv.curry (Fin N) (Fin N) (𝓞 F ⧸ I)).symm
        rw [Nat.card_congr e, Nat.card_fun, hq_card, Nat.card_prod,
          Nat.card_eq_fintype_card, Fintype.card_fin, sq]

/-- For every $1 \le q$, $\mathrm{GL}_N(\mathcal{O}_F / q \mathcal{O}_F)$ is finite of cardinality
at most $q^{[F : \mathbb{Q}] \cdot N^2}$. -/
theorem natCard_gl_quotient_natScaleIdeal_le (F : Type u) [Field F] [NumberField F] (N : ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    Finite (GL (Fin N) (𝓞 F ⧸ natScaleIdeal F q)) ∧
      Nat.card (GL (Fin N) (𝓞 F ⧸ natScaleIdeal F q)) ≤
        q ^ (Module.finrank ℚ F * N ^ 2) := by
  have hne : natScaleIdeal F q ≠ ⊥ := by
    rw [natScaleIdeal, Submodule.ne_bot_iff]
    refine ⟨(q : 𝓞 F), Ideal.mem_span_singleton_self _, ?_⟩
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hfin, hle⟩ := natCard_gl_quotient_le_absNorm F N hne
  rw [absNorm_natScaleIdeal, ← pow_mul] at hle
  exact ⟨hfin, hle⟩

/-- Subgroup index of `congruenceKer F N (natScaleIdeal F q)` in `GL (Fin N) (𝓞 F)` is at most
$q^{[F : \mathbb{Q}] \cdot N^2}$ whenever $1 \le q$. -/
theorem index_congruenceKer_natScaleIdeal_le (F : Type u) [Field F] [NumberField F] (N : ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    (congruenceKer F N (natScaleIdeal F q)).index ≤
      q ^ (Module.finrank ℚ F * N ^ 2) := by
  obtain ⟨_, hle⟩ := natCard_gl_quotient_natScaleIdeal_le F N hq
  rw [Subgroup.index_eq_card]
  have hinj : Function.Injective
      (QuotientGroup.kerLift (congruenceMap F N (natScaleIdeal F q))) :=
    QuotientGroup.kerLift_injective (congruenceMap F N (natScaleIdeal F q))
  exact (Nat.card_le_card_of_injective _ hinj).trans hle

/-! ### 2. Faithful $\mathbb{Z}$-Restriction and Mod-$q \mathcal{O}_F$ Torsion-Freeness -/

/-- Canonical $\mathbb{Z}$-basis of $\mathcal{O}_F$ indexed by `Fin (Module.finrank ℚ F)`. -/
@[expose]
def intBasis (F : Type u) [Field F] [NumberField F] :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F) :=
  (RingOfIntegers.basis F).reindex
    (Fintype.equivFinOfCardEq
      ((Module.finrank_eq_card_basis (RingOfIntegers.basis F)).symm.trans
        (RingOfIntegers.rank F)))

/-- Canonical $\mathbb{Z}$-basis of `Fin N → 𝓞 F` indexed by `Fin (Module.finrank ℚ F * N)`. -/
@[expose]
def vecBasis (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    Module.Basis (Fin (Module.finrank ℚ F * N)) ℤ (Fin N → 𝓞 F) :=
  (Pi.basis fun _ : Fin N ↦ intBasis F).reindex
    ((Equiv.sigmaEquivProd (Fin N) (Fin (Module.finrank ℚ F))).trans
      ((Equiv.prodComm (Fin N) (Fin (Module.finrank ℚ F))).trans finProdFinEquiv))

/-- Faithful restriction-of-scalars ring homomorphism
$M_N(\mathcal{O}_F) \to M_{[F:\mathbb{Q}] N}(\mathbb{Z})$ in the basis `vecBasis F N`. -/
@[expose]
def intMatHom (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    Matrix (Fin N) (Fin N) (𝓞 F) →+*
      Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℤ where
  toFun A := LinearMap.toMatrix (vecBasis F N) (vecBasis F N) (A.mulVecLin.restrictScalars ℤ)
  map_one' := by
    have hid : (1 : Matrix (Fin N) (Fin N) (𝓞 F)).mulVecLin.restrictScalars ℤ = LinearMap.id := by
      ext v i
      simp
    rw [hid, LinearMap.toMatrix_id]
  map_mul' A B := by
    have hmul : (A * B).mulVecLin.restrictScalars ℤ =
        (A.mulVecLin.restrictScalars ℤ).comp (B.mulVecLin.restrictScalars ℤ) := by
      ext v i
      simp
    rw [hmul, LinearMap.toMatrix_comp (vecBasis F N) (vecBasis F N) (vecBasis F N)]
  map_zero' := by
    have hzero : (0 : Matrix (Fin N) (Fin N) (𝓞 F)).mulVecLin.restrictScalars ℤ = 0 := by
      ext v i
      simp
    rw [hzero, map_zero]
  map_add' A B := by
    have hadd : (A + B).mulVecLin.restrictScalars ℤ =
        A.mulVecLin.restrictScalars ℤ + B.mulVecLin.restrictScalars ℤ := by
      ext v i
      simp
    rw [hadd, map_add]

/-- Faithful restriction-of-scalars group homomorphism
$\mathrm{GL}_N(\mathcal{O}_F) \to \mathrm{GL}_{[F:\mathbb{Q}] N}(\mathbb{Z})$. -/
@[expose]
def intRestrictHom (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    GL (Fin N) (𝓞 F) →* GL (Fin (Module.finrank ℚ F * N)) ℤ :=
  Units.map (intMatHom F N).toMonoidHom

/-- Coercion compatibility `(intRestrictHom F N g).val = intMatHom F N g.val`. -/
@[scoped simp]
theorem intRestrictHom_val (F : Type u) [Field F] [NumberField F] (N : ℕ)
    (g : GL (Fin N) (𝓞 F)) :
    (intRestrictHom F N g).val = intMatHom F N g.val :=
  rfl

/-- Injectivity of the integral matrix representation `intMatHom F N`. -/
theorem intMatHom_injective (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    Function.Injective (intMatHom F N) := by
  intro A B hAB
  have hlin : A.mulVecLin.restrictScalars ℤ = B.mulVecLin.restrictScalars ℤ :=
    (LinearMap.toMatrix (vecBasis F N) (vecBasis F N)).injective hAB
  ext i j
  have hcol := congrFun (LinearMap.congr_fun hlin (Pi.single j (1 : 𝓞 F))) i
  simpa using hcol

/-- Injectivity of the general linear restriction homomorphism `intRestrictHom F N`. -/
theorem intRestrictHom_injective (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    Function.Injective (intRestrictHom F N) := by
  intro g h hgh
  apply Units.ext
  exact intMatHom_injective F N (congrArg Units.val hgh)

private theorem modPrimeMat_intRestrict_eq_one_of_mem_ker (F : Type u) [Field F] [NumberField F]
    {N q : ℕ} {g : GL (Fin N) (𝓞 F)}
    (hg : g ∈ congruenceKer F N (natScaleIdeal F q)) :
    modPrimeMat q (intRestrictHom F N g).val = 1 := by
  obtain ⟨C, hC⟩ := (mem_congruenceKer_natScaleIdeal_iff F N q g).mp hg
  have hsub : (intRestrictHom F N g).val - 1 = q • intMatHom F N C := by
    rw [intRestrictHom_val, ← map_one (intMatHom F N), ← map_sub, hC, map_nsmul]
  ext a b
  have hab := congrArg (fun M : Matrix _ _ ℤ ↦ M a b) hsub
  simp only [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul] at hab
  have hcast : (((intRestrictHom F N g).val a b -
      (1 : Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℤ) a b : ℤ) :
      ZMod q) = 0 := by
    rw [hab]
    push_cast
    simp
  rw [Int.cast_sub, sub_eq_zero] at hcast
  by_cases heq : a = b
  · subst heq
    change ((intRestrictHom F N g).val a a : ZMod q) =
      (1 : Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) (ZMod q)) a a
    simpa using hcast
  · change ((intRestrictHom F N g).val a b : ZMod q) =
      (1 : Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) (ZMod q)) a b
    simpa [Matrix.one_apply_ne heq] using hcast

/-- **Minkowski's Principal Congruence Torsion-Freeness over $\mathcal{O}_F$**: for every number
field $F$, rank $N \in \mathbb{N}$, and odd rational prime $q \ne 2$, any element
$g \in \ker(\mathrm{GL}_N(\mathcal{O}_F) \to \mathrm{GL}_N(\mathcal{O}_F / q \mathcal{O}_F))$
satisfying $g^m = 1$ for some $m \ge 1$ equals $1$. -/
theorem eq_one_of_mem_congruenceKer_oddPrime (F : Type u) [Field F] [NumberField F]
    {N q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    {g : GL (Fin N) (𝓞 F)} (hg : g ∈ congruenceKer F N (natScaleIdeal F q))
    {m : ℕ} (hm : 1 ≤ m) (hpow : g ^ m = 1) :
    g = 1 := by
  have hq_three : 3 ≤ q := by
    have htwo := hq.two_le
    omega
  have htors : IsTorsionMat (intRestrictHom F N g).val := by
    refine ⟨m, hm, ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hpow, map_one, Units.val_one]
  have hmod : modPrimeMat q (intRestrictHom F N g).val = 1 :=
    modPrimeMat_intRestrict_eq_one_of_mem_ker F hg
  have hone_val : (intRestrictHom F N g).val = (intRestrictHom F N 1).val := by
    rw [map_one, Units.val_one]
    exact eq_one_of_modPrimeMat_eq_one hq hq_three htors hmod
  exact intRestrictHom_injective F N (Units.ext hone_val)

/-- Every finite-order element in the level-$3$ congruence kernel
`congruenceKer F N ((3 : 𝓞 F) • ⊤)` of $\mathrm{GL}_N(\mathcal{O}_F)$ is trivial. -/
theorem eq_one_of_isOfFinOrder_mem_congruenceKer_three (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {g : GL (Fin N) (𝓞 F)}
    (hg : g ∈ congruenceKer F N ((3 : 𝓞 F) • (⊤ : Ideal (𝓞 F)))) (hfin : IsOfFinOrder g) :
    g = 1 := by
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨m, hm, hpow⟩ := hfin
  have hg' : g ∈ congruenceKer F N (natScaleIdeal F 3) := by
    have h3 := coe_smul_top_eq_natScaleIdeal F (3 : ℕ)
    norm_num at h3
    rwa [h3] at hg
  exact eq_one_of_mem_congruenceKer_oddPrime F Nat.prime_three (by decide) hg' hm hpow

/-- Central involution $-I_N \in \mathrm{GL}_N(\mathcal{O}_F)$ witnessing dyadic torsion at
level $q = 2$. -/
@[expose]
def negOneGL (F : Type u) [Field F] (N : ℕ) : GL (Fin N) (𝓞 F) where
  val := -1
  inv := -1
  val_inv := by simp
  inv_val := by simp

/-- The central involution `negOneGL F N` belongs to the dyadic congruence kernel
`congruenceKer F N (natScaleIdeal F 2)` and has square equal to `1`. -/
theorem negOneGL_mem_congruenceKer_two (F : Type u) [Field F] (N : ℕ) :
    negOneGL F N ∈ congruenceKer F N (natScaleIdeal F 2) ∧
      negOneGL F N ^ 2 = 1 := by
  refine ⟨(mem_congruenceKer_natScaleIdeal_iff F N 2 (negOneGL F N)).mpr ⟨-1, ?_⟩, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [negOneGL, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, nsmul_eq_mul]
      ring
    · simp [negOneGL, Matrix.one_apply_ne hij]
  · apply Units.ext
    change ((-1 : Matrix (Fin N) (Fin N) (𝓞 F)) ^ 2) = 1
    simp

/-- Dyadic sharpness: for every $1 \le N$, `negOneGL F N ≠ 1`, showing that
`congruenceKer F N (natScaleIdeal F 2)` contains nontrivial $2$-torsion. -/
theorem negOneGL_ne_one (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    negOneGL F N ≠ 1 := by
  intro heq
  let i₀ : Fin N := ⟨0, hN⟩
  have hij := congrArg (fun u : GL (Fin N) (𝓞 F) ↦ (algebraMap (𝓞 F) F (u.val i₀ i₀))) heq
  simp only [negOneGL, Matrix.neg_apply, Matrix.one_apply_eq, Units.val_one, map_neg,
    map_one] at hij
  have h2 : (2 : F) = 0 := by linear_combination -hij
  exact two_ne_zero h2

/-! ### 3. Unramified Odd Prime Ideal Congruence-Kernel Torsion-Freeness -/

private theorem matrix_pow_mem_ideal_pow {R : Type*} [CommRing R] {N : ℕ}
    {D : Matrix (Fin N) (Fin N) R} {J : Ideal R} (hD : ∀ i j, D i j ∈ J) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ i j, (D ^ m) i j ∈ J ^ m
  | 0, hm, _, _ => absurd hm (by decide)
  | 1, _, i, j => by simpa using hD i j
  | m + 2, _, i, j => by
      have ih := matrix_pow_mem_ideal_pow hD (Nat.le_add_left 1 m)
      rw [pow_succ (D : Matrix (Fin N) (Fin N) R) (m + 1), pow_succ J (m + 1), Matrix.mul_apply]
      refine Submodule.sum_mem (J ^ (m + 1) * J) fun l _ ↦ ?_
      exact Ideal.mul_mem_mul (ih i l) (hD l j)

private theorem not_mem_next_pow_of_unramified_mul (F : Type u) [Field F] [NumberField F]
    {q k : ℕ} {𝔮 : Ideal (𝓞 F)} [h𝔮 : 𝔮.IsPrime]
    (hq_ne : (q : 𝓞 F) ≠ 0) (hq_mem : (q : 𝓞 F) ∈ 𝔮) (hunram : (q : 𝓞 F) ∉ 𝔮 ^ 2)
    {d : 𝓞 F} (hd_mem : d ∈ 𝔮 ^ k) (hd_not : d ∉ 𝔮 ^ (k + 1)) :
    (q : 𝓞 F) * d ∉ 𝔮 ^ (k + 2) := by
  intro hprod
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hq_mem
    exact hq_ne hq_mem
  have hprime : Prime 𝔮 := Ideal.prime_of_isPrime h𝔮_ne_bot h𝔮
  have hdvd_q : 𝔮 ∣ Ideal.span {(q : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hq_mem)
  obtain ⟨A, hA⟩ := hdvd_q
  have hnot_dvd_A : ¬ (𝔮 ∣ A) := by
    rintro ⟨A', rfl⟩
    apply hunram
    rw [← Submodule.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
    change 𝔮 ^ 2 ∣ Ideal.span {(q : 𝓞 F)}
    rw [hA, sq, ← mul_assoc]
    exact dvd_mul_right (𝔮 * 𝔮) A'
  have hdvd_d : 𝔮 ^ k ∣ Ideal.span {d} :=
    Ideal.dvd_iff_le.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hd_mem)
  obtain ⟨B, hB⟩ := hdvd_d
  have hdvd_prod : 𝔮 ^ (k + 2) ∣ Ideal.span {(q : 𝓞 F) * d} :=
    Ideal.dvd_iff_le.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hprod)
  rw [← Ideal.span_singleton_mul_span_singleton, hA, hB] at hdvd_prod
  have hmul_eq : (𝔮 * A) * (𝔮 ^ k * B) = (𝔮 * 𝔮 ^ k) * (A * B) := by
    simp only [mul_assoc, mul_left_comm A (𝔮 ^ k) B]
  rw [hmul_eq] at hdvd_prod
  have hlhs_eq : 𝔮 ^ (k + 2) = (𝔮 * 𝔮 ^ k) * 𝔮 := by
    rw [pow_succ, pow_succ', mul_assoc]
  rw [hlhs_eq] at hdvd_prod
  have hpow_ne : 𝔮 * 𝔮 ^ k ≠ 0 := mul_ne_zero h𝔮_ne_bot (pow_ne_zero k h𝔮_ne_bot)
  have hdvd_AB : 𝔮 ∣ A * B := (mul_dvd_mul_iff_left hpow_ne).mp hdvd_prod
  have hdvd_B : 𝔮 ∣ B := (hprime.dvd_or_dvd hdvd_AB).resolve_left hnot_dvd_A
  apply hd_not
  rw [← Submodule.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  change 𝔮 ^ (k + 1) ∣ Ideal.span {d}
  rw [hB, pow_succ]
  exact mul_dvd_mul_left (𝔮 ^ k) hdvd_B

private theorem coprime_ideal_pow_dvd_right (F : Type u) [Field F] [NumberField F]
    {𝔮 : Ideal (𝓞 F)} [h𝔮 : 𝔮.IsPrime] (h𝔮_ne_bot : 𝔮 ≠ ⊥)
    {I : Ideal (𝓞 F)} (hnot_dvd : ¬ (𝔮 ∣ I)) :
    ∀ {t : ℕ} {J : Ideal (𝓞 F)}, 𝔮 ^ t ∣ I * J → 𝔮 ^ t ∣ J
  | 0, _, _ => by simp
  | t + 1, J, hdvd => by
      have hprime : Prime 𝔮 := Ideal.prime_of_isPrime h𝔮_ne_bot h𝔮
      obtain ⟨C, hC⟩ := hdvd
      have hd1 : 𝔮 ∣ I * J :=
        dvd_trans (dvd_pow_self 𝔮 (Nat.succ_ne_zero t)) ⟨C, hC⟩
      obtain ⟨E, hE⟩ := (hprime.dvd_or_dvd hd1).resolve_left hnot_dvd
      rw [hE] at hC
      have hr1 : I * (𝔮 * E) = 𝔮 * (I * E) := mul_left_comm I 𝔮 E
      have hr2 : 𝔮 ^ (t + 1) * C = 𝔮 * (𝔮 ^ t * C) := by rw [pow_succ', mul_assoc]
      rw [hr1, hr2] at hC
      have hcancel : I * E = 𝔮 ^ t * C := mul_left_cancel₀ h𝔮_ne_bot hC
      have hdE : 𝔮 ^ t ∣ E := coprime_ideal_pow_dvd_right F h𝔮_ne_bot hnot_dvd ⟨C, hcancel⟩
      rw [hE, pow_succ']
      exact mul_dvd_mul_left 𝔮 hdE

private theorem eq_one_of_pow_prime_mem_congruenceKer_primeIdeal (F : Type u) [Field F]
    [NumberField F] {N q r : ℕ} (hq : q.Prime) (hq_odd : 3 ≤ q) (hr : r.Prime)
    {𝔮 : Ideal (𝓞 F)} [h𝔮 : 𝔮.IsPrime]
    (hq_mem : (q : 𝓞 F) ∈ 𝔮) (hunram : (q : 𝓞 F) ∉ 𝔮 ^ 2)
    {A : Matrix (Fin N) (Fin N) (𝓞 F)} (hpow : A ^ r = 1)
    (hmod : ∀ i j : Fin N, (A - 1) i j ∈ 𝔮) :
    A = 1 := by
  classical
  by_contra hne
  let D : Matrix (Fin N) (Fin N) (𝓞 F) := A - 1
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ i₀ j₀ : Fin N, D i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD_ne (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hq_ne : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := fun hb ↦ hq_ne (Ideal.mem_bot.mp (hb ▸ hq_mem))
  let cap : ℕ := Ideal.absNorm (Ideal.span {D i₀ j₀})
  have hnot_all : ∃ k : ℕ, ¬ ∀ i j : Fin N, D i j ∈ 𝔮 ^ (k + 1) := by
    refine ⟨cap, fun hall ↦ ?_⟩
    have hdvd : 𝔮 ^ (cap + 1) ∣ Ideal.span {D i₀ j₀} :=
      Ideal.dvd_iff_le.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr (hall i₀ j₀))
    have hnorm_dvd : (Ideal.absNorm 𝔮) ^ (cap + 1) ∣ cap := by
      rw [← map_pow]
      exact map_dvd Ideal.absNorm hdvd
    have hnorm_ge : 2 ≤ Ideal.absNorm 𝔮 := by
      have hne0 : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne_bot
      have hne1 : Ideal.absNorm 𝔮 ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp h𝔮.ne_top
      omega
    have hspan_ne : Ideal.span {D i₀ j₀} ≠ ⊥ := fun hb ↦
      hij₀ (Ideal.mem_bot.mp (hb ▸ Ideal.mem_span_singleton_self _))
    have hcap_pos : 0 < cap :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hspan_ne)
    have hle : (Ideal.absNorm 𝔮) ^ (cap + 1) ≤ cap := Nat.le_of_dvd hcap_pos hnorm_dvd
    have hgt : cap < (Ideal.absNorm 𝔮) ^ (cap + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self cap)
        (le_trans (Nat.lt_pow_self (by decide : 1 < 2)).le (Nat.pow_le_pow_left hnorm_ge _))
    omega
  let k := Nat.find hnot_all
  have hk_spec : ¬ ∀ i j : Fin N, D i j ∈ 𝔮 ^ (k + 1) := Nat.find_spec hnot_all
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq, zero_add, pow_one] at hk_spec
    exact hk_spec hmod
  have hk_mem : ∀ i j : Fin N, D i j ∈ 𝔮 ^ k := by
    have hlt : k - 1 < Nat.find hnot_all := by
      change k - 1 < k
      omega
    have hprev := Nat.find_min hnot_all hlt
    push Not at hprev
    simpa [Nat.sub_add_cancel hk_pos] using hprev
  have hA_eq : A = D + 1 := (sub_add_cancel A 1).symm
  have hbin : (D + 1) ^ r = ∑ m ∈ Finset.range (r + 1), (r.choose m) • D ^ m := by
    rw [Commute.add_pow (Commute.one_right D) r]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, ← Nat.cast_comm, nsmul_eq_mul]
  have hsplit : (1 : Matrix (Fin N) (Fin N) (𝓞 F)) + r • D +
      ∑ m ∈ Finset.Ico 2 (r + 1), (r.choose m) • D ^ m = 1 := by
    have hr2 := hr.two_le
    have hrng : Finset.range (r + 1) = insert 0 (insert 1 (Finset.Ico 2 (r + 1))) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsum0 : ∑ m ∈ Finset.range (r + 1), (r.choose m) • D ^ m = 1 := by
      rw [← hbin, ← hA_eq, hpow]
    rw [hrng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum0
    simpa [Nat.choose_zero_right, Nat.choose_one_right, add_assoc] using hsum0
  have hlin : ∀ i j : Fin N, (r : 𝓞 F) * D i j =
      -∑ m ∈ Finset.Ico 2 (r + 1), (r.choose m : 𝓞 F) * (D ^ m) i j := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) (𝓞 F) ↦ M i j) hsplit
    have hsum_ij : (∑ m ∈ Finset.Ico 2 (r + 1), (r.choose m) • D ^ m) i j =
        ∑ m ∈ Finset.Ico 2 (r + 1), (r.choose m : 𝓞 F) * (D ^ m) i j := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.smul_apply, nsmul_eq_mul]
    have hrD_ij : (r • D) i j = (r : 𝓞 F) * D i j := by
      rw [Matrix.smul_apply, nsmul_eq_mul]
    change (1 : Matrix (Fin N) (Fin N) (𝓞 F)) i j + (r • D) i j +
      (∑ m ∈ Finset.Ico 2 (r + 1), (r.choose m) • D ^ m) i j =
        (1 : Matrix (Fin N) (Fin N) (𝓞 F)) i j at hij
    rw [hrD_ij, hsum_ij] at hij
    linear_combination hij
  by_cases hrq : r = q
  · have hqD_mem : ∀ i j : Fin N, (q : 𝓞 F) * D i j ∈ 𝔮 ^ (k + 2) := by
      intro i j
      have hlin_q := hlin i j
      rw [hrq] at hlin_q
      rw [hlin_q]
      apply Submodule.neg_mem
      refine Submodule.sum_mem (𝔮 ^ (k + 2)) fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hDm : (D ^ m) i j ∈ (𝔮 ^ k) ^ m :=
        matrix_pow_mem_ideal_pow hk_mem (by omega : 1 ≤ m) i j
      rw [← pow_mul] at hDm
      by_cases hmq : m < q
      · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hq (by omega : m ≠ 0) hmq
        have hch_mem : (q.choose m : 𝓞 F) ∈ 𝔮 := by
          rw [hc, Nat.cast_mul]
          exact Ideal.mul_mem_right _ 𝔮 hq_mem
        have hprod_mem : (q.choose m : 𝓞 F) * (D ^ m) i j ∈ 𝔮 * 𝔮 ^ (k * m) :=
          Ideal.mul_mem_mul hch_mem hDm
        have hexp : k + 2 ≤ 1 + k * m := by nlinarith [hk_pos, hm.1]
        have hle_id : 𝔮 * 𝔮 ^ (k * m) ≤ 𝔮 ^ (k + 2) := by
          have heq_pow : 𝔮 * 𝔮 ^ (k * m) = 𝔮 ^ (1 + k * m) := by rw [pow_add, pow_one]
          rw [heq_pow]
          exact Ideal.pow_le_pow_right hexp
        exact hle_id hprod_mem
      · have hmeq : m = q := by omega
        subst hmeq
        have hexp : k + 2 ≤ k * m := by nlinarith [hk_pos, hq_odd]
        exact (Ideal.pow_le_pow_right hexp) (Ideal.mul_mem_left _ _ hDm)
    apply hk_spec
    intro i j
    by_contra hnot_ij
    exact not_mem_next_pow_of_unramified_mul F hq_ne hq_mem hunram (hk_mem i j) hnot_ij
      (hqD_mem i j)
  · apply hk_spec
    intro i j
    have hrD_mem : (r : 𝓞 F) * D i j ∈ 𝔮 ^ (k + 1) := by
      rw [hlin i j]
      apply Submodule.neg_mem
      refine Submodule.sum_mem (𝔮 ^ (k + 1)) fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hDm : (D ^ m) i j ∈ (𝔮 ^ k) ^ m :=
        matrix_pow_mem_ideal_pow hk_mem (by omega : 1 ≤ m) i j
      rw [← pow_mul] at hDm
      have hexp : k + 1 ≤ k * m := by nlinarith [hk_pos, hm.1]
      exact (Ideal.pow_le_pow_right hexp) (Ideal.mul_mem_left _ _ hDm)
    have hcop_nat : Nat.Coprime r q :=
      hr.coprime_iff_not_dvd.mpr fun hdvd ↦ hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd)
    obtain ⟨u, v, huv⟩ := hcop_nat.isCoprime
    have hr_not_mem : (r : 𝓞 F) ∉ 𝔮 := by
      intro hrm
      have hone_mem : (1 : 𝓞 F) ∈ 𝔮 := by
        have hcomb : (u : 𝓞 F) * (r : 𝓞 F) + (v : 𝓞 F) * (q : 𝓞 F) = 1 := by
          exact_mod_cast huv
        rw [← hcomb]
        exact 𝔮.add_mem (Ideal.mul_mem_left 𝔮 _ hrm) (Ideal.mul_mem_left 𝔮 _ hq_mem)
      exact h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hone_mem isUnit_one)
    have hdvd_prod : 𝔮 ^ (k + 1) ∣ Ideal.span {(r : 𝓞 F)} * Ideal.span {D i j} := by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact Ideal.dvd_iff_le.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hrD_mem)
    have hnot_dvd_r : ¬ (𝔮 ∣ Ideal.span {(r : 𝓞 F)}) := by
      rw [Ideal.dvd_iff_le, Submodule.span_singleton_le_iff_mem]
      exact hr_not_mem
    have hdvd_d := coprime_ideal_pow_dvd_right F h𝔮_ne_bot hnot_dvd_r hdvd_prod
    exact (Submodule.span_singleton_le_iff_mem _ _).mp (Ideal.dvd_iff_le.mp hdvd_d)

/-- **Minkowski's Unramified Prime Ideal Congruence Theorem**: if $\mathfrak{q}$ is a prime ideal
of $\mathcal{O}_F$ lying over an odd rational prime $q \ge 3$ with $q \notin \mathfrak{q}^2$, then
$\ker(\mathrm{GL}_N(\mathcal{O}_F) \to \mathrm{GL}_N(\mathcal{O}_F / \mathfrak{q}))$ is
torsion-free. -/
theorem eq_one_of_mem_congruenceKer_primeIdeal (F : Type u) [Field F] [NumberField F]
    {N q : ℕ} (hq : q.Prime) (hq_odd : 3 ≤ q) {𝔮 : Ideal (𝓞 F)} [h𝔮 : 𝔮.IsPrime]
    (hq_mem : (q : 𝓞 F) ∈ 𝔮) (hunram : (q : 𝓞 F) ∉ 𝔮 ^ 2)
    {g : GL (Fin N) (𝓞 F)} (hg : g ∈ congruenceKer F N 𝔮)
    {m : ℕ} (hm : 1 ≤ m) (hpow : g ^ m = 1) :
    g = 1 := by
  have hmain : ∀ t : ℕ, ∀ A : Matrix (Fin N) (Fin N) (𝓞 F),
      1 ≤ t → A ^ t = 1 → (∀ i j : Fin N, (A - 1) i j ∈ 𝔮) → A = 1 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
        intro A ht1 hAt hAmod
        by_cases hteq : t = 1
        · subst hteq
          simpa using hAt
        · let r := t.minFac
          have hr_prime : r.Prime := Nat.minFac_prime hteq
          have hr_dvd : r ∣ t := Nat.minFac_dvd t
          let s := t / r
          have hs_mul : s * r = t := Nat.div_mul_cancel hr_dvd
          have hs_pos : 1 ≤ s := by
            have hpos : 0 < s * r := by omega
            exact Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hpos
          have hs_lt : s < t := Nat.div_lt_self (by omega) hr_prime.one_lt
          have hAs_pow : (A ^ s) ^ r = 1 := by rw [← pow_mul, hs_mul, hAt]
          have hAs_mod : ∀ i j : Fin N, (A ^ s - 1) i j ∈ 𝔮 := by
            intro i j
            have hmat : (A ^ s).map (Ideal.Quotient.mk 𝔮) =
                (A.map (Ideal.Quotient.mk 𝔮)) ^ s := by
              simpa using ((Ideal.Quotient.mk 𝔮).mapMatrix).map_pow A s
            have hA1 : A.map (Ideal.Quotient.mk 𝔮) = 1 := by
              ext a b
              have hsub : Ideal.Quotient.mk 𝔮 ((A - 1) a b) = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr (hAmod a b)
              rw [Matrix.sub_apply, map_sub, sub_eq_zero] at hsub
              by_cases hab : a = b
              · subst hab
                simpa using hsub
              · simpa [Matrix.one_apply_ne hab] using hsub
            have hpow1 : (A ^ s).map (Ideal.Quotient.mk 𝔮) = 1 := by
              rw [hmat, hA1, one_pow]
            have hij_eq := congrArg (fun M : Matrix (Fin N) (Fin N) (𝓞 F ⧸ 𝔮) ↦ M i j) hpow1
            rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
            by_cases hij : i = j
            · subst hij
              simpa using hij_eq
            · simpa [Matrix.one_apply_ne hij] using hij_eq
          have hAs_one : A ^ s = 1 :=
            eq_one_of_pow_prime_mem_congruenceKer_primeIdeal F hq hq_odd hr_prime hq_mem hunram
              hAs_pow hAs_mod
          exact ih s hs_lt A hs_pos hAs_one hAmod
  have hg_pow : g.val ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  exact Units.ext (hmain m g.val hm hg_pow ((mem_congruenceKer_iff F N 𝔮 g).mp hg))

/-! ### 4. Finite Subgroups, $\ell$-Primary Torsion, Cyclotomic Threshold, and Serre Class -/

/-- Exact $\ell$-primary divisor $\ell^{v_\ell(n)}$ of a natural number $n$. -/
@[expose]
def primePart (ℓ n : ℕ) : ℕ :=
  ℓ ^ padicValNat ℓ n

/-- Definitional unfolding of `primePart`. -/
theorem primePart_def (ℓ n : ℕ) : primePart ℓ n = ℓ ^ padicValNat ℓ n :=
  rfl

/-- Strict positivity `1 ≤ primePart ℓ n` for every prime `ℓ`. -/
theorem one_le_primePart {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℕ) : 1 ≤ primePart ℓ n :=
  Nat.one_le_pow _ ℓ hℓ.pos

/-- Restriction of `congruenceMap F N (natScaleIdeal F q)` to any finite subgroup
$H \le \mathrm{GL}_N(\mathcal{O}_F)$ is injective for every odd prime $q \ne 2$. -/
theorem congruenceMap_injective_on_finiteSubgroup (F : Type u) [Field F] [NumberField F]
    {N q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    Function.Injective ((congruenceMap F N (natScaleIdeal F q)).comp H.subtype) := by
  classical
  cases nonempty_fintype H
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  have hmem : x.val ∈ congruenceKer F N (natScaleIdeal F q) := hx
  have hcard_pos : 1 ≤ Fintype.card H := Fintype.card_pos
  have hpow_H : x ^ Fintype.card H = 1 := pow_card_eq_one
  have hpow_G : x.val ^ Fintype.card H = 1 := by
    rw [← Subgroup.coe_pow, hpow_H, Subgroup.coe_one]
  exact Subtype.ext (eq_one_of_mem_congruenceKer_oddPrime F hq hq_odd hmem hcard_pos hpow_G)

/-- For every odd prime $q \ne 2$ and finite subgroup $H \le \mathrm{GL}_N(\mathcal{O}_F)$,
$|H|$ divides $|\mathrm{GL}_N(\mathcal{O}_F / q \mathcal{O}_F)|$ and satisfies
$|H| \le q^{[F : \mathbb{Q}] \cdot N^2}$. -/
theorem natCard_finiteSubgroup_dvd_and_le (F : Type u) [Field F] [NumberField F]
    {N q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    Nat.card H ∣ Nat.card (GL (Fin N) (𝓞 F ⧸ natScaleIdeal F q)) ∧
      Nat.card H ≤ q ^ (Module.finrank ℚ F * N ^ 2) := by
  have hq1 : 1 ≤ q := hq.pos
  obtain ⟨hfin_gl, hle_gl⟩ := natCard_gl_quotient_natScaleIdeal_le F N hq1
  let φ := (congruenceMap F N (natScaleIdeal F q)).comp H.subtype
  have hinj : Function.Injective φ :=
    congruenceMap_injective_on_finiteSubgroup F hq hq_odd H
  have hcard_eq : Nat.card H = Nat.card φ.range :=
    Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card H ∣ Nat.card (GL (Fin N) (𝓞 F ⧸ natScaleIdeal F q)) := by
    rw [hcard_eq]
    exact Subgroup.card_subgroup_dvd_card φ.range
  exact ⟨hdvd, (Nat.card_le_card_of_injective φ hinj).trans hle_gl⟩

/-- **Unconditional Minkowski Level-$3$ Cardinality Cap**: every finite subgroup
$H \le \mathrm{GL}_N(\mathcal{O}_F)$ satisfies $|H| \le 3^{[F : \mathbb{Q}] \cdot N^2}$. -/
theorem natCard_finiteSubgroup_le_three_pow (F : Type u) [Field F] [NumberField F]
    (N : ℕ) (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    Nat.card H ≤ 3 ^ (Module.finrank ℚ F * N ^ 2) :=
  (natCard_finiteSubgroup_dvd_and_le F Nat.prime_three (by decide) H).2

/-- For every unramified odd prime ideal $\mathfrak{q}$ ($q \ge 3$, $q \notin \mathfrak{q}^2$),
every finite subgroup $H \le \mathrm{GL}_N(\mathcal{O}_F)$ has cardinality at most
$(\mathrm{N}(\mathfrak{q}))^{N^2}$. -/
theorem natCard_finiteSubgroup_le_absNorm_pow (F : Type u) [Field F] [NumberField F]
    {N q : ℕ} (hq : q.Prime) (hq_odd : 3 ≤ q) {𝔮 : Ideal (𝓞 F)} [h𝔮 : 𝔮.IsPrime]
    (hq_mem : (q : 𝓞 F) ∈ 𝔮) (hunram : (q : 𝓞 F) ∉ 𝔮 ^ 2)
    (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    Nat.card H ≤ (Ideal.absNorm 𝔮) ^ (N ^ 2) := by
  classical
  cases nonempty_fintype H
  have hq_ne : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have h𝔮_ne : 𝔮 ≠ ⊥ := fun hb ↦ hq_ne (Ideal.mem_bot.mp (hb ▸ hq_mem))
  obtain ⟨hfin_gl, hle_gl⟩ := natCard_gl_quotient_le_absNorm F N h𝔮_ne
  let φ := (congruenceMap F N 𝔮).comp H.subtype
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    have hpow_H : x ^ Fintype.card H = 1 := pow_card_eq_one
    have hpow_G : x.val ^ Fintype.card H = 1 := by
      rw [← Subgroup.coe_pow, hpow_H, Subgroup.coe_one]
    exact Subtype.ext
      (eq_one_of_mem_congruenceKer_primeIdeal F hq hq_odd hq_mem hunram hx Fintype.card_pos hpow_G)
  exact (Nat.card_le_card_of_injective φ hinj).trans hle_gl

/-- **$\ell$-Primary Torsion Order Bound**: for every $ℓ \in \mathbb{N}$ and finite subgroup
$H \le \mathrm{GL}_N(\mathcal{O}_F)$, $\ell^{v_\ell(|H|)}$ divides $|H|$ and is at most
$3^{[F : \mathbb{Q}] \cdot N^2}$. -/
theorem primePart_card_dvd_and_le (F : Type u) [Field F] [NumberField F]
    (N ℓ : ℕ) (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    primePart ℓ (Nat.card H) ∣ Nat.card H ∧
      primePart ℓ (Nat.card H) ≤ 3 ^ (Module.finrank ℚ F * N ^ 2) := by
  have hdvd : primePart ℓ (Nat.card H) ∣ Nat.card H :=
    ⟨Nat.divMaxPow (Nat.card H) ℓ, by rw [primePart, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
  exact ⟨hdvd, (Nat.le_of_dvd Nat.card_pos hdvd).trans (natCard_finiteSubgroup_le_three_pow F N H)⟩

/-- **Minkowski–Serre Cyclotomic Prime-Threshold Theorem**: if $\ell$ is a prime satisfying
$[F : \mathbb{Q}] \cdot N + 1 < \ell$, then every finite subgroup
$H \le \mathrm{GL}_N(\mathcal{O}_F)$ has order coprime to $\ell$. -/
theorem coprime_natCard_finiteSubgroup_of_gt (F : Type u) [Field F] [NumberField F]
    {N ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hgt : Module.finrank ℚ F * N + 1 < ℓ)
    (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    Nat.Coprime ℓ (Nat.card H) := by
  classical
  cases nonempty_fintype H
  rw [hℓ.out.coprime_iff_not_dvd]
  intro hdvd
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card ℓ hdvd
  have hx_ne : x ≠ 1 := by
    intro hx1
    rw [hx1, orderOf_one] at hx
    exact hℓ.out.ne_one hx.symm
  have hval_ne : x.val ≠ 1 := fun hv ↦ hx_ne (Subtype.ext hv)
  have hpow_H : x ^ ℓ = 1 := hx ▸ pow_orderOf_eq_one x
  have hpow_G : x.val ^ ℓ = 1 := by rw [← Subgroup.coe_pow, hpow_H, Subgroup.coe_one]
  let m : ℕ := Module.finrank ℚ F * N
  let M_int : Matrix (Fin m) (Fin m) ℤ := (intRestrictHom F N x.val).val
  have hM_int_ne : M_int ≠ 1 := by
    intro h1
    apply hval_ne
    apply intRestrictHom_injective F N
    apply Units.ext
    rw [map_one, Units.val_one]
    exact h1
  let A : Matrix (Fin m) (Fin m) ℚ := M_int.map (Int.castRingHom ℚ)
  have hA_ne : A ≠ 1 := by
    intro hA1
    apply hM_int_ne
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℚ ↦ M i j) hA1
    by_cases heq : i = j
    · subst heq
      have hij' : (M_int i i : ℚ) = ((1 : ℤ) : ℚ) := by simpa [A] using hij
      simpa using Int.cast_injective hij'
    · have hij' : (M_int i j : ℚ) = ((0 : ℤ) : ℚ) := by
        simpa [A, Matrix.one_apply_ne heq] using hij
      simpa [Matrix.one_apply_ne heq] using Int.cast_injective hij'
  have hA_pow : A ^ ℓ = 1 := by
    have hmap : A ^ ℓ = (M_int ^ ℓ).map (Int.castRingHom ℚ) := by
      simpa [A] using (((Int.castRingHom ℚ).mapMatrix).map_pow M_int ℓ).symm
    have hM_pow : M_int ^ ℓ = 1 := by
      change (intRestrictHom F N x.val).val ^ ℓ = 1
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hpow_G, map_one, Units.val_one]
    rw [hmap, hM_pow]
    ext i j
    by_cases heq : i = j
    · subst heq
      simp
    · simp [Matrix.one_apply_ne heq]
  let μ : Polynomial ℚ := minpoly ℚ A
  have hμ_dvd_pow : μ ∣ Polynomial.X ^ ℓ - 1 := by
    refine minpoly.dvd ℚ A ?_
    simp [hA_pow]
  rw [← Polynomial.cyclotomic_prime_mul_X_sub_one ℚ ℓ] at hμ_dvd_pow
  have hirr : Irreducible (Polynomial.cyclotomic ℓ ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hℓ.out.pos
  have hmax : (Ideal.span {Polynomial.cyclotomic ℓ ℚ}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hcyc_dvd_μ : Polynomial.cyclotomic ℓ ℚ ∣ μ := by
    by_cases htop : Ideal.span {Polynomial.cyclotomic ℓ ℚ} ⊔ Ideal.span {μ} = ⊤
    · exfalso
      have hone_mem : (1 : Polynomial ℚ) ∈
          Ideal.span {Polynomial.cyclotomic ℓ ℚ} ⊔ Ideal.span {μ} :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hone_mem
      rcases hone_mem with ⟨y, hy, z, hz, hyz⟩
      rcases Ideal.mem_span_singleton.mp hy with ⟨u, rfl⟩
      rcases Ideal.mem_span_singleton.mp hz with ⟨v, rfl⟩
      have hcop : IsCoprime (Polynomial.cyclotomic ℓ ℚ) μ :=
        ⟨u, v, by linear_combination hyz⟩
      have hμ_dvd_lin : μ ∣ (Polynomial.X - 1 : Polynomial ℚ) :=
        hcop.symm.dvd_of_dvd_mul_left hμ_dvd_pow
      obtain ⟨Q, hQ⟩ := hμ_dvd_lin
      have haeval : (Polynomial.aeval A) (Polynomial.X - 1 : Polynomial ℚ) = 0 := by
        rw [hQ, map_mul, minpoly.aeval ℚ A, zero_mul]
      simp only [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at haeval
      exact hA_ne haeval
    · have hle := hmax.eq_of_le htop le_sup_left
      have hsub : Ideal.span {μ} ≤ Ideal.span {Polynomial.cyclotomic ℓ ℚ} :=
        le_sup_right.trans hle.symm.le
      exact Ideal.mem_span_singleton.mp ((Submodule.span_singleton_le_iff_mem _ _).mp hsub)
  have hμ_dvd_char : μ ∣ A.charpoly := minpoly.dvd ℚ A (Matrix.aeval_self_charpoly A)
  have hcyc_dvd_char : Polynomial.cyclotomic ℓ ℚ ∣ A.charpoly :=
    dvd_trans hcyc_dvd_μ hμ_dvd_char
  have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hdeg_le : (Polynomial.cyclotomic ℓ ℚ).natDegree ≤ A.charpoly.natDegree :=
    Polynomial.natDegree_le_of_dvd hcyc_dvd_char hchar_ne
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ.out,
    Matrix.charpoly_natDegree_eq_dim A, Fintype.card_fin] at hdeg_le
  omega

/-- Above the Minkowski–Serre threshold $[F : \mathbb{Q}] \cdot N + 1 < \ell$, the $\ell$-adic
valuation of $|H|$ vanishes and `primePart ℓ (Nat.card H) = 1`. -/
theorem padicValNat_finiteSubgroup_eq_zero_of_gt (F : Type u) [Field F] [NumberField F]
    {N ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hgt : Module.finrank ℚ F * N + 1 < ℓ)
    (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    padicValNat ℓ (Nat.card H) = 0 ∧ primePart ℓ (Nat.card H) = 1 := by
  have hcop := coprime_natCard_finiteSubgroup_of_gt F hgt H
  have hndvd : ¬ (ℓ ∣ Nat.card H) := hℓ.out.coprime_iff_not_dvd.mp hcop
  have hval : padicValNat ℓ (Nat.card H) = 0 := by
    by_contra hne
    have hpos : 1 ≤ padicValNat ℓ (Nat.card H) := Nat.one_le_iff_ne_zero.mpr hne
    have hdvd_pow : ℓ ^ padicValNat ℓ (Nat.card H) ∣ Nat.card H :=
      ⟨Nat.divMaxPow (Nat.card H) ℓ, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
    exact hndvd (dvd_trans (by simpa using pow_dvd_pow ℓ hpos) hdvd_pow)
  exact ⟨hval, by simp [primePart, hval]⟩

/-- Above the Minkowski–Serre threshold $[F : \mathbb{Q}] \cdot N + 1 < \ell$, $|H|$ embeds as a
unit in the $\ell$-adic integers $\mathbb{Z}_\ell$. -/
theorem isUnit_natCard_padicInt_of_gt (F : Type u) [Field F] [NumberField F]
    {N ℓ : ℕ} [Fact ℓ.Prime] (hgt : Module.finrank ℚ F * N + 1 < ℓ)
    (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    IsUnit ((Nat.card H : ℕ) : ℤ_[ℓ]) :=
  PadicInt.isUnit_natCast_of_coprime (coprime_natCard_finiteSubgroup_of_gt F hgt H)

/-- **Soulé Serre-Class Annihilation**: every additive commutative group $A$ annihilated by
$|H|$ for a finite subgroup $H \le \mathrm{GL}_N(\mathcal{O}_F)$ belongs to
`AddCommGroup.IsInSouleSerreClass (Module.finrank ℚ F * N + 2) A`. -/
theorem isInSouleSerreClass_of_natCard_annihilator (F : Type u) [Field F] [NumberField F]
    {N : ℕ} (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H]
    {A : Type*} [AddCommGroup A] (hann : ∀ a : A, Nat.card H • a = 0) :
    AddCommGroup.IsInSouleSerreClass (Module.finrank ℚ F * N + 2) A := by
  rw [AddCommGroup.isInSouleSerreClass_iff_exists_pos_nat]
  refine ⟨Nat.card H, Nat.card_pos, fun p hp hdvd ↦ ?_, hann⟩
  right
  by_contra hnot_lt
  have hgt : Module.finrank ℚ F * N + 1 < p := by omega
  let instHp : Fact p.Prime := ⟨hp⟩
  have hcop := @coprime_natCard_finiteSubgroup_of_gt F _ _ N p instHp hgt H _
  exact (hp.coprime_iff_not_dvd.mp hcop) hdvd

/-- **Logarithmic Discriminant Envelope Bound on Finite Subgroups of
$\mathrm{GL}_N(\mathcal{O}_F)$**: for every finite subgroup $H \le \mathrm{GL}_N(\mathcal{O}_F)$,
$\log |H| \le 2 ([F : \mathbb{Q}] \cdot N)^2 \log(2 |D_F|)$. -/
theorem log_natCard_finiteSubgroup_le (F : Type u) [Field F] [NumberField F]
    (N : ℕ) (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    Real.log (Nat.card H : ℝ) ≤
      2 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 2 *
        Real.log (2 * ((NumberField.discr F).natAbs : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos
  have hle_three : (Nat.card H : ℝ) ≤ ((3 ^ (Module.finrank ℚ F * N ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast natCard_finiteSubgroup_le_three_pow F N H
  have hlog_le := Real.log_le_log hcard_pos hle_three
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog_le
  have hd_pos : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hexp_le : Module.finrank ℚ F * N ^ 2 ≤ (Module.finrank ℚ F * N) ^ 2 := by
    calc Module.finrank ℚ F * N ^ 2
        ≤ Module.finrank ℚ F ^ 2 * N ^ 2 :=
          Nat.mul_le_mul_right (N ^ 2) (by nlinarith)
      _ = (Module.finrank ℚ F * N) ^ 2 := by ring
  have hlog3_le : Real.log 3 ≤ 2 * Real.log 2 := by
    have h34 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h34
    simpa using h34
  have hdiscr_pos : 1 ≤ (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hlog2_le : Real.log 2 ≤ Real.log (2 * ((NumberField.discr F).natAbs : ℝ)) := by
    have hd_real : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := by exact_mod_cast hdiscr_pos
    exact Real.log_le_log (by norm_num) (by linarith)
  calc Real.log (Nat.card H : ℝ)
      ≤ ((Module.finrank ℚ F * N ^ 2 : ℕ) : ℝ) * Real.log 3 := hlog_le
    _ ≤ (((Module.finrank ℚ F * N) ^ 2 : ℕ) : ℝ) * Real.log 3 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hexp_le) (Real.log_nonneg (by norm_num))
    _ ≤ (((Module.finrank ℚ F * N) ^ 2 : ℕ) : ℝ) * (2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog3_le (Nat.cast_nonneg _)
    _ ≤ (((Module.finrank ℚ F * N) ^ 2 : ℕ) : ℝ) *
          (2 * Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = 2 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 2 *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ)) := by
        push_cast
        ring

/-- **Singly-Exponential Cardinality and $\ell$-Primary Torsion Bound on
$\mathrm{GL}_N(\mathcal{O}_F)$**: for every finite subgroup $H \le \mathrm{GL}_N(\mathcal{O}_F)$
and $\ell \in \mathbb{N}$, both $|H|$ and $\ell^{v_\ell(|H|)}$ are bounded above by
$\exp\bigl(2 ([F : \mathbb{Q}] \cdot N)^2 \log(2 |D_F|)\bigr)$. -/
theorem natCard_finiteSubgroup_le_exp (F : Type u) [Field F] [NumberField F]
    (N ℓ : ℕ) (H : Subgroup (GL (Fin N) (𝓞 F))) [Finite H] :
    (Nat.card H : ℝ) ≤
        Real.exp (2 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 2 *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) ∧
      (primePart ℓ (Nat.card H) : ℝ) ≤
        Real.exp (2 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 2 *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
  have hcard_pos : (0 : ℝ) < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos
  have hexp_H : (Nat.card H : ℝ) ≤
      Real.exp (2 * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 2 *
        Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
    rw [← Real.exp_log hcard_pos]
    exact Real.exp_le_exp.mpr (log_natCard_finiteSubgroup_le F N H)
  have hp_le : (primePart ℓ (Nat.card H) : ℝ) ≤ (Nat.card H : ℝ) := by
    exact_mod_cast Nat.le_of_dvd Nat.card_pos (primePart_card_dvd_and_le F N ℓ H).1
  exact ⟨hexp_H, hp_le.trans hexp_H⟩

/-! ### 5. Ground Realizations and Sharpness at the Cyclotomic Threshold $\ell = 3$ -/

/-- Hexagonal order-$3$ rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathcal{O}_F)$. -/
@[expose]
def hexRotGL (F : Type u) [Field F] : GL (Fin 2) (𝓞 F) where
  val := Matrix.of ![![0, -1], ![1, -1]]
  inv := Matrix.of ![![-1, 1], ![-1, 0]]
  val_inv := by
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    rw [← Matrix.ext_iff]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic finite subgroup of $\mathrm{GL}_2(\mathcal{O}_F)$ of exact order $3$ generated by
`hexRotGL F`. -/
@[expose]
def hexSubgroup (F : Type u) [Field F] : Subgroup (GL (Fin 2) (𝓞 F)) :=
  Subgroup.zpowers (hexRotGL F)

/-- Exact multiplicative order $3$ of `hexRotGL F` over every number field $F$. -/
theorem orderOf_hexRotGL (F : Type u) [Field F] [NumberField F] :
    hexRotGL F ^ 3 = 1 ∧ orderOf (hexRotGL F) = 3 := by
  have hsq : ((hexRotGL F ^ 2).val : Matrix (Fin 2) (Fin 2) (𝓞 F)) =
      Matrix.of ![![(-1 : 𝓞 F), 1], ![-1, 0]] := by
    rw [sq, Units.val_mul, ← Matrix.ext_iff]
    simp [hexRotGL, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hcube : hexRotGL F ^ 3 = 1 := Units.ext <| by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, Units.val_mul, hsq, ← Matrix.ext_iff]
    simp [hexRotGL, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : hexRotGL F ≠ 1 := fun h ↦ by
    have hentry : ((hexRotGL F).val 1 0 : F) = ((1 : GL (Fin 2) (𝓞 F)).val 1 0 : F) :=
      congrArg (fun u : GL (Fin 2) (𝓞 F) ↦ (u.val 1 0 : F)) h
    simp [hexRotGL] at hentry
  have hdvd : orderOf (hexRotGL F) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hcube
  have hle : orderOf (hexRotGL F) ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : orderOf (hexRotGL F) ≠ 1 := fun ho1 ↦ hne (orderOf_eq_one_iff.mp ho1)
  have hne2 : orderOf (hexRotGL F) ≠ 2 := by
    intro ho2
    rw [ho2] at hdvd
    norm_num at hdvd
  have hpos : 0 < orderOf (hexRotGL F) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hcube⟩)
  exact ⟨hcube, by omega⟩

/-- Sharpness of the cyclotomic threshold $[F : \mathbb{Q}] \cdot N + 1 < \ell$: at $(F, N) =
(\mathbb{Q}, 2)$ where $[\mathbb{Q} : \mathbb{Q}] \cdot 2 + 1 = 3$, `hexSubgroup ℚ` is finite of
exact order $3$ with `primePart 3 (Nat.card (hexSubgroup ℚ)) = 3`. -/
theorem natCard_hexSubgroup_rat :
    Finite (hexSubgroup ℚ) ∧
      Nat.card (hexSubgroup ℚ) = 3 ∧
      primePart 3 (Nat.card (hexSubgroup ℚ)) = 3 := by
  have hord := (orderOf_hexRotGL ℚ).2
  have hcard : Nat.card (hexSubgroup ℚ) = 3 := by
    rw [hexSubgroup, Nat.card_zpowers, hord]
  have hfin : Finite (hexSubgroup ℚ) :=
    Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  have hp3 : primePart 3 3 = 3 := by
    have hmax := Nat.maxPowDvdDiv_of_pow_mul_eq (p := 3) (n := 3) (k := 1) (l := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hv1 : padicValNat 3 3 = 1 := by
      rw [Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv, hmax]
    rw [primePart, hv1, pow_one]
  exact ⟨hfin, hcard, hcard ▸ hp3⟩

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap

end
