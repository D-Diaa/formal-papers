module

public import PaperLib.NumberTheory.FunctionField.Cyclotomic.Basic
public import PaperLib.NumberTheory.FunctionField.Cyclotomic.WittTower
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Teichmüller Characters and Truncated Dirichlet Polynomials

Over a finite field $F$ of characteristic $p = \mathrm{char}(F)$ and cardinality
$q = \lvert F \rvert \ge 2$, let $P \in F[X]$ be a monic irreducible polynomial of degree
$d = \deg(P) \ge 1$ with finite residue field $k_P = F[X] / (P)$ of cardinality $q^d$. Building on
`PaperLib.NumberTheory.FunctionField.Cyclotomic.Basic` and
`PaperLib.NumberTheory.FunctionField.Cyclotomic.WittTower`, in
`PaperLib.NumberTheory.FunctionField.Cyclotomic.DirichletPoly` we develop the multiplicative
Teichmüller character and truncated Dirichlet polynomial attached to $P$:

1. **Teichmüller characters and character parity**: the multiplicative Teichmüller lift
   $\tau_P : F[X] / (P) \to W_P$ (`PaperLib.Carlitz.teichmullerMulChar F P`), the Galois
   Teichmüller character $\omega_P : \mathrm{Gal}(K_P / \mathrm{RatFunc}(F)) \to W_P^\times$
   (`PaperLib.Carlitz.galTeichmullerChar`), constant-field parity
   `PaperLib.Carlitz.IsEvenDirichletChar`, the divisibility criterion $(q - 1) \mid i$ for
   $\tau_P^i$, and the truncated Dirichlet polynomial
   $D_\chi(X) = \sum_{m < d} (\sum_{a' \in A_m} \chi(a')) X^m$ (`PaperLib.Carlitz.dirichletPoly`).
2. **High-degree slice cancellation, trivial zero at $X = 1$, and Gauss-sum degree**: vanishing of
   $\sum_{a' \in A_m} \chi(a' \bmod P) = 0$ for every $m \ge \deg(P)$ and formal power series
   truncation in $R\llbracket X \rrbracket$, the trivial zero $D_\chi(1) = 0$ and factor
   $(1 - X) \mid D_\chi(X)$ for nontrivial even characters, and exact degree
   $\deg_X D_\chi(X) = \deg(P) - 1$ for every nontrivial character $\chi$ into $W_P$ via
   finite-field Gauss sums in $\Omega_P$.

## Main declarations

* `PaperLib.Carlitz.teichmullerMulChar`, `PaperLib.Carlitz.constantCoeff_teichmullerMulChar`,
  `PaperLib.Carlitz.constantCoeff_teichmullerMulChar_pow`, `PaperLib.Carlitz.galTeichmullerChar`.
* `PaperLib.Carlitz.IsEvenDirichletChar`,
  `PaperLib.Carlitz.isEvenDirichletChar_teichmullerMulChar_pow_iff`,
  `PaperLib.Carlitz.teichmullerMulChar_pow_ne_one_of_bounds`,
  `PaperLib.Carlitz.two_le_natDegree_of_isEvenDirichletChar`.
* `PaperLib.Carlitz.dirichletPoly`, `PaperLib.Carlitz.coeff_dirichletPoly`,
  `PaperLib.Carlitz.coeff_zero_dirichletPoly`, `PaperLib.Carlitz.eval_zero_dirichletPoly`,
  `PaperLib.Carlitz.map_dirichletPoly`.
* `PaperLib.Carlitz.sum_monicPolysOfNatDegree_mulChar_eq_zero`,
  `PaperLib.Carlitz.coe_dirichletPoly_powerSeries`,
  `PaperLib.Carlitz.eval_one_dirichletPoly_eq_zero`,
  `PaperLib.Carlitz.one_sub_X_dvd_dirichletPoly`,
  `PaperLib.Carlitz.coeff_dirichletPoly_pred_ne_zero`,
  `PaperLib.Carlitz.natDegree_dirichletPoly`, `PaperLib.Carlitz.dirichletPoly_ne_zero`.

## References

* B. Anglès, *On $L$-functions of cyclotomic function fields*, J. Number Theory 116 (2006),
  247–269.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), Vol. 35, Springer-Verlag, Berlin, 1996. ISBN 978-3-540-61087-8.
* D. R. Hayes, *Explicit class field theory for rational function fields*, Trans. Amer. Math. Soc.
  189 (1974), 77–91.
* M. Rosen, *Number Theory in Function Fields*, Graduate Texts in Mathematics, Vol. 210,
  Springer-Verlag, New York, 2002. ISBN 978-0-387-95335-9.
* D. S. Thakur, *Function Field Arithmetic*, World Scientific, River Edge, NJ, 2004.
  ISBN 978-981-238-839-1.
-/

public section

open Polynomial

namespace PaperLib.Carlitz

open scoped PaperLib.Carlitz

/-! ### 1. Teichmüller Characters, Parity, and Truncated Dirichlet Polynomials -/

section TeichmullerAndDirichlet

/-- Multiplicative Teichmüller character $\tau_P : F[X] / (P) \to W_P$, wrapping
`WittVector.teichmuller (ringChar F)` as a `MulChar` (mapping $0 \mapsto 0$). -/
noncomputable def teichmullerMulChar (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P) where
  toFun := WittVector.teichmuller (ringChar F)
  map_one' := map_one _
  map_mul' := map_mul _
  map_nonunit' a ha := by
    have ha0 : a = 0 := Classical.not_not.mp fun hne ↦ ha (IsUnit.mk0 a hne)
    rw [ha0, WittVector.teichmuller_zero]

/-- Explicit evaluation of `PaperLib.Carlitz.teichmullerMulChar`. -/
@[simp, grind =]
theorem teichmullerMulChar_apply {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] (x : F[X] ⧸ Ideal.span {P}) :
    teichmullerMulChar F P x = WittVector.teichmuller (ringChar F) x := by rfl

/-- Reducing `teichmullerMulChar F P x` modulo $p W_P$ recovers $x \in F[X] / (P)$. -/
theorem constantCoeff_teichmullerMulChar {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] (x : F[X] ⧸ Ideal.span {P}) :
    WittVector.constantCoeff (teichmullerMulChar F P x) = x := by
  exact WittVector.teichmuller_coeff_zero (ringChar F) x

/-- Reducing the $i$-th power `(teichmullerMulChar F P ^ i) x` ($i \ge 1$) modulo $p W_P$ yields
$x^i \in F[X] / (P)$. -/
theorem constantCoeff_teichmullerMulChar_pow {F : Type*} [Field F] [Finite F] {P : F[X]}
    [Fact (Irreducible P)] {i : ℕ} (hi : 1 ≤ i) (x : F[X] ⧸ Ideal.span {P}) :
    WittVector.constantCoeff ((teichmullerMulChar F P ^ i) x) = x ^ i := by
  rw [MulChar.pow_apply' _ (by omega), map_pow, constantCoeff_teichmullerMulChar]

/-- `teichmullerMulChar F P` is injective on $F[X] / (P)$. -/
theorem teichmullerMulChar_injective (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] :
    Function.Injective (teichmullerMulChar F P) := fun _ _ h ↦ by
  simpa only [constantCoeff_teichmullerMulChar] using congrArg WittVector.constantCoeff h

/-- **Galois Teichmüller character** $\omega_P : \mathrm{Gal}(K_P / \mathrm{RatFunc}(F)) \to
W_P^\times$ obtained by composing the Hayes--Carlitz Galois isomorphism
`PaperLib.Carlitz.galEquivUnits` with `(teichmullerMulChar F P).toUnitHom`. -/
noncomputable def galTeichmullerChar {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] :
    Gal(CyclotomicField F P/RatFunc F) →* (TeichmullerRing F P)ˣ :=
  (teichmullerMulChar F P).toUnitHom.comp (galEquivUnits hP Fact.out).toMonoidHom

/-- Definitional unfolding of `PaperLib.Carlitz.galTeichmullerChar`. -/
theorem galTeichmullerChar_def {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] (σ : Gal(CyclotomicField F P/RatFunc F)) :
    galTeichmullerChar hP σ =
      (teichmullerMulChar F P).toUnitHom (galEquivUnits hP Fact.out σ) := by rfl

@[simp, grind =]
theorem coe_galTeichmullerChar_apply {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] (σ : Gal(CyclotomicField F P/RatFunc F)) :
    (galTeichmullerChar hP σ : TeichmullerRing F P) =
      teichmullerMulChar F P (galEquivUnits hP Fact.out σ : F[X] ⧸ Ideal.span {P}) := by rfl

/-- `PaperLib.Carlitz.galTeichmullerChar` is injective. -/
theorem galTeichmullerChar_injective {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] :
    Function.Injective (galTeichmullerChar hP) := fun σ₁ σ₂ h ↦ by
  apply (galEquivUnits hP Fact.out).injective; apply Units.ext
  exact teichmullerMulChar_injective F P (congrArg Units.val h)

/-- **Even Dirichlet character**: a multiplicative character $\chi$ on $F[X] / (P)$ is *even* if
its restriction to the constant-field units $F^\times \hookrightarrow (F[X] / (P))^\times$ is
trivial ($\chi(c) = 1$ for all $c \in F^\times$). -/
def IsEvenDirichletChar {F : Type*} [Field F] {P : F[X]} {R : Type*} [CommMonoidWithZero R]
    (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) : Prop :=
  ∀ c : Fˣ, χ (algebraMap F (F[X] ⧸ Ideal.span {P}) c) = 1

/-- Definitional unfolding of `PaperLib.Carlitz.IsEvenDirichletChar`. -/
theorem isEvenDirichletChar_def {F : Type*} [Field F] {P : F[X]} {R : Type*}
    [CommMonoidWithZero R] (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) :
    IsEvenDirichletChar χ = ∀ c : Fˣ, χ (algebraMap F (F[X] ⧸ Ideal.span {P}) c) = 1 := by rfl

@[grind =]
theorem isEvenDirichletChar_iff {F : Type*} [Field F] {P : F[X]} {R : Type*}
    [CommMonoidWithZero R] {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} :
    IsEvenDirichletChar χ ↔ ∀ c : Fˣ, χ (algebraMap F (F[X] ⧸ Ideal.span {P}) c) = 1 := by rfl

theorem isEvenDirichletChar_one {F : Type*} [Field F] {P : F[X]}
    {R : Type*} [CommMonoidWithZero R] :
    IsEvenDirichletChar (1 : MulChar (F[X] ⧸ Ideal.span {P}) R) := by
  intro c
  exact MulChar.one_apply (c.isUnit.map (algebraMap F (F[X] ⧸ Ideal.span {P})))

/-- Post-composing a `MulChar` with an injective ring homomorphism preserves
`IsEvenDirichletChar`. -/
theorem isEvenDirichletChar_ringHomComp_iff {F : Type*} [Field F] {P : F[X]} {R R' : Type*}
    [CommRing R] [CommRing R'] {f : R →+* R'} (hf : Function.Injective f)
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} :
    IsEvenDirichletChar (χ.ringHomComp f) ↔ IsEvenDirichletChar χ := by
  simp_rw [isEvenDirichletChar_iff, MulChar.ringHomComp_apply, ← f.map_one, hf.eq_iff]

/-- **Parity criterion for Teichmüller powers**: for irreducible $P \in F[X]$ over a finite field
$F$ of cardinality $q = \lvert F \rvert$, `(teichmullerMulChar F P) ^ i` is even if and only if
$(q - 1) \mid i$. -/
theorem isEvenDirichletChar_teichmullerMulChar_pow_iff {F : Type*} [Field F] [Finite F]
    {P : F[X]} [Fact (Irreducible P)] (i : ℕ) :
    IsEvenDirichletChar (teichmullerMulChar F P ^ i) ↔ (Nat.card F - 1) ∣ i := by
  classical
  let _ := Fintype.ofFinite F
  have hcard_units : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [pow_zero, isEvenDirichletChar_iff, Nat.card_eq_fintype_card, dvd_zero, iff_true]
    intro c
    exact MulChar.one_apply (c.isUnit.map (algebraMap F (CyclotomicResidue F P)))
  · constructor
    · intro heven
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
      rw [← hcard_units, ← hg, orderOf_dvd_iff_pow_eq_one]
      apply Units.ext; apply (algebraMap F (CyclotomicResidue F P)).injective
      rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one,
        ← constantCoeff_teichmullerMulChar_pow hi, heven g, map_one]
    · rintro ⟨k, rfl⟩ c
      have hpow : (c : F) ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one (c : F) c.ne_zero
      rw [MulChar.pow_apply' _ (by omega), ← map_pow, ← map_pow, pow_mul, hpow, one_pow,
        map_one, map_one]

/-- **Nontriviality of Teichmüller powers**: for monic irreducible $P \in F[X]$ and
$1 \le i \le \lvert F \rvert^{\deg(P)} - 2$, `teichmullerMulChar F P ^ i ≠ 1`. -/
theorem teichmullerMulChar_pow_ne_one_of_bounds {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ Nat.card F ^ P.natDegree - 2) :
    teichmullerMulChar F P ^ i ≠ 1 := by
  classical
  let _ := Fintype.ofFinite (CyclotomicResidue F P)
  have hcard : Nat.card (CyclotomicResidue F P)ˣ = Nat.card F ^ P.natDegree - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      natCard_quotient_span_eq_polyNorm hP.ne_zero, hP.polyNorm]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (CyclotomicResidue F P)ˣ)
  intro htriv
  have hval := congrArg (fun χ : MulChar (CyclotomicResidue F P) (TeichmullerRing F P) ↦
    WittVector.constantCoeff (χ g)) htriv
  rw [constantCoeff_teichmullerMulChar_pow hi1, MulChar.one_apply g.isUnit, map_one,
    ← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj, ← orderOf_dvd_iff_pow_eq_one,
    hg, hcard] at hval
  exact (Nat.le_of_dvd (by omega) hval).not_gt (by omega)

/-- **Degree lower bound for nontrivial even characters**: if $P \in F[X]$ is monic and irreducible
and $\chi$ is a nontrivial even character on $F[X] / (P)$, then $2 \le \deg(P)$. -/
theorem two_le_natDegree_of_isEvenDirichletChar {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommMonoidWithZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) (heven : IsEvenDirichletChar χ) :
    2 ≤ P.natDegree := by
  have hd_pos : 0 < P.natDegree := (Fact.out : Irreducible P).natDegree_pos
  by_contra hlt
  have hd1 : P.natDegree = 1 := by omega
  have hbij : Function.Bijective (algebraMap F (CyclotomicResidue F P)) :=
    (Nat.bijective_iff_injective_and_card (algebraMap F (CyclotomicResidue F P))).mpr
      ⟨(algebraMap F _).injective, by
        rw [natCard_quotient_span_eq_polyNorm hP.ne_zero, hP.polyNorm, hd1, pow_one]⟩
  refine hχ (MulChar.ext fun u ↦ ?_)
  obtain ⟨c, hc⟩ := hbij.2 u
  have hc0 : c ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hc, h0, map_zero])
  rw [MulChar.one_apply u.isUnit, ← hc]
  exact heven (Units.mk0 c hc0)

/-- **Truncated Dirichlet polynomial** $D_\chi(X) := \sum_{m=0}^{\deg(P) - 1}
(\sum_{a' \in A_m} \chi(a' \bmod P)) X^m \in R[X]$ attached to a multiplicative character
$\chi$ on $F[X] / (P)$. -/
noncomputable def dirichletPoly (F : Type*) [Field F] [Finite F] (P : F[X]) {R : Type*}
    [CommRing R] (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) : R[X] :=
  ∑ m ∈ Finset.range P.natDegree,
    C (∑ a' ∈ monicPolysOfNatDegree F m, χ (Ideal.Quotient.mk (Ideal.span {P}) a')) * X ^ m

/-- Definitional unfolding of `PaperLib.Carlitz.dirichletPoly`. -/
theorem dirichletPoly_def (F : Type*) [Field F] [Finite F] (P : F[X]) {R : Type*} [CommRing R]
    (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) :
    dirichletPoly F P χ =
      ∑ m ∈ Finset.range P.natDegree,
        C (∑ a' ∈ monicPolysOfNatDegree F m,
          χ (Ideal.Quotient.mk (Ideal.span {P}) a')) * X ^ m := by
  rfl

@[simp, grind =]
theorem coeff_dirichletPoly (F : Type*) [Field F] [Finite F] (P : F[X]) {R : Type*} [CommRing R]
    (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) (m : ℕ) :
    (dirichletPoly F P χ).coeff m =
      if m < P.natDegree then
        ∑ a' ∈ monicPolysOfNatDegree F m, χ (Ideal.Quotient.mk (Ideal.span {P}) a')
      else 0 := by
  rw [dirichletPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]

private theorem monicPolysOfNatDegree_zero_eq (F : Type*) [Field F] [Finite F] :
    monicPolysOfNatDegree F 0 = {1} := by
  ext f; rw [mem_monicPolysOfNatDegree, Finset.mem_singleton]
  refine ⟨fun ⟨hfm, hdeg⟩ ↦ ?_, fun hf ↦ hf ▸ ⟨monic_one, natDegree_one⟩⟩
  rw [eq_C_of_natDegree_eq_zero hdeg] at hfm ⊢
  rw [Monic.def, leadingCoeff_C] at hfm; rw [hfm, C_1]

/-- For $0 < \deg(P)$, the constant term $[X^0] D_\chi(X)$ equals $1$. -/
@[grind =]
theorem coeff_zero_dirichletPoly {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hd : 0 < P.natDegree) {R : Type*} [CommRing R]
    (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) :
    (dirichletPoly F P χ).coeff 0 = 1 := by
  rw [coeff_dirichletPoly, ite_eq_left hd, monicPolysOfNatDegree_zero_eq, Finset.sum_singleton,
    map_one, MulChar.map_one]

/-- For $0 < \deg(P)$, $D_\chi(0) = 1$. -/
@[simp, grind =]
theorem eval_zero_dirichletPoly {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hd : 0 < P.natDegree) {R : Type*} [CommRing R]
    (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) :
    (dirichletPoly F P χ).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_dirichletPoly hd]

/-- Functoriality of `PaperLib.Carlitz.dirichletPoly` along ring homomorphisms on the target
ring. -/
theorem map_dirichletPoly {F : Type*} [Field F] [Finite F] (P : F[X]) {R R' : Type*}
    [CommRing R] [CommRing R'] (f : R →+* R') (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) :
    (dirichletPoly F P χ).map f = dirichletPoly F P (χ.ringHomComp f) := by
  rw [dirichletPoly_def, dirichletPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_sum]; rfl

end TeichmullerAndDirichlet

/-! ### 2. High-Degree Slice Cancellation, Trivial Zero at $X = 1$, and Gauss-Sum Degree -/

section CancellationAndDegree

private noncomputable def modQuotRep {F : Type*} [Field F] (P : F[X]) :
    CyclotomicResidue F P → F[X] := fun x ↦ Quotient.out x %ₘ P

private theorem degree_modQuotRep_lt {F : Type*} [Field F] {P : F[X]} (hP : P.Monic)
    (x : CyclotomicResidue F P) : (modQuotRep P x).degree < P.degree :=
  degree_modByMonic_lt _ hP

private theorem mk_modQuotRep {F : Type*} [Field F] (P : F[X]) (x : CyclotomicResidue F P) :
    Ideal.Quotient.mk (Ideal.span {P}) (modQuotRep P x) = x := by
  have hdiv := modByMonic_add_div (Quotient.out x) P
  have hmk := congrArg (Ideal.Quotient.mk (Ideal.span {P})) hdiv
  rw [map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, add_zero] at hmk
  exact hmk.trans (Quotient.out_eq x)

private theorem modQuotRep_mk {F : Type*} [Field F] {P : F[X]} (hP : P.Monic) (g : F[X]) :
    modQuotRep P (Ideal.Quotient.mk (Ideal.span {P}) g) = g %ₘ P := by
  by_contra hne
  have hlt : (modQuotRep P (Ideal.Quotient.mk (Ideal.span {P}) g) - g %ₘ P).degree < P.degree :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_modQuotRep_lt hP _) (degree_modByMonic_lt g hP))
  have hdvd : P ∣ modQuotRep P (Ideal.Quotient.mk (Ideal.span {P}) g) - g %ₘ P := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_modQuotRep]
    have hmk := congrArg (Ideal.Quotient.mk (Ideal.span {P})) (modByMonic_add_div g P)
    rw [map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, add_zero] at hmk
    rw [hmk, sub_self]
  exact not_lt_of_ge (degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)) hlt

private theorem modQuotRep_eq_zero_iff {F : Type*} [Field F] {P : F[X]} (hP : P.Monic)
    {x : CyclotomicResidue F P} : modQuotRep P x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by rw [← mk_modQuotRep P x, h, map_zero],
   fun h ↦ by rw [h, ← map_zero (Ideal.Quotient.mk (Ideal.span {P})), modQuotRep_mk hP,
     zero_modByMonic]⟩

private theorem monicPolysOfNatDegree_bijective_degreeLt {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R]
    (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) {m : ℕ} (hm : P.natDegree ≤ m) :
    ∑ a' ∈ monicPolysOfNatDegree F m, χ (Ideal.Quotient.mk (Ideal.span {P}) a') =
      let _ := Fintype.ofFinite (CyclotomicResidue F P)
      ∑ qx ∈ monicPolysOfNatDegree F (m - P.natDegree) ×ˢ
        (Finset.univ : Finset (CyclotomicResidue F P)), χ qx.2 := by
  classical
  let _ := Fintype.ofFinite (CyclotomicResidue F P)
  symm
  refine Finset.sum_bij (fun qx _ ↦ P * qx.1 + modQuotRep P qx.2) ?_ ?_ ?_ ?_
  · rintro ⟨q, x⟩ hqx
    obtain ⟨hqm, hqdeg⟩ := (mem_monicPolysOfNatDegree (m - P.natDegree)).mp
      (Finset.mem_product.mp hqx).1
    have hPqm : (P * q).Monic := hP.mul hqm
    have hPqdeg : (P * q).natDegree = m := by rw [hP.natDegree_mul hqm, hqdeg]; omega
    have hlt : (modQuotRep P x).degree < (P * q).degree := by
      refine (degree_modQuotRep_lt hP x).trans_le ?_
      rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hPqm.ne_zero, hPqdeg]
      exact_mod_cast hm
    exact (mem_monicPolysOfNatDegree m).mpr ⟨hPqm.add_of_left hlt, by
      rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), hPqdeg]⟩
  · rintro ⟨q₁, x₁⟩ _ ⟨q₂, x₂⟩ _ (heq : P * q₁ + modQuotRep P x₁ = P * q₂ + modQuotRep P x₂)
    have hx : x₁ = x₂ := by
      have hmk := congrArg (Ideal.Quotient.mk (Ideal.span {P})) heq
      simpa only [map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, zero_add,
        mk_modQuotRep] using hmk
    subst hx
    exact Prod.ext (mul_left_cancel₀ hP.ne_zero (add_right_cancel heq)) rfl
  · intro a' ha'
    obtain ⟨ha'm, ha'deg⟩ := (mem_monicPolysOfNatDegree m).mp ha'
    let q := a' /ₘ P
    let x := Ideal.Quotient.mk (Ideal.span {P}) a'
    have ha'_eq : P * q + modQuotRep P x = a' := by
      dsimp only [q, x]; rw [modQuotRep_mk hP, add_comm]; exact modByMonic_add_div a' P
    have hlt : (modQuotRep P x).degree < a'.degree := by
      refine (degree_modQuotRep_lt hP x).trans_le ?_
      rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree ha'm.ne_zero, ha'deg]
      exact_mod_cast hm
    have hPq_eq : P * q = a' - modQuotRep P x := eq_sub_of_add_eq ha'_eq
    have hPqm : (P * q).Monic := by rw [hPq_eq]; exact ha'm.sub_of_left hlt
    have hqm : q.Monic := by
      rw [Monic.def] at hPqm ⊢
      have hlc := leadingCoeff_mul P q
      rwa [hPqm, hP.leadingCoeff, one_mul, eq_comm] at hlc
    have hqdeg : q.natDegree = m - P.natDegree := by
      have hPqdeg : (P * q).natDegree = m := by
        rw [hPq_eq, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), ha'deg]
      rw [hP.natDegree_mul hqm] at hPqdeg; omega
    exact ⟨(q, x), Finset.mem_product.mpr ⟨(mem_monicPolysOfNatDegree _).mpr ⟨hqm, hqdeg⟩,
      Finset.mem_univ _⟩, ha'_eq⟩
  · rintro ⟨q, x⟩ _
    rw [map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, zero_add, mk_modQuotRep]

/-- **High-degree slice cancellation**: for monic irreducible $P \in F[X]$, nontrivial character
$\chi$ into a domain $R$, and $m \ge \deg(P)$,
$\sum_{a' \in A_m} \chi(a' \bmod P) = 0$. -/
theorem sum_monicPolysOfNatDegree_mulChar_eq_zero {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) {m : ℕ} (hm : P.natDegree ≤ m) :
    ∑ a' ∈ monicPolysOfNatDegree F m, χ (Ideal.Quotient.mk (Ideal.span {P}) a') = 0 := by
  classical
  let _ := Fintype.ofFinite (CyclotomicResidue F P)
  rw [monicPolysOfNatDegree_bijective_degreeLt hP χ hm, Finset.sum_product,
    Finset.sum_congr rfl fun _ _ ↦ MulChar.sum_eq_zero_of_ne_one hχ, Finset.sum_const_zero]

/-- **Formal power series truncation identity**: in $R\llbracket X \rrbracket$, the polynomial
$D_\chi(X)$ coincides with the infinite monic Dirichlet series
$\sum_{m=0}^\infty (\sum_{a' \in A_m} \chi(a' \bmod P)) X^m$. -/
theorem coe_dirichletPoly_powerSeries {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (dirichletPoly F P χ : PowerSeries R) =
      PowerSeries.mk fun m ↦
        ∑ a' ∈ monicPolysOfNatDegree F m, χ (Ideal.Quotient.mk (Ideal.span {P}) a') := by
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, coeff_dirichletPoly]
  split_ifs with hm
  · rfl
  · exact (sum_monicPolysOfNatDegree_mulChar_eq_zero hP hχ (not_lt.mp hm)).symm

private theorem sum_degreeLt_ne_zero_eq_sum_prod {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R]
    (Φ : CyclotomicResidue F P → R) :
    (let _ := Fintype.ofFinite (CyclotomicResidue F P)
      let _ := Classical.decEq (CyclotomicResidue F P)
      ∑ u ∈ (Finset.univ : Finset (CyclotomicResidue F P)).erase 0, Φ u) =
      let _ := Fintype.ofFinite F
      let _ := Classical.decEq F
      ∑ c ∈ (Finset.univ : Finset Fˣ),
        ∑ m ∈ Finset.range P.natDegree,
          ∑ a' ∈ monicPolysOfNatDegree F m,
            Φ (algebraMap F (CyclotomicResidue F P) (c : F) *
              Ideal.Quotient.mk (Ideal.span {P}) a') := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (CyclotomicResidue F P)
  have hbij : ∑ p ∈ (Finset.univ : Finset Fˣ) ×ˢ
      ((Finset.range P.natDegree).biUnion (monicPolysOfNatDegree F)),
      Φ (algebraMap F (CyclotomicResidue F P) (p.1 : F) *
        Ideal.Quotient.mk (Ideal.span {P}) p.2) =
      ∑ u ∈ (Finset.univ : Finset (CyclotomicResidue F P)).erase 0, Φ u := by
    refine Finset.sum_bij
      (fun p _ ↦ algebraMap F _ (p.1 : F) * Ideal.Quotient.mk (Ideal.span {P}) p.2)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨c, a'⟩ hp
      obtain ⟨_, ha'⟩ := Finset.mem_product.mp hp
      obtain ⟨m, hm, ha'm⟩ := Finset.mem_biUnion.mp ha'
      obtain ⟨hm_monic, hm_deg⟩ := (mem_monicPolysOfNatDegree m).mp ha'm
      rw [Finset.mem_erase]
      refine ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
      have hmk0 : Ideal.Quotient.mk (Ideal.span {P}) a' = 0 :=
        (mul_eq_zero.mp h0).resolve_left
          ((map_ne_zero_iff (algebraMap F (CyclotomicResidue F P))
            (algebraMap F (CyclotomicResidue F P)).injective).mpr c.ne_zero)
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
      have hdvd := natDegree_le_of_dvd hmk0 hm_monic.ne_zero
      rw [hm_deg] at hdvd
      have hlt : m < P.natDegree := Finset.mem_range.mp hm
      omega
    · rintro ⟨c₁, a₁⟩ hp₁ ⟨c₂, a₂⟩ hp₂ heq
      obtain ⟨_, ha₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨m₁, hm₁, ha₁m⟩ := Finset.mem_biUnion.mp ha₁
      obtain ⟨ha₁_monic, ha₁_deg⟩ := (mem_monicPolysOfNatDegree m₁).mp ha₁m
      obtain ⟨_, ha₂⟩ := Finset.mem_product.mp hp₂
      obtain ⟨m₂, hm₂, ha₂m⟩ := Finset.mem_biUnion.mp ha₂
      obtain ⟨ha₂_monic, ha₂_deg⟩ := (mem_monicPolysOfNatDegree m₂).mp ha₂m
      have hca₁_deg : (C (c₁ : F) * a₁).degree < P.degree := by
        rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr c₁.ne_zero) ha₁_monic.ne_zero),
          natDegree_C_mul c₁.ne_zero, ha₁_deg, degree_eq_natDegree hP.ne_zero]
        exact_mod_cast Finset.mem_range.mp hm₁
      have hca₂_deg : (C (c₂ : F) * a₂).degree < P.degree := by
        rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr c₂.ne_zero) ha₂_monic.ne_zero),
          natDegree_C_mul c₂.ne_zero, ha₂_deg, degree_eq_natDegree hP.ne_zero]
        exact_mod_cast Finset.mem_range.mp hm₂
      have hsub0 : C (c₁ : F) * a₁ - C (c₂ : F) * a₂ = 0 := by
        by_contra hne
        have hdvd : P ∣ C (c₁ : F) * a₁ - C (c₂ : F) * a₂ := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          exact sub_eq_zero.mpr heq
        exact not_lt_of_ge (degree_le_of_dvd hdvd hne)
          ((degree_sub_le _ _).trans_lt (max_lt hca₁_deg hca₂_deg))
      have hca_eq : C (c₁ : F) * a₁ = C (c₂ : F) * a₂ := sub_eq_zero.mp hsub0
      have hlc := congrArg leadingCoeff hca_eq
      rw [leadingCoeff_mul, leadingCoeff_C, ha₁_monic.leadingCoeff, mul_one,
        leadingCoeff_mul, leadingCoeff_C, ha₂_monic.leadingCoeff, mul_one] at hlc
      obtain rfl : c₁ = c₂ := Units.ext hlc
      exact Prod.ext rfl (mul_left_cancel₀ (C_ne_zero.mpr c₁.ne_zero) hca_eq)
    · intro u hu
      rw [Finset.mem_erase] at hu
      let r := modQuotRep P u
      have hr0 : r ≠ 0 := fun h0 ↦ hu.1 ((modQuotRep_eq_zero_iff hP).mp h0)
      have hlc0 : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0
      let c : Fˣ := Units.mk0 r.leadingCoeff hlc0
      let a' : F[X] := C (c⁻¹ : Fˣ).1 * r
      have ha'_monic : a'.Monic := by
        rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, Units.val_inv_eq_inv_val]
        exact inv_mul_cancel₀ hlc0
      have ha'_deg : a'.natDegree < P.natDegree := by
        have hlt := degree_modQuotRep_lt hP u
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hP.ne_zero, Nat.cast_lt] at hlt
        rwa [natDegree_C_mul (c⁻¹ : Fˣ).ne_zero]
      refine ⟨(c, a'), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨a'.natDegree, Finset.mem_range.mpr ha'_deg,
          (mem_monicPolysOfNatDegree _).mpr ⟨ha'_monic, rfl⟩⟩⟩, ?_⟩
      change algebraMap F (CyclotomicResidue F P) (c : F) *
        Ideal.Quotient.mk (Ideal.span {P}) (C (c⁻¹ : Fˣ).1 * r) = u
      have hc_eq : algebraMap F (CyclotomicResidue F P) (c : F) =
          Ideal.Quotient.mk (Ideal.span {P}) (C (c : F)) := rfl
      rw [hc_eq, ← map_mul, ← mul_assoc, ← C.map_mul, Units.mul_inv, map_one, one_mul,
        mk_modQuotRep]
  rw [← hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  have h₁ := ((mem_monicPolysOfNatDegree m₁).mp ha₁).2
  have h₂ := ((mem_monicPolysOfNatDegree m₂).mp ha₂).2
  exact hne (h₁.symm.trans h₂)

/-- **Trivial zero at $X = 1$ for even characters**: for monic irreducible $P \in F[X]$, nontrivial
character $\chi$ into a characteristic-zero domain $R$, and `heven : IsEvenDirichletChar χ`,
$D_\chi(1) = 0$. -/
theorem eval_one_dirichletPoly_eq_zero {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) (heven : IsEvenDirichletChar χ) :
    (dirichletPoly F P χ).eval 1 = 0 := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (CyclotomicResidue F P)
  have heval : (dirichletPoly F P χ).eval 1 =
      ∑ m ∈ Finset.range P.natDegree,
        ∑ a' ∈ monicPolysOfNatDegree F m, χ (Ideal.Quotient.mk (Ideal.span {P}) a') := by
    rw [dirichletPoly_def, eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have hmul : ((Nat.card F - 1 : ℕ) : R) * (dirichletPoly F P χ).eval 1 =
      ∑ u ∈ (Finset.univ : Finset (CyclotomicResidue F P)).erase 0, χ u := by
    rw [sum_degreeLt_ne_zero_eq_sum_prod hP χ]
    have hinner : ∀ c : Fˣ,
        ∑ m ∈ Finset.range P.natDegree, ∑ a' ∈ monicPolysOfNatDegree F m,
          χ (algebraMap F (CyclotomicResidue F P) (c : F) *
            Ideal.Quotient.mk (Ideal.span {P}) a') = (dirichletPoly F P χ).eval 1 := fun c ↦ by
      rw [heval]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [map_mul, heven c, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_units,
      Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hsum_zero : ∑ u ∈ (Finset.univ : Finset (CyclotomicResidue F P)).erase 0, χ u = 0 := by
    have hfull := MulChar.sum_eq_zero_of_ne_one hχ
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : CyclotomicResidue F P)),
      MulChar.map_zero, zero_add] at hfull
  rw [hsum_zero] at hmul
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- For monic irreducible $P \in F[X]$ and nontrivial even character $\chi$ into a
characteristic-zero domain $R$, $(1 - X) \mid D_\chi(X)$ in $R[X]$. -/
theorem one_sub_X_dvd_dirichletPoly {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) (heven : IsEvenDirichletChar χ) :
    (1 - X : R[X]) ∣ dirichletPoly F P χ := by
  have hdvd : X - C (1 : R) ∣ dirichletPoly F P χ :=
    dvd_iff_isRoot.mpr (eval_one_dirichletPoly_eq_zero hP hχ heven)
  rw [C_1] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  exact ⟨-Q, by rw [hQ]; ring⟩

/-- **Top-coefficient nonvanishing via Gauss sums**: for every monic irreducible $P \in F[X]$ and
every nontrivial character $\chi : (F[X] / (P))^\times \to W_P^\times$, the coefficient of
$X^{\deg(P) - 1}$ in $D_\chi(X)$ is nonzero. -/
theorem coeff_dirichletPoly_pred_ne_zero {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1) :
    (dirichletPoly F P χ).coeff (P.natDegree - 1) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (CyclotomicResidue F P)
  set p := ringChar F
  let Ω := AlgClosureField F P
  let ι : TeichmullerRing F P →+* Ω := algebraMap (TeichmullerRing F P) Ω
  have hι_inj : Function.Injective ι :=
    (algebraMap (TeichmullerField F P) Ω).injective.comp
      (IsFractionRing.injective (TeichmullerRing F P) (TeichmullerField F P))
  let χΩ : MulChar (CyclotomicResidue F P) Ω := χ.ringHomComp ι
  have hχΩ : χΩ ≠ 1 := (MulChar.ringHomComp_ne_one_iff hι_inj).mpr hχ
  have hneZero_pΩ : NeZero (p : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := (IsSepClosed.hasEnoughRootsOfUnity Ω p).prim
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have htrace_ne : ∃ c₀ : F, Algebra.trace (ZMod p) F c₀ ≠ 0 := by
    obtain ⟨c₀, hc₀⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
    rw [one_mul] at hc₀; exact ⟨c₀, hc₀⟩
  let ψZ : AddChar (ZMod p) Ω := AddChar.zmodChar p hζp
  have hψZ_prim : ψZ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  let ψ₀ : AddChar F Ω := ψZ.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ₀_ne : ψ₀ ≠ 1 := by
    obtain ⟨c₀, hc₀⟩ := htrace_ne
    rw [AddChar.ne_one_iff]
    refine ⟨c₀, fun h1 ↦ hc₀ ?_⟩
    exact (hψZ_prim.zmod_char_eq_one_iff p _).mp h1
  let ℓ : CyclotomicResidue F P →+ F :=
    { toFun := fun u ↦ (modQuotRep P u).coeff (P.natDegree - 1)
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk (Ideal.span {P})), modQuotRep_mk hP, zero_modByMonic,
          coeff_zero]
      map_add' := fun u v ↦ by
        have hlt : (modQuotRep P u + modQuotRep P v).degree < P.degree :=
          (degree_add_le _ _).trans_lt (max_lt (degree_modQuotRep_lt hP u)
            (degree_modQuotRep_lt hP v))
        have hrep : modQuotRep P (u + v) = modQuotRep P u + modQuotRep P v := by
          conv_lhs => rw [← mk_modQuotRep P u, ← mk_modQuotRep P v, ← map_add]
          rw [modQuotRep_mk hP, (modByMonic_eq_self_iff hP).mpr hlt]
        rw [hrep, coeff_add] }
  have hℓ_smul : ∀ (c : F) (u : CyclotomicResidue F P),
      ℓ (algebraMap F _ c * u) = c * ℓ u := fun c u ↦ by
    have hlt : (C c * modQuotRep P u).degree < P.degree := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp [degree_eq_natDegree hP.ne_zero]
      · rw [degree_C_mul hc0]; exact degree_modQuotRep_lt hP u
    have hrep : modQuotRep P (algebraMap F _ c * u) = C c * modQuotRep P u := by
      conv_lhs => rw [← mk_modQuotRep P u]
      have hc_eq : algebraMap F (CyclotomicResidue F P) c =
          Ideal.Quotient.mk (Ideal.span {P}) (C c) := rfl
      rw [hc_eq, ← map_mul, modQuotRep_mk hP, (modByMonic_eq_self_iff hP).mpr hlt]
    change (modQuotRep P (algebraMap F _ c * u)).coeff (P.natDegree - 1) =
      c * (modQuotRep P u).coeff (P.natDegree - 1)
    rw [hrep, coeff_C_mul]
  let ψ : AddChar (CyclotomicResidue F P) Ω := ψ₀.compAddMonoidHom ℓ
  have hℓ_top : ℓ (Ideal.Quotient.mk (Ideal.span {P}) (X ^ (P.natDegree - 1))) = 1 := by
    have hdeg_lt : (X ^ (P.natDegree - 1) : F[X]).degree < P.degree := by
      rw [degree_X_pow, degree_eq_natDegree hP.ne_zero, Nat.cast_lt]
      have := (Fact.out : Irreducible P).natDegree_pos; omega
    change (modQuotRep P (Ideal.Quotient.mk (Ideal.span {P}) (X ^ (P.natDegree - 1)))).coeff
        (P.natDegree - 1) = 1
    rw [modQuotRep_mk hP, (modByMonic_eq_self_iff hP).mpr hdeg_lt, coeff_X_pow_self]
  have hψ_prim : ψ.IsPrimitive := by
    refine AddChar.IsPrimitive.of_ne_one ?_
    obtain ⟨c₀, hc₀⟩ := AddChar.ne_one_iff.mp hψ₀_ne
    rw [AddChar.ne_one_iff]
    refine ⟨algebraMap F _ c₀ * Ideal.Quotient.mk (Ideal.span {P}) (X ^ (P.natDegree - 1)), ?_⟩
    change ψ₀ (ℓ (algebraMap F _ c₀ *
      Ideal.Quotient.mk (Ideal.span {P}) (X ^ (P.natDegree - 1)))) ≠ 1
    rw [hℓ_smul, hℓ_top, mul_one]; exact hc₀
  have hgauss_ne : gaussSum χΩ ψ ≠ 0 := by
    have hcard_ne : (Fintype.card (CyclotomicResidue F P) : Ω) ≠ 0 := by
      rw [Nat.cast_ne_zero]; exact Fintype.card_ne_zero
    exact gaussSum_ne_zero_of_nontrivial hcard_ne hχΩ hψ_prim
  have hd_pos : 0 < P.natDegree := (Fact.out : Irreducible P).natDegree_pos
  have hcd_eq : (dirichletPoly F P χ).coeff (P.natDegree - 1) =
      ∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
        χ (Ideal.Quotient.mk (Ideal.span {P}) a') := by
    rw [coeff_dirichletPoly, ite_eq_left (by omega)]
  rw [hcd_eq]
  intro hcd0
  have hcdΩ : ∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
      χΩ (Ideal.Quotient.mk (Ideal.span {P}) a') = 0 := by
    have h0 := congrArg ι hcd0
    simpa only [χΩ, MulChar.ringHomComp_apply, map_sum, map_zero] using h0
  have hℓ_monic : ∀ (m : ℕ), m < P.natDegree → ∀ a' ∈ monicPolysOfNatDegree F m,
      ℓ (Ideal.Quotient.mk (Ideal.span {P}) a') = if m = P.natDegree - 1 then 1 else 0 := by
    intro m hm a' ha'
    obtain ⟨ha'm, ha'deg⟩ := (mem_monicPolysOfNatDegree m).mp ha'
    have hlt : a'.degree < P.degree := by
      rw [degree_eq_natDegree ha'm.ne_zero, degree_eq_natDegree hP.ne_zero, ha'deg]
      exact_mod_cast hm
    change (modQuotRep P (Ideal.Quotient.mk (Ideal.span {P}) a')).coeff (P.natDegree - 1) = _
    rw [modQuotRep_mk hP, (modByMonic_eq_self_iff hP).mpr hlt]
    split_ifs with hmeq
    · rw [← hmeq, ← ha'deg, ← leadingCoeff, ha'm.leadingCoeff]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hgauss_eq : gaussSum χΩ ψ =
      ∑ c : Fˣ, ∑ m ∈ Finset.range P.natDegree, ∑ a' ∈ monicPolysOfNatDegree F m,
        (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
          ψ₀ (if m = P.natDegree - 1 then (c : F) else 0) := by
    rw [gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : CyclotomicResidue F P)),
      MulChar.map_zero, zero_mul, zero_add,
      sum_degreeLt_ne_zero_eq_sum_prod hP (fun u ↦ χΩ u * ψ u)]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m hm ↦
      Finset.sum_congr rfl fun a' ha' ↦ ?_
    change χΩ (algebraMap F _ (c : F) * Ideal.Quotient.mk (Ideal.span {P}) a') *
      ψ₀ (ℓ (algebraMap F _ (c : F) * Ideal.Quotient.mk (Ideal.span {P}) a')) = _
    rw [map_mul, hℓ_smul, hℓ_monic m (Finset.mem_range.mp hm) a' ha']
    split_ifs <;> simp
  have hgauss_split : gaussSum χΩ ψ =
      (∑ c : Fˣ, χΩ (algebraMap F _ (c : F))) *
        (∑ m ∈ Finset.range (P.natDegree - 1),
          ∑ a' ∈ monicPolysOfNatDegree F m, χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) +
      (∑ c : Fˣ, χΩ (algebraMap F _ (c : F)) * ψ₀ (c : F)) *
        (∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
          χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) := by
    rw [hgauss_eq]
    have hsplit_c : ∀ c : Fˣ,
        (∑ m ∈ Finset.range P.natDegree, ∑ a' ∈ monicPolysOfNatDegree F m,
          (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
            ψ₀ (if m = P.natDegree - 1 then (c : F) else 0)) =
        χΩ (algebraMap F _ (c : F)) *
          (∑ m ∈ Finset.range (P.natDegree - 1),
            ∑ a' ∈ monicPolysOfNatDegree F m, χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) +
        (χΩ (algebraMap F _ (c : F)) * ψ₀ (c : F)) *
          (∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
            χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) := fun c ↦ by
      have hsub_add : P.natDegree = (P.natDegree - 1) + 1 := by omega
      have hsum_step : ∑ m ∈ Finset.range P.natDegree, ∑ a' ∈ monicPolysOfNatDegree F m,
            (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
              ψ₀ (if m = P.natDegree - 1 then (c : F) else 0) =
          (∑ m ∈ Finset.range (P.natDegree - 1), ∑ a' ∈ monicPolysOfNatDegree F m,
            (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
              ψ₀ (if m = P.natDegree - 1 then (c : F) else 0)) +
          ∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
            (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
              ψ₀ (if P.natDegree - 1 = P.natDegree - 1 then (c : F) else 0) := by
        conv_lhs => rw [hsub_add, Finset.sum_range_succ, ← hsub_add]
      have hlow : ∑ m ∈ Finset.range (P.natDegree - 1), ∑ a' ∈ monicPolysOfNatDegree F m,
          (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
            ψ₀ (if m = P.natDegree - 1 then (c : F) else 0) =
          χΩ (algebraMap F _ (c : F)) *
            (∑ m ∈ Finset.range (P.natDegree - 1),
              ∑ a' ∈ monicPolysOfNatDegree F m, χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m ≠ P.natDegree - 1 := (Finset.mem_range.mp hm).ne
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [ite_eq_right (fun h ↦ (hne h).elim), ψ₀.map_zero_eq_one, mul_one]
      have htop : ∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
          (χΩ (algebraMap F _ (c : F)) * χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) *
            ψ₀ (if P.natDegree - 1 = P.natDegree - 1 then (c : F) else 0) =
          (χΩ (algebraMap F _ (c : F)) * ψ₀ (c : F)) *
            (∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
              χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) := by
        rw [ite_eq_left rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ ↦ by ring
      rw [hsum_step, hlow, htop]
    simp_rw [hsplit_c, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hcdΩ, mul_zero, add_zero] at hgauss_split
  by_cases heven : IsEvenDirichletChar χΩ
  · have hD1 : (dirichletPoly F P χΩ).eval 1 = 0 :=
      eval_one_dirichletPoly_eq_zero hP hχΩ heven
    have hD1_eq : (dirichletPoly F P χΩ).eval 1 =
        (∑ m ∈ Finset.range (P.natDegree - 1),
          ∑ a' ∈ monicPolysOfNatDegree F m, χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) +
        (∑ a' ∈ monicPolysOfNatDegree F (P.natDegree - 1),
          χΩ (Ideal.Quotient.mk (Ideal.span {P}) a')) := by
      rw [dirichletPoly_def, eval_finsetSum]
      conv_lhs => rw [show P.natDegree = (P.natDegree - 1) + 1 by omega, Finset.sum_range_succ]
      simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    rw [hD1_eq, hcdΩ, add_zero] at hD1
    rw [hD1, mul_zero] at hgauss_split
    exact hgauss_ne hgauss_split
  · let χF : MulChar F Ω :=
      { toFun := fun c ↦ χΩ (algebraMap F _ c)
        map_one' := by rw [map_one, MulChar.map_one]
        map_mul' := fun a b ↦ by rw [map_mul, map_mul]
        map_nonunit' := fun a ha ↦ by
          have ha0 : a = 0 := Classical.not_not.mp fun h0 ↦ ha (IsUnit.mk0 a h0)
          rw [ha0, map_zero, MulChar.map_zero] }
    have hχF_ne : χF ≠ 1 := fun h1 ↦ heven fun c ↦ by
      have hval := congrArg (fun φ : MulChar F Ω ↦ φ c) h1
      simpa only [χF, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        MulChar.one_apply c.isUnit] using hval
    have hsum_c : (∑ c : Fˣ, χΩ (algebraMap F _ (c : F))) = 0 := by
      have hfull := MulChar.sum_eq_zero_of_ne_one hχF_ne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero, zero_add] at hfull
      have hbijF : ∑ c : Fˣ, χΩ (algebraMap F _ (c : F)) =
          ∑ x ∈ (Finset.univ : Finset F).erase 0, χF x := by
        refine Finset.sum_bij (fun c _ ↦ (c : F)) (fun c _ ↦ Finset.mem_erase.mpr
          ⟨c.ne_zero, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Units.ext h) (fun x hx ↦ ?_)
          fun _ _ ↦ rfl
        exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
      rw [hbijF, hfull]
    rw [hsum_c, zero_mul] at hgauss_split
    exact hgauss_ne hgauss_split

/-- **Exact degree of the truncated Dirichlet polynomial**: for monic irreducible $P \in F[X]$
and nontrivial $\chi : (F[X] / (P))^\times \to W_P^\times$, $\deg_X D_\chi(X) = \deg(P) - 1$. -/
@[simp, grind =]
theorem natDegree_dirichletPoly {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)}
    (hχ : χ ≠ 1) :
    (dirichletPoly F P χ).natDegree = P.natDegree - 1 := by
  have hle : (dirichletPoly F P χ).natDegree ≤ P.natDegree - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      have hm_ge : P.natDegree ≤ m := by
        have := (Fact.out : Irreducible P).natDegree_pos; omega
      rw [coeff_dirichletPoly, ite_eq_right (not_lt.mpr hm_ge)]
  exact le_antisymm hle (le_natDegree_of_ne_zero (coeff_dirichletPoly_pred_ne_zero hP hχ))

/-- For monic irreducible $P \in F[X]$ and nontrivial $\chi : (F[X] / (P))^\times \to W_P^\times$,
$D_\chi(X) \neq 0$ in $W_P[X]$. -/
theorem dirichletPoly_ne_zero {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)}
    (hχ : χ ≠ 1) :
    dirichletPoly F P χ ≠ 0 := by
  intro h0
  have hc := coeff_dirichletPoly_pred_ne_zero hP hχ
  rw [h0, coeff_zero] at hc
  exact hc rfl

end CancellationAndDegree

end PaperLib.Carlitz
