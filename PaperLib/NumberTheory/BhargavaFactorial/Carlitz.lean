module

public import PaperLib.NumberTheory.BhargavaFactorial.PolyaFactorial
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The Carlitz Factorial, Monic Degree Products, and Digital Stirling Identities

Over a finite field $F$ of cardinality $q = \lvert F \rvert$ and polynomial ring $A = F[X]$, this
module formalizes Carlitz's degree products $D_i = \prod_{\deg a = i,\,a\text{ monic}} a$, the
Carlitz factorial $\Pi_A(n) = \prod_{i \ge 0} D_i^{n_i}$ ($n = \sum_{i \ge 0} n_i q^i$), the
identification $[n]!_{A,A} = (\Pi_A(n))$ with the Pólya--Ostrowski factorial ideal, the local
irreducible valuations $v_P(\Pi_A(n)) = w_{q^{\deg P}}(n)$, Carlitz's carry recurrence
$\Pi_A(n+1) / \Pi_A(n) = \prod_{j=1}^{v_q(n+1)} (X^{q^j} - X)$, and exact degree formulas
including the extreme digital phases $n = q^m$ and $n = q^m - 1$.

## Main declarations

- `Polynomial.carlitzMonicProd`, `Polynomial.carlitzMonicProd_def`,
  `Polynomial.carlitzMonicProd_zero`, `Polynomial.carlitzMonicProd_monic`,
  `Polynomial.carlitzMonicProd_ne_zero`, `Polynomial.natDegree_carlitzMonicProd`,
  `Polynomial.carlitzMonicProd_succ`: the Carlitz product $D_i$ of all monic polynomials of
  degree $i$, its degree $i q^i$, and the recurrence $D_{i+1} = (X^{q^{i+1}} - X) D_i^q$.
- `Polynomial.carlitzFactorial`, `Polynomial.carlitzFactorial_def`,
  `Polynomial.carlitzFactorial_zero`, `Polynomial.carlitzFactorial_monic`,
  `Polynomial.carlitzFactorial_ne_zero`, `Polynomial.carlitzFactorial_succ`,
  `Polynomial.emultiplicity_irreducible_carlitzFactorial`,
  `Polynomial.bhargavaFactorial_polynomial_univ`: the Carlitz factorial $\Pi_A(n)$, its carry
  recurrence, irreducible valuations, and equality $[n]!_{F[X],F[X]} = (\Pi_A(n))$.
- `Polynomial.natDegree_carlitzFactorial`,
  `Polynomial.natDegree_carlitzFactorial_pow_card`,
  `Polynomial.natDegree_carlitzFactorial_pow_card_sub_one`: exact degree expansion of $\Pi_A(n)$
  and evaluations at the extreme digital phases $q^m$ and $q^m - 1$.
-/

public noncomputable section

open IsDedekindDomain
open scoped BigOperators nonZeroDivisors

namespace Polynomial

section CarlitzMonicProd

variable (F : Type*) [Field F] [Finite F]

/-- The Carlitz degree-$i$ product $D_i = \prod_{a \in F[X]\text{ monic},\,\deg a = i} a$. -/
def carlitzMonicProd (i : ℕ) : F[X] :=
  ∏ a ∈ monicPolysOfNatDegree F i, a

/-- Definitional unfolding of `Polynomial.carlitzMonicProd`. -/
theorem carlitzMonicProd_def (i : ℕ) :
    carlitzMonicProd F i = ∏ a ∈ monicPolysOfNatDegree F i, a := by
  unfold carlitzMonicProd
  rfl

/-- `carlitzMonicProd F 0 = 1`. -/
@[simp, grind =]
theorem carlitzMonicProd_zero : carlitzMonicProd F 0 = 1 := by
  have hset : monicPolysOfNatDegree F 0 = {1} := by
    ext a
    simp only [mem_monicPolysOfNatDegree, Finset.mem_singleton]
    exact ⟨fun ⟨hm, hd⟩ ↦ eq_one_of_monic_natDegree_zero hm hd,
      fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
  simp [carlitzMonicProd_def, hset]

/-- Every Carlitz product `carlitzMonicProd F i` is monic. -/
theorem carlitzMonicProd_monic (i : ℕ) : (carlitzMonicProd F i).Monic :=
  monic_prod_of_monic _ _ fun _ ha ↦ (mem_monicPolysOfNatDegree i |>.mp ha).1

/-- Every Carlitz product `carlitzMonicProd F i` is nonzero. -/
theorem carlitzMonicProd_ne_zero (i : ℕ) : carlitzMonicProd F i ≠ 0 :=
  (carlitzMonicProd_monic F i).ne_zero

/-- The degree of `carlitzMonicProd F i` is `i * Nat.card F ^ i`. -/
@[simp, grind =]
theorem natDegree_carlitzMonicProd (i : ℕ) :
    (carlitzMonicProd F i).natDegree = i * Nat.card F ^ i := by
  rw [carlitzMonicProd_def,
    natDegree_prod_of_monic _ _ fun _ ha ↦ (mem_monicPolysOfNatDegree i |>.mp ha).1]
  have hsum : ∑ a ∈ monicPolysOfNatDegree F i, a.natDegree =
      ∑ _a ∈ monicPolysOfNatDegree F i, i :=
    Finset.sum_congr rfl fun a ha ↦ (mem_monicPolysOfNatDegree i |>.mp ha).2
  rw [hsum, Finset.sum_const, card_monicPolysOfNatDegree, smul_eq_mul, mul_comm]

variable {F}

private lemma monic_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Nat.card F ^ m) - X : F[X]).Monic := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hlt : 1 < Nat.card F ^ m := Nat.one_lt_pow (by omega) (by omega)
  refine (monic_X_pow (Nat.card F ^ m)).sub_of_left ?_
  rw [degree_X_pow, degree_X]
  exact Nat.cast_lt.mpr hlt

private lemma separable_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    Separable (X ^ (Nat.card F ^ m) - X : F[X]) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [separable_def]
  have hdvd : Nat.card F ∣ Nat.card F ^ m := dvd_pow_self _ (by omega : m ≠ 0)
  have hcast : ((Nat.card F ^ m : ℕ) : F) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero, zero_mul]
  have hderiv : derivative (X ^ (Nat.card F ^ m) - X : F[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast]
    simp
  rw [hderiv]
  exact isCoprime_one_right.neg_right

private lemma dvd_X_pow_card_pow_sub_X_iff_natDegree_dvd {P : F[X]} (hP : Irreducible P)
    {m : ℕ} (hm : 1 ≤ m) :
    P ∣ (X ^ (Nat.card F ^ m) - X : F[X]) ↔ P.natDegree ∣ m := by
  let _ : Fintype F := Fintype.ofFinite F
  let I : Ideal F[X] := Ideal.span {P}
  have hmax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  let _ : Field (F[X] ⧸ I) := Ideal.Quotient.field I
  have hcardE : Nat.card (F[X] ⧸ I) = Nat.card F ^ P.natDegree := by
    rw [natCard_quotient_span_eq_polyNorm hP.ne_zero, polyNorm_of_ne_zero hP.ne_zero]
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hfinE : Finite (F[X] ⧸ I) := Nat.finite_of_card_ne_zero
    (hcardE ▸ pow_ne_zero _ (by omega))
  let _ : Fintype (F[X] ⧸ I) := Fintype.ofFinite (F[X] ⧸ I)
  let α : F[X] ⧸ I := Ideal.Quotient.mk I X
  have hdvd_iff : P ∣ (X ^ (Nat.card F ^ m) - X : F[X]) ↔ α ^ (Nat.card F ^ m) = α := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      sub_eq_zero]
  rw [hdvd_iff]
  have hpow_step : ∀ (r : ℕ) (x : F[X] ⧸ I), x ^ (Nat.card F ^ (P.natDegree * r)) = x := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      have hexp : Nat.card F ^ (P.natDegree * (r + 1)) =
          (Nat.card F ^ (P.natDegree * r)) * Nat.card (F[X] ⧸ I) := by
        rw [mul_add, mul_one, pow_add, hcardE]
      rw [hexp, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hadd_pow : ∀ (k : ℕ) (u v : F[X] ⧸ I),
      (u + v) ^ (Nat.card F ^ k) = u ^ (Nat.card F ^ k) + v ^ (Nat.card F ^ k) := by
    intro k
    induction k with
    | zero => intro u v; simp
    | succ k ih =>
      intro u v
      rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, Nat.card_eq_fintype_card]
      exact map_add (FiniteField.frobeniusAlgHom F (F[X] ⧸ I))
        (u ^ (Fintype.card F ^ k)) (v ^ (Fintype.card F ^ k))
  have hc_pow : ∀ (k : ℕ) (c : F), c ^ (Nat.card F ^ k) = c := by
    intro k c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]
  constructor
  · intro hα
    have hall : ∀ f : F[X], (Ideal.Quotient.mk I f) ^ (Nat.card F ^ m) = Ideal.Quotient.mk I f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, hadd_pow m, hp, hq]
      | monomial k c =>
        have hcomp : Ideal.Quotient.mk I (monomial k c) =
            algebraMap F (F[X] ⧸ I) c * α ^ k := by
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
        have hc : (algebraMap F (F[X] ⧸ I) c) ^ (Nat.card F ^ m) =
            algebraMap F (F[X] ⧸ I) c := by
          rw [← map_pow, hc_pow]
        rw [hcomp, mul_pow, hc, ← pow_mul, mul_comm k, pow_mul, hα]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (F[X] ⧸ I)ˣ)
    have hgpow : (g : F[X] ⧸ I) ^ (Nat.card F ^ m) = (g : F[X] ⧸ I) := by
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g : F[X] ⧸ I)
      simpa [hf] using hall f
    have hqm : 1 ≤ Nat.card F ^ m := Nat.one_le_pow m _ (by omega)
    have hgunit : g ^ (Nat.card F ^ m - 1) = 1 := by
      ext
      apply mul_right_cancel₀ g.ne_zero
      rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel hqm, hgpow, Units.val_one,
        one_mul]
    have hord : orderOf g ∣ Nat.card F ^ m - 1 := orderOf_dvd_of_pow_eq_one hgunit
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardE] at hord
    by_contra hndvd
    have hrem_pos : 0 < m % P.natDegree := Nat.pos_of_ne_zero fun h0 ↦
      hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : m % P.natDegree < P.natDegree := Nat.mod_lt m hP.natDegree_pos
    set Q := Nat.card F ^ P.natDegree
    set R := Nat.card F ^ (m % P.natDegree)
    have h1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
    have hcong : Nat.card F ^ m ≡ R [MOD Q - 1] := by
      have hdiv : m = P.natDegree * (m / P.natDegree) + m % P.natDegree :=
        (Nat.div_add_mod m P.natDegree).symm
      conv_lhs => rw [hdiv, pow_add]
      have hbase : Q ≡ 1 [MOD Q - 1] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        zify [h1]
        ring
      have hpow_mod : Nat.card F ^ (P.natDegree * (m / P.natDegree)) ≡ 1 [MOD Q - 1] := by
        rw [pow_mul]
        simpa [Q] using hbase.pow (m / P.natDegree)
      simpa [R] using hpow_mod.mul_right R
    have h1_mod : Nat.card F ^ m ≡ 1 [MOD Q - 1] := by
      rw [Nat.modEq_iff_dvd]
      obtain ⟨c, hc⟩ := hord
      refine ⟨-c, ?_⟩
      zify [hqm, h1] at hc ⊢
      linarith
    have hrem_mod : R ≡ 1 [MOD Q - 1] :=
      hcong.symm.trans h1_mod
    have hlt_pow : R < Q :=
      Nat.pow_lt_pow_right (by omega) hrem_lt
    have hge_two : 2 ≤ R :=
      hq.trans (Nat.le_self_pow hrem_pos.ne' (Nat.card F))
    rw [Nat.modEq_iff_dvd] at hrem_mod
    obtain ⟨c, hc⟩ := hrem_mod
    have hpos_d : 2 ≤ Q :=
      hq.trans (Nat.le_self_pow hP.natDegree_pos.ne' (Nat.card F))
    zify [h1, show 1 ≤ R by omega] at hc hlt_pow hge_two hpos_d
    have hQ1 : (1 : ℤ) ≤ (Q : ℤ) - 1 := by omega
    rcases le_or_gt c 0 with hc0 | hc1
    · rcases eq_or_lt_of_le hc0 with rfl | hneg
      · simp at hc; omega
      · have hc_le : c ≤ -1 := by omega
        have hmul : ((Q : ℤ) - 1) * c ≤ ((Q : ℤ) - 1) * (-1) :=
          mul_le_mul_of_nonneg_left hc_le (by omega)
        linarith
    · have : ((Q : ℤ) - 1) * 1 ≤ ((Q : ℤ) - 1) * c := by nlinarith
      linarith
  · rintro ⟨r, rfl⟩
    exact hpow_step r α

private lemma emultiplicity_irreducible_X_pow_card_pow_sub_X {P : F[X]} (hP : Irreducible P)
    {m : ℕ} (hm : 1 ≤ m) :
    emultiplicity P (X ^ (Nat.card F ^ m) - X : F[X]) = if P.natDegree ∣ m then 1 else 0 := by
  have hsep := separable_X_pow_card_pow_sub_X (F := F) hm
  have hsq : Squarefree (X ^ (Nat.card F ^ m) - X : F[X]) := hsep.squarefree
  by_cases hdvd : P.natDegree ∣ m
  · rw [ite_eq_left hdvd]
    have hPdvd : P ∣ (X ^ (Nat.card F ^ m) - X : F[X]) :=
      (dvd_X_pow_card_pow_sub_X_iff_natDegree_dvd hP hm).mpr hdvd
    have hle : emultiplicity P (X ^ (Nat.card F ^ m) - X : F[X]) ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have h2 : (2 : ℕ∞) ≤ emultiplicity P (X ^ (Nat.card F ^ m) - X : F[X]) :=
        ENat.add_one_le_iff (by decide) |>.mpr hgt
      have hp2 : P ^ 2 ∣ (X ^ (Nat.card F ^ m) - X : F[X]) := pow_dvd_of_le_emultiplicity h2
      exact hP.not_isUnit (hsq P (by simpa [sq] using hp2))
    have hge : (1 : ℕ∞) ≤ emultiplicity P (X ^ (Nat.card F ^ m) - X : F[X]) :=
      le_emultiplicity_of_pow_dvd (by simpa using hPdvd)
    exact le_antisymm hle hge
  · rw [ite_eq_right hdvd]
    have hndvd : ¬ P ∣ (X ^ (Nat.card F ^ m) - X : F[X]) := fun h ↦
      hdvd ((dvd_X_pow_card_pow_sub_X_iff_natDegree_dvd hP hm).mp h)
    exact emultiplicity_eq_zero.mpr hndvd

private lemma card_monicPolysOfNatDegree_dvd {P : F[X]} (hPm : P.Monic) (i j : ℕ)
    {_ : DecidablePred fun a : F[X] ↦ P ^ j ∣ a} :
    ((monicPolysOfNatDegree F i).filter fun a ↦ P ^ j ∣ a).card =
      if j * P.natDegree ≤ i then Nat.card F ^ (i - j * P.natDegree) else 0 := by
  classical
  by_cases hle : j * P.natDegree ≤ i
  · rw [ite_eq_left hle]
    let f : F[X] → F[X] := fun b ↦ P ^ j * b
    have hfinj : Function.Injective f := mul_right_injective₀ (pow_ne_zero j hPm.ne_zero)
    have himg : (monicPolysOfNatDegree F (i - j * P.natDegree)).image f =
        (monicPolysOfNatDegree F i).filter fun a ↦ P ^ j ∣ a := by
      ext a
      simp only [Finset.mem_image, mem_monicPolysOfNatDegree, Finset.mem_filter]
      constructor
      · rintro ⟨b, ⟨hbm, hbdeg⟩, rfl⟩
        refine ⟨⟨(hPm.pow j).mul hbm, ?_⟩, dvd_mul_right _ _⟩
        rw [(hPm.pow j).natDegree_mul hbm, hPm.natDegree_pow, hbdeg]
        omega
      · rintro ⟨⟨ham, hadeg⟩, ⟨b, rfl⟩⟩
        have hbm : b.Monic := by
          rw [Monic.def] at ham ⊢
          have hlc := leadingCoeff_mul (P ^ j) b
          rwa [ham, (hPm.pow j).leadingCoeff, one_mul, eq_comm] at hlc
        have hbdeg : b.natDegree = i - j * P.natDegree := by
          rw [(hPm.pow j).natDegree_mul hbm, hPm.natDegree_pow] at hadeg
          omega
        exact ⟨b, ⟨hbm, hbdeg⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hfinj, card_monicPolysOfNatDegree]
  · rw [ite_eq_right hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hdvd
    obtain ⟨ham, hadeg⟩ := mem_monicPolysOfNatDegree i |>.mp ha
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd ham.ne_zero
    rw [hPm.natDegree_pow] at hdeg_le
    omega

private lemma emultiplicity_monic_irreducible_carlitzMonicProd {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (i : ℕ) :
    emultiplicity P (carlitzMonicProd F i) =
      ((∑ j ∈ Finset.Icc 1 (i / P.natDegree), Nat.card F ^ (i - j * P.natDegree) : ℕ) : ℕ∞) := by
  classical
  have hdpos : 0 < P.natDegree := hPi.natDegree_pos
  have hprod : emultiplicity P (carlitzMonicProd F i) =
      ∑ a ∈ monicPolysOfNatDegree F i, emultiplicity P a := by
    rw [carlitzMonicProd_def]
    induction (monicPolysOfNatDegree F i) using Finset.induction_on with
    | empty => simp [emultiplicity_eq_zero.mpr hPi.not_dvd_one]
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has,
        emultiplicity_mul hPi.prime, ih]
  rw [hprod]
  have hfin : ∀ a ∈ monicPolysOfNatDegree F i, FiniteMultiplicity P a := fun a ha ↦
    FiniteMultiplicity.of_not_isUnit hPi.not_isUnit
      (mem_monicPolysOfNatDegree i |>.mp ha).1.ne_zero
  have hcast_sum : ∑ a ∈ monicPolysOfNatDegree F i, emultiplicity P a =
      ((∑ a ∈ monicPolysOfNatDegree F i, multiplicity P a : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha ↦ (hfin a ha).emultiplicity_eq_multiplicity
  rw [hcast_sum]
  congr 1
  have hmulti : ∀ a ∈ monicPolysOfNatDegree F i,
      multiplicity P a = ∑ j ∈ Finset.Icc 1 (i / P.natDegree), if P ^ j ∣ a then 1 else 0 := by
    intro a ha
    obtain ⟨ham, hadeg⟩ := mem_monicPolysOfNatDegree i |>.mp ha
    have hle_div : multiplicity P a ≤ i / P.natDegree := by
      have hp : P ^ multiplicity P a ∣ a := pow_multiplicity_dvd P a
      have hdeg := Polynomial.natDegree_le_of_dvd hp ham.ne_zero
      rw [hPm.natDegree_pow] at hdeg
      exact (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
    have hcard_eq : (Finset.Icc 1 (multiplicity P a)).card = multiplicity P a := by simp
    conv_lhs => rw [← hcard_eq]
    have hfilt : (Finset.Icc 1 (i / P.natDegree)).filter (fun j ↦ P ^ j ∣ a) =
        Finset.Icc 1 (multiplicity P a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, _⟩, hdvd⟩
        exact ⟨hj1, (hfin a ha).le_multiplicity_of_pow_dvd hdvd⟩
      · rintro ⟨hj1, hjle⟩
        exact ⟨⟨hj1, hjle.trans hle_div⟩, (hfin a ha).pow_dvd_iff_le_multiplicity.mpr hjle⟩
    rw [← hfilt, Finset.card_filter]
  rw [Finset.sum_congr rfl hmulti, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j * P.natDegree ≤ i :=
    (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hj).2
  rw [← Finset.card_filter, card_monicPolysOfNatDegree_dvd hPm i j, ite_eq_left hjle]

variable (F)

/-- **Carlitz's monic degree-product recurrence**:
`D_{i+1} = (X^{q^{i+1}} - X) * D_i^q`. -/
theorem carlitzMonicProd_succ (i : ℕ) :
    carlitzMonicProd F (i + 1) =
      (X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F := by
  classical
  have hm_lhs : (carlitzMonicProd F (i + 1)).Monic := carlitzMonicProd_monic F (i + 1)
  have hm_rhs : ((X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F).Monic :=
    (monic_X_pow_card_pow_sub_X (by omega)).mul ((carlitzMonicProd_monic F i).pow _)
  refine eq_of_monic_of_associated hm_lhs hm_rhs ?_
  rw [UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
    hm_lhs.ne_zero hm_rhs.ne_zero]
  ext P
  by_cases hPi : Irreducible P
  · by_cases hPnorm : normalize P = P
    · have hPm : P.Monic := hPnorm ▸ Polynomial.monic_normalize hPi.ne_zero
      have hem : emultiplicity P (carlitzMonicProd F (i + 1)) =
          emultiplicity P
            ((X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F) := by
        rw [emultiplicity_mul hPi.prime, emultiplicity_pow hPi.prime,
          emultiplicity_monic_irreducible_carlitzMonicProd hPm hPi (i + 1),
          emultiplicity_monic_irreducible_carlitzMonicProd hPm hPi i,
          emultiplicity_irreducible_X_pow_card_pow_sub_X hPi (by omega)]
        set d := P.natDegree
        have hdpos : 0 < d := hPi.natDegree_pos
        set q := Nat.card F
        norm_cast
        by_cases hdvd : d ∣ i + 1
        · rw [ite_eq_left hdvd]
          obtain ⟨k, hk⟩ := hdvd
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · omega
            · exact hkpos
          have hdiv1 : (i + 1) / d = k := by
            rw [hk, Nat.mul_div_cancel_left k hdpos]
          have hdiv0 : i / d = k - 1 := by
            have hi_eq : i = d * (k - 1) + (d - 1) := by
              have hdk : d * k = d * (k - 1) + d := by
                zify [hk1]
                ring
              omega
            rw [hi_eq, Nat.mul_add_div hdpos, Nat.div_eq_of_lt (by omega), add_zero]
          rw [hdiv1, hdiv0,
            show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
            hk, mul_comm k d, Nat.sub_self, pow_zero, Finset.mul_sum]
          have himg_eq : Finset.Icc 1 (k - 1) = (Finset.Ioc 1 k).image (fun j ↦ j - 1) := by
            ext r
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ioc]
            constructor
            · intro hr; exact ⟨r + 1, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          have himg_sum :
              ∑ r ∈ Finset.Icc 1 (k - 1), q * q ^ (i - r * d) =
              ∑ j ∈ Finset.Ioc 1 k, q * q ^ (i - (j - 1) * d) := by
            conv_lhs => rw [himg_eq]
            exact Finset.sum_image (g := fun j ↦ j - 1) fun j₁ hj₁ j₂ hj₂ heq ↦ by
              simp only [Finset.mem_coe, Finset.mem_Ioc] at hj₁ hj₂; dsimp at heq; omega
          rw [show ∑ r ∈ Finset.Icc 1 (k - 1), q * q ^ (i - r * d) =
              ∑ j ∈ Finset.Ioc 1 k, q * q ^ (i - (j - 1) * d) from himg_sum]
          congr 1
          conv_lhs => rw [himg_eq]
          rw [Finset.sum_image (g := fun j ↦ j - 1) fun j₁ hj₁ j₂ hj₂ heq ↦ by
            simp only [Finset.mem_coe, Finset.mem_Ioc] at hj₁ hj₂; dsimp at heq; omega]
          exact Finset.sum_congr rfl fun j hj ↦ by
            simp only [Finset.mem_Ioc] at hj
            have hexp : d * k - (j - 1) * d = (i - (j - 1) * d) + 1 := by
              have hle1 : (j - 1) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
              have hdk : d * k = (k - 1) * d + d := by
                zify [hk1]
                ring
              omega
            rw [hexp, pow_succ']
        · rw [ite_eq_right hdvd, zero_add]
          have hdiv_eq : (i + 1) / d = i / d := by
            have hsucc_div : (i + 1) / d = i / d + if d ∣ i + 1 then 1 else 0 := Nat.succ_div
            rw [hsucc_div, ite_eq_right hdvd, add_zero]
          rw [hdiv_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j * d ≤ i := (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hj).2
          have hexp : i + 1 - j * d = (i - j * d) + 1 := by omega
          rw [hexp, pow_succ']
      have hfin1 : FiniteMultiplicity P (carlitzMonicProd F (i + 1)) :=
        FiniteMultiplicity.of_not_isUnit hPi.not_isUnit hm_lhs.ne_zero
      have hfin2 : FiniteMultiplicity P
          ((X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F) :=
        FiniteMultiplicity.of_not_isUnit hPi.not_isUnit hm_rhs.ne_zero
      rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity] at hem
      have hmult : multiplicity P (carlitzMonicProd F (i + 1)) =
          multiplicity P ((X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F) :=
        Nat.cast_injective hem
      have hcnt1 := UniqueFactorizationMonoid.count_normalizedFactors_eq
        (p := P) (x := carlitzMonicProd F (i + 1)) hPi hPnorm
        (pow_multiplicity_dvd P _)
        (fun hdvd ↦ by
          have hle := le_emultiplicity_of_pow_dvd hdvd
          rw [hfin1.emultiplicity_eq_multiplicity] at hle
          exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self _))
      have hcnt2 := UniqueFactorizationMonoid.count_normalizedFactors_eq
        (p := P) (x := (X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F)
        hPi hPnorm (pow_multiplicity_dvd P _)
        (fun hdvd ↦ by
          have hle := le_emultiplicity_of_pow_dvd hdvd
          rw [hfin2.emultiplicity_eq_multiplicity] at hle
          exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self _))
      rw [hcnt1, hcnt2, hmult]
    · have h1 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
          (carlitzMonicProd F (i + 1))) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦
          hPnorm (UniqueFactorizationMonoid.normalize_normalized_factor P hmem)
      have h2 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
          ((X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F)) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦
          hPnorm (UniqueFactorizationMonoid.normalize_normalized_factor P hmem)
      rw [h1, h2]
  · have h1 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
        (carlitzMonicProd F (i + 1))) = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦
        hPi (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem)
    have h2 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
        ((X ^ (Nat.card F ^ (i + 1)) - X) * carlitzMonicProd F i ^ Nat.card F)) = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦
        hPi (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem)
    rw [h1, h2]

end CarlitzMonicProd

section CarlitzFactorial

variable (F : Type*) [Field F] [Finite F]

/-- The Carlitz factorial $\Pi_{F[X]}(n) = \prod_{i \ge 0} D_i^{n_i}$ for
$n = \sum_{i \ge 0} n_i q^i$ ($q = \lvert F \rvert$, $0 \le n_i < q$). -/
def carlitzFactorial (n : ℕ) : F[X] :=
  ∏ i ∈ Finset.range (n + 1), carlitzMonicProd F i ^ ((n / Nat.card F ^ i) % Nat.card F)

/-- Definitional unfolding of `Polynomial.carlitzFactorial`. -/
theorem carlitzFactorial_def (n : ℕ) :
    carlitzFactorial F n =
      ∏ i ∈ Finset.range (n + 1), carlitzMonicProd F i ^ ((n / Nat.card F ^ i) % Nat.card F) := by
  unfold carlitzFactorial
  rfl

/-- At `n = 0`, `carlitzFactorial F 0 = 1`. -/
@[simp, grind =]
theorem carlitzFactorial_zero : carlitzFactorial F 0 = 1 := by
  simp [carlitzFactorial_def]

/-- Every Carlitz factorial `carlitzFactorial F n` is monic. -/
theorem carlitzFactorial_monic (n : ℕ) : (carlitzFactorial F n).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (carlitzMonicProd_monic F i).pow _

/-- Every Carlitz factorial `carlitzFactorial F n` is nonzero. -/
theorem carlitzFactorial_ne_zero (n : ℕ) : carlitzFactorial F n ≠ 0 :=
  (carlitzFactorial_monic F n).ne_zero

private lemma carlitzFactorial_eq_prod_range {n M : ℕ} (hM : n < M) :
    carlitzFactorial F n =
      ∏ i ∈ Finset.range M, carlitzMonicProd F i ^ ((n / Nat.card F ^ i) % Nat.card F) := by
  rw [carlitzFactorial_def]
  refine Finset.prod_subset (Finset.range_mono (Nat.succ_le_of_lt hM)) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hlt : n < Nat.card F ^ i :=
    calc n < i := Nat.lt_of_succ_le hi
      _ < Nat.card F ^ i := Nat.lt_pow_self hq
  simp [Nat.div_eq_of_lt hlt]

variable {F}

private lemma div_pow_mul_eq_sum_digits {q m j : ℕ} (hq : 2 ≤ q) (hm : m < q ^ (m + 1)) :
    m / q ^ j = ∑ i ∈ Finset.Icc j m, ((m / q ^ i) % q) * q ^ (i - j) := by
  have hqpos : 0 < q := by omega
  have hbase : ∀ k : ℕ, m % q ^ k = ∑ i ∈ Finset.range k, ((m / q ^ i) % q) * q ^ i := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hdiv : m % q ^ (k + 1) = q ^ k * ((m / q ^ k) % q) + m % q ^ k := by
        have h1 : m = q ^ k * (m / q ^ k) + m % q ^ k := (Nat.div_add_mod m (q ^ k)).symm
        have h2 : m / q ^ k = q * ((m / q ^ k) / q) + (m / q ^ k) % q :=
          (Nat.div_add_mod (m / q ^ k) q).symm
        have h3 : (m / q ^ k) / q = m / q ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
        rw [h3] at h2
        have hlt : q ^ k * ((m / q ^ k) % q) + m % q ^ k < q ^ (k + 1) := by
          have hr1 : m % q ^ k < q ^ k := Nat.mod_lt m (pow_pos hqpos k)
          have hr2 : (m / q ^ k) % q + 1 ≤ q := Nat.succ_le_of_lt (Nat.mod_lt _ hqpos)
          calc q ^ k * ((m / q ^ k) % q) + m % q ^ k
              < q ^ k * ((m / q ^ k) % q) + q ^ k := Nat.add_lt_add_left hr1 _
            _ = q ^ k * ((m / q ^ k) % q + 1) := by ring
            _ ≤ q ^ k * q := Nat.mul_le_mul_left _ hr2
            _ = q ^ (k + 1) := (pow_succ q k).symm
        have heq : m = q ^ (k + 1) * (m / q ^ (k + 1)) +
            (q ^ k * ((m / q ^ k) % q) + m % q ^ k) := by
          calc m = q ^ k * (q * (m / q ^ (k + 1)) + (m / q ^ k) % q) + m % q ^ k := by
                conv_lhs => rw [h1, h2]
            _ = q ^ (k + 1) * (m / q ^ (k + 1)) + (q ^ k * ((m / q ^ k) % q) + m % q ^ k) := by
                rw [pow_succ]; ring
        conv_lhs => rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hdiv]
      ring
  have hfull : m = ∑ i ∈ Finset.range (m + 1), ((m / q ^ i) % q) * q ^ i := by
    rw [← hbase (m + 1), Nat.mod_eq_of_lt hm]
  rcases lt_or_ge m j with hlt | hle
  · have hzero : m / q ^ j = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.le_of_lt (Nat.lt_pow_self hq)))
    have hemp : Finset.Icc j m = ∅ := Finset.Icc_eq_empty_of_lt hlt
    rw [hzero, hemp, Finset.sum_empty]
  · have hsplit : Finset.range (m + 1) = Finset.range j ∪ Finset.Icc j m := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Icc j m) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2
      omega
    have hlow_lt : (∑ i ∈ Finset.range j, ((m / q ^ i) % q) * q ^ i) < q ^ j := by
      rw [← hbase j]
      exact Nat.mod_lt m (pow_pos hqpos j)
    have hhigh_eq : (∑ i ∈ Finset.Icc j m, ((m / q ^ i) % q) * q ^ i) =
        q ^ j * ∑ i ∈ Finset.Icc j m, ((m / q ^ i) % q) * q ^ (i - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : j ≤ i := (Finset.mem_Icc.mp hi).1
      calc ((m / q ^ i) % q) * q ^ i
          = ((m / q ^ i) % q) * (q ^ j * q ^ (i - j)) := by rw [← pow_add, Nat.add_sub_cancel' hij]
        _ = q ^ j * (((m / q ^ i) % q) * q ^ (i - j)) := by ring
    conv_lhs => rw [hfull, hsplit, Finset.sum_union hdisj, add_comm, hhigh_eq]
    rw [Nat.mul_add_div (pow_pos hqpos j), Nat.div_eq_of_lt hlow_lt, add_zero]

/-- For a monic irreducible polynomial `P : F[X]`, its multiplicity in `carlitzFactorial F n` is
`Nat.legendreWeight (Nat.card F ^ P.natDegree) n`. -/
theorem emultiplicity_irreducible_carlitzFactorial {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (n : ℕ) :
    emultiplicity P (carlitzFactorial F n) =
      (Nat.legendreWeight (Nat.card F ^ P.natDegree) n : ℕ∞) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hdpos : 0 < P.natDegree := hPi.natDegree_pos
  have hprod : emultiplicity P (carlitzFactorial F n) =
      ∑ i ∈ Finset.range (n + 1),
        (((n / Nat.card F ^ i) % Nat.card F : ℕ) : ℕ∞) *
          emultiplicity P (carlitzMonicProd F i) := by
    rw [carlitzFactorial_def]
    induction (Finset.range (n + 1)) using Finset.induction_on with
    | empty => simp [emultiplicity_eq_zero.mpr hPi.not_dvd_one]
    | insert j s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has,
        emultiplicity_mul hPi.prime, emultiplicity_pow hPi.prime, ih]
  rw [hprod]
  simp_rw [emultiplicity_monic_irreducible_carlitzMonicProd hPm hPi]
  set q := Nat.card F
  set d := P.natDegree
  norm_cast
  have hqd : 2 ≤ q ^ d := hq.trans (Nat.le_self_pow hdpos.ne' q)
  rw [Nat.legendreWeight_def]
  have hrewrite :
      ∑ i ∈ Finset.range (n + 1),
        ((n / q ^ i) % q) * ∑ j ∈ Finset.Icc 1 (i / d), q ^ (i - j * d) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.Icc 1 n, if j * d ≤ i then ((n / q ^ i) % q) * q ^ (i - j * d) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 (i / d) ⊆ Finset.Icc 1 n := by
      intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans ((Nat.div_le_self i d).trans hin)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j * d ≤ i := (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hj).2
      rw [ite_eq_left hjle]
    · intro j hj hnot
      have hgt : i / d < j := by
        simp only [Finset.mem_Icc] at hj hnot
        omega
      have hnotle : ¬ j * d ≤ i := fun hle ↦
        not_le_of_gt hgt ((Nat.le_div_iff_mul_le hdpos).mpr hle)
      rw [ite_eq_right hnotle]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilter :
      ∑ i ∈ Finset.range (n + 1), (if j * d ≤ i then ((n / q ^ i) % q) * q ^ (i - j * d) else 0) =
      ∑ i ∈ Finset.Icc (j * d) n, ((n / q ^ i) % q) * q ^ (i - j * d) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfilter, ← pow_mul, mul_comm j d]
  have hn_lt : n < q ^ (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_pow_self hq)
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
  exact (div_pow_mul_eq_sum_digits hq hn_lt).symm

variable (F)

private lemma hasFiniteQuotients_polynomial : Ring.HasFiniteQuotients F[X] where
  finiteQuotient {I} hI := by
    let g : F[X] := Submodule.IsPrincipal.generator I
    have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg0 : g ≠ 0 := by
      intro h0
      apply hI
      rw [hg_span, h0, Ideal.span_singleton_eq_bot]
    rw [hg_span]
    refine Nat.finite_of_card_ne_zero ?_
    rw [natCard_quotient_span_eq_polyNorm hg0]
    exact (polyNorm_pos_iff.mpr hg0).ne'

/-- **Identification of the Bhargava factorial of `F[X]` with the Carlitz factorial ideal**:
`bhargavaFactorial F[X] Set.univ n = Ideal.span {carlitzFactorial F n}`. -/
theorem bhargavaFactorial_polynomial_univ (n : ℕ) :
    bhargavaFactorial F[X] Set.univ n = Ideal.span {carlitzFactorial F n} := by
  have _ : Ring.HasFiniteQuotients F[X] := hasFiniteQuotients_polynomial F
  have hne_lhs : bhargavaFactorial F[X] Set.univ n ≠ ⊥ := bhargavaFactorial_ne_bot F[X] Set.univ n
  have hne_rhs : Ideal.span {carlitzFactorial F n} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (carlitzFactorial_ne_zero F n)
  have h0_lhs : bhargavaFactorial F[X] Set.univ n ≠ 0 := by simpa [Ideal.zero_eq_bot] using hne_lhs
  have h0_rhs : Ideal.span {carlitzFactorial F n} ≠ 0 := by simpa [Ideal.zero_eq_bot] using hne_rhs
  rw [← Ideal.finprod_heightOneSpectrum_factorization h0_lhs,
    ← Ideal.finprod_heightOneSpectrum_factorization h0_rhs]
  refine finprod_congr fun p ↦ ?_
  simp only [HeightOneSpectrum.maxPowDividing]
  congr 1
  rw [bhargavaFactorial_univ_eq_finprod_legendreWeight,
    Ideal.count_finprod_asIdeal_pow (by
      refine (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le (S := F[X]) n).subset
        fun v hv ↦ ?_
      simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top] at hv
      by_contra hnot
      simp only [Set.mem_ofPred_eq, Submodule.cardQuot_apply, not_le] at hnot
      exact hv (by rw [Nat.legendreWeight_eq_zero_of_lt hnot, pow_zero, Ideal.one_eq_top])) p]
  let g₀ : F[X] := Submodule.IsPrincipal.generator p.asIdeal
  have hg₀_span : p.asIdeal = Ideal.span {g₀} :=
    (Submodule.IsPrincipal.span_singleton_generator p.asIdeal).symm
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    apply p.ne_bot
    rw [hg₀_span, h0, Ideal.span_singleton_eq_bot]
  have hg₀_irr : Irreducible g₀ := by
    have hp_prime : Prime (Ideal.span {g₀}) := by
      rw [← hg₀_span]
      exact Ideal.prime_of_isPrime p.ne_bot p.isPrime
    rw [Ideal.prime_iff_isPrime, Ideal.span_singleton_prime hg₀_ne] at hp_prime
    · exact hp_prime.irreducible
    · intro h0
      apply p.ne_bot
      rw [hg₀_span, h0]
  have hlc : g₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg₀_irr.ne_zero
  let P : F[X] := C g₀.leadingCoeff⁻¹ * g₀
  have hPm : P.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hassoc : Associated g₀ P :=
    (associated_unit_mul_left g₀ _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm
  have hPi : Irreducible P := hassoc.irreducible_iff.mp hg₀_irr
  have hp_span : p.asIdeal = Ideal.span {P} := by
    rw [hg₀_span]
    exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
  have hcard_p : Nat.card (F[X] ⧸ p.asIdeal) = Nat.card F ^ P.natDegree := by
    rw [hp_span, natCard_quotient_span_eq_polyNorm hPi.ne_zero, polyNorm_of_ne_zero hPi.ne_zero]
  rw [hcard_p]
  have hcount_span :
      (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {carlitzFactorial F n})).factors =
        multiplicity P (carlitzFactorial F n) := by
    have hfin_el : FiniteMultiplicity P (carlitzFactorial F n) :=
      FiniteMultiplicity.of_not_isUnit hPi.not_isUnit (carlitzFactorial_ne_zero F n)
    have hkey : ∀ k : ℕ,
        k ≤ (Associates.mk p.asIdeal).count
          (Associates.mk (Ideal.span {carlitzFactorial F n})).factors ↔
          k ≤ multiplicity P (carlitzFactorial F n) := fun k ↦ by
      rw [p.le_count_associates_iff_le_pow hne_rhs, hp_span, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_span_singleton, hfin_el.pow_dvd_iff_le_multiplicity]
    exact le_antisymm ((hkey _).mp le_rfl) ((hkey _).mpr le_rfl)
  rw [hcount_span]
  have hem := emultiplicity_irreducible_carlitzFactorial hPm hPi n
  have hfin_el : FiniteMultiplicity P (carlitzFactorial F n) :=
    FiniteMultiplicity.of_not_isUnit hPi.not_isUnit (carlitzFactorial_ne_zero F n)
  rw [hfin_el.emultiplicity_eq_multiplicity] at hem
  exact Nat.cast_injective hem.symm

private lemma carlitzMonicProd_eq_mul_prod_X_pow_sub_X (v : ℕ) :
    carlitzMonicProd F v =
      (∏ i ∈ Finset.range v, carlitzMonicProd F i ^ (Nat.card F - 1)) *
        ∏ j ∈ Finset.Icc 1 v, (X ^ (Nat.card F ^ j) - X) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  induction v with
  | zero => simp
  | succ v ih =>
    rw [carlitzMonicProd_succ, Finset.prod_range_succ,
      show Finset.Icc 1 (v + 1) = insert (v + 1) (Finset.Icc 1 v) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp)]
    have hpow : carlitzMonicProd F v ^ Nat.card F =
        carlitzMonicProd F v ^ (Nat.card F - 1) * carlitzMonicProd F v := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    conv_lhs =>
      arg 2
      arg 2
      rw [ih]
    ring

/-- **Carlitz's carry recurrence** (`\eqref{eq:carlitz-recurrence}`):
`Π_{F[X]}(n + 1) = Π_{F[X]}(n) * ∏_{j=1}^{v_q(n + 1)} (X^{q^j} - X)`. -/
theorem carlitzFactorial_succ (n : ℕ) :
    carlitzFactorial F (n + 1) =
      carlitzFactorial F n *
        ∏ j ∈ Finset.Icc 1 (multiplicity (Nat.card F) (n + 1)),
          (X ^ (Nat.card F ^ j) - X) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  set q := Nat.card F
  have hfin : FiniteMultiplicity q (n + 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by omega, Nat.succ_pos n⟩
  set v := multiplicity q (n + 1)
  have hqvdvd : q ^ v ∣ n + 1 := pow_multiplicity_dvd q (n + 1)
  have hqv1_ndvd : ¬ q ^ (v + 1) ∣ n + 1 :=
    hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self v)
  obtain ⟨c, hc⟩ := hqvdvd
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp at hc
    · exact hpos
  have hq_ndvd_c : ¬ q ∣ c := by
    intro hqc
    obtain ⟨d, rfl⟩ := hqc
    apply hqv1_ndvd
    refine ⟨d, ?_⟩
    rw [hc, pow_succ]
    ring
  have hv_le : v ≤ n := by
    have h1 : v < q ^ v := Nat.lt_pow_self hq
    have h2 : q ^ v ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) ⟨c, hc⟩
    omega
  rw [carlitzFactorial_eq_prod_range F (n := n) (M := n + 2) (by omega),
    carlitzFactorial_def F (n + 1)]
  have hdigit_lt : ∀ i < v, (n / q ^ i) % q = q - 1 ∧ ((n + 1) / q ^ i) % q = 0 := by
    intro i hi
    have hqiv : q ^ (i + 1) ∣ n + 1 := dvd_trans (pow_dvd_pow q hi) ⟨c, hc⟩
    obtain ⟨d, hd⟩ := hqiv
    have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd
      · exact hpos
    have hqi_pos : 0 < q ^ i := pow_pos (by omega) i
    have hsucc_div : (n + 1) / q ^ i = q * d := by
      rw [hd, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ hqi_pos]
    have hn_eq : n = q ^ i * (q * (d - 1) + (q - 1)) + (q ^ i - 1) := by
      have h1 : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
      have h2 : q ^ (i + 1) * d = q ^ i * (q * (d - 1) + (q - 1)) + q ^ i := by
        zify [h1, hd_pos, show 1 ≤ q by omega]
        rw [pow_succ]
        ring
      omega
    have hn_div : n / q ^ i = q * (d - 1) + (q - 1) := by
      rw [hn_eq, Nat.mul_add_div hqi_pos,
        Nat.div_eq_of_lt (by have : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega); omega), add_zero]
    refine ⟨?_, ?_⟩
    · rw [hn_div, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [hsucc_div, Nat.mul_mod_right]
  have hdigit_eq : ((n + 1) / q ^ v) % q = (n / q ^ v) % q + 1 := by
    have hqv_pos : 0 < q ^ v := pow_pos (by omega) v
    have hsucc_div : (n + 1) / q ^ v = c := by
      rw [hc, Nat.mul_div_cancel_left _ hqv_pos]
    have h1 : 1 ≤ q ^ v := Nat.one_le_pow v q (by omega)
    have hn_eq : n = q ^ v * (c - 1) + (q ^ v - 1) := by
      have h2 : q ^ v * c = q ^ v * (c - 1) + q ^ v := by
        zify [h1, hc_pos]
        ring
      omega
    have hn_div : n / q ^ v = c - 1 := by
      rw [hn_eq, Nat.mul_add_div hqv_pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    rw [hsucc_div, hn_div]
    have hc_mod_ne : c % q ≠ 0 := fun h0 ↦ hq_ndvd_c (Nat.dvd_of_mod_eq_zero h0)
    have hc_mod_pos : 1 ≤ c % q := Nat.one_le_iff_ne_zero.mpr hc_mod_ne
    have hc_mod_lt : c % q < q := Nat.mod_lt c (by omega)
    have hc_decomp : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
    have hc1_decomp : c - 1 = q * (c / q) + (c % q - 1) := by omega
    have hmod_eq : (c - 1) % q = c % q - 1 := by
      rw [hc1_decomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hdigit_gt : ∀ i > v, ((n + 1) / q ^ i) % q = (n / q ^ i) % q := by
    intro i hi
    have hqi_pos : 0 < q ^ i := pow_pos (by omega) i
    have hqiv_pos : 0 < q ^ (i - v) := pow_pos (by omega) (i - v)
    have hqi_split : q ^ i = q ^ v * q ^ (i - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le]
    have hsucc_div : (n + 1) / q ^ i = c / q ^ (i - v) := by
      rw [hc, hqi_split, Nat.mul_div_mul_left _ _ (pow_pos (by omega) v)]
    have hndvd_c : ¬ q ^ (i - v) ∣ c := by
      intro hd
      apply hq_ndvd_c
      exact dvd_trans (dvd_pow_self q (by omega)) hd
    have h1 : 1 ≤ q ^ v := Nat.one_le_pow v q (by omega)
    have hn_base : n = q ^ v * (c - 1) + (q ^ v - 1) := by
      have h2 : q ^ v * c = q ^ v * (c - 1) + q ^ v := by
        zify [h1, hc_pos]
        ring
      omega
    have hn_eq : n = q ^ i * ((c - 1) / q ^ (i - v)) +
        (q ^ v * ((c - 1) % q ^ (i - v)) + (q ^ v - 1)) := by
      have hc_div_mod : c - 1 = q ^ (i - v) * ((c - 1) / q ^ (i - v)) + (c - 1) % q ^ (i - v) :=
        (Nat.div_add_mod (c - 1) (q ^ (i - v))).symm
      rw [hn_base, hqi_split]
      conv_lhs => rw [hc_div_mod]
      ring
    have hrem_lt : q ^ v * ((c - 1) % q ^ (i - v)) + (q ^ v - 1) < q ^ i := by
      have h2 : (c - 1) % q ^ (i - v) + 1 ≤ q ^ (i - v) :=
        Nat.succ_le_of_lt (Nat.mod_lt _ hqiv_pos)
      calc q ^ v * ((c - 1) % q ^ (i - v)) + (q ^ v - 1)
          < q ^ v * ((c - 1) % q ^ (i - v)) + q ^ v := by omega
        _ = q ^ v * ((c - 1) % q ^ (i - v) + 1) := by ring
        _ ≤ q ^ v * q ^ (i - v) := Nat.mul_le_mul_left _ h2
        _ = q ^ i := hqi_split.symm
    have hn_div : n / q ^ i = (c - 1) / q ^ (i - v) := by
      rw [hn_eq, Nat.mul_add_div hqi_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hdiv_same : c / q ^ (i - v) = (c - 1) / q ^ (i - v) := by
      have hc_mod_ne : c % q ^ (i - v) ≠ 0 := fun h0 ↦ hndvd_c (Nat.dvd_of_mod_eq_zero h0)
      have hc_mod_pos : 1 ≤ c % q ^ (i - v) := Nat.one_le_iff_ne_zero.mpr hc_mod_ne
      have hc_mod_lt : c % q ^ (i - v) < q ^ (i - v) := Nat.mod_lt c hqiv_pos
      have hc_decomp : c = q ^ (i - v) * (c / q ^ (i - v)) + c % q ^ (i - v) :=
        (Nat.div_add_mod c (q ^ (i - v))).symm
      set qiv := q ^ (i - v)
      have hc1_decomp : c - 1 = qiv * (c / qiv) + (c % qiv - 1) := by omega
      have hrem_small : c % qiv - 1 < qiv := by omega
      rw [hc1_decomp, Nat.mul_add_div hqiv_pos, Nat.div_eq_of_lt hrem_small, add_zero]
    rw [hsucc_div, hn_div, hdiv_same]
  have hsplit : Finset.range (n + 2) =
      Finset.range v ∪ insert v (Finset.Icc (v + 1) (n + 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.range v) (insert v (Finset.Icc (v + 1) (n + 1))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hi1 hi2
    omega
  have hv_not_mem : v ∉ Finset.Icc (v + 1) (n + 1) := by simp
  have hprod_lhs :
      ∏ i ∈ Finset.range (n + 2), carlitzMonicProd F i ^ (((n + 1) / q ^ i) % q) =
      carlitzMonicProd F v ^ ((n / q ^ v) % q + 1) *
        ∏ i ∈ Finset.Icc (v + 1) (n + 1), carlitzMonicProd F i ^ ((n / q ^ i) % q) := by
    rw [hsplit, Finset.prod_union hdisj1, Finset.prod_insert hv_not_mem]
    have hlow1 : ∏ i ∈ Finset.range v, carlitzMonicProd F i ^ (((n + 1) / q ^ i) % q) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [(hdigit_lt i (Finset.mem_range.mp hi)).2, pow_zero]
    have hhigh1 :
        ∏ i ∈ Finset.Icc (v + 1) (n + 1), carlitzMonicProd F i ^ (((n + 1) / q ^ i) % q) =
        ∏ i ∈ Finset.Icc (v + 1) (n + 1), carlitzMonicProd F i ^ ((n / q ^ i) % q) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hdigit_gt i (by have := (Finset.mem_Icc.mp hi).1; omega)]
    rw [hlow1, one_mul, hdigit_eq, hhigh1]
  have hprod_rhs :
      ∏ i ∈ Finset.range (n + 2), carlitzMonicProd F i ^ ((n / q ^ i) % q) =
      (∏ i ∈ Finset.range v, carlitzMonicProd F i ^ (q - 1)) *
        carlitzMonicProd F v ^ ((n / q ^ v) % q) *
        ∏ i ∈ Finset.Icc (v + 1) (n + 1), carlitzMonicProd F i ^ ((n / q ^ i) % q) := by
    rw [hsplit, Finset.prod_union hdisj1, Finset.prod_insert hv_not_mem, mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(hdigit_lt i (Finset.mem_range.mp hi)).1]
  rw [hprod_lhs, hprod_rhs, pow_succ']
  conv_lhs =>
    arg 1
    arg 1
    rw [carlitzMonicProd_eq_mul_prod_X_pow_sub_X F v]
  dsimp only [q]
  ring

end CarlitzFactorial

section CarlitzDegrees

variable (F : Type*) [Field F] [Finite F]

/-- Exact degree formula for the Carlitz factorial:
`deg Π_{F[X]}(n) = ∑_{i=0}^n i * ((n / q^i) % q) * q^i`. -/
theorem natDegree_carlitzFactorial (n : ℕ) :
    (carlitzFactorial F n).natDegree =
      ∑ i ∈ Finset.range (n + 1), i * ((n / Nat.card F ^ i) % Nat.card F) * Nat.card F ^ i := by
  rw [carlitzFactorial_def,
    natDegree_prod_of_monic _ _ fun i _ ↦ (carlitzMonicProd_monic F i).pow _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(carlitzMonicProd_monic F i).natDegree_pow, natDegree_carlitzMonicProd]
  ring

/-- Extreme digital phase `n = q^m`: `deg Π_{F[X]}(q^m) = m * q^m`. -/
theorem natDegree_carlitzFactorial_pow_card (m : ℕ) :
    (carlitzFactorial F (Nat.card F ^ m)).natDegree = m * Nat.card F ^ m := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hqpos : 0 < Nat.card F := by omega
  have hm_le : m < Nat.card F ^ m + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_pow_self hq))
  rw [natDegree_carlitzFactorial, Finset.sum_eq_single m]
  · rw [Nat.div_self (pow_pos hqpos m), Nat.mod_eq_of_lt (by omega), mul_one]
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with hil | hig
    · have hquot : Nat.card F ^ m / Nat.card F ^ i = Nat.card F ^ (m - i) :=
        Nat.pow_div hil.le hqpos
      have hdvd_q : Nat.card F ∣ Nat.card F ^ (m - i) := dvd_pow_self _ (by omega)
      rw [hquot, Nat.mod_eq_zero_of_dvd hdvd_q, mul_zero, zero_mul]
    · have hlt_i : Nat.card F ^ m < Nat.card F ^ i := Nat.pow_lt_pow_right (by omega) hig
      rw [Nat.div_eq_of_lt hlt_i, Nat.zero_mod, mul_zero, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hm_le)).elim

/-- Extreme digital phase `n = q^m - 1`:
`(q - 1) * deg Π_{F[X]}(q^m - 1) + q^m = (m - 1) * q^m * (q - 1) + q` for `1 ≤ m`. -/
theorem natDegree_carlitzFactorial_pow_card_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.card F - 1) * (carlitzFactorial F (Nat.card F ^ m - 1)).natDegree + Nat.card F ^ m =
      (m - 1) * Nat.card F ^ m * (Nat.card F - 1) + Nat.card F := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hqpos : 0 < Nat.card F := by omega
  set q := Nat.card F
  have hqm1_pos : 1 ≤ q ^ m := Nat.one_le_pow m q hqpos
  have hdeg : (carlitzFactorial F (q ^ m - 1)).natDegree =
      ∑ i ∈ Finset.range m, i * (q - 1) * q ^ i := by
    rw [natDegree_carlitzFactorial]
    have hsub : Finset.range m ⊆ Finset.range (q ^ m - 1 + 1) := by
      refine Finset.range_mono ?_
      have : m < q ^ m := Nat.lt_pow_self hq
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hqi_pos : 0 < q ^ i := pow_pos hqpos i
      have hqm_split : q ^ m = q ^ (m - i) * q ^ i := by
        rw [← pow_add, Nat.sub_add_cancel him.le]
      have h1 : 1 ≤ q ^ (m - i) := Nat.one_le_pow _ q hqpos
      have h1i : 1 ≤ q ^ i := Nat.one_le_pow i q hqpos
      have hquot : (q ^ m - 1) / q ^ i = q ^ (m - i) - 1 := by
        have hstep : q ^ (m - i) * q ^ i = q ^ i * (q ^ (m - i) - 1) + q ^ i := by
          zify [h1]
          ring
        have heq : q ^ m - 1 = q ^ i * (q ^ (m - i) - 1) + (q ^ i - 1) := by
          omega
        rw [heq, Nat.mul_add_div hqi_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (q ^ (m - i) - 1) % q = q - 1 := by
        have hmi1 : 1 ≤ m - i := by omega
        have hqmi : q ^ (m - i) = q * q ^ (m - i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hmi1]
        have h1m : 1 ≤ q ^ (m - i - 1) := Nat.one_le_pow _ q hqpos
        have hstep : q * q ^ (m - i - 1) = q * (q ^ (m - i - 1) - 1) + q := by
          zify [h1m]
          ring
        have heq : q ^ (m - i) - 1 = q * (q ^ (m - i - 1) - 1) + (q - 1) := by
          omega
        rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hquot, hmod]
    · intro i _ hnot
      have him : m ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hnot)
      have hlt : q ^ m - 1 < q ^ i :=
        lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right hqpos him)
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, mul_zero, zero_mul]
  rw [hdeg]
  clear hdeg hqm1_pos
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.sum_range_succ, mul_add]
      have hrec := ih hk
      zify [show 1 ≤ q by omega, hk] at hrec ⊢
      push_cast
      have hpow_k1 : (q : ℤ) ^ (k + 1) = (q : ℤ) ^ k * (q : ℤ) := pow_succ _ _
      rw [hpow_k1]
      linear_combination hrec

end CarlitzDegrees

end Polynomial
