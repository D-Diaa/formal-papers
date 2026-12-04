/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient

import PaperLib.RingTheory.Ideal.ChineseRemainder.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Quotient Ring Identification and Local Unit Counts for Circulant Matrices

Over a commutative ring $R$, the remainder equivalence
$R[X]/(X^n - 1) \simeq_R R^{\mathrm{Fin}(n)}$ identifies polynomial multiplication modulo $X^n - 1$
with circulant matrix multiplication. Over a field $K$, a residue class in $K[X]/(X^n - 1)$ is
a unit if and only if its associated $n \times n$ circulant matrix is invertible, and the Chinese
Remainder Theorem determines the cardinality of $(K[X]/(X^n - 1))^\times$ from any prime-power
factorization $X^n - 1 = \prod_{i \in S} f_i^{e_i}$.

## Main declarations

* `Polynomial.card_units_quotient_irreducible_pow`: unit count of $K[X]/(f^e)$ for monic
  irreducible $f \in K[X]$ and $e \ge 1$.
* `Polynomial.card_units_quotient_X_pow_sub_one`: unit count of $K[X]/(X^n - 1)$ for a prime-power
  factorization $X^n - 1 = \prod_{i \in S} f_i^{e_i}$.
* `Matrix.circulantModEquiv`: linear equivalence between $R[X]/(X^n - 1)$ and $R^{\mathrm{Fin}(n)}$.
* `Matrix.circulant_circulantModEquiv_mul`: multiplicativity of `Matrix.circulant` under
  `Matrix.circulantModEquiv`.
* `Matrix.isUnit_circulantModEquiv_iff`: a residue class in $K[X]/(X^n - 1)$ is a unit iff its
  associated circulant matrix over a field $K$ is invertible.
-/

public section

open scoped Polynomial

namespace Polynomial

section MonicQuotient

private noncomputable def modByMonicEquiv {R : Type*} [CommRing R]
    {g : R[X]} (hg : g.Monic) :
    (R[X] ⧸ Ideal.span ({g} : Set R[X])) ≃ₗ[R] (Fin g.natDegree → R) :=
  ((AdjoinRoot.powerBasisAux' hg).repr).trans (Finsupp.linearEquivFunOnFinite R R (Fin g.natDegree))

private theorem modByMonicEquiv_symm_apply {R : Type*} [CommRing R]
    {g : R[X]} (hg : g.Monic) (v : Fin g.natDegree → R) :
    (modByMonicEquiv hg).symm v =
      Ideal.Quotient.mk (Ideal.span ({g} : Set R[X]))
        (∑ i : Fin g.natDegree, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  change (AdjoinRoot.powerBasisAux' hg).repr.symm
      ((Finsupp.linearEquivFunOnFinite R R (Fin g.natDegree)).symm v) = _
  rw [AdjoinRoot.powerBasisAux'_repr_symm_apply]
  change Ideal.Quotient.mk (Ideal.span ({g} : Set R[X])) _ = _
  refine congrArg (Ideal.Quotient.mk _) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Polynomial.monomial (i : ℕ) (v i) = Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  rw [← Polynomial.C_mul_X_pow_eq_monomial]

private theorem card_quotient_span_of_monic {K : Type*} [Field K] [Fintype K]
    {g : K[X]} (hg : g.Monic) :
    Nat.card (K[X] ⧸ Ideal.span ({g} : Set K[X])) = (Fintype.card K) ^ g.natDegree := by
  rw [Nat.card_congr (modByMonicEquiv hg).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem isUnit_mk_iff_not_dvd {K : Type*} [Field K]
    {f : K[X]} (hf : Irreducible f) {e : ℕ} (he : 1 ≤ e) (p : K[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) p) ↔ ¬ (f ∣ p) := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, hu⟩
    have huv' : Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) p * v = 1 := hu.symm ▸ huv
    induction v using Submodule.Quotient.induction_on with
    | H q =>
      change Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) p *
        Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) q = 1 at huv'
      rw [← map_one (Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X]))),
        ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at huv'
      have hfe : f ∣ f ^ e := dvd_pow_self f (by omega)
      intro hfp
      have hdvd1 : f ∣ 1 := by
        have h1 : (1 : K[X]) = p * q - (p * q - 1) := by ring
        rw [h1]
        exact dvd_sub (dvd_mul_of_dvd_left hfp q) (hfe.trans huv')
      exact hf.not_isUnit (isUnit_of_dvd_one hdvd1)
  · intro hndvd
    have hrel : IsRelPrime p f := (hf.isRelPrime_iff_not_dvd).mpr hndvd |>.symm
    have hcop : IsCoprime p (f ^ e) := (IsRelPrime.pow_right (n := e) hrel).isCoprime
    rcases hcop with ⟨a, b, hab⟩
    refine ⟨⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ a, ?_, ?_⟩, rfl⟩
    · have hsub : p * a - 1 = -(b * f ^ e) := by linear_combination hab
      rw [← map_one (Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X]))),
        ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-b, by linear_combination hsub⟩
    · have hsub : a * p - 1 = -(b * f ^ e) := by linear_combination hab
      rw [← map_one (Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X]))),
        ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-b, by linear_combination hsub⟩

/-- For a finite field `K`, a monic irreducible polynomial `f : K[X]`, and an exponent `e ≥ 1`,
the group of units `(K[X] ⧸ Ideal.span {f ^ e})ˣ` has cardinality
`(Fintype.card K) ^ (f.natDegree * e) - (Fintype.card K) ^ (f.natDegree * (e - 1))`. -/
theorem card_units_quotient_irreducible_pow {K : Type*} [Field K] [Fintype K]
    {f : K[X]} (hf : Irreducible f) (hm : f.Monic) {e : ℕ} (he : 1 ≤ e) :
    Nat.card (K[X] ⧸ Ideal.span ({f ^ e} : Set K[X]))ˣ =
      (Fintype.card K) ^ (f.natDegree * e) - (Fintype.card K) ^ (f.natDegree * (e - 1)) := by
  classical
  let R := K[X] ⧸ Ideal.span ({f ^ e} : Set K[X])
  let Q := K[X] ⧸ Ideal.span ({f ^ (e - 1)} : Set K[X])
  let _instR : Fintype R :=
    Fintype.ofEquiv (Fin (f ^ e).natDegree → K)
      (modByMonicEquiv (Polynomial.Monic.pow hm e)).symm.toEquiv
  let _instQ : Fintype Q :=
    Fintype.ofEquiv (Fin (f ^ (e - 1)).natDegree → K)
      (modByMonicEquiv (Polynomial.Monic.pow hm (e - 1))).symm.toEquiv
  let mulFLin : Q →ₗ[K] R :=
    Submodule.liftQ ((Ideal.span ({f ^ (e - 1)} : Set K[X])).restrictScalars K)
      { toFun := fun g ↦ Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g)
        map_add' := fun g₁ g₂ ↦ by rw [mul_add, map_add]
        map_smul' := fun r g ↦ by
          rw [RingHom.id_apply, smul_eq_C_mul, ← mul_assoc, mul_comm f (C r), mul_assoc,
            ← smul_eq_C_mul]
          exact Submodule.Quotient.mk_smul _ r (f * g) }
      (fun g hg ↦ by
        rcases Ideal.mem_span_singleton.mp hg with ⟨h, rfl⟩
        change Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * (f ^ (e - 1) * h)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨h, ?_⟩
        calc
          f * (f ^ (e - 1) * h) = (f ^ (e - 1) * f) * h := by ring
          _ = f ^ (e - 1 + 1) * h := by rw [pow_succ]
          _ = f ^ e * h := by rw [Nat.sub_add_cancel he])
  have hmulFLin : ∀ g : K[X],
      mulFLin (Ideal.Quotient.mk (Ideal.span ({f ^ (e - 1)} : Set K[X])) g) =
        Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g) :=
    fun _ ↦ rfl
  let nonUnitEquiv : Q ≃ {x : R // ¬ IsUnit x} :=
    { toFun := fun q ↦ ⟨mulFLin q, by
        induction q using Submodule.Quotient.induction_on with
        | H g =>
          change ¬ IsUnit (mulFLin (Ideal.Quotient.mk (Ideal.span ({f ^ (e - 1)} : Set K[X])) g))
          rw [hmulFLin g, isUnit_mk_iff_not_dvd hf he, not_not]
          exact dvd_mul_right f g⟩
      invFun := fun x ↦
        if hx : ∃ g : K[X], Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g) = x.1
        then Ideal.Quotient.mk _ hx.choose
        else 0
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H g =>
          change (if hx : ∃ g' : K[X],
              Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g') =
                mulFLin (Ideal.Quotient.mk (Ideal.span ({f ^ (e - 1)} : Set K[X])) g)
            then Ideal.Quotient.mk _ hx.choose else 0) =
              Ideal.Quotient.mk (Ideal.span ({f ^ (e - 1)} : Set K[X])) g
          have hex : ∃ g' : K[X],
              Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g') =
                mulFLin (Ideal.Quotient.mk (Ideal.span ({f ^ (e - 1)} : Set K[X])) g) :=
            ⟨g, (hmulFLin g).symm⟩
          split_ifs
          have hspec : Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * hex.choose) =
              Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g) :=
            hex.choose_spec.trans (hmulFLin g)
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hspec
          rcases hspec with ⟨h, hh⟩
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨h, ?_⟩
          have hfe : f ^ e = f * f ^ (e - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
          have hh' : f * (hex.choose - g) = f * (f ^ (e - 1) * h) := by
            calc
              f * (hex.choose - g) = f * hex.choose - f * g := by ring
              _ = f ^ e * h := hh
              _ = (f * f ^ (e - 1)) * h := by rw [hfe]
              _ = f * (f ^ (e - 1) * h) := by ring
          exact mul_left_cancel₀ (Polynomial.Monic.ne_zero hm) hh'
      right_inv := fun ⟨x, hx⟩ ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H p =>
          change ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) p) at hx
          rw [isUnit_mk_iff_not_dvd hf he, not_not] at hx
          rcases hx with ⟨g, rfl⟩
          have hex : ∃ g' : K[X],
              Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g') =
                Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g) := ⟨g, rfl⟩
          ext1
          change mulFLin (if hx' : ∃ g' : K[X],
              Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g') =
                Ideal.Quotient.mk (Ideal.span ({f ^ e} : Set K[X])) (f * g)
            then Ideal.Quotient.mk _ hx'.choose else 0) = _
          split_ifs
          rw [hmulFLin]
          exact hex.choose_spec }
  let unitEquiv : Rˣ ≃ {x : R // IsUnit x} :=
    { toFun := fun u ↦ ⟨u.1, u.isUnit⟩
      invFun := fun x ↦ x.2.unit
      left_inv := fun u ↦ Units.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  have h_units_card : Nat.card Rˣ = Fintype.card {x : R // IsUnit x} := by
    rw [Nat.card_congr unitEquiv, Nat.card_eq_fintype_card]
  have h_compl : Fintype.card {x : R // IsUnit x} + Fintype.card {x : R // ¬ IsUnit x} =
      Fintype.card R := by
    rw [Fintype.card_subtype_compl (fun x : R ↦ IsUnit x)]
    have hle : Fintype.card {x : R // IsUnit x} ≤ Fintype.card R :=
      Fintype.card_subtype_le _
    omega
  have h_R : Fintype.card R = (Fintype.card K) ^ (f.natDegree * e) := by
    rw [← Nat.card_eq_fintype_card, card_quotient_span_of_monic (Polynomial.Monic.pow hm e),
      Polynomial.Monic.natDegree_pow hm e, mul_comm]
  have h_Q : Fintype.card {x : R // ¬ IsUnit x} = (Fintype.card K) ^ (f.natDegree * (e - 1)) := by
    rw [← Fintype.card_congr nonUnitEquiv, ← Nat.card_eq_fintype_card,
      card_quotient_span_of_monic (Polynomial.Monic.pow hm (e - 1)),
      Polynomial.Monic.natDegree_pow hm (e - 1), mul_comm]
  rw [h_units_card]
  omega

/-- Given a finite factorization `X ^ n - 1 = ∏ i ∈ s, f i ^ e i` into pairwise coprime monic
irreducible polynomials over a finite field `K` with positive exponents `e i ≥ 1`, the unit group
`(K[X] ⧸ Ideal.span {X ^ n - 1})ˣ` has cardinality
`∏ i ∈ s, ((Fintype.card K) ^ ((f i).natDegree * e i) -`
`(Fintype.card K) ^ ((f i).natDegree * (e i - 1)))`. -/
theorem card_units_quotient_X_pow_sub_one {K : Type*} [Field K] [Fintype K]
    {n : ℕ} (_hn : 1 ≤ n) {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (e : ι → ℕ)
    (h_irred : ∀ i ∈ s, Irreducible (f i))
    (h_monic : ∀ i ∈ s, (f i).Monic)
    (h_pos : ∀ i ∈ s, 1 ≤ e i)
    (h_pairwise : Pairwise fun i j ↦ i ∈ s → j ∈ s → IsRelPrime (f i) (f j))
    (h_prod : X ^ n - 1 = ∏ i ∈ s, f i ^ e i) :
    Nat.card (K[X] ⧸ Ideal.span ({X ^ n - 1} : Set K[X]))ˣ =
      ∏ i ∈ s,
        ((Fintype.card K) ^ ((f i).natDegree * e i) -
          (Fintype.card K) ^ ((f i).natDegree * (e i - 1))) := by
  classical
  let I : s → Ideal K[X] := fun i ↦ Ideal.span ({(f i.1) ^ (e i.1)} : Set K[X])
  have h_coprime_poly : (s : Set ι).Pairwise (Function.onFun IsCoprime fun i ↦ (f i) ^ (e i)) := by
    intro i hi j hj hij
    exact (IsRelPrime.pow (m := e i) (n := e j) (h_pairwise hij hi hj)).isCoprime
  have h_coprime : Pairwise (fun i j : s ↦ IsCoprime (I i) (I j)) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hne : i ≠ j := fun h ↦ hij (Subtype.ext h)
    rw [Ideal.isCoprime_span_singleton_iff]
    exact h_coprime_poly hi hj hne
  have h_inf : (⨅ i : s, I i) = Ideal.span ({X ^ n - 1} : Set K[X]) := by
    have h1 := (PaperLib.Ideal.iInf_span_singleton_eq_span_singleton_prod h_coprime_poly).symm
    rw [← h_prod] at h1
    rw [iInf_subtype]
    exact h1.symm
  let equivRing := Ideal.quotientInfRingEquivPiQuotient I h_coprime
  rw [h_inf] at equivRing
  let equivUnits := Units.mapEquiv equivRing.toMulEquiv
  have h_pi := Nat.card_congr equivUnits.toEquiv
  rw [h_pi, Nat.card_congr (MulEquiv.piUnits (M := fun i : s ↦ K[X] ⧸ I i)).toEquiv,
    Nat.card_pi, Finset.prod_coe_sort s
      (fun i ↦ Nat.card (K[X] ⧸ Ideal.span ({f i ^ e i} : Set K[X]))ˣ)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact card_units_quotient_irreducible_pow (h_irred i hi) (h_monic i hi) (h_pos i hi)

end MonicQuotient

end Polynomial

namespace Matrix

section CirculantQuotient

variable (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]

private theorem natDegree_X_pow_sub_one : (Polynomial.X ^ n - 1 : R[X]).natDegree = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hn]

omit [Nontrivial R] in
private theorem monic_X_pow_sub_one : (Polynomial.X ^ n - 1 : R[X]).Monic :=
  Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)

/-- The `R`-linear equivalence between `R[X] ⧸ Ideal.span {X ^ n - 1}` and `Fin n → R`
associating to each residue class the coefficients of its unique remainder modulo `X ^ n - 1`. -/
noncomputable def circulantModEquiv :
    (R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) ≃ₗ[R] (Fin n → R) :=
  (Polynomial.modByMonicEquiv (monic_X_pow_sub_one R n)).trans
    (LinearEquiv.piCongrLeft R (fun _ ↦ R) (finCongr (natDegree_X_pow_sub_one R n)))

@[simp]
theorem circulantModEquiv_symm (a : Fin n → R) :
    (circulantModEquiv R n).symm a =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
        (Matrix.circulantPoly a) := by
  rw [circulantModEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Polynomial.modByMonicEquiv_symm_apply]
  refine congrArg (Ideal.Quotient.mk _) ?_
  rw [Matrix.circulantPoly_def]
  let e : Fin (Polynomial.X ^ n - 1 : R[X]).natDegree ≃ Fin n :=
    finCongr (natDegree_X_pow_sub_one R n)
  refine Finset.sum_bij (fun i _ ↦ e i)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hij ↦ e.injective hij)
    (fun j _ ↦ ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩)
    (fun i _ ↦ ?_)
  have hpi : (LinearEquiv.piCongrLeft R (fun _ ↦ R) e).symm a i = a (e i) := by
    simp [LinearEquiv.piCongrLeft, e]
  rw [hpi]
  rfl

omit [Nontrivial R] [NeZero n] in
private theorem X_pow_mod_X_pow_sub_one (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (Polynomial.X ^ m) =
      Ideal.Quotient.mk _ (Polynomial.X ^ (m % n)) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  have hpow : (Polynomial.X : R[X]) ^ m =
      ((Polynomial.X : R[X]) ^ n) ^ (m / n) * Polynomial.X ^ (m % n) := by
    rw [← pow_mul, ← pow_add, ← hm]
  rw [hpow]
  have hdvd : (Polynomial.X ^ n - 1 : R[X]) ∣ (Polynomial.X ^ n) ^ (m / n) - (1 : R[X]) := by
    simpa using sub_dvd_pow_sub_pow (Polynomial.X ^ n : R[X]) (1 : R[X]) (m / n)
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q * Polynomial.X ^ (m % n), ?_⟩
  have heq : (Polynomial.X ^ n) ^ (m / n) * Polynomial.X ^ (m % n) - Polynomial.X ^ (m % n) =
      ((Polynomial.X ^ n) ^ (m / n) - (1 : R[X])) * Polynomial.X ^ (m % n) := by ring
  rw [heq, hq]
  ring

omit [Nontrivial R] in
private theorem mk_circulantPoly_mul_circulantPoly (a b : Fin n → R) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
        (Matrix.circulantPoly a * Matrix.circulantPoly b) =
      Ideal.Quotient.mk _ (Matrix.circulantPoly (Matrix.circulant a *ᵥ b)) := by
  simp only [Matrix.circulantPoly_def, Finset.sum_mul, Finset.mul_sum, map_sum]
  have hterm : ∀ i j : Fin n,
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
          ((Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) *
            (Polynomial.C (b j) * Polynomial.X ^ (j : ℕ))) =
        Ideal.Quotient.mk _ (Polynomial.C (a i * b j) * Polynomial.X ^ ((i + j : Fin n) : ℕ)) := by
    intro i j
    have heq : (Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) *
        (Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)) =
        Polynomial.C (a i * b j) * Polynomial.X ^ (i.1 + j.1) := by
      rw [map_mul, pow_add]
      ring
    rw [heq, map_mul, X_pow_mod_X_pow_sub_one R n (i.1 + j.1), Fin.val_add, ← map_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ j : Fin n,
      (∑ i : Fin n,
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
          (Polynomial.C (a i * b j) * Polynomial.X ^ ((i + j : Fin n) : ℕ))) =
      ∑ k : Fin n,
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
          (Polynomial.C (a (k - j) * b j) * Polynomial.X ^ (k : ℕ)) := by
    intro j
    refine Finset.sum_bij (fun i _ ↦ i + j)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ (h : i₁ + j = i₂ + j) ↦ add_right_cancel h)
      (fun k _ ↦ ⟨k - j, Finset.mem_univ _, sub_add_cancel k j⟩)
      (fun i _ ↦ ?_)
    have hsub : (i + j) - j = i := add_sub_cancel_right i j
    rw [hsub]
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
          (Polynomial.C (a i * b j) * Polynomial.X ^ ((i + j : Fin n) : ℕ))) =
      ∑ j : Fin n, ∑ i : Fin n,
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
          (Polynomial.C (a i * b j) * Polynomial.X ^ ((i + j : Fin n) : ℕ)) :=
    Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n,
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
            (Polynomial.C (a (k - j) * b j) * Polynomial.X ^ (k : ℕ)) :=
      Finset.sum_congr rfl fun j _ ↦ hswap j
    _ = ∑ k : Fin n, ∑ j : Fin n,
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
            (Polynomial.C (a (k - j) * b j) * Polynomial.X ^ (k : ℕ)) :=
      Finset.sum_comm
    _ = ∑ k : Fin n,
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
            (Polynomial.C ((Matrix.circulant a *ᵥ b) k) * Polynomial.X ^ (k : ℕ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, map_sum, Finset.sum_mul]

/-- `Matrix.circulant` commutes with multiplication in `R[X] ⧸ Ideal.span {X ^ n - 1}` under
`circulantModEquiv`. -/
theorem circulant_circulantModEquiv_mul
    (x y : R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) :
    Matrix.circulant (circulantModEquiv R n (x * y)) =
      Matrix.circulant (circulantModEquiv R n x) *
        Matrix.circulant (circulantModEquiv R n y) := by
  have hx : x = (circulantModEquiv R n).symm (circulantModEquiv R n x) :=
    ((circulantModEquiv R n).symm_apply_apply x).symm
  have hy : y = (circulantModEquiv R n).symm (circulantModEquiv R n y) :=
    ((circulantModEquiv R n).symm_apply_apply y).symm
  set a := circulantModEquiv R n x
  set b := circulantModEquiv R n y
  rw [hx, hy, circulantModEquiv_symm, circulantModEquiv_symm, ← map_mul,
    mk_circulantPoly_mul_circulantPoly, ← circulantModEquiv_symm,
    (circulantModEquiv R n).apply_symm_apply, Matrix.circulant_mul]

end CirculantQuotient

section CirculantUnitEquiv

/-- Over a field `K`, the circulant matrix associated to `x : K[X] ⧸ Ideal.span {X ^ n - 1}` is
invertible if and only if `x` is a unit. -/
theorem isUnit_circulantModEquiv_iff {K : Type*} [Field K] (n : ℕ) [NeZero n]
    (x : K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X])) :
    IsUnit (Matrix.circulant (circulantModEquiv K n x)) ↔ IsUnit x := by
  constructor
  · intro hunit
    let f : (K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X])) →ₗ[K]
        (K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X])) :=
      LinearMap.mul K (K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X])) x
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hmul : Matrix.circulant (circulantModEquiv K n x) *ᵥ circulantModEquiv K n y = 0 := by
        have hcirc : Matrix.circulant (circulantModEquiv K n (x * y)) =
            Matrix.circulant (circulantModEquiv K n 0) := by
          rw [show x * y = f y from rfl, hy]
        rw [circulant_circulantModEquiv_mul, map_zero, Matrix.circulant_zero,
          Matrix.circulant_mul] at hcirc
        exact Matrix.circulant_injective hcirc
      rcases hunit with ⟨M, hM⟩
      have hvec : circulantModEquiv K n y = 0 := by
        have h1 : (M⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ (M *ᵥ circulantModEquiv K n y) =
            (M⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ 0 := by rw [hM, hmul]
        simpa [Matrix.mulVec_mulVec] using h1
      exact (circulantModEquiv K n).injective (by simpa using hvec)
    let _fin : FiniteDimensional K (K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X])) :=
      Module.Finite.equiv (Polynomial.modByMonicEquiv (monic_X_pow_sub_one K n)).symm
    have hsurj : Function.Surjective f := LinearMap.surjective_of_injective hinj
    rcases hsurj 1 with ⟨y, hy⟩
    refine ⟨⟨x, y, hy, mul_comm x y ▸ hy⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    have hsingle : (1 : K[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set K[X])) =
        (circulantModEquiv K n).symm (Pi.single 0 1) := by
      rw [circulantModEquiv_symm, Matrix.circulantPoly_def]
      classical
      have hsum : ∑ j : Fin n, Polynomial.C ((Pi.single 0 (1 : K) : Fin n → K) j) *
          Polynomial.X ^ (j : ℕ) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h0
          exact absurd (Finset.mem_univ 0) h0
      rw [hsum, map_one]
    have h1 : Matrix.circulant (circulantModEquiv K n (u : _)) *
        Matrix.circulant (circulantModEquiv K n (u⁻¹ : _)) = 1 := by
      rw [← circulant_circulantModEquiv_mul, Units.mul_inv, hsingle,
        (circulantModEquiv K n).apply_symm_apply, Matrix.circulant_single_one]
    have h2 : Matrix.circulant (circulantModEquiv K n (u⁻¹ : _)) *
        Matrix.circulant (circulantModEquiv K n (u : _)) = 1 := by
      rw [← circulant_circulantModEquiv_mul, Units.inv_mul, hsingle,
        (circulantModEquiv K n).apply_symm_apply, Matrix.circulant_single_one]
    exact ⟨⟨Matrix.circulant (circulantModEquiv K n (u : _)),
      Matrix.circulant (circulantModEquiv K n (u⁻¹ : _)), h1, h2⟩, rfl⟩

end CirculantUnitEquiv

end Matrix
