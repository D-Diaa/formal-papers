module

public import PaperLib.NumberTheory.Polynomial.CanonicalNumberSystem.Basic
public import PaperLib.NumberTheory.Polynomial.CanonicalNumberSystem.NegativeBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Penney-Type Base Conversion via Pure Power Binomials

This module bridges negative-base radix representations of rational integers
(`PaperLib.Int.negRadixDigits`, `PaperLib.Int.negRadixPoly`, `PaperLib.Int.negRadixLen`,
`PaperLib.Int.negRadixLead`) with polynomial canonical number systems over $\mathbb{Z}[X]$, and
establishes the general Penney base-conversion reduction modulo monic divisors of pure power
binomials $X^d + c$:

1. **Negative-radix bridge for $X + b$**: for every integer radix $-b$ with $b > 1$, the linear
   polynomial $X + C(b) \in \mathbb{Z}[X]$ has canonical digit set $\{0, \dots, b - 1\}$,
   canonically represents every integer $z \in \mathbb{Z}$ (`cnsRepresentable = Set.univ`), and
   has unique canonical representative polynomial `PaperLib.Int.negRadixPoly b z` and minimal
   representation length `PaperLib.Int.negRadixLen b z`.
2. **Leading-digit $p$-length**: the leading-digit length functional
   `PaperLib.Polynomial.cnsLeadLen` $\lambda_{p, -c}(z) = \ell_p(\mathrm{lead}_{-c}(z))$, together
   with its evaluation at $0$, single-digit evaluations, representability extension below $c$, and
   uniform positivity bound $1 \le \lambda_{p, -c}(z)$.
3. **Vieta constant-term identity and root simplicity**: for $1 \le c$ and $1 \le d$, every divisor
   $p \in \mathbb{Z}[X]$ of $X^d + c$ has simple complex roots
   (`PaperLib.Polynomial.HasSimpleComplexRoots`); every monic divisor satisfies
   $|p(0)|^d = c^{\mathrm{natDegree}(p)}$; and when $|p(0)| > 1$ and $\mathrm{natDegree}(p) < d$,
   one has $|p(0)| < c$.
4. **General Penney base-conversion theorem**: equivalence of the multiple-only and full
   digit-block length bounds below $c$, and for any monic divisor $p \mid (X^d + c)$ with
   $|p(0)| > 1$, $\mathrm{natDegree}(p) < d$, representable multiples $q |p(0)|$ below $c$, and
   block lengths bounded by $d$, full integer representability $Z_p = \mathbb{Z}$, block-sum
   decomposition of `cnsPoly p z`, and the exact length formula
   $\ell_p(z) = d (\ell_{-c}(z) - 1) + \lambda_{p, -c}(z)$.
5. **Block-width obstruction benchmark**: the monic separable polynomial
   `PaperLib.Polynomial.penneyObstructionPoly` $p(X) = X^2 + 4X + 8$ dividing $X^4 + 64$ satisfies
   $8q \in Z_p$ and $\ell_p(8q) = 4$ for $1 \le q \le 6$, whereas $56 = 8 \cdot 7 \in Z_p$ has
   canonical polynomial $X^6 + 4X^5 + 7X^4 + X^2 + 4X$ of length $\ell_p(56) = 7 > 4$.

## Main definitions

- `PaperLib.Polynomial.cnsLeadLen`, `PaperLib.Polynomial.penneyObstructionPoly`.

## Main results

- `PaperLib.Polynomial.cnsDigits_X_add_C`,
  `PaperLib.Polynomial.isCNSPoly_X_add_C_negRadixPoly`,
  `PaperLib.Polynomial.cnsRepresentable_X_add_C`, `PaperLib.Polynomial.cnsPoly_X_add_C`,
  `PaperLib.Polynomial.cnsLen_X_add_C`,
  `PaperLib.Polynomial.hasCNSRep_X_add_C_negRadixDigits`.
- `PaperLib.Polynomial.cnsLeadLen_zero`, `PaperLib.Polynomial.cnsLeadLen_natCast_of_lt`,
  `PaperLib.Polynomial.cnsLeadLen_natCast_of_mem_cnsDigits`,
  `PaperLib.Polynomial.natCast_mem_cnsRepresentable_of_lt`,
  `PaperLib.Polynomial.one_le_cnsLeadLen`.
- `PaperLib.Polynomial.hasSimpleComplexRoots_X_pow_add_C`,
  `PaperLib.Polynomial.hasSimpleComplexRoots_of_dvd_X_pow_add_C`,
  `PaperLib.Polynomial.natAbs_eval_zero_pow_eq_pow_natDegree`,
  `PaperLib.Polynomial.natAbs_eval_zero_lt_of_dvd_X_pow_add_C`.
- `PaperLib.Polynomial.forall_lt_cnsRepresentable_and_cnsLen_le_iff`,
  `PaperLib.Polynomial.isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C`,
  `PaperLib.Polynomial.mem_cnsRepresentable_of_dvd_X_pow_add_C`,
  `PaperLib.Polynomial.cnsRepresentable_eq_univ_of_dvd_X_pow_add_C`,
  `PaperLib.Polynomial.cnsPoly_eq_sum_negRadixDigits_of_dvd_X_pow_add_C`,
  `PaperLib.Polynomial.cnsLen_eq_of_dvd_X_pow_add_C`,
  `PaperLib.Polynomial.penney_cns_reduction`,
  `PaperLib.Polynomial.penney_cns_reduction_of_mul_natAbs`.
- `PaperLib.Polynomial.monic_penneyObstructionPoly`,
  `PaperLib.Polynomial.hasSimpleComplexRoots_penneyObstructionPoly`,
  `PaperLib.Polynomial.natAbs_eval_zero_penneyObstructionPoly`,
  `PaperLib.Polynomial.mul_penneyObstructionPoly`,
  `PaperLib.Polynomial.penneyObstructionPoly_dvd_X_pow_four_add_C`,
  `PaperLib.Polynomial.cnsRepresentable_and_cnsLen_penneyObstructionPoly_eight_mul`,
  `PaperLib.Polynomial.cnsRepresentable_penneyObstructionPoly_fifty_six`,
  `PaperLib.Polynomial.cnsPoly_penneyObstructionPoly_fifty_six`,
  `PaperLib.Polynomial.cnsLen_penneyObstructionPoly_fifty_six`.

## References

- Henri Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in
  Mathematics 138, Springer, 1993, DOI:10.1007/978-3-662-02945-9.
- I. Kátai and B. Kovács, *Canonical number systems in imaginary quadratic fields*, Acta
  Mathematica Academiae Scientiarum Hungaricae 37 (1981), 159–164, DOI:10.1007/bf01904880.
-/

public section

open Polynomial PaperLib.Int

namespace PaperLib.Polynomial

/-! ### Bridge between negative-radix expansions and `X + C (b : ℤ)` -/

private lemma natAbs_eval_zero_X_add_C (b : ℕ) : ((X + C (b : ℤ)).eval 0).natAbs = b := by
  rw [eval_add, eval_X, eval_C, zero_add, _root_.Int.natAbs_natCast]

private lemma getD_negRadixDigits_lt_of_lt {b : ℕ} (hb : 1 < b) (z : ℤ) {j : ℕ}
    (hj : j < (negRadixDigits b z).length) : (negRadixDigits b z).getD j 0 < b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact lt_of_mem_negRadixDigits hb (List.getElem_mem hj)

/-- For any natural number $b$, the canonical digit set of $X + C(b) \in \mathbb{Z}[X]$ is
$\{u \in \mathbb{N} \mid u < b\}$. -/
theorem cnsDigits_X_add_C (b : ℕ) : cnsDigits (X + C (b : ℤ)) = {u : ℕ | u < b} := by
  rw [cnsDigits_def, natAbs_eval_zero_X_add_C]

/-- For $1 < b$ and every integer $z \in \mathbb{Z}$, `PaperLib.Int.negRadixPoly b z` is the
$(X + C(b))$-canonical representative polynomial of $z$. -/
theorem isCNSPoly_X_add_C_negRadixPoly {b : ℕ} (hb : 1 < b) (z : ℤ) :
    IsCNSPoly (X + C (b : ℤ)) z (negRadixPoly b z) := by
  rw [isCNSPoly_iff]
  refine ⟨?_, X_add_C_dvd_negRadixPoly_sub_C hb z⟩
  rw [negRadixPoly_def]
  refine memCNSCoeffs_sum_range_C_mul_X_pow ?_ fun j hj ↦ ?_
  · rw [natAbs_eval_zero_X_add_C]; exact hb.le
  · rw [cnsDigits_X_add_C]
    exact getD_negRadixDigits_lt_of_lt hb z hj

/-- For $1 < b$, every integer is canonically representable modulo $X + C(b)$. -/
theorem cnsRepresentable_X_add_C {b : ℕ} (hb : 1 < b) :
    cnsRepresentable (X + C (b : ℤ)) = Set.univ :=
  Set.eq_univ_of_forall fun z ↦
    mem_cnsRepresentable_iff_exists_isCNSPoly.mpr
      ⟨negRadixPoly b z, isCNSPoly_X_add_C_negRadixPoly hb z⟩

/-- For $1 < b$ and $z \in \mathbb{Z}$, the unique $(X + C(b))$-canonical polynomial of $z$
coincides with `PaperLib.Int.negRadixPoly b z`. -/
theorem cnsPoly_X_add_C {b : ℕ} (hb : 1 < b) (z : ℤ) :
    cnsPoly (X + C (b : ℤ)) z = negRadixPoly b z :=
  (isCNSPoly_X_add_C_negRadixPoly hb z).cnsPoly_eq

/-- For $1 < b$ and $z \in \mathbb{Z}$, the minimal $(X + C(b))$-canonical representation length of
$z$ equals its base-$(-b)$ digit length `PaperLib.Int.negRadixLen b z`. -/
theorem cnsLen_X_add_C {b : ℕ} (hb : 1 < b) (z : ℤ) :
    cnsLen (X + C (b : ℤ)) z = negRadixLen b z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [cnsLen_zero (by rw [natAbs_eval_zero_X_add_C]; exact hb.le), negRadixLen_zero]
  · have hz_mem : z ∈ cnsRepresentable (X + C (b : ℤ)) := by
      rw [cnsRepresentable_X_add_C hb]; exact Set.mem_univ z
    rw [cnsLen_eq_natDegree_add_one hz_mem, cnsPoly_X_add_C hb z,
      natDegree_negRadixPoly_add_one hb hz, ← negRadixLen_def]

/-- For $1 < b$ and $z \in \mathbb{Z}$, the base-$(-b)$ digit list `PaperLib.Int.negRadixDigits b z`
furnishes an explicit $(X + C(b))$-canonical representation of $z$ of length
`PaperLib.Int.negRadixLen b z`. -/
theorem hasCNSRep_X_add_C_negRadixDigits {b : ℕ} (hb : 1 < b) (z : ℤ) :
    HasCNSRep (X + C (b : ℤ)) z (negRadixLen b z)
      (fun j ↦ (negRadixDigits b z).getD j 0) := by
  rw [hasCNSRep_iff]
  refine ⟨negRadixLen_pos hb z, fun j hj ↦ ?_, ?_⟩
  · rw [cnsDigits_X_add_C]
    rw [negRadixLen_def] at hj
    exact getD_negRadixDigits_lt_of_lt hb z hj
  · rw [negRadixLen_def, ← negRadixPoly_def]
    exact X_add_C_dvd_negRadixPoly_sub_C hb z

/-! ### Leading-digit `p`-length `cnsLeadLen` -/

/-- The leading-digit $p$-length $\lambda_{p, -c}(z) = \ell_p(\mathrm{lead}_{-c}(z))$, defined as
the minimal $p$-canonical length of the leading base-$(-c)$ digit
`PaperLib.Int.negRadixLead c z`. -/
@[expose]
noncomputable def cnsLeadLen (p : ℤ[X]) (c : ℕ) (z : ℤ) : ℕ :=
  cnsLen p (negRadixLead c z)

/-- Definitional formula for `PaperLib.Polynomial.cnsLeadLen`. -/
theorem cnsLeadLen_def (p : ℤ[X]) (c : ℕ) (z : ℤ) :
    cnsLeadLen p c z = cnsLen p (negRadixLead c z) := rfl

/-- Whenever $1 \le |p(0)|$, the leading-digit $p$-length of $0$ in base $-c$ equals $1$. -/
@[simp, grind =]
theorem cnsLeadLen_zero {p : ℤ[X]} (hp0 : 1 ≤ (p.eval 0).natAbs) (c : ℕ) :
    cnsLeadLen p c 0 = 1 := by
  rw [cnsLeadLen_def, negRadixLead_zero, Nat.cast_zero, cnsLen_zero hp0]

/-- For $1 < c$ and any natural number $u < c$, the leading-digit $p$-length of $u$ in base $-c$
coincides with `cnsLen p u`. -/
theorem cnsLeadLen_natCast_of_lt {p : ℤ[X]} {c u : ℕ} (hc : 1 < c) (hu : u < c) :
    cnsLeadLen p c u = cnsLen p u := by
  rw [cnsLeadLen_def, negRadixLead_of_lt hc hu]

/-- Whenever $|p(0)| < c$ and $u \in D_p$, the leading-digit $p$-length of $u$ in base $-c$ equals
$1$. -/
theorem cnsLeadLen_natCast_of_mem_cnsDigits {p : ℤ[X]} {c u : ℕ}
    (hc : (p.eval 0).natAbs < c) (hu : u ∈ cnsDigits p) :
    cnsLeadLen p c u = 1 := by
  have hu_lt : u < (p.eval 0).natAbs := mem_cnsDigits_iff.mp hu
  have hc1 : 1 < c := lt_of_le_of_lt (Nat.succ_le_of_lt ((Nat.zero_le u).trans_lt hu_lt)) hc
  rw [cnsLeadLen_natCast_of_lt hc1 (hu_lt.trans hc), cnsLen_natCast_of_mem_cnsDigits hu]

/-- If every natural number $i$ with $|p(0)| \le i < c$ is $p$-canonically representable, then
every natural number $i < c$ is $p$-canonically representable. -/
theorem natCast_mem_cnsRepresentable_of_lt {p : ℤ[X]} {c : ℕ}
    (hmem : ∀ i : ℕ, (p.eval 0).natAbs ≤ i → i < c → (i : ℤ) ∈ cnsRepresentable p)
    {i : ℕ} (hi : i < c) : (i : ℤ) ∈ cnsRepresentable p := by
  by_cases hlt : i < (p.eval 0).natAbs
  · exact natCast_mem_cnsRepresentable_of_mem_cnsDigits (mem_cnsDigits_iff.mpr hlt)
  · exact hmem i (not_lt.mp hlt) hi

/-- Whenever $1 \le |p(0)| < c$ and every natural number $i$ with $|p(0)| \le i < c$ belongs to
$Z_p$, the leading-digit $p$-length satisfies $1 \le \lambda_{p, -c}(z)$ for all
$z \in \mathbb{Z}$. -/
theorem one_le_cnsLeadLen {p : ℤ[X]} {c : ℕ} (hp0 : 1 ≤ (p.eval 0).natAbs)
    (hc : (p.eval 0).natAbs < c)
    (hmem : ∀ i : ℕ, (p.eval 0).natAbs ≤ i → i < c → (i : ℤ) ∈ cnsRepresentable p) (z : ℤ) :
    1 ≤ cnsLeadLen p c z := by
  rw [cnsLeadLen_def]
  have hc1 : 1 < c := lt_of_le_of_lt hp0 hc
  exact cnsLen_pos (natCast_mem_cnsRepresentable_of_lt hmem (negRadixLead_lt hc1 z))

/-! ### Vieta constant-term identity and root simplicity for divisors of `X ^ d + C (c : ℤ)` -/

/-- For integers $c \ge 1$ and $d \ge 1$, the pure power binomial $X^d + C(c) \in \mathbb{Z}[X]$
has only simple complex roots. -/
theorem hasSimpleComplexRoots_X_pow_add_C {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    HasSimpleComplexRoots (X ^ d + C (c : ℤ)) := by
  rw [hasSimpleComplexRoots_iff]
  have hmap : (X ^ d + C (c : ℤ)).map (Int.castRingHom ℂ) = X ^ d + C (c : ℂ) := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C]
    simp only [eq_intCast, Int.cast_natCast]
  rw [hmap]
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hc)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  refine ⟨C (c : ℂ)⁻¹, -(C (c : ℂ)⁻¹ * C (d : ℂ)⁻¹ * X), ?_⟩
  rw [derivative_add, derivative_X_pow, derivative_C, add_zero]
  have hpow : X * (C (d : ℂ) * X ^ (d - 1)) = C (d : ℂ) * X ^ d := by
    calc X * (C (d : ℂ) * X ^ (d - 1)) = C (d : ℂ) * (X ^ (d - 1) * X) := by ring
      _ = C (d : ℂ) * X ^ (d - 1 + 1) := by rw [← pow_succ]
      _ = C (d : ℂ) * X ^ d := by rw [Nat.sub_add_cancel hd]
  have hc1 : C (c : ℂ)⁻¹ * C (c : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  have hd1 : C (d : ℂ)⁻¹ * C (d : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hd0, C_1]
  calc C (c : ℂ)⁻¹ * (X ^ d + C (c : ℂ)) +
          -(C (c : ℂ)⁻¹ * C (d : ℂ)⁻¹ * X) * (C (d : ℂ) * X ^ (d - 1))
      = C (c : ℂ)⁻¹ * X ^ d + C (c : ℂ)⁻¹ * C (c : ℂ) -
          C (c : ℂ)⁻¹ * (C (d : ℂ)⁻¹ * (X * (C (d : ℂ) * X ^ (d - 1)))) := by ring
    _ = C (c : ℂ)⁻¹ * X ^ d + 1 - C (c : ℂ)⁻¹ * ((C (d : ℂ)⁻¹ * C (d : ℂ)) * X ^ d) := by
          rw [hc1, hpow, mul_assoc (C (d : ℂ)⁻¹)]
    _ = 1 := by rw [hd1, one_mul]; ring

/-- Every integer polynomial divisor $p$ of $X^d + C(c)$ ($1 \le c$, $1 \le d$) has only simple
complex roots. -/
theorem hasSimpleComplexRoots_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) : HasSimpleComplexRoots p := by
  have hsepF := hasSimpleComplexRoots_X_pow_add_C hc hd
  rw [hasSimpleComplexRoots_iff] at hsepF ⊢
  exact hsepF.of_dvd (Polynomial.map_dvd (Int.castRingHom ℂ) hdvd)

private lemma norm_multiset_prod_X_sub_C_eval_zero (s : Multiset ℂ) :
    ‖(s.map (fun ρ : ℂ ↦ X - C ρ)).prod.eval 0‖ = (s.map (fun ρ : ℂ ↦ ‖ρ‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
      norm_mul, norm_neg, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma multiset_prod_pow_real (s : Multiset ℝ) (d : ℕ) :
    s.prod ^ d = (s.map (fun x : ℝ ↦ x ^ d)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, mul_pow, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Vieta constant-term power identity: if $p \in \mathbb{Z}[X]$ is monic, $1 \le d$, and
$p \mid (X^d + C(c))$ in $\mathbb{Z}[X]$, then $|p(0)|^d = c^{\mathrm{natDegree}(p)}$. -/
theorem natAbs_eval_zero_pow_eq_pow_natDegree {p : ℤ[X]} {c d : ℕ} (hp : p.Monic) (hd : 1 ≤ d)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) : (p.eval 0).natAbs ^ d = c ^ p.natDegree := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let pC : ℂ[X] := p.map φ
  have hpC : pC.Monic := hp.map φ
  have hdegC : pC.natDegree = p.natDegree := hp.natDegree_map φ
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hprod : pC = (pC.roots.map (fun ρ : ℂ ↦ X - C ρ)).prod :=
    (hsplits.eq_prod_roots_of_monic hpC).trans (by simp)
  have hcard : pC.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm.trans hdegC
  have hdvdC : pC ∣ X ^ d + C (c : ℂ) := by
    have hmap : (X ^ d + C (c : ℤ)).map φ = X ^ d + C (c : ℂ) := by
      rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C]
      simp only [φ, eq_intCast, Int.cast_natCast]
    exact hmap ▸ Polynomial.map_dvd φ hdvd
  rcases eq_or_ne c 0 with rfl | hc0
  · by_cases hm0 : p.natDegree = 0
    · rw [hm0, pow_zero, eq_one_of_monic_natDegree_zero hp hm0, eval_one, Int.natAbs_one, one_pow]
    · have hcard_pos : 0 < pC.roots.card := hcard ▸ Nat.pos_of_ne_zero hm0
      obtain ⟨ρ, hρ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
      have hrootp : pC.eval ρ = 0 := isRoot_of_mem_roots hρ
      obtain ⟨q, hq⟩ := hdvdC
      have hρd : ρ ^ d = 0 := by
        have hev := congrArg (eval ρ) hq
        simpa only [Nat.cast_zero, C_0, add_zero, eval_pow, eval_X, eval_mul, hrootp,
          zero_mul] using hev
      have hρ0 : ρ = 0 := eq_zero_of_pow_eq_zero hρd
      have hp0 : p.eval 0 = 0 := by
        have hev : ((p.eval 0 : ℤ) : ℂ) = 0 := by
          have h := hrootp
          rw [hρ0, ← coeff_zero_eq_eval_zero] at h
          dsimp only [pC] at h
          rw [coeff_map, coeff_zero_eq_eval_zero] at h
          simpa [φ] using h
        exact Int.cast_eq_zero.mp hev
      rw [hp0, Int.natAbs_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hd), zero_pow hm0]
  · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
    have hsep : HasSimpleComplexRoots p := hasSimpleComplexRoots_of_dvd_X_pow_add_C hc1 hd hdvd
    have hnodup : pC.roots.Nodup :=
      (nodup_roots_iff_of_splits hpC.ne_zero hsplits).mpr (hasSimpleComplexRoots_iff.mp hsep)
    have heval0 : ((p.eval 0).natAbs : ℝ) = (pC.roots.map (fun ρ : ℂ ↦ ‖ρ‖)).prod := by
      have h1 : ‖pC.eval 0‖ = ((p.eval 0).natAbs : ℝ) := by
        have hev : pC.eval 0 = ((p.eval 0 : ℤ) : ℂ) := by
          rw [← coeff_zero_eq_eval_zero]
          dsimp only [pC]
          rw [coeff_map, coeff_zero_eq_eval_zero]
          simp [φ]
        rw [hev, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [← h1]
      conv_lhs => rw [hprod]
      exact norm_multiset_prod_X_sub_C_eval_zero pC.roots
    have hdedup : pC.roots = pC.roots.toFinset.val :=
      (Multiset.dedup_eq_self.mpr hnodup).symm
    have hpow_real : (((p.eval 0).natAbs ^ d : ℕ) : ℝ) = ((c ^ p.natDegree : ℕ) : ℝ) := by
      calc (((p.eval 0).natAbs ^ d : ℕ) : ℝ)
          = ((p.eval 0).natAbs : ℝ) ^ d := by push_cast; rfl
        _ = (pC.roots.map (fun ρ : ℂ ↦ ‖ρ‖)).prod ^ d := by rw [heval0]
        _ = (pC.roots.map (fun ρ : ℂ ↦ ‖ρ‖ ^ d)).prod := by
              rw [multiset_prod_pow_real, Multiset.map_map]; rfl
        _ = (pC.roots.toFinset.val.map (fun ρ : ℂ ↦ ‖ρ‖ ^ d)).prod := by
              conv_lhs => rw [hdedup]
        _ = (pC.roots.toFinset.val.map (fun _ : ℂ ↦ (c : ℝ))).prod := by
              refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ hρ ↦ ?_)
              have hρ_mem : ρ ∈ pC.roots := Multiset.mem_toFinset.mp hρ
              have hrootp : pC.eval ρ = 0 := isRoot_of_mem_roots hρ_mem
              obtain ⟨q, hq⟩ := hdvdC
              have hρd : ρ ^ d = -(c : ℂ) := by
                have hev := congrArg (eval ρ) hq
                rw [eval_add, eval_pow, eval_X, eval_C, eval_mul, hrootp, zero_mul] at hev
                exact eq_neg_of_add_eq_zero_left hev
              rw [← norm_pow, hρd, norm_neg, Complex.norm_natCast]
        _ = (c : ℝ) ^ pC.roots.toFinset.card := by
              rw [Multiset.map_const', Multiset.prod_replicate]; rfl
        _ = ((c ^ p.natDegree : ℕ) : ℝ) := by
              rw [Multiset.toFinset_card_of_nodup hnodup, hcard]; push_cast; rfl
    exact Nat.cast_inj.mp hpow_real

/-- If $p \in \mathbb{Z}[X]$ is monic with $|p(0)| > 1$, divides $X^d + C(c)$, and satisfies
$\mathrm{natDegree}(p) < d$, then $|p(0)| < c$. -/
theorem natAbs_eval_zero_lt_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ} (hp : p.Monic)
    (hp0 : 1 < (p.eval 0).natAbs) (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d) :
    (p.eval 0).natAbs < c := by
  have hm : 1 ≤ p.natDegree := Monic.one_le_natDegree_of_one_lt_natAbs_eval_zero hp hp0
  have hd : 1 ≤ d := hm.trans hdeg.le
  have hpow : (p.eval 0).natAbs ^ d = c ^ p.natDegree :=
    natAbs_eval_zero_pow_eq_pow_natDegree hp hd hdvd
  have hlt : (p.eval 0).natAbs ^ p.natDegree < c ^ p.natDegree :=
    hpow ▸ Nat.pow_lt_pow_right hp0 hdeg
  by_contra hge
  exact not_le_of_gt hlt (Nat.pow_le_pow_left (not_lt.mp hge) p.natDegree)

/-! ### General Penney base-conversion theorem -/

private lemma cnsRepresentable_of_lt_of_mul_natAbs {p : ℤ[X]} {c : ℕ}
    (hc : 1 ≤ c) (hp0 : 1 ≤ (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    {i : ℕ} (hi : i < c) : (i : ℤ) ∈ cnsRepresentable p := by
  set A := (p.eval 0).natAbs
  have hi_le : i ≤ c - 1 := (Nat.lt_iff_le_pred hc).mp hi
  have hdiv_eq : i / A * A + i % A = i := by rw [mul_comm, Nat.div_add_mod]
  have hr_mem : i % A ∈ cnsDigits p := mem_cnsDigits_iff.mpr (Nat.mod_lt i hp0)
  rcases eq_or_ne (i / A) 0 with hq0 | hq_ne
  · rw [← hdiv_eq, hq0, zero_mul, zero_add]
    exact natCast_mem_cnsRepresentable_of_mem_cnsDigits hr_mem
  · have hq1 : 1 ≤ i / A := Nat.one_le_iff_ne_zero.mpr hq_ne
    have hq_le : i / A ≤ (c - 1) / A := Nat.div_le_div_right hi_le
    rw [← hdiv_eq]
    exact cnsRepresentable_mul_natAbs_eval_zero_add (hmult (i / A) hq1 hq_le) hr_mem

/-- Equivalence of the multiple-only and full digit-block representability and length bounds below
$c$: when $1 \le d$ and $1 \le |p(0)|$, every $i < c$ belongs to $Z_p$ with $\ell_p(i) \le d$ if
and only if every multiple $q |p(0)|$ with $1 \le q \le \lfloor (c - 1) / |p(0)| \rfloor$ belongs
to $Z_p$ with $\ell_p(q |p(0)|) \le d$. -/
theorem forall_lt_cnsRepresentable_and_cnsLen_le_iff {p : ℤ[X]} {c d : ℕ} (hd : 1 ≤ d)
    (hp0 : 1 ≤ (p.eval 0).natAbs) :
    (∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
        ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p ∧
          cnsLen p ((q * (p.eval 0).natAbs : ℕ) : ℤ) ≤ d) ↔
      (∀ i < c, (i : ℤ) ∈ cnsRepresentable p ∧ cnsLen p i ≤ d) := by
  set A := (p.eval 0).natAbs
  refine ⟨fun hmult i hi ↦ ?_, fun hall q hq1 hq_le ↦ ?_⟩
  · have hc : 1 ≤ c := (Nat.zero_le i).trans_lt hi
    have hi_le : i ≤ c - 1 := (Nat.lt_iff_le_pred hc).mp hi
    have hdiv_eq : i / A * A + i % A = i := by rw [mul_comm, Nat.div_add_mod]
    have hr_mem : i % A ∈ cnsDigits p := mem_cnsDigits_iff.mpr (Nat.mod_lt i hp0)
    rcases eq_or_ne (i / A) 0 with hq0 | hq_ne
    · rw [← hdiv_eq, hq0, zero_mul, zero_add]
      exact ⟨natCast_mem_cnsRepresentable_of_mem_cnsDigits hr_mem,
        (cnsLen_natCast_of_mem_cnsDigits hr_mem).le.trans hd⟩
    · have hq1 : 1 ≤ i / A := Nat.one_le_iff_ne_zero.mpr hq_ne
      have hq_le : i / A ≤ (c - 1) / A := Nat.div_le_div_right hi_le
      obtain ⟨hq_rep, hq_len⟩ := hmult (i / A) hq1 hq_le
      refine ⟨?_, ?_⟩
      · rw [← hdiv_eq]
        exact cnsRepresentable_mul_natAbs_eval_zero_add hq_rep hr_mem
      · rw [← hdiv_eq]
        have hcast : (((i / A * A + i % A : ℕ) : ℤ)) =
            ((i / A : ℤ) * |p.eval 0|) + ((i % A : ℕ) : ℤ) := by
          push_cast; rw [Int.natCast_natAbs]
        have hmul_cast : (((i / A * A : ℕ) : ℤ)) = (i / A : ℤ) * |p.eval 0| := by
          push_cast; rw [Int.natCast_natAbs]
        rw [hcast]
        rcases le_or_gt 0 (p.eval 0) with hp_nn | hp_neg
        · rw [abs_of_nonneg hp_nn] at hmul_cast ⊢
          rw [cnsLen_mul_eval_zero_add (hmul_cast ▸ hq_rep) hr_mem, ← hmul_cast]
          exact hq_len
        · have hneg_eq : (i / A : ℤ) * |p.eval 0| = (-(i / A : ℤ)) * p.eval 0 := by
            rw [abs_of_neg hp_neg]; ring
          rw [hneg_eq] at hmul_cast ⊢
          rw [cnsLen_mul_eval_zero_add (hmul_cast ▸ hq_rep) hr_mem, ← hmul_cast]
          exact hq_len
  · have hqA_pos : 1 ≤ q * A := Nat.mul_pos hq1 hp0
    have hqA_le : q * A ≤ c - 1 :=
      (Nat.mul_le_mul_right A hq_le).trans (Nat.div_mul_le_self (c - 1) A)
    have hqA_lt : q * A < c := by omega
    exact hall (q * A) hqA_lt

private lemma isCNSPoly_block_core {p : ℤ[X]} {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p.Monic) (hsep : HasSimpleComplexRoots p) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) (z : ℤ) :
    IsCNSPoly p z (∑ j ∈ Finset.range (negRadixLen c z),
      cnsPoly p ((negRadixDigits c z).getD j 0) * X ^ (j * d)) := by
  have hpow : (p.eval 0).natAbs ^ d = c ^ p.natDegree :=
    natAbs_eval_zero_pow_eq_pow_natDegree hp hd hdvd
  have hlt_pow : (p.eval 0).natAbs ^ p.natDegree < c ^ p.natDegree :=
    hpow ▸ Nat.pow_lt_pow_right hp0 hdeg
  have hc_gt : (p.eval 0).natAbs < c := by
    by_contra hge
    exact not_le_of_gt hlt_pow (Nat.pow_le_pow_left (not_lt.mp hge) p.natDegree)
  have hc1 : 1 < c := lt_of_lt_of_le hp0 hc_gt.le
  have hi_mem : ∀ i < c, (i : ℤ) ∈ cnsRepresentable p := fun i hi ↦
    cnsRepresentable_of_lt_of_mul_natAbs hc hp0.le hmult hi
  let ℓ := negRadixLen c z
  have hℓ_pos : 1 ≤ ℓ := negRadixLen_pos hc1 z
  let n := ℓ - 1
  have hn_succ : n + 1 = ℓ := Nat.sub_add_cancel hℓ_pos
  let f : ℕ → ℤ[X] := fun j ↦ cnsPoly p ((negRadixDigits c z).getD j 0)
  have hv_lt : ∀ j ≤ n, (negRadixDigits c z).getD j 0 < c := fun j hj ↦ by
    have hj_lt : j < (negRadixDigits c z).length := by
      rw [← negRadixLen_def]; omega
    exact getD_negRadixDigits_lt_of_lt hc1 z hj_lt
  have hf_cns : ∀ j ≤ n, IsCNSPoly p ((negRadixDigits c z).getD j 0) (f j) :=
    fun j hj ↦ cnsPoly_isCNSPoly (hi_mem _ (hv_lt j hj))
  have hf_deg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ) := fun j hj ↦ by
    by_cases hfj : f j = 0
    · rw [hfj, degree_zero]; exact WithBot.bot_lt_coe d
    · rw [degree_eq_natDegree hfj, Nat.cast_lt]
      have hlen_eq := cnsLen_eq_natDegree_add_one (hi_mem _ (hv_lt j hj))
      have hle_d := hlen _ (hv_lt j hj)
      dsimp only [f]
      omega
  have h0D : (0 : ℤ) ∈ ((↑) '' cnsDigits p : Set ℤ) :=
    ⟨0, zero_mem_cnsDigits hp0.le, Nat.cast_zero⟩
  have hG_coeffs : MemCNSCoeffs p (∑ j ∈ Finset.range ℓ, f j * X ^ (j * d)) := by
    rw [← hn_succ, memCNSCoeffs_iff_memCoeffs]
    exact memCoeffs_sum_mul_X_pow h0D hd
      (fun j hj ↦ memCNSCoeffs_iff_memCoeffs.mp (hf_cns j hj).1) hf_deg
  refine isCNSPoly_of_aeval_complexRoots hp hsep hG_coeffs fun ρ hρ ↦ ?_
  have hp_aeval : Polynomial.aeval ρ p = 0 := mem_complexRoots_iff.mp hρ
  obtain ⟨q, hq⟩ := hdvd
  have hρd : ρ ^ d = -(c : ℂ) := by
    have hev := congrArg (Polynomial.aeval ρ) hq
    rw [map_add, map_pow, aeval_X, aeval_C, eq_intCast, Int.cast_natCast, map_mul, hp_aeval,
      zero_mul] at hev
    exact eq_neg_of_add_eq_zero_left hev
  have hf_aeval : ∀ j ≤ n, Polynomial.aeval ρ (f j) =
      (((negRadixDigits c z).getD j 0 : ℕ) : ℂ) := fun j hj ↦ by
    obtain ⟨t, ht⟩ := (hf_cns j hj).2
    have hev := congrArg (Polynomial.aeval ρ) ht
    rw [map_sub, aeval_C, eq_intCast, Int.cast_natCast, map_mul, hp_aeval, zero_mul,
      sub_eq_zero] at hev
    exact hev
  calc Polynomial.aeval ρ (∑ j ∈ Finset.range ℓ, f j * X ^ (j * d))
      = ∑ j ∈ Finset.range (n + 1), Polynomial.aeval ρ (f j) * ρ ^ (j * d) := by
          rw [← hn_succ, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_pow, aeval_X]
    _ = ∑ j ∈ Finset.range (n + 1),
          (((negRadixDigits c z).getD j 0 : ℕ) : ℂ) * (-(c : ℂ)) ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hf_aeval j hjn, mul_comm j d, pow_mul, hρd]
    _ = ((∑ j ∈ Finset.range (negRadixDigits c z).length,
          (((negRadixDigits c z).getD j 0 : ℕ) : ℤ) * (-(c : ℤ)) ^ j : ℤ) : ℂ) := by
          rw [hn_succ]
          dsimp only [ℓ]
          rw [negRadixLen_def]
          push_cast; rfl
    _ = (z : ℂ) := by rw [sum_negRadixDigits hc1 z]

private lemma cnsLen_block_core {p : ℤ[X]} {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p.Monic) (hsep : HasSimpleComplexRoots p) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) (z : ℤ) :
    cnsLen p z = d * (negRadixLen c z - 1) + cnsLeadLen p c z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [cnsLen_zero hp0.le, negRadixLen_zero, Nat.sub_self, mul_zero, zero_add,
      cnsLeadLen_zero hp0.le]
  · have hc_gt : (p.eval 0).natAbs < c :=
      natAbs_eval_zero_lt_of_dvd_X_pow_add_C hp hp0 hdvd hdeg
    have hc1 : 1 < c := lt_of_lt_of_le hp0 hc_gt.le
    have hi_mem : ∀ i < c, (i : ℤ) ∈ cnsRepresentable p := fun i hi ↦
      cnsRepresentable_of_lt_of_mul_natAbs hc hp0.le hmult hi
    have hG := isCNSPoly_block_core hc hd hp hsep hp0 hmult hdvd hdeg hlen z
    have hz_mem : z ∈ cnsRepresentable p :=
      mem_cnsRepresentable_iff_exists_isCNSPoly.mpr ⟨_, hG⟩
    let ℓ := negRadixLen c z
    have hℓ_pos : 1 ≤ ℓ := negRadixLen_pos hc1 z
    let n := ℓ - 1
    have hn_succ : n + 1 = ℓ := Nat.sub_add_cancel hℓ_pos
    let f : ℕ → ℤ[X] := fun j ↦ cnsPoly p ((negRadixDigits c z).getD j 0)
    have hv_lt : ∀ j ≤ n, (negRadixDigits c z).getD j 0 < c := fun j hj ↦ by
      have hj_lt : j < (negRadixDigits c z).length := by
        rw [← negRadixLen_def]; omega
      exact getD_negRadixDigits_lt_of_lt hc1 z hj_lt
    have hf_deg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ) := fun j hj ↦ by
      by_cases hfj : f j = 0
      · rw [hfj, degree_zero]; exact WithBot.bot_lt_coe d
      · rw [degree_eq_natDegree hfj, Nat.cast_lt]
        have hlen_eq := cnsLen_eq_natDegree_add_one (hi_mem _ (hv_lt j hj))
        have hle_d := hlen _ (hv_lt j hj)
        dsimp only [f]
        omega
    have hlead_eq : (negRadixDigits c z).getD n 0 = negRadixLead c z :=
      (negRadixLead_eq_getD hc1 z).symm
    have hlead_mem : (negRadixLead c z : ℤ) ∈ cnsRepresentable p :=
      hi_mem _ (negRadixLead_lt hc1 z)
    have hlead_ne : (negRadixLead c z : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (one_le_negRadixLead hc1 hz))
    have hfn_ne : f n ≠ 0 := by
      change cnsPoly p ((negRadixDigits c z).getD n 0) ≠ 0
      rw [hlead_eq]
      exact (cnsPoly_eq_zero_iff hp hp0 hlead_mem).not.mpr hlead_ne
    have hG_deg : (cnsPoly p z).natDegree = n * d + (f n).natDegree := by
      rw [hG.cnsPoly_eq]
      change (∑ j ∈ Finset.range ℓ, f j * X ^ (j * d)).natDegree = n * d + (f n).natDegree
      rw [← hn_succ]
      exact natDegree_sum_mul_X_pow hd hf_deg hfn_ne
    have hlead_len : cnsLeadLen p c z = (f n).natDegree + 1 := by
      rw [cnsLeadLen_def, cnsLen_eq_natDegree_add_one hlead_mem]
      change (cnsPoly p (negRadixLead c z)).natDegree + 1 =
        (cnsPoly p ((negRadixDigits c z).getD n 0)).natDegree + 1
      rw [hlead_eq]
    rw [cnsLen_eq_natDegree_add_one hz_mem, hG_deg, mul_comm n d, add_assoc, ← hlead_len]

/-- Under the hypotheses of Penney base conversion ($p$ monic with $|p(0)| > 1$,
$p \mid (X^d + C(c))$, $\mathrm{natDegree}(p) < d$, representable multiples $q |p(0)|$ below $c$,
and $\ell_p(i) \le d$ for all $i < c$), the block polynomial assembled from the base-$(-c)$ digits
of $z$ is the $p$-canonical representative polynomial of $z$. -/
theorem isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ}
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) (z : ℤ) :
    IsCNSPoly p z (∑ j ∈ Finset.range (negRadixLen c z),
      cnsPoly p ((negRadixDigits c z).getD j 0) * X ^ (j * d)) := by
  have hc : 1 ≤ c :=
    hp0.le.trans (natAbs_eval_zero_lt_of_dvd_X_pow_add_C hp hp0 hdvd hdeg).le
  have hd : 1 ≤ d := (Monic.one_le_natDegree_of_one_lt_natAbs_eval_zero hp hp0).trans hdeg.le
  have hsep : HasSimpleComplexRoots p := hasSimpleComplexRoots_of_dvd_X_pow_add_C hc hd hdvd
  exact isCNSPoly_block_core hc hd hp hsep hp0 hmult hdvd hdeg hlen z

/-- Under the hypotheses of
`PaperLib.Polynomial.isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C`, every integer
$z \in \mathbb{Z}$ belongs to `cnsRepresentable p`. -/
theorem mem_cnsRepresentable_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ}
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) (z : ℤ) :
    z ∈ cnsRepresentable p :=
  mem_cnsRepresentable_iff_exists_isCNSPoly.mpr
    ⟨_, isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C hp hp0 hmult hdvd hdeg hlen z⟩

/-- Under the hypotheses of
`PaperLib.Polynomial.isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C`, the set of
$p$-canonically representable integers equals `Set.univ`. -/
theorem cnsRepresentable_eq_univ_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ}
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) :
    cnsRepresentable p = Set.univ :=
  Set.eq_univ_of_forall
    (mem_cnsRepresentable_of_dvd_X_pow_add_C hp hp0 hmult hdvd hdeg hlen)

/-- Under the hypotheses of
`PaperLib.Polynomial.isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C`, the unique
$p$-canonical polynomial of $z \in \mathbb{Z}$ equals the block sum
$\sum_{j=0}^{\ell_{-c}(z) - 1} \mathrm{cnsPoly}(p, v_j) X^{j d}$. -/
theorem cnsPoly_eq_sum_negRadixDigits_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ}
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) (z : ℤ) :
    cnsPoly p z = ∑ j ∈ Finset.range (negRadixLen c z),
      cnsPoly p ((negRadixDigits c z).getD j 0) * X ^ (j * d) :=
  (isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C hp hp0 hmult hdvd hdeg hlen z).cnsPoly_eq

/-- Under the hypotheses of
`PaperLib.Polynomial.isCNSPoly_sum_negRadixDigits_of_dvd_X_pow_add_C`, the minimal
$p$-canonical representation length of every integer $z \in \mathbb{Z}$ satisfies
$\ell_p(z) = d (\ell_{-c}(z) - 1) + \lambda_{p, -c}(z)$. -/
theorem cnsLen_eq_of_dvd_X_pow_add_C {p : ℤ[X]} {c d : ℕ}
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) (z : ℤ) :
    cnsLen p z = d * (negRadixLen c z - 1) + cnsLeadLen p c z := by
  have hc : 1 ≤ c :=
    hp0.le.trans (natAbs_eval_zero_lt_of_dvd_X_pow_add_C hp hp0 hdvd hdeg).le
  have hd : 1 ≤ d := (Monic.one_le_natDegree_of_one_lt_natAbs_eval_zero hp hp0).trans hdeg.le
  have hsep : HasSimpleComplexRoots p := hasSimpleComplexRoots_of_dvd_X_pow_add_C hc hd hdvd
  exact cnsLen_block_core hc hd hp hsep hp0 hmult hdvd hdeg hlen z

/-- General Penney base-conversion theorem modulo a monic polynomial $p \in \mathbb{Z}[X]$
dividing $X^d + C(c)$ ($1 \le c$, $1 \le d$, $|p(0)| > 1$, $\mathrm{natDegree}(p) < d$): if
$q |p(0)| \in Z_p$ for all $1 \le q \le \lfloor (c - 1) / |p(0)| \rfloor$ and $\ell_p(i) \le d$ for
all $i < c$, then every integer $z \in \mathbb{Z}$ belongs to $Z_p$, its canonical polynomial
`cnsPoly p z` is assembled in degree blocks of width $d$ from its base-$(-c)$ digits, and
$\ell_p(z) = d (\ell_{-c}(z) - 1) + \lambda_{p, -c}(z)$. -/
theorem penney_cns_reduction {p : ℤ[X]} {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hlen : ∀ i < c, cnsLen p i ≤ d) :
    (∀ z : ℤ, z ∈ cnsRepresentable p) ∧
      (∀ z : ℤ, cnsPoly p z = ∑ j ∈ Finset.range (negRadixLen c z),
        cnsPoly p ((negRadixDigits c z).getD j 0) * X ^ (j * d)) ∧
      (∀ z : ℤ, cnsLen p z = d * (negRadixLen c z - 1) + cnsLeadLen p c z) :=
  let hsep : HasSimpleComplexRoots p := hasSimpleComplexRoots_of_dvd_X_pow_add_C hc hd hdvd
  ⟨fun z ↦ mem_cnsRepresentable_iff_exists_isCNSPoly.mpr
      ⟨_, isCNSPoly_block_core hc hd hp hsep hp0 hmult hdvd hdeg hlen z⟩,
    fun z ↦ (isCNSPoly_block_core hc hd hp hsep hp0 hmult hdvd hdeg hlen z).cnsPoly_eq,
    fun z ↦ cnsLen_block_core hc hd hp hsep hp0 hmult hdvd hdeg hlen z⟩

/-- Multiple-only formulation of Penney base conversion: if $p \in \mathbb{Z}[X]$ is monic with
$|p(0)| > 1$, divides $X^d + C(c)$ with $\mathrm{natDegree}(p) < d$, and satisfies
$q |p(0)| \in Z_p$ and $\ell_p(q |p(0)|) \le d$ for all
$1 \le q \le \lfloor (c - 1) / |p(0)| \rfloor$, then $Z_p = \mathbb{Z}$, `cnsPoly p z` decomposes
into base-$(-c)$ blocks of width $d$, and $\ell_p(z) = d (\ell_{-c}(z) - 1) + \lambda_{p, -c}(z)$
for all $z \in \mathbb{Z}$. -/
theorem penney_cns_reduction_of_mul_natAbs {p : ℤ[X]} {c d : ℕ}
    (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    (hdvd : p ∣ X ^ d + C (c : ℤ)) (hdeg : p.natDegree < d)
    (hmult : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p ∧
        cnsLen p ((q * (p.eval 0).natAbs : ℕ) : ℤ) ≤ d) :
    cnsRepresentable p = Set.univ ∧
      (∀ z : ℤ, cnsPoly p z = ∑ j ∈ Finset.range (negRadixLen c z),
        cnsPoly p ((negRadixDigits c z).getD j 0) * X ^ (j * d)) ∧
      (∀ z : ℤ, cnsLen p z = d * (negRadixLen c z - 1) + cnsLeadLen p c z) := by
  have hd : 1 ≤ d := (Monic.one_le_natDegree_of_one_lt_natAbs_eval_zero hp hp0).trans hdeg.le
  have hall := (forall_lt_cnsRepresentable_and_cnsLen_le_iff hd hp0.le).mp hmult
  have hrep : ∀ q : ℕ, 1 ≤ q → q ≤ (c - 1) / (p.eval 0).natAbs →
      ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p :=
    fun q hq1 hq_le ↦ (hmult q hq1 hq_le).1
  have hlen : ∀ i < c, cnsLen p i ≤ d := fun i hi ↦ (hall i hi).2
  exact ⟨cnsRepresentable_eq_univ_of_dvd_X_pow_add_C hp hp0 hrep hdvd hdeg hlen,
    cnsPoly_eq_sum_negRadixDigits_of_dvd_X_pow_add_C hp hp0 hrep hdvd hdeg hlen,
    cnsLen_eq_of_dvd_X_pow_add_C hp hp0 hrep hdvd hdeg hlen⟩

/-! ### Block-width obstruction benchmark `X ^ 2 + 4 * X + 8` -/

/-- The monic quadratic polynomial $X^2 + 4X + 8 \in \mathbb{Z}[X]$, which divides $X^4 + 64$ and
witnesses the sharpness of the block-width hypothesis $\ell_p(q |p(0)|) \le d$ at $q = 7$
($56 = 8 \cdot 7$ has canonical length $7 > 4$). -/
@[expose]
noncomputable def penneyObstructionPoly : ℤ[X] := X ^ 2 + 4 * X + 8

/-- Definitional formula for `PaperLib.Polynomial.penneyObstructionPoly`. -/
theorem penneyObstructionPoly_def : penneyObstructionPoly = X ^ 2 + 4 * X + 8 := rfl

private lemma degree_four_mul_X_add_eight : (4 * X + 8 : ℤ[X]).degree < (2 : WithBot ℕ) := by
  have h1 : (4 * X : ℤ[X]).degree ≤ 1 := by
    have h4 : (C (4 : ℤ) : ℤ[X]) = 4 := map_ofNat C 4
    exact h4 ▸ degree_C_mul_X_le (4 : ℤ)
  have h2 : (8 : ℤ[X]).degree ≤ 0 := by
    have h8 : (C (8 : ℤ) : ℤ[X]) = 8 := map_ofNat C 8
    exact h8 ▸ degree_C_le
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt h1 (by decide))
    (lt_of_le_of_lt h2 (by decide)))

/-- `PaperLib.Polynomial.penneyObstructionPoly` is monic. -/
theorem monic_penneyObstructionPoly : penneyObstructionPoly.Monic := by
  rw [penneyObstructionPoly_def, add_assoc]
  refine (monic_X_pow 2).add_of_left ?_
  rw [degree_X_pow]
  exact degree_four_mul_X_add_eight

/-- `PaperLib.Polynomial.penneyObstructionPoly` has `natDegree` equal to $2$. -/
@[simp, grind =]
theorem natDegree_penneyObstructionPoly : penneyObstructionPoly.natDegree = 2 := by
  rw [penneyObstructionPoly_def, add_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_four_mul_X_add_eight

/-- The constant term of `PaperLib.Polynomial.penneyObstructionPoly` has absolute value $8$. -/
@[simp, grind =]
theorem natAbs_eval_zero_penneyObstructionPoly : (penneyObstructionPoly.eval 0).natAbs = 8 := by
  rw [penneyObstructionPoly_def]
  simp

/-- The canonical digit set of `PaperLib.Polynomial.penneyObstructionPoly` is
$\{u \in \mathbb{N} \mid u < 8\}$. -/
theorem cnsDigits_penneyObstructionPoly :
    cnsDigits penneyObstructionPoly = {u : ℕ | u < 8} := by
  rw [cnsDigits_def, natAbs_eval_zero_penneyObstructionPoly]

/-- Explicit factorization $(X^2 - 4X + 8)(X^2 + 4X + 8) = X^4 + 64$ in $\mathbb{Z}[X]$. -/
theorem mul_penneyObstructionPoly :
    (X ^ 2 - 4 * X + 8) * penneyObstructionPoly = X ^ 4 + 64 := by
  rw [penneyObstructionPoly_def]
  ring

/-- `PaperLib.Polynomial.penneyObstructionPoly` divides $X^4 + C(64)$ in $\mathbb{Z}[X]$. -/
theorem penneyObstructionPoly_dvd_X_pow_four_add_C :
    penneyObstructionPoly ∣ X ^ 4 + C (64 : ℤ) :=
  ⟨X ^ 2 - 4 * X + 8, by rw [mul_comm, mul_penneyObstructionPoly, map_ofNat]⟩

/-- `PaperLib.Polynomial.penneyObstructionPoly` has only simple complex roots. -/
theorem hasSimpleComplexRoots_penneyObstructionPoly :
    HasSimpleComplexRoots penneyObstructionPoly :=
  hasSimpleComplexRoots_of_dvd_X_pow_add_C (by decide : 1 ≤ 64) (by decide : 1 ≤ 4)
    penneyObstructionPoly_dvd_X_pow_four_add_C

/-- For every $1 \le q \le 6$, the multiple $8q$ is canonically representable with respect to
`PaperLib.Polynomial.penneyObstructionPoly` and has minimal canonical length $\ell_p(8q) = 4$. -/
theorem cnsRepresentable_and_cnsLen_penneyObstructionPoly_eight_mul :
    ∀ q : ℕ, 1 ≤ q → q ≤ 6 →
      ((8 * q : ℕ) : ℤ) ∈ cnsRepresentable penneyObstructionPoly ∧
        cnsLen penneyObstructionPoly ((8 * q : ℕ) : ℤ) = 4 := by
  intro q hq1 hq6
  let k : ℕ := (q + 1) / 2
  let e : ℕ := q % 2
  let u : ℕ → ℕ := fun j ↦ [0, 4 * e, 2 * k + e, k].getD j 0
  have hrep : HasCNSRep penneyObstructionPoly ((8 * q : ℕ) : ℤ) 4 u := by
    rw [hasCNSRep_iff]
    refine ⟨by decide, fun j hj ↦ ?_, ?_⟩
    · rw [cnsDigits_penneyObstructionPoly, Set.mem_ofPred_eq]
      dsimp only [u, k, e]
      rcases j with _ | _ | _ | _ | j <;> simp_all <;> omega
    · refine ⟨C (k : ℤ) * X - C (q : ℤ), ?_⟩
      have hqe : (q : ℤ) = 2 * (k : ℤ) - (e : ℤ) := by dsimp only [k, e]; omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      change C (0 : ℤ) * X ^ 0 + C ((4 * e : ℕ) : ℤ) * X ^ 1 +
          C ((2 * k + e : ℕ) : ℤ) * X ^ 2 + C (k : ℤ) * X ^ 3 - C ((8 * q : ℕ) : ℤ) =
        penneyObstructionPoly * (C (k : ℤ) * X - C (q : ℤ))
      rw [penneyObstructionPoly_def]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hqe, map_zero, map_add, map_sub,
        map_mul, map_ofNat]
      ring
  have hz_mem : ((8 * q : ℕ) : ℤ) ∈ cnsRepresentable penneyObstructionPoly := ⟨4, u, hrep⟩
  refine ⟨hz_mem, le_antisymm (cnsLen_le_of_hasCNSRep hrep) ?_⟩
  rw [cnsLen_eq_natDegree_add_one hz_mem]
  have hk_ne : (k : ℤ) ≠ 0 := by
    have hk_pos : 1 ≤ k := by dsimp only [k]; omega
    exact Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk_pos)
  have hcoeff3 : (cnsPoly penneyObstructionPoly ((8 * q : ℕ) : ℤ)).coeff 3 ≠ 0 := by
    rw [← hrep.natCast_eq_coeff_cnsPoly (by decide : 3 < 4)]
    exact hk_ne
  have hdeg3 : 3 ≤ (cnsPoly penneyObstructionPoly ((8 * q : ℕ) : ℤ)).natDegree :=
    le_natDegree_of_ne_zero hcoeff3
  omega

private lemma hasCNSRep_penneyObstructionPoly_fifty_six :
    HasCNSRep penneyObstructionPoly 56 7 (fun j ↦ [0, 4, 1, 0, 7, 4, 1].getD j 0) := by
  rw [hasCNSRep_iff]
  refine ⟨by decide, fun j hj ↦ ?_, ⟨X ^ 4 - X ^ 2 + 4 * X - 7, ?_⟩⟩
  · rw [cnsDigits_penneyObstructionPoly, Set.mem_ofPred_eq]
    rcases j with _ | _ | _ | _ | _ | _ | _ | j
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · omega
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, C_0, C_1, map_ofNat]
    rw [penneyObstructionPoly_def]
    ring

/-- The multiple $56 = 8 \cdot 7$ is canonically representable with respect to
`PaperLib.Polynomial.penneyObstructionPoly`. -/
theorem cnsRepresentable_penneyObstructionPoly_fifty_six :
    (56 : ℤ) ∈ cnsRepresentable penneyObstructionPoly :=
  ⟨7, _, hasCNSRep_penneyObstructionPoly_fifty_six⟩

/-- The canonical polynomial of $56$ with respect to `PaperLib.Polynomial.penneyObstructionPoly` is
$X^6 + 4X^5 + 7X^4 + X^2 + 4X$. -/
theorem cnsPoly_penneyObstructionPoly_fifty_six :
    cnsPoly penneyObstructionPoly 56 = X ^ 6 + 4 * X ^ 5 + 7 * X ^ 4 + X ^ 2 + 4 * X := by
  rw [hasCNSRep_penneyObstructionPoly_fifty_six.cnsPoly_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, C_0, C_1, map_ofNat]
  ring

/-- The multiple $56 = 8 \cdot 7$ has minimal canonical length $7 > 4$ with respect to
`PaperLib.Polynomial.penneyObstructionPoly`, obstructing the Penney block-width condition for
$X^4 + 64$. -/
theorem cnsLen_penneyObstructionPoly_fifty_six : cnsLen penneyObstructionPoly 56 = 7 := by
  refine le_antisymm (cnsLen_le_of_hasCNSRep hasCNSRep_penneyObstructionPoly_fifty_six) ?_
  rw [cnsLen_eq_natDegree_add_one cnsRepresentable_penneyObstructionPoly_fifty_six]
  have hcoeff6 : (cnsPoly penneyObstructionPoly 56).coeff 6 ≠ 0 := by
    rw [← hasCNSRep_penneyObstructionPoly_fifty_six.natCast_eq_coeff_cnsPoly (by decide : 6 < 7)]
    decide
  have hdeg6 : 6 ≤ (cnsPoly penneyObstructionPoly 56).natDegree :=
    le_natDegree_of_ne_zero hcoeff6
  omega

end PaperLib.Polynomial
