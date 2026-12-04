module

public import PaperLib.AlgebraicGeometry.Enumerative.HankelDeterminant
public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Thom–Porteous Degeneracy Classes, Kempf–Laksov Pushforward, and Catalan Pencils

This module develops the intersection-theoretic Thom–Porteous formula, its line-bundle twist and
dual-bundle symmetries, Kempf–Laksov corank-one projective-bundle pushforward, Jacobi–Trudi
rectangular Schur specialization, and the Castelnuovo–Kleiman–Laksov Brill–Noether Catalan count
over an arbitrary commutative ring $R$, corresponding to parts (c)–(d) of Definition
`\label{def:enum-porteous-determinant}`, the bundle corollaries of Theorem
`\label{thm:enum-porteous-twist-and-duality}`, and Theorem:

1. **Relative Chern series, Thom–Porteous degeneracy classes, and rank-twisted Chern tuples**
   (`\label{def:enum-porteous-determinant}` (c)–(d)): relative Chern formal power series
   `AlgebraicGeometry.ProjectiveBundle.relChernSeries`, Thom–Porteous degeneracy classes
   `AlgebraicGeometry.ProjectiveBundle.porteousClass`, rank-$e$ twisted Chern polynomials
   `AlgebraicGeometry.ProjectiveBundle.rankTwistChernPoly`, and rank-twisted Chern tuples
   `AlgebraicGeometry.ProjectiveBundle.rankTwistChern` (reconciled with
   `AlgebraicGeometry.ProjectiveBundle.twistChern`).
2. **Simultaneous line-bundle twist invariance and dual bundle symmetry**
   (`\label{thm:enum-porteous-twist-and-duality}`): power-series substitution identities for
   `rankTwistChern` and `dualChern` yielding
   $\mathrm{Port}_r(c_{\mathcal{E}} \otimes_{\mathrm{rk}} l,
   c_{\mathcal{F}} \otimes_{\mathrm{rk}} l) = \mathrm{Port}_r(c_{\mathcal{E}}, c_{\mathcal{F}})$
   and $\mathrm{Port}_r(c_{\mathcal{F}}^\vee, c_{\mathcal{E}}^\vee) =
   \mathrm{Port}_r(c_{\mathcal{E}}, c_{\mathcal{F}})$.
3. **Kempf–Laksov corank-one pushforward, Jacobi–Trudi Schur specialization, and Brill–Noether
   Catalan numbers** (`\label{thm:enum-porteous-kempf-laksov-and-catalan}`): recovery of
   $\mathrm{Port}_{e - 1}(c_{\mathcal{E}}, c_{\mathcal{F}})$ via Grothendieck relative pushforward
   $\pi_*$ on $\mathrm{AdjoinRoot}(P_{c_{\mathcal{E}}^\vee})$; evaluation of
   $\Delta^{(p)}_q(\prod_i (1 - x_i X)^{-1})$ as the rectangular Schur polynomial
   `TauCeti.diagramSchurPoly k R (YoungDiagram.BoxDiagram.boxTop p q).1`; and the genus-$2k$
   theta-series evaluation $\Delta^{(2)}_k(\exp(\theta X)) = \theta^{2k} / (k! (k + 1)!)$
   recovering the Catalan number $C_k$.

## Main declarations

* `AlgebraicGeometry.ProjectiveBundle.relChernSeries`,
  `AlgebraicGeometry.ProjectiveBundle.porteousClass`,
  `AlgebraicGeometry.ProjectiveBundle.rankTwistChernPoly`,
  `AlgebraicGeometry.ProjectiveBundle.rankTwistChern`,
  `AlgebraicGeometry.ProjectiveBundle.rankTwistChern_eq_twistChern`
* `AlgebraicGeometry.ProjectiveBundle.totalChernSeries_rankTwistChern`,
  `AlgebraicGeometry.ProjectiveBundle.relChernSeries_rankTwistChern`,
  `AlgebraicGeometry.ProjectiveBundle.porteousClass_rankTwistChern`,
  `AlgebraicGeometry.ProjectiveBundle.totalChernSeries_dualChern`,
  `AlgebraicGeometry.ProjectiveBundle.relChernSeries_dualChern`,
  `AlgebraicGeometry.ProjectiveBundle.porteousClass_dualChern`
* `AlgebraicGeometry.ProjectiveBundle.relPushforward_topChern_eq_porteousClass_pred`
* `AlgebraicGeometry.ProjectiveBundle.porteousClass_witness_nontrivial`
* `PowerSeries.hsymmGenSeries`,
  `PowerSeries.porteousDet_hsymmGenSeries_eq_diagramSchurPoly`,
  `PowerSeries.thetaExpSeries`, `PowerSeries.porteousDet_thetaExpSeries_two`,
  `PowerSeries.factorial_mul_coeff_porteousDet_thetaExpSeries_two`,
  `PowerSeries.factorial_mul_coeff_porteousDet_thetaExpSeries_two_low`
-/

public section

namespace AlgebraicGeometry.ProjectiveBundle

open Polynomial

variable {R : Type*} [CommRing R]

/-- Relative Chern formal power series $c(\mathcal{F} - \mathcal{E})(X) =
C_{\mathcal{F}}(X) \cdot C_{\mathcal{E}}(X)^{-1} \in R\llbracket X \rrbracket$ associated to finite
Chern class tuples $c_{\mathcal{E}} \in R^e$ and $c_{\mathcal{F}} \in R^f$. -/
noncomputable def relChernSeries {e f : ℕ} (cE : Fin e → R) (cF : Fin f → R) : PowerSeries R :=
  totalChernSeries cF * totalSegreSeries cE

/-- Defining formula for `relChernSeries`. -/
lemma relChernSeries_def {e f : ℕ} (cE : Fin e → R) (cF : Fin f → R) :
    relChernSeries cE cF = totalChernSeries cF * totalSegreSeries cE := by rfl

/-- Constant term $c(\mathcal{F} - \mathcal{E})(0) = 1$ of the relative Chern series. -/
@[simp, grind =] theorem constantCoeff_relChernSeries {e f : ℕ} (cE : Fin e → R) (cF : Fin f → R) :
    PowerSeries.constantCoeff (relChernSeries cE cF) = 1 := by
  rw [relChernSeries_def, map_mul, constantCoeff_totalChernSeries, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, ← segreClass_def, segreClass_zero]

/-- Multiplicative inverse identity $c(\mathcal{F} - \mathcal{E})(X) \cdot
c(\mathcal{E} - \mathcal{F})(X) = 1$ in $R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem relChernSeries_mul_relChernSeries_swap {e f : ℕ} (cE : Fin e → R)
    (cF : Fin f → R) :
    relChernSeries cE cF * relChernSeries cF cE = 1 := by
  calc
    relChernSeries cE cF * relChernSeries cF cE =
        totalChernSeries cF * (totalSegreSeries cE * totalChernSeries cE) *
          totalSegreSeries cF := by
      rw [relChernSeries_def, relChernSeries_def]
      ring
    _ = 1 := by
      rw [totalSegreSeries_mul_totalChernSeries, mul_one, totalChernSeries_mul_totalSegreSeries]

/-- Explicit coefficient expansion of the relative Chern series $c(\mathcal{F} - \mathcal{E})(X)$
in terms of the Chern classes of $\mathcal{F}$ and Segre classes of $\mathcal{E}$. -/
theorem coeff_relChernSeries {e f : ℕ} (cE : Fin e → R) (cF : Fin f → R) (n : ℕ) :
    PowerSeries.coeff n (relChernSeries cE cF) =
      segreClass cE n +
        ∑ j : Fin f, if (j : ℕ) + 1 ≤ n then cF j * segreClass cE (n - ((j : ℕ) + 1)) else 0 := by
  rw [relChernSeries_def, totalChernSeries_def, add_mul, one_mul, map_add, Finset.sum_mul, map_sum,
    ← segreClass_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [segreClass_def]
  · rw [mul_zero]

/-- Thom–Porteous degeneracy class $\mathrm{Port}_r(c_{\mathcal{E}}, c_{\mathcal{F}}) =
\Delta^{(e - r)}_{f - r}(C_{\mathcal{F}} \cdot C_{\mathcal{E}}^{-1}) \in R$. -/
noncomputable def porteousClass {e f : ℕ} (r : ℕ) (cE : Fin e → R) (cF : Fin f → R) : R :=
  (relChernSeries cE cF).porteousDet (e - r) (f - r)

/-- Defining formula for `porteousClass`. -/
lemma porteousClass_def {e f : ℕ} (r : ℕ) (cE : Fin e → R) (cF : Fin f → R) :
    porteousClass r cE cF = (relChernSeries cE cF).porteousDet (e - r) (f - r) := by rfl

/-- When $e \le r$, the Thom–Porteous degeneracy class equals $1$. -/
@[simp, grind =] theorem porteousClass_of_le_left {e f r : ℕ} (her : e ≤ r) (cE : Fin e → R)
    (cF : Fin f → R) :
    porteousClass r cE cF = 1 := by
  rw [porteousClass_def, Nat.sub_eq_zero_of_le her, PowerSeries.porteousDet_zero_left]

/-- When $f \le r$, the Thom–Porteous degeneracy class equals $1$. -/
@[simp, grind =] theorem porteousClass_of_le_right {e f r : ℕ} (hfr : f ≤ r) (cE : Fin e → R)
    (cF : Fin f → R) :
    porteousClass r cE cF = 1 := by
  rw [porteousClass_def, Nat.sub_eq_zero_of_le hfr,
    PowerSeries.porteousDet_zero_right_of_constantCoeff_eq_one (constantCoeff_relChernSeries cE cF)]

/-- Rank-$e$ twisted Chern polynomial $C_{c \otimes l}(X) = (1 + l X)^e + \sum_{i = 0}^{e - 1} c_i
X^{i + 1} (1 + l X)^{e - 1 - i} \in R[X]$ of a rank-$e$ bundle with Chern tuple $c \in R^e$ twisted
by a line bundle with first Chern class $l \in R$. -/
noncomputable def rankTwistChernPoly {e : ℕ} (c : Fin e → R) (l : R) : R[X] :=
  (1 + C l * X) ^ e + ∑ i : Fin e, C (c i) * X ^ ((i : ℕ) + 1) * (1 + C l * X) ^ (e - 1 - (i : ℕ))

/-- Defining formula for `rankTwistChernPoly`. -/
lemma rankTwistChernPoly_def {e : ℕ} (c : Fin e → R) (l : R) :
    rankTwistChernPoly c l =
      (1 + C l * X) ^ e +
        ∑ i : Fin e, C (c i) * X ^ ((i : ℕ) + 1) * (1 + C l * X) ^ (e - 1 - (i : ℕ)) := by rfl

private lemma coeff_one_add_C_mul_X_pow (l : R) (d m : ℕ) :
    ((1 + C l * X : R[X]) ^ d).coeff m = (d.choose m : R) * l ^ m := by
  have h1 : ((1 + C l * X : R[X]) : PowerSeries R) =
      ((PowerSeries.oneAddLinearUnit l : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [PowerSeries.val_oneAddLinearUnit, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have h2 := PowerSeries.coeff_pow_oneAddLinearUnit l d m
  rw [Units.val_pow_eq_pow_val, ← h1, ← Polynomial.coe_pow, Polynomial.coeff_coe] at h2
  exact h2

/-- Constant term $C_{c \otimes l}(0) = 1$ of the rank-$e$ twisted Chern polynomial. -/
@[simp, grind =] lemma coeff_zero_rankTwistChernPoly {e : ℕ} (c : Fin e → R) (l : R) :
    (rankTwistChernPoly c l).coeff 0 = 1 := by
  rw [rankTwistChernPoly_def, coeff_add, coeff_one_add_C_mul_X_pow, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [mul_comm (C (c i)) (X ^ ((i : ℕ) + 1)), mul_assoc, coeff_X_pow_mul']
  simp

/-- Vanishing of the coefficients of $C_{c \otimes l}(X)$ strictly above degree $e$. -/
lemma coeff_rankTwistChernPoly_of_gt {e n : ℕ} (c : Fin e → R) (l : R) (hn : e < n) :
    (rankTwistChernPoly c l).coeff n = 0 := by
  rw [rankTwistChernPoly_def, coeff_add, coeff_one_add_C_mul_X_pow, Nat.choose_eq_zero_of_lt hn,
    Nat.cast_zero, zero_mul, zero_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : (i : ℕ) < e := i.isLt
  rw [mul_comm (C (c i)) (X ^ ((i : ℕ) + 1)), mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with hle
  · rw [coeff_one_add_C_mul_X_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul,
      mul_zero]
  · rfl

/-- Rank-$e$ twisted Chern tuple $c \otimes_{\mathrm{rk}} l \in R^e$, whose $k$-th entry
($0 \le k < e$) is $\mathrm{coeff}_{k + 1}(C_{c \otimes l})$. -/
noncomputable def rankTwistChern {e : ℕ} (c : Fin e → R) (l : R) : Fin e → R :=
  fun k ↦ (rankTwistChernPoly c l).coeff ((k : ℕ) + 1)

/-- Defining formula for `rankTwistChern`. -/
lemma rankTwistChern_def {e : ℕ} (c : Fin e → R) (l : R) :
    rankTwistChern c l = fun k : Fin e ↦ (rankTwistChernPoly c l).coeff ((k : ℕ) + 1) := by rfl

/-- The `k`-th twisted Chern class is the `(k + 1)`-st coefficient of `rankTwistChernPoly`. -/
@[simp, grind =] lemma rankTwistChern_apply {e : ℕ} (c : Fin e → R) (l : R) (k : Fin e) :
    rankTwistChern c l k = (rankTwistChernPoly c l).coeff ((k : ℕ) + 1) := by rfl

/-- Coercing `rankTwistChernPoly c l` to $R\llbracket X \rrbracket$ coincides with the total Chern
series `totalChernSeries (rankTwistChern c l)`. -/
theorem coe_rankTwistChernPoly_eq_totalChernSeries {e : ℕ} (c : Fin e → R) (l : R) :
    ((rankTwistChernPoly c l : R[X]) : PowerSeries R) =
      totalChernSeries (rankTwistChern c l) := by
  ext n
  rw [Polynomial.coeff_coe, totalChernSeries_def, map_add, PowerSeries.coeff_one, map_sum]
  rcases n with _ | m
  · rw [coeff_zero_rankTwistChernPoly, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro k _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp
  · rw [ite_eq_right (Nat.succ_ne_zero m), zero_add]
    by_cases hm : m < e
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one,
          rankTwistChern_apply]
      · intro k _ hk
        have hne : m + 1 ≠ (k : ℕ) + 1 := fun h ↦ hk (Fin.ext (Nat.succ.inj h).symm)
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [coeff_rankTwistChernPoly_of_gt c l (by omega), Finset.sum_eq_zero]
      intro k _
      have hne : m + 1 ≠ (k : ℕ) + 1 := by have := k.isLt; omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]

/-- Agreement of `rankTwistChern` with `GrothendieckRing.twistChern`: both define the Chern class
tuple of $\mathcal{E} \otimes \mathcal{L}$. -/
theorem rankTwistChern_eq_twistChern {e : ℕ} (c : Fin e → R) (l : R) :
    rankTwistChern c l = twistChern c l := by
  ext k
  rw [rankTwistChern_apply, rankTwistChernPoly_def, coeff_add,
    coeff_one_add_C_mul_X_pow l e ((k : ℕ) + 1), finsetSum_coeff, twistChern_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (C (c j)) (X ^ ((j : ℕ) + 1)), mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h1 h2
  · have hsub : (k : ℕ) + 1 - ((j : ℕ) + 1) = (k : ℕ) - (j : ℕ) := by omega
    rw [hsub, coeff_one_add_C_mul_X_pow]
    ring
  · omega
  · omega
  · rfl

/-- Twisting a Chern tuple by $0$ acts as the identity. -/
@[simp, grind =] theorem rankTwistChern_zero {e : ℕ} (c : Fin e → R) :
    rankTwistChern c 0 = c := by
  rw [rankTwistChern_eq_twistChern, twistChern_zero]

/-- Additive composition law $(c \otimes_{\mathrm{rk}} l_1) \otimes_{\mathrm{rk}} l_2 =
c \otimes_{\mathrm{rk}} (l_1 + l_2)$ for rank-twisted Chern tuples. -/
theorem rankTwistChern_rankTwistChern {e : ℕ} (c : Fin e → R) (l₁ l₂ : R) :
    rankTwistChern (rankTwistChern c l₁) l₂ = rankTwistChern c (l₁ + l₂) := by
  simp only [rankTwistChern_eq_twistChern, twistChern_twistChern]

/-- Power-series identity $C_{c \otimes l}(X) = (1 + l X)^e \cdot C_c(X / (1 + l X))$ in
$R\llbracket X \rrbracket$. -/
theorem totalChernSeries_rankTwistChern {e : ℕ} (c : Fin e → R) (l : R) :
    totalChernSeries (rankTwistChern c l) =
      (((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) *
        (totalChernSeries c).subst (PowerSeries.twistSubstSeries l) := by
  have hs : PowerSeries.HasSubst (PowerSeries.twistSubstSeries l) :=
    PowerSeries.hasSubst_twistSubstSeries l
  rw [← coe_rankTwistChernPoly_eq_totalChernSeries, rankTwistChernPoly_def, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, ← PowerSeries.val_oneAddLinearUnit,
    ← Units.val_pow_eq_pow_val, ← PowerSeries.coe_substAlgHom hs, totalChernSeries_def, map_add,
    map_one, map_sum, mul_add, mul_one, Finset.mul_sum]
  congr 1
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply]
  have hi : (i : ℕ) + 1 ≤ e := i.isLt
  have hexp : e - 1 - (i : ℕ) = e - ((i : ℕ) + 1) := by omega
  have hunit : (((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) *
      ((((PowerSeries.oneAddLinearUnit l)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^
        ((i : ℕ) + 1)) =
      (((PowerSeries.oneAddLinearUnit l : (PowerSeries R)ˣ) : PowerSeries R) ^
        (e - ((i : ℕ) + 1))) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
    congr 1
    omega
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, ← PowerSeries.val_oneAddLinearUnit,
    hexp, map_mul, map_pow, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_C,
    PowerSeries.subst_X hs, PowerSeries.twistSubstSeries_def, mul_pow]
  calc
    PowerSeries.C (c i) * PowerSeries.X ^ ((i : ℕ) + 1) *
        (((PowerSeries.oneAddLinearUnit l : (PowerSeries R)ˣ) : PowerSeries R) ^
          (e - ((i : ℕ) + 1)))
      = PowerSeries.C (c i) * PowerSeries.X ^ ((i : ℕ) + 1) *
          ((((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) *
            ((((PowerSeries.oneAddLinearUnit l)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^
              ((i : ℕ) + 1))) := by rw [hunit]
    _ = (((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) *
          (MvPowerSeries.C (c i) *
            (PowerSeries.X ^ ((i : ℕ) + 1) *
              ((((PowerSeries.oneAddLinearUnit l)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^
                ((i : ℕ) + 1)))) := by
        change _ = (((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) *
          (PowerSeries.C (c i) *
            (PowerSeries.X ^ ((i : ℕ) + 1) *
              ((((PowerSeries.oneAddLinearUnit l)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^
                ((i : ℕ) + 1))))
        ring

/-- Relative Chern series twist identity: for $r \le e$ and $r \le f$, twisting both Chern tuples
by $l \in R$ applies `PowerSeries.porteousTwist (e - r) (f - r) l` to `relChernSeries cE cF`. -/
theorem relChernSeries_rankTwistChern {e f r : ℕ} (hre : r ≤ e) (hrf : r ≤ f) (cE : Fin e → R)
    (cF : Fin f → R) (l : R) :
    relChernSeries (rankTwistChern cE l) (rankTwistChern cF l) =
      (relChernSeries cE cF).porteousTwist (e - r) (f - r) l := by
  have hs : PowerSeries.HasSubst (PowerSeries.twistSubstSeries l) :=
    PowerSeries.hasSubst_twistSubstSeries l
  have hsegre_subst : (totalChernSeries cE).subst (PowerSeries.twistSubstSeries l) *
      (totalSegreSeries cE).subst (PowerSeries.twistSubstSeries l) = 1 := by
    rw [← PowerSeries.subst_mul hs, totalChernSeries_mul_totalSegreSeries,
      ← PowerSeries.coe_substAlgHom hs, map_one]
  have hsub_eq : ((f - r : ℕ) : ℤ) - ((e - r : ℕ) : ℤ) = (f : ℤ) - (e : ℤ) := by omega
  have hpow_mul : (((PowerSeries.oneAddLinearUnit l) ^ ((f : ℤ) - (e : ℤ)) :
        (PowerSeries R)ˣ) : PowerSeries R) *
      (((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) =
      (((PowerSeries.oneAddLinearUnit l) ^ f : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_natCast]
  have hkey : ((relChernSeries cE cF).porteousTwist (e - r) (f - r) l) *
      totalChernSeries (rankTwistChern cE l) = totalChernSeries (rankTwistChern cF l) := by
    rw [PowerSeries.porteousTwist_def, hsub_eq, relChernSeries_def, PowerSeries.subst_mul hs,
      totalChernSeries_rankTwistChern cE l, totalChernSeries_rankTwistChern cF l]
    calc
      (((PowerSeries.oneAddLinearUnit l) ^ ((f : ℤ) - (e : ℤ)) : (PowerSeries R)ˣ) :
          PowerSeries R) *
          ((totalChernSeries cF).subst (PowerSeries.twistSubstSeries l) *
            (totalSegreSeries cE).subst (PowerSeries.twistSubstSeries l)) *
          ((((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R) *
            (totalChernSeries cE).subst (PowerSeries.twistSubstSeries l))
        = ((((PowerSeries.oneAddLinearUnit l) ^ ((f : ℤ) - (e : ℤ)) : (PowerSeries R)ˣ) :
              PowerSeries R) *
            (((PowerSeries.oneAddLinearUnit l) ^ e : (PowerSeries R)ˣ) : PowerSeries R)) *
            (totalChernSeries cF).subst (PowerSeries.twistSubstSeries l) *
            ((totalChernSeries cE).subst (PowerSeries.twistSubstSeries l) *
              (totalSegreSeries cE).subst (PowerSeries.twistSubstSeries l)) := by ring
      _ = (((PowerSeries.oneAddLinearUnit l) ^ f : (PowerSeries R)ˣ) : PowerSeries R) *
            (totalChernSeries cF).subst (PowerSeries.twistSubstSeries l) := by
          rw [hpow_mul, hsegre_subst, mul_one]
  calc
    relChernSeries (rankTwistChern cE l) (rankTwistChern cF l)
      = totalChernSeries (rankTwistChern cF l) * totalSegreSeries (rankTwistChern cE l) :=
        relChernSeries_def _ _
    _ = ((relChernSeries cE cF).porteousTwist (e - r) (f - r) l *
          totalChernSeries (rankTwistChern cE l)) *
          totalSegreSeries (rankTwistChern cE l) := by rw [hkey]
    _ = (relChernSeries cE cF).porteousTwist (e - r) (f - r) l *
          (totalChernSeries (rankTwistChern cE l) * totalSegreSeries (rankTwistChern cE l)) := by
        ring
    _ = (relChernSeries cE cF).porteousTwist (e - r) (f - r) l := by
        rw [totalChernSeries_mul_totalSegreSeries, mul_one]

/-- Simultaneous line-bundle twist invariance of the Thom–Porteous degeneracy class:
$\mathrm{Port}_r(c_{\mathcal{E}} \otimes_{\mathrm{rk}} l, c_{\mathcal{F}} \otimes_{\mathrm{rk}} l) =
\mathrm{Port}_r(c_{\mathcal{E}}, c_{\mathcal{F}})$ for $r \le \min(e, f)$ — and in fact
unconditionally for all $e, f, r \in \mathbb{N}$. -/
@[simp, grind =] theorem porteousClass_rankTwistChern {e f : ℕ} (r : ℕ) (cE : Fin e → R)
    (cF : Fin f → R) (l : R) :
    porteousClass r (rankTwistChern cE l) (rankTwistChern cF l) = porteousClass r cE cF := by
  rcases lt_or_ge e r with her | hre
  · rw [porteousClass_of_le_left her.le, porteousClass_of_le_left her.le]
  · rcases lt_or_ge f r with hfr | hrf
    · rw [porteousClass_of_le_right hfr.le, porteousClass_of_le_right hfr.le]
    · rw [porteousClass_def, porteousClass_def, relChernSeries_rankTwistChern hre hrf,
        PowerSeries.porteousDet_porteousTwist]

/-- Dual total Chern series identity $C_{c^\vee}(X) = C_c(-X)$. -/
theorem totalChernSeries_dualChern {e : ℕ} (c : Fin e → R) :
    totalChernSeries (dualChern c) = PowerSeries.evalNegHom (totalChernSeries c) := by
  ext m
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, totalChernSeries_def,
    totalChernSeries_def, map_add, map_add, PowerSeries.coeff_one, map_sum, map_sum]
  rcases m with _ | d
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Finset.mul_sum,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hdk
    · have hdk' : d = (k : ℕ) := by omega
      rw [hdk', dualChern_apply, mul_one, mul_one]
    · rw [mul_zero, mul_zero, mul_zero]

/-- Dual relative Chern series identity $c(\mathcal{E}^\vee - \mathcal{F}^\vee)(X) =
c(\mathcal{F} - \mathcal{E})(-X)^{-1}$. -/
theorem relChernSeries_dualChern {e f : ℕ} (cE : Fin e → R) (cF : Fin f → R) :
    relChernSeries (dualChern cF) (dualChern cE) = (relChernSeries cE cF).dualInvSeries := by
  have hmul : PowerSeries.evalNegHom (relChernSeries cE cF) *
      relChernSeries (dualChern cF) (dualChern cE) = 1 := by
    rw [relChernSeries_def cE cF, map_mul, ← totalChernSeries_dualChern cF]
    have hsegre : PowerSeries.evalNegHom (totalSegreSeries cE) *
        totalChernSeries (dualChern cE) = 1 := by
      rw [totalChernSeries_dualChern cE, ← map_mul, totalSegreSeries_mul_totalChernSeries, map_one]
    calc
      (totalChernSeries (dualChern cF) * PowerSeries.evalNegHom (totalSegreSeries cE)) *
          relChernSeries (dualChern cF) (dualChern cE)
        = (PowerSeries.evalNegHom (totalSegreSeries cE) * totalChernSeries (dualChern cE)) *
            (totalChernSeries (dualChern cF) * totalSegreSeries (dualChern cF)) := by
          rw [relChernSeries_def]
          ring
      _ = 1 := by rw [hsegre, totalChernSeries_mul_totalSegreSeries, one_mul]
  calc
    relChernSeries (dualChern cF) (dualChern cE)
      = relChernSeries (dualChern cF) (dualChern cE) *
          (PowerSeries.evalNegHom (relChernSeries cE cF) *
            (relChernSeries cE cF).dualInvSeries) := by
        rw [PowerSeries.evalNegHom_mul_dualInvSeries (constantCoeff_relChernSeries cE cF), mul_one]
    _ = (PowerSeries.evalNegHom (relChernSeries cE cF) *
          relChernSeries (dualChern cF) (dualChern cE)) *
          (relChernSeries cE cF).dualInvSeries := by ring
    _ = (relChernSeries cE cF).dualInvSeries := by rw [hmul, one_mul]

/-- Dual bundle symmetry $\mathrm{Port}_r(c_{\mathcal{F}}^\vee, c_{\mathcal{E}}^\vee) =
\mathrm{Port}_r(c_{\mathcal{E}}, c_{\mathcal{F}})$ for all $e, f, r \in \mathbb{N}$. -/
@[simp, grind =] theorem porteousClass_dualChern {e f : ℕ} (r : ℕ) (cE : Fin e → R)
    (cF : Fin f → R) :
    porteousClass r (dualChern cF) (dualChern cE) = porteousClass r cE cF := by
  rw [porteousClass_def, porteousClass_def, relChernSeries_dualChern,
    PowerSeries.porteousDet_dualInvSeries (constantCoeff_relChernSeries cE cF)]

/-- Kempf–Laksov corank-one projective-bundle Gysin formula: for $e \ge 1$ (`[NeZero e]`) and
$e - 1 \le f$, pushing forward the top Chern class
$\xi^f + \sum_{j = 0}^{f - 1} c_{\mathcal{F}, j} \xi^{f - 1 - j}$ of
$\mathcal{O}(1) \otimes \pi^* \mathcal{F}$ along
$\pi_* \colon \mathrm{AdjoinRoot}(P_{c_{\mathcal{E}}^\vee}) \to R$ recovers the corank-one
Thom–Porteous degeneracy class $\mathrm{Port}_{e - 1}(c_{\mathcal{E}}, c_{\mathcal{F}})$. -/
theorem relPushforward_topChern_eq_porteousClass_pred {e f : ℕ} [NeZero e] (hef : e - 1 ≤ f)
    (cE : Fin e → R) (cF : Fin f → R) :
    relPushforward (dualChern cE)
      (tautologicalClass (dualChern cE) ^ f +
        ∑ j : Fin f,
          algebraMap R (AdjoinRoot (grothendieckChernPoly (dualChern cE))) (cF j) *
            tautologicalClass (dualChern cE) ^ (f - 1 - (j : ℕ))) =
      porteousClass (e - 1) cE cF := by
  have he : 0 < e := NeZero.pos e
  have hsub : e - (e - 1) = 1 := by omega
  rw [porteousClass_def, hsub, PowerSeries.porteousDet_one_left, coeff_relChernSeries, map_add,
    map_sum]
  congr 1
  · have hf : f = e - 1 + (f - (e - 1)) := (Nat.add_sub_of_le hef).symm
    conv_lhs => rw [hf]
    exact relPushforward_dualChern_pow_eq_segreClass cE (f - (e - 1))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : (j : ℕ) < f := j.isLt
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    split_ifs with hjle
    · have hexp : f - 1 - (j : ℕ) = e - 1 + (f - (e - 1) - ((j : ℕ) + 1)) := by omega
      rw [hexp, relPushforward_dualChern_pow_eq_segreClass]
    · have hlt : f - 1 - (j : ℕ) < e - 1 := by omega
      rw [relPushforward_tautologicalClass_pow_of_lt _ hlt, mul_zero]


/-- Non-vacuity and separation witness over any nontrivial commutative ring `R`: on trivial `cE = 0`
and nontrivial `cF = ![1, 0]` of rank `2`, the corank-`1` Thom–Porteous class equals `1 ≠ 0` and
is invariant under line-bundle twisting and bundle duality, whereas trivial bundles `(0, 0)` give
`porteousClass 1 0 0 = 0`. -/
theorem porteousClass_witness_nontrivial [Nontrivial R] (l : R) :
    let cE : Fin 2 → R := 0
    let cF : Fin 2 → R := ![1, 0]
    (porteousClass 1 cE cF = 1 ∧ porteousClass 1 cE cF ≠ 0) ∧
      porteousClass 1 (rankTwistChern cE l) (rankTwistChern cF l) = 1 ∧
      porteousClass 1 (dualChern cF) (dualChern cE) = 1 ∧
      porteousClass 1 cE cE = 0 := by
  intro cE cF
  have hcE : totalChernSeries cE = 1 := by
    simp [cE, totalChernSeries_def]
  have hsE : totalSegreSeries cE = 1 := by
    have hmul := totalChernSeries_mul_totalSegreSeries cE
    rw [hcE, one_mul] at hmul
    exact hmul
  have hrel : relChernSeries cE cF = totalChernSeries cF := by
    rw [relChernSeries_def, hsE, mul_one]
  have h1 : porteousClass 1 cE cF = 1 := by
    rw [porteousClass_def, hrel]
    change (totalChernSeries cF).porteousDet 1 1 = 1
    rw [PowerSeries.porteousDet_one_left, totalChernSeries_def]
    simp [cF, Fin.sum_univ_two, PowerSeries.coeff_one]
  have h0 : porteousClass 1 cE cE = 0 := by
    rw [porteousClass_def, relChernSeries_def, hcE, hsE, one_mul]
    change (1 : PowerSeries R).porteousDet 1 1 = 0
    rw [PowerSeries.porteousDet_one_left, PowerSeries.coeff_one]
    simp
  exact ⟨⟨h1, h1.symm ▸ one_ne_zero⟩,
    by rw [porteousClass_rankTwistChern, h1],
    by rw [porteousClass_dualChern, h1], h0⟩

end AlgebraicGeometry.ProjectiveBundle

namespace PowerSeries

section SchurAndCatalan

/-- Generating formal power series $\prod_{i = 0}^{k - 1} (1 - x_i X)^{-1} \in R[x_0, \dots,
x_{k - 1}]\llbracket X \rrbracket$ of complete homogeneous symmetric polynomials. -/
noncomputable def hsymmGenSeries (k : ℕ) (R : Type*) [CommRing R] :
    (MvPolynomial (Fin k) R)⟦X⟧ :=
  ∏ i : Fin k, (((oneAddLinearUnit (-MvPolynomial.X i : MvPolynomial (Fin k) R))⁻¹ :
    (MvPolynomial (Fin k) R)⟦X⟧ˣ) : (MvPolynomial (Fin k) R)⟦X⟧)

/-- Defining formula for `PowerSeries.hsymmGenSeries`. -/
lemma hsymmGenSeries_def (k : ℕ) (R : Type*) [CommRing R] :
    hsymmGenSeries k R =
      ∏ i : Fin k, (((oneAddLinearUnit (-MvPolynomial.X i : MvPolynomial (Fin k) R))⁻¹ :
        (MvPolynomial (Fin k) R)⟦X⟧ˣ) : (MvPolynomial (Fin k) R)⟦X⟧) := by rfl

/-- The $n$-th coefficient of `hsymmGenSeries k R` is `MvPolynomial.hsymm (Fin k) R n`. -/
@[simp, grind =] theorem coeff_hsymmGenSeries (k : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (hsymmGenSeries k R) = MvPolynomial.hsymm (Fin k) R n := by
  have heq : hsymmGenSeries k R = mk fun m ↦ MvPolynomial.hsymm (Fin k) R m := by
    rw [TauCeti.mk_hsymm_eq_prod_mk_pow, hsymmGenSeries_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [val_inv_oneAddLinearUnit]
    simp
  rw [heq, coeff_mk]

/-- Signed integer-indexed coefficients of `hsymmGenSeries k R` agree with `TauCeti.hsymmInt`. -/
@[simp, grind =] theorem coeffInt_hsymmGenSeries (k : ℕ) (R : Type*) [CommRing R] (m : ℤ) :
    (hsymmGenSeries k R).coeffInt m = TauCeti.hsymmInt (Fin k) R m := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [coeffInt_of_neg _ hm, TauCeti.hsymmInt_of_neg hm]
  · rw [coeffInt_of_nonneg _ hm, coeff_hsymmGenSeries, TauCeti.hsymmInt_of_nonneg hm]

/-- Jacobi–Trudi Schur specialization of the Hankel Porteous determinant:
$\Delta^{(p)}_q\bigl(\prod_{i = 0}^{k - 1} (1 - x_i X)^{-1}\bigr) = s_{(q^p)}(x_0, \dots,
x_{k - 1})$ over any commutative ring $R$, evaluated on the rectangular Young diagram
`(YoungDiagram.BoxDiagram.boxTop p q).1`. -/
theorem porteousDet_hsymmGenSeries_eq_diagramSchurPoly {R : Type*} [CommRing R] (k p q : ℕ) :
    (hsymmGenSeries k R).porteousDet p q =
      TauCeti.diagramSchurPoly k R (YoungDiagram.BoxDiagram.boxTop p q).1 := by
  rw [porteousDet_def, porteousMatrix_def,
    TauCeti.diagramSchurPoly_eq_det_hsymmInt k (YoungDiagram.BoxDiagram.boxTop p q).1
      (YoungDiagram.BoxDiagram.boxTop p q).colLen_zero_le]
  congr 1
  ext i j
  simp only [Matrix.of_apply, coeffInt_hsymmGenSeries, YoungDiagram.BoxDiagram.rowLen_boxTop,
    i.isLt, ↓reduceIte]
  have hidx : (q : ℤ) + (j : ℕ) - (i : ℕ) = (q : ℤ) - (i : ℕ) + (j : ℕ) := by omega
  rw [hidx]

/-- Theta exponential formal power series $Q_\theta(X) = \exp(\theta X) = \sum_{n \ge 0}
\frac{\theta^n}{n!} X^n \in \mathbb{Q}[\theta]\llbracket X \rrbracket$, where $\theta$ is the
indeterminate `Polynomial.X : ℚ[X]`. -/
noncomputable def thetaExpSeries : (Polynomial ℚ)⟦X⟧ :=
  mk fun n ↦ (1 / (n.factorial : ℚ)) • Polynomial.X ^ n

/-- Defining formula for `PowerSeries.thetaExpSeries`. -/
lemma thetaExpSeries_def :
    thetaExpSeries = mk fun n ↦ (1 / (n.factorial : ℚ)) • Polynomial.X ^ n := by rfl

/-- The `n`-th coefficient of `thetaExpSeries` is `(1 / n!) • X^n`. -/
@[simp, grind =] lemma coeff_thetaExpSeries (n : ℕ) :
    coeff n thetaExpSeries = (1 / (n.factorial : ℚ)) • Polynomial.X ^ n := by
  rw [thetaExpSeries_def, coeff_mk]

/-- The constant term of `thetaExpSeries` is `1`. -/
@[simp, grind =] lemma constantCoeff_thetaExpSeries :
    constantCoeff thetaExpSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_thetaExpSeries]
  simp

/-- Castelnuovo–Kleiman–Laksov Porteous evaluation for genus $g = 2k$ and degree $d = k + 1$:
$\Delta^{(2)}_k(\exp(\theta X)) = \frac{1}{k! (k + 1)!} \theta^{2k}$ in $\mathbb{Q}[\theta]$ for all
$k \in \mathbb{N}$. -/
theorem porteousDet_thetaExpSeries_two (k : ℕ) :
    thetaExpSeries.porteousDet 2 k =
      (1 / ((k.factorial * (k + 1).factorial : ℕ) : ℚ)) • Polynomial.X ^ (2 * k) := by
  rw [porteousDet_two_left]
  rcases k with _ | m
  · have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
    rw [coeffInt_of_neg _ hneg, mul_zero, sub_zero, Nat.cast_zero, coeffInt_zero_right,
      constantCoeff_thetaExpSeries, one_mul]
    simp
  · have h1 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    rw [coeffInt_natCast, h1, coeffInt_natCast, h2, coeffInt_natCast, coeff_thetaExpSeries,
      coeff_thetaExpSeries, coeff_thetaExpSeries, smul_mul_smul_comm, smul_mul_smul_comm,
      ← pow_add, ← pow_add, show (m + 1) + (m + 1) = 2 * (m + 1) by omega,
      show (m + 2) + m = 2 * (m + 1) by omega, ← sub_smul]
    congr 1
    have hf0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hf1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hf2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    have hs1 : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hs2 : ((m + 2).factorial : ℚ) =
        ((m + 2 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    rw [Nat.cast_mul, hs1, hs2]
    push_cast at hf1 hf2 ⊢
    field_simp
    ring

/-- Integrating against Poincaré's theta degree $\int_{\mathrm{Pic}^d(C)} \theta^{2k} = (2k)!$
recovers the $k$-th Catalan number $C_k = \frac{1}{k + 1}\binom{2k}{k}$ counting special pencils
$g^1_{k + 1}$ on a general curve of genus $2k$. -/
theorem factorial_mul_coeff_porteousDet_thetaExpSeries_two (k : ℕ) :
    ((2 * k).factorial : ℚ) * (thetaExpSeries.porteousDet 2 k).coeff (2 * k) =
      (catalan k : ℚ) := by
  rw [porteousDet_thetaExpSeries_two, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hcat : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = ((k.centralBinom : ℕ) : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have hbinom : ((2 * k).factorial : ℚ) =
      ((k.centralBinom : ℕ) : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) := by
    have hnat : (2 * k).factorial = (2 * k).choose k * k.factorial * (2 * k - k).factorial :=
      (Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)).symm
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hfac : ((k.factorial * (k + 1).factorial : ℕ) : ℚ) =
      (k.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  rw [hfac, hbinom, ← hcat]
  field_simp


/-- Concrete low-genus Castelnuovo–Kleiman–Laksov Catalan pencil counts: for `k = 1, 2, 3`
(genera `2, 4, 6`), the normalized Porteous theta evaluations yield `1, 2, 5`. -/
theorem factorial_mul_coeff_porteousDet_thetaExpSeries_two_low :
    ((2 * 1).factorial : ℚ) * (thetaExpSeries.porteousDet 2 1).coeff (2 * 1) = 1 ∧
      ((2 * 2).factorial : ℚ) * (thetaExpSeries.porteousDet 2 2).coeff (2 * 2) = 2 ∧
      ((2 * 3).factorial : ℚ) * (thetaExpSeries.porteousDet 2 3).coeff (2 * 3) = 5 := by
  rw [factorial_mul_coeff_porteousDet_thetaExpSeries_two 1,
    factorial_mul_coeff_porteousDet_thetaExpSeries_two 2,
    factorial_mul_coeff_porteousDet_thetaExpSeries_two 3]
  norm_num [catalan_one, catalan_two, catalan_three]

end SchurAndCatalan

end PowerSeries
