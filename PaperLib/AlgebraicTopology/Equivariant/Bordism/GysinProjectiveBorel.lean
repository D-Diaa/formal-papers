module

public import TauCeti.RingTheory.FormalGroup.LazardRing.Basic

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.Equivariant.Bordism.FormalGroupEuler
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Miščenko–Gysin Formal-Group Pushforwards and Projective Bundle Borel Series

For any commutative ring $R$ and commutative one-dimensional formal group law
$F \in R\llbracket X, Y \rrbracket$, we construct the universal Miščenko–Gysin projective bundle
series $H_{F, d}(U) \in R\llbracket U \rrbracket$ ($d \ge 1$) via Weierstrass division of $F(X, U)$
and $\omega_F(X) = F_X(0, X)^{-1}$ along the formal-inverse locus $X = i_F(U)$, proving the exact
localization pole-cancellation identity in $(S^{-1} B)\llbracket X \rrbracket$:
$$[X^{d - 1}]\bigl(\omega_F(X) \cdot \lambda(X +_F u)^{-1}\bigr) + \lambda(i_F(u))^{-d}
  = \lambda\bigl(H_{F, d}(u)\bigr).$$
Evaluating at $u = 0$ yields $H_{F, d}(0) = [X^d] \omega_F(X) = [\mathbb{C}P^d]_F$, while over
`TauCeti.LazardRing.formalGroup` a first-order coordinate deformation over `DualNumber ℤ` proves
$[U^3](H_{F, 2}(U) - H_{F, 2}(i_F(U))) \neq 0$, separating conjugate projective bundles
$\mathbb{P}(\mathbb{C}^2 \oplus \rho_1)$ and $\mathbb{P}(\mathbb{C}^2 \oplus \rho_{-1})$.

## Main definitions

- `PaperLib.AlgebraicTopology.bivarSliceX0`,
  `PaperLib.AlgebraicTopology.bivarToIteratedRingHom`,
  `PaperLib.AlgebraicTopology.shiftBivarX0`,
  `PaperLib.AlgebraicTopology.weierstrassDivAddInv`: iterated univariate slice homomorphism,
  $X_0$-shift operator, and Weierstrass division along $X_0 = i_F(X_1)$ in
  $R\llbracket X_0, X_1 \rrbracket$.
- `PaperLib.AlgebraicTopology.formalGroupWeierstrassQuot`,
  `PaperLib.AlgebraicTopology.gysinProjectiveUnivBivar`,
  `PaperLib.AlgebraicTopology.gysinProjectiveUnivSeries`: formal-group Weierstrass quotient
  $Q_F(X_0, X_1)$, universal Gysin series $H_F(X_0, X_1)$, and univariate slices
  $H_{F, m + 1}(U) \in R\llbracket U \rrbracket$.
- `PaperLib.AlgebraicTopology.gysinProjectiveBorelSeries`,
  `PaperLib.AlgebraicTopology.localizedFormalAddSeries`,
  `PaperLib.AlgebraicTopology.gysinNormalVarLocTarget`: projective bundle Borel series
  $H_{F, d}(u)$, localized addition series $\lambda(X +_F u)$, and localized Gysin pushforward
  $[X^{d - 1}](\omega_F(X) \cdot \lambda(X +_F u)^{-1})$.

## Main results

- `PaperLib.AlgebraicTopology.mul_weierstrassDivAddInv`,
  `PaperLib.AlgebraicTopology.mul_formalGroupWeierstrassQuot`,
  `PaperLib.AlgebraicTopology.constantCoeff_formalGroupWeierstrassQuot`: Weierstrass division
  identity and normalization $Q_F(0, 0) = 1$.
- `PaperLib.AlgebraicTopology.invariantDifferential_eq_quot_add_mul_gysin`,
  `PaperLib.AlgebraicTopology.constantCoeff_gysinProjectiveUnivSeries`: Miščenko–Gysin
  decomposition $\omega_F(X_0) = Q_F(X_0, X_1) + F(X_0, X_1) H_F(X_0, X_1)$ and specialization
  $H_{F, m + 1}(0) = [X^{m + 1}] \omega_F(X)$.
- `PaperLib.AlgebraicTopology.gysinNormalVarLocTarget_one`,
  `PaperLib.AlgebraicTopology.gysinNormalVarLocTarget_add_inv_pow_eq_algebraMap`: exact
  formal-group Euler pole cancellation for all $d \ge 1$.
- `PaperLib.AlgebraicTopology.lazardGysinTwo_ne_subst_addInvX`: universal asymmetry
  $H_{F_{\mathrm{univ}}, 2}(U) \neq H_{F_{\mathrm{univ}}, 2}(i_F(U))$ over `TauCeti.LazardRing`.

## References

- P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Springer-Verlag, 1964,
  DOI `10.1007/978-3-662-41633-4`.
- D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*,
  Bull. Amer. Math. Soc. 75 (1969), 1293–1298, DOI `10.1090/s0002-9904-1969-12401-8`.
- T. tom Dieck, *Bordism of $G$-manifolds and integrality theorems*,
  Topology 9 (1970), 345–358, DOI `10.1016/0040-9383(70)90058-3`.
- D. Quillen, *Elementary proofs of some results of cobordism theory using Steenrod operations*,
  Adv. Math. 7 (1971), 29–56, DOI `10.1016/0001-8708(71)90041-7`.
- T. tom Dieck, *Transformation Groups and Representation Theory*, Springer-Verlag, 1979,
  DOI `10.1007/bfb0085965`.
-/

public section
noncomputable section
namespace PaperLib.AlgebraicTopology

/-! ### 1. Bivariate-to-Iterated Power Series Ring Homomorphism and Weierstrass Division -/

section WeierstrassDivision

private lemma finTwo_finsupp_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp

/-- Coefficient slice $[X_0^m] S \in R\llbracket U \rrbracket$ of
$S \in R\llbracket X_0, X_1 \rrbracket$. -/
def bivarSliceX0 {R : Type*} [Semiring R] (m : ℕ) (S : MvPowerSeries (Fin 2) R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) S

@[simp]
theorem coeff_bivarSliceX0 {R : Type*} [Semiring R] (m n : ℕ) (S : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff n (bivarSliceX0 m S) =
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) S := by
  rw [bivarSliceX0, PowerSeries.coeff_mk]

/-- Canonical ring homomorphism from $R\llbracket X_0, X_1 \rrbracket$ to
$(R\llbracket U \rrbracket)\llbracket X \rrbracket$ sending $S(X_0, X_1)$ to
$\sum_{m \ge 0} ([X_0^m] S)(U) X^m$. -/
def bivarToIteratedRingHom (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R →+* PowerSeries (PowerSeries R) where
  toFun S := PowerSeries.mk fun m ↦ bivarSliceX0 m S
  map_one' := by
    ext m n; rw [PowerSeries.coeff_mk, coeff_bivarSliceX0, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm; rw [Finsupp.single_zero, zero_add, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn, Finsupp.single_ne_zero.mpr hn]
    · have hne : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n ≠ 0 := fun h ↦
        hm (by simpa using congrArg (· 0) h)
      simp [hm, hne, PowerSeries.coeff_one]
  map_mul' S₁ S₂ := by
    ext m n
    rw [PowerSeries.coeff_mk, coeff_bivarSliceX0, PowerSeries.coeff_mul, map_sum]
    simp_rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, coeff_bivarSliceX0,
      MvPowerSeries.coeff_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ab _ ↦ ((ab.1 0, ab.2 0), (ab.1 1, ab.2 1)))
      (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ heq ↦ ?_) (fun pq hpq ↦ ?_) (fun ab _ ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hab
      rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      exact ⟨by simpa using congrArg (· 0) hab, by simpa using congrArg (· 1) hab⟩
    · rcases Prod.mk.inj (congrArg Prod.fst heq) with ⟨ha0, hb0⟩
      rcases Prod.mk.inj (congrArg Prod.snd heq) with ⟨ha1, hb1⟩
      dsimp only at ha0 hb0 ha1 hb1
      exact Prod.ext (by rw [finTwo_finsupp_eq ab₁.1, finTwo_finsupp_eq ab₂.1, ha0, ha1])
        (by rw [finTwo_finsupp_eq ab₁.2, finTwo_finsupp_eq ab₂.2, hb0, hb1])
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hpq
      refine ⟨(Finsupp.single 0 pq.1.1 + Finsupp.single 1 pq.2.1,
          Finsupp.single 0 pq.1.2 + Finsupp.single 1 pq.2.2), ?_, by simp⟩
      rw [Finset.mem_antidiagonal]; ext i; fin_cases i <;> simp [hpq.1, hpq.2]
    · exact congrArg₂ (· * ·)
        (congrArg (fun d ↦ MvPowerSeries.coeff d S₁) (finTwo_finsupp_eq ab.1))
        (congrArg (fun d ↦ MvPowerSeries.coeff d S₂) (finTwo_finsupp_eq ab.2))
  map_zero' := by ext m n; simp
  map_add' S₁ S₂ := by ext m n; simp

@[simp]
theorem coeff_bivarToIteratedRingHom {R : Type*} [CommRing R] (m : ℕ)
    (S : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff m (bivarToIteratedRingHom R S) = bivarSliceX0 m S := by
  rw [bivarToIteratedRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]

theorem bivarSliceX0_def {R : Type*} [Semiring R] (m : ℕ) (S : MvPowerSeries (Fin 2) R) :
    bivarSliceX0 m S =
      PowerSeries.mk fun n ↦ MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) S := by
  ext n; rw [coeff_bivarSliceX0, PowerSeries.coeff_mk]

theorem bivarToIteratedRingHom_apply {R : Type*} [CommRing R] (S : MvPowerSeries (Fin 2) R) :
    bivarToIteratedRingHom R S = PowerSeries.mk fun m ↦ bivarSliceX0 m S := by
  ext m; rw [coeff_bivarToIteratedRingHom, PowerSeries.coeff_mk]

private lemma bivarToIterated_injective (R : Type*) [CommRing R] :
    Function.Injective (bivarToIteratedRingHom R) := by
  intro S₁ S₂ h; ext d; rw [finTwo_finsupp_eq d]
  simpa using congrArg (fun P ↦ PowerSeries.coeff (d 1) (PowerSeries.coeff (d 0) P)) h

private def liftX1Series {R : Type*} [Semiring R] (f : PowerSeries R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ if d 0 = 0 then PowerSeries.coeff (d 1) f else 0

private lemma coeff_liftX1Series {R : Type*} [Semiring R] (f : PowerSeries R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (liftX1Series f) = if d 0 = 0 then PowerSeries.coeff (d 1) f else 0 := rfl

private lemma hasSubst_bivarX (R : Type*) [CommRing R] (i : Fin 2) :
    PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

private lemma liftX1Series_eq_subst {R : Type*} [CommRing R] (f : PowerSeries R) :
    liftX1Series f = PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) f := by
  ext d; rw [coeff_liftX1Series, PowerSeries.coeff_subst (hasSubst_bivarX R 1),
    finsum_eq_single _ (d 1)]
  · rw [MvPowerSeries.coeff_X_pow]
    by_cases hd0 : d 0 = 0
    · have hd_eq : d = Finsupp.single 1 (d 1) :=
        (finTwo_finsupp_eq d).trans (by rw [hd0, Finsupp.single_zero, zero_add])
      have hite : (if d = Finsupp.single 1 (d 1) then (1 : R) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hd_eq)
      rw [hite]; simp [hd0]
    · simp [hd0, show d ≠ Finsupp.single 1 (d 1) from fun h ↦ hd0 (by simpa using congrArg (· 0) h)]
  · intro k hk; rw [MvPowerSeries.coeff_X_pow]
    simp [show d ≠ Finsupp.single 1 k from fun h ↦ hk (by simpa using (congrArg (· 1) h).symm)]

private lemma bivarToIterated_X0 {R : Type*} [CommRing R] :
    bivarToIteratedRingHom R (MvPowerSeries.X 0) = PowerSeries.X := by
  apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  rw [coeff_bivarToIteratedRingHom, coeff_bivarSliceX0, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
  by_cases hm1 : m = 1
  · subst hm1; by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [show Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 n ≠ Finsupp.single 0 1 from
        fun h ↦ hn0 (by simpa using congrArg (· 1) h), PowerSeries.coeff_one, hn0]
  · simp [hm1, show Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n ≠ Finsupp.single 0 1 from
      fun h ↦ hm1 (by simpa using congrArg (· 0) h)]

private lemma bivarToIterated_subst_X1 {R : Type*} [CommRing R] (f : PowerSeries R) :
    bivarToIteratedRingHom R (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) f) =
      PowerSeries.C f := by
  rw [← liftX1Series_eq_subst]; apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  rw [coeff_bivarToIteratedRingHom, coeff_bivarSliceX0, coeff_liftX1Series, PowerSeries.coeff_C]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    show (Finsupp.single (1 : Fin 2) n : Fin 2 →₀ ℕ) 0 = 0 by simp,
    show (Finsupp.single (0 : Fin 2) m : Fin 2 →₀ ℕ) 1 = 0 by simp, add_zero, zero_add]
  split_ifs <;> simp

private lemma bivarToIterated_subst_X0 {R : Type*} [CommRing R] (f : PowerSeries R) :
    bivarToIteratedRingHom R (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) f) =
      PowerSeries.map PowerSeries.C f := by
  apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  rw [coeff_bivarToIteratedRingHom, coeff_bivarSliceX0,
    PowerSeries.coeff_subst (hasSubst_bivarX R 0), finsum_eq_single _ m, MvPowerSeries.coeff_X_pow,
    PowerSeries.coeff_map, PowerSeries.coeff_C]
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [hn0, show Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n ≠ Finsupp.single 0 m from
        fun h ↦ hn0 (by simpa using congrArg (· 1) h)]
  · intro k hk; rw [MvPowerSeries.coeff_X_pow]
    simp [show Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n ≠ Finsupp.single 0 k from
      fun h ↦ hk (by simpa using (congrArg (· 0) h).symm)]

/-- Shift operator $S \mapsto (S(X_0, X_1) - S(0, X_1)) / X_0$ on
$R\llbracket X_0, X_1 \rrbracket$. -/
def shiftBivarX0 {R : Type*} [Semiring R] (S : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  fun d ↦ MvPowerSeries.coeff (d + Finsupp.single 0 1) S

theorem shiftBivarX0_def {R : Type*} [Semiring R] (S : MvPowerSeries (Fin 2) R) :
    shiftBivarX0 S = fun d ↦ MvPowerSeries.coeff (d + Finsupp.single 0 1) S := by rfl

@[simp]
theorem coeff_shiftBivarX0 {R : Type*} [Semiring R] (S : MvPowerSeries (Fin 2) R)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (shiftBivarX0 S) =
      MvPowerSeries.coeff (d + Finsupp.single 0 1) S := by rfl

private lemma X0_mul_shiftBivarX0_add_slice0 {R : Type*} [CommRing R]
    (S : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.X 0 * shiftBivarX0 S +
        PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (bivarSliceX0 0 S) = S := by
  apply bivarToIterated_injective R
  rw [map_add, map_mul, bivarToIterated_X0, bivarToIterated_subst_X1]
  apply PowerSeries.ext; intro m
  cases m with
  | zero => simp
  | succ m =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, coeff_bivarToIteratedRingHom,
      coeff_bivarToIteratedRingHom]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    apply PowerSeries.ext; intro n
    rw [coeff_bivarSliceX0, coeff_shiftBivarX0, coeff_bivarSliceX0]
    exact congrArg (fun d ↦ MvPowerSeries.coeff d S)
      (by rw [add_assoc, add_comm (Finsupp.single 1 n), ← add_assoc, ← Finsupp.single_add])

private lemma hasSubst_addInvX_pair {R : Type*} [CommRing R] (F : FormalGroup R) :
    MvPowerSeries.HasSubst (![F.addInvX, PowerSeries.X] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.hasSubst_finTwo F.hasSubst_addInvX
    (PowerSeries.HasSubst.of_constantCoeff_zero PowerSeries.constantCoeff_X)

private lemma subst_addInvX_pair_subst_X1 {R : Type*} [CommRing R] (F : FormalGroup R)
    (f : PowerSeries R) :
    MvPowerSeries.subst ![F.addInvX, PowerSeries.X]
        (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) f) = f := by
  rw [MvPowerSeries.subst_powerSeriesSubst (hasSubst_addInvX_pair F) (hasSubst_bivarX R 1),
    MvPowerSeries.subst_X (hasSubst_addInvX_pair F), Matrix.cons_val_one,
    Matrix.cons_val_fin_one, PowerSeries.X_subst]

private lemma subst_addInvX_pair_subst_X0 {R : Type*} [CommRing R] (F : FormalGroup R)
    (f : PowerSeries R) :
    MvPowerSeries.subst ![F.addInvX, PowerSeries.X]
        (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) f) =
      PowerSeries.subst F.addInvX f := by
  rw [MvPowerSeries.subst_powerSeriesSubst (hasSubst_addInvX_pair F) (hasSubst_bivarX R 0),
    MvPowerSeries.subst_X (hasSubst_addInvX_pair F), Matrix.cons_val_zero]

private lemma coeff_shiftBivarX0_iter {R : Type*} [Semiring R] (k : ℕ)
    (S : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((shiftBivarX0^[k]) S) =
      MvPowerSeries.coeff (d + Finsupp.single 0 k) S := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_shiftBivarX0, add_assoc, ← Finsupp.single_add]

/-- Weierstrass quotient of $G \in R\llbracket X_0, X_1 \rrbracket$ upon division by
$X_0 - i_F(X_1)$. -/
def weierstrassDivAddInv {R : Type*} [CommRing R] (F : FormalGroup R)
    (G : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ PowerSeries.coeff (d 1)
    (MvPowerSeries.subst ![F.addInvX, PowerSeries.X] ((shiftBivarX0^[d 0 + 1]) G))

theorem weierstrassDivAddInv_def {R : Type*} [CommRing R] (F : FormalGroup R)
    (G : MvPowerSeries (Fin 2) R) :
    weierstrassDivAddInv F G = fun d ↦ PowerSeries.coeff (d 1)
      (MvPowerSeries.subst ![F.addInvX, PowerSeries.X] ((shiftBivarX0^[d 0 + 1]) G)) := by rfl

@[simp]
theorem coeff_weierstrassDivAddInv {R : Type*} [CommRing R] (F : FormalGroup R)
    (G : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (weierstrassDivAddInv F G) =
      PowerSeries.coeff (d 1)
        (MvPowerSeries.subst ![F.addInvX, PowerSeries.X] ((shiftBivarX0^[d 0 + 1]) G)) := by rfl

@[simp]
theorem bivarSliceX0_weierstrassDivAddInv {R : Type*} [CommRing R] (F : FormalGroup R)
    (G : MvPowerSeries (Fin 2) R) (m : ℕ) :
    bivarSliceX0 m (weierstrassDivAddInv F G) =
      MvPowerSeries.subst ![F.addInvX, PowerSeries.X] ((shiftBivarX0^[m + 1]) G) := by
  apply PowerSeries.ext; intro n; rw [coeff_bivarSliceX0, coeff_weierstrassDivAddInv]; simp

/-- Weierstrass division along $X_0 = i_F(X_1)$: for every
$G \in R\llbracket X_0, X_1 \rrbracket$,
$$(X_0 - i_F(X_1)) \cdot Q_F(G) = G - G(i_F(X_1), X_1).$$ -/
theorem mul_weierstrassDivAddInv {R : Type*} [CommRing R] (F : FormalGroup R)
    (G : MvPowerSeries (Fin 2) R) :
    (MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1) F.addInvX) *
        weierstrassDivAddInv F G =
      G - PowerSeries.subst (MvPowerSeries.X 1)
        (MvPowerSeries.subst ![F.addInvX, PowerSeries.X] G) := by
  have ha := hasSubst_addInvX_pair F
  have step_eq : ∀ H : MvPowerSeries (Fin 2) R,
      F.addInvX * MvPowerSeries.subst ![F.addInvX, PowerSeries.X] (shiftBivarX0 H) +
        bivarSliceX0 0 H = MvPowerSeries.subst ![F.addInvX, PowerSeries.X] H := fun H ↦ by
    have h := congrArg (MvPowerSeries.substAlgHom ha) (X0_mul_shiftBivarX0_add_slice0 H)
    rw [map_add, map_mul, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha,
      Matrix.cons_val_zero, subst_addInvX_pair_subst_X1 F] at h
    exact h
  apply bivarToIterated_injective R
  rw [map_mul, map_sub, map_sub, bivarToIterated_X0, bivarToIterated_subst_X1,
    bivarToIterated_subst_X1]
  apply PowerSeries.ext; intro m
  cases m with
  | zero =>
    rw [sub_mul, map_sub, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
      coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom, PowerSeries.coeff_zero_C,
      bivarSliceX0_weierstrassDivAddInv, Function.iterate_one, ← step_eq G]
    ring
  | succ m =>
    have hslice_shift : bivarSliceX0 0 ((shiftBivarX0^[m + 1]) G) = bivarSliceX0 (m + 1) G := by
      apply PowerSeries.ext; intro k
      rw [coeff_bivarSliceX0, coeff_shiftBivarX0_iter, coeff_bivarSliceX0, Finsupp.single_zero,
        zero_add, add_comm]
    rw [sub_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom,
      PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, bivarSliceX0_weierstrassDivAddInv]
    rw [Function.iterate_succ_apply' shiftBivarX0 (m + 1) G, ← hslice_shift,
      ← step_eq ((shiftBivarX0^[m + 1]) G)]
    ring

end WeierstrassDivision

/-! ### 2. Universal Miščenko–Gysin Projective Bundle Series -/

section UniversalGysin

/-- Weierstrass quotient $Q_F(X_0, X_1)$ satisfying $(X_0 - i_F(X_1)) Q_F = F(X_0, X_1)$. -/
def formalGroupWeierstrassQuot {R : Type*} [CommRing R] (F : FormalGroup R) :
    MvPowerSeries (Fin 2) R :=
  weierstrassDivAddInv F F.toPowerSeries

theorem formalGroupWeierstrassQuot_def {R : Type*} [CommRing R] (F : FormalGroup R) :
    formalGroupWeierstrassQuot F = weierstrassDivAddInv F F.toPowerSeries := by rfl

/-- Exact factorization $(X_0 - i_F(X_1)) \cdot Q_F(X_0, X_1) = F(X_0, X_1)$ in
$R\llbracket X_0, X_1 \rrbracket$. -/
theorem mul_formalGroupWeierstrassQuot {R : Type*} [CommRing R] (F : FormalGroup R) :
    (MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1) F.addInvX) *
        formalGroupWeierstrassQuot F = F.toPowerSeries := by
  rw [formalGroupWeierstrassQuot, mul_weierstrassDivAddInv, F.subst_addInvX_X_eq_zero,
    ← PowerSeries.coe_substAlgHom (hasSubst_bivarX R 1), map_zero, sub_zero]

/-- Constant coefficient normalization $Q_F(0, 0) = 1$. -/
theorem constantCoeff_formalGroupWeierstrassQuot {R : Type*} [CommRing R] (F : FormalGroup R) :
    MvPowerSeries.constantCoeff (formalGroupWeierstrassQuot F) = 1 := by
  have ha := hasSubst_addInvX_pair F
  have h0 : ∀ s, MvPowerSeries.constantCoeff (![F.addInvX, PowerSeries.X] s) = 0 := fun s ↦ by
    fin_cases s
    · exact F.constantCoeff_addInvX
    · exact PowerSeries.constantCoeff_X
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, formalGroupWeierstrassQuot,
    coeff_weierstrassDivAddInv]
  change PowerSeries.coeff 0
    (MvPowerSeries.subst ![F.addInvX, PowerSeries.X] (shiftBivarX0 F.toPowerSeries)) = 1
  have hc0 := MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero ha h0
    (f := shiftBivarX0 F.toPowerSeries)
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact hc0.trans (by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftBivarX0, zero_add,
      F.coeff_single_zero]; simp)

private lemma pderiv_zero_subst_X1 {R : Type*} [CommRing R] (f : PowerSeries R) :
    MvPowerSeries.pderiv (R := R) (0 : Fin 2)
      (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) f) = 0 := by
  rw [← liftX1Series_eq_subst]; ext d; rw [MvPowerSeries.coeff_pderiv, coeff_liftX1Series]; simp

private lemma subst_addInvX_formalGroupWeierstrassQuot {R : Type*} [CommRing R]
    (F : FormalGroup R) :
    MvPowerSeries.subst ![F.addInvX, PowerSeries.X] (formalGroupWeierstrassQuot F) =
      PowerSeries.subst F.addInvX F.invariantDifferential := by
  have ha := hasSubst_addInvX_pair F
  have hp := congrArg (MvPowerSeries.pderiv (R := R) (0 : Fin 2))
    (mul_formalGroupWeierstrassQuot F)
  rw [Derivation.leibniz, map_sub, MvPowerSeries.pderiv_X_self, pderiv_zero_subst_X1, sub_zero,
    smul_eq_mul, smul_eq_mul, mul_one] at hp
  have hev := congrArg (MvPowerSeries.substAlgHom ha) hp
  rw [map_add, map_mul, map_sub, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha,
    Matrix.cons_val_zero, subst_addInvX_pair_subst_X1 F, sub_self, zero_mul, zero_add] at hev
  have hinv := congrArg (MvPowerSeries.substAlgHom ha) F.subst_invariantDifferential_mul_pderiv
  rw [map_mul, MvPowerSeries.coe_substAlgHom, subst_addInvX_pair_subst_X0 F,
    MvPowerSeries.subst_powerSeriesSubst ha
      (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
    F.subst_addInvX_X_eq_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
    F.constantCoeff_invariantDifferential, map_one, map_one, one_mul] at hinv
  exact hev.trans hinv

/-- Universal bivariate Gysin projective series $H_F(X_0, X_1) \in R\llbracket X_0, X_1 \rrbracket$
satisfying $\omega_F(X_0) = Q_F(X_0, X_1) + F(X_0, X_1) H_F(X_0, X_1)$. -/
def gysinProjectiveUnivBivar {R : Type*} [CommRing R] (F : FormalGroup R) :
    MvPowerSeries (Fin 2) R :=
  weierstrassDivAddInv F
    (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential *
      MvPowerSeries.invOfUnit (formalGroupWeierstrassQuot F) 1)

theorem gysinProjectiveUnivBivar_def {R : Type*} [CommRing R] (F : FormalGroup R) :
    gysinProjectiveUnivBivar F = weierstrassDivAddInv F
      (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential *
        MvPowerSeries.invOfUnit (formalGroupWeierstrassQuot F) 1) := by rfl

/-- Fundamental Miščenko–Gysin decomposition:
$$\omega_F(X_0) = Q_F(X_0, X_1) + F(X_0, X_1) \cdot H_F(X_0, X_1)$$
in $R\llbracket X_0, X_1 \rrbracket$. -/
theorem invariantDifferential_eq_quot_add_mul_gysin {R : Type*} [CommRing R] (F : FormalGroup R) :
    PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential =
      formalGroupWeierstrassQuot F + F.toPowerSeries * gysinProjectiveUnivBivar F := by
  have ha := hasSubst_addInvX_pair F
  let Q := formalGroupWeierstrassQuot F
  let Qinv := MvPowerSeries.invOfUnit Q 1
  have hQQinv : Q * Qinv = 1 :=
    MvPowerSeries.mul_invOfUnit Q 1 (constantCoeff_formalGroupWeierstrassQuot F)
  have hev1 : MvPowerSeries.subst ![F.addInvX, PowerSeries.X]
      (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential * Qinv) = 1 := by
    have hq := congrArg (MvPowerSeries.substAlgHom ha) hQQinv
    rw [map_mul, map_one, MvPowerSeries.coe_substAlgHom,
      subst_addInvX_formalGroupWeierstrassQuot F] at hq
    rw [← MvPowerSeries.coe_substAlgHom ha, map_mul, MvPowerSeries.coe_substAlgHom,
      subst_addInvX_pair_subst_X0 F, hq]
  have hdiv := mul_weierstrassDivAddInv F
    (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential * Qinv)
  have hone : PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)
      (1 : PowerSeries R) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (hasSubst_bivarX R 1)]; exact map_one _
  rw [hev1, hone] at hdiv
  have hmul := congrArg (· * Q) hdiv
  change ((MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1) F.addInvX) *
      gysinProjectiveUnivBivar F) * Q =
    (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential * Qinv - 1) * Q at hmul
  have hlhs : ((MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1) F.addInvX) *
      gysinProjectiveUnivBivar F) * Q = F.toPowerSeries * gysinProjectiveUnivBivar F := by
    calc ((MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1) F.addInvX) *
          gysinProjectiveUnivBivar F) * Q
        = ((MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1) F.addInvX) * Q) *
            gysinProjectiveUnivBivar F := by ring
      _ = F.toPowerSeries * gysinProjectiveUnivBivar F := by rw [mul_formalGroupWeierstrassQuot]
  have hrhs : (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential * Qinv - 1) * Q =
      PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential - Q := by
    calc (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential * Qinv - 1) * Q
        = PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential * (Q * Qinv) - Q := by ring
      _ = PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential - Q := by
          rw [hQQinv, mul_one]
  rw [hlhs, hrhs] at hmul
  linear_combination -hmul

/-- Universal univariate Gysin projective bundle series
$H_{F, m + 1}(U) \in R\llbracket U \rrbracket$ (`m = d - 1`). -/
def gysinProjectiveUnivSeries {R : Type*} [CommRing R] (F : FormalGroup R) (m : ℕ) :
    PowerSeries R :=
  bivarSliceX0 m (gysinProjectiveUnivBivar F)

theorem gysinProjectiveUnivSeries_def {R : Type*} [CommRing R] (F : FormalGroup R) (m : ℕ) :
    gysinProjectiveUnivSeries F m = bivarSliceX0 m (gysinProjectiveUnivBivar F) := by rfl

/-- At $U = 0$, the constant term of $H_{F, m + 1}(U)$ equals $[X^{m + 1}] \omega_F(X) =
[\mathbb{C}P^{m + 1}]_F$. -/
@[simp]
theorem constantCoeff_gysinProjectiveUnivSeries {R : Type*} [CommRing R] (F : FormalGroup R)
    (m : ℕ) :
    PowerSeries.constantCoeff (gysinProjectiveUnivSeries F m) =
      PowerSeries.coeff (m + 1) F.invariantDifferential := by
  have hid := congrArg (bivarToIteratedRingHom R) (invariantDifferential_eq_quot_add_mul_gysin F)
  rw [map_add, map_mul, bivarToIterated_subst_X0] at hid
  have hc := congrArg (fun P ↦ PowerSeries.constantCoeff (PowerSeries.coeff (m + 1) P)) hid
  rw [PowerSeries.coeff_map, PowerSeries.constantCoeff_C, map_add, map_add,
    coeff_bivarToIteratedRingHom] at hc
  have hQ0 :
      PowerSeries.constantCoeff (bivarSliceX0 (m + 1) (formalGroupWeierstrassQuot F)) = 0 := by
    have ha := hasSubst_addInvX_pair F
    have h0 : ∀ s, MvPowerSeries.constantCoeff (![F.addInvX, PowerSeries.X] s) = 0 := fun s ↦ by
      fin_cases s
      · exact F.constantCoeff_addInvX
      · exact PowerSeries.constantCoeff_X
    rw [formalGroupWeierstrassQuot, bivarSliceX0_weierstrassDivAddInv]
    have hc0 := MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero ha h0
      (f := (shiftBivarX0^[m + 1 + 1]) F.toPowerSeries)
    exact hc0.trans (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftBivarX0_iter, zero_add,
        F.coeff_single_zero]; simp)
  have hprod : PowerSeries.constantCoeff
      (PowerSeries.coeff (m + 1)
        (bivarToIteratedRingHom R F.toPowerSeries *
          bivarToIteratedRingHom R (gysinProjectiveUnivBivar F))) =
      PowerSeries.constantCoeff (gysinProjectiveUnivSeries F m) := by
    rw [PowerSeries.coeff_mul, map_sum, Finset.sum_eq_single (1, m)]
    · rw [map_mul, coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom]
      have hf1 : PowerSeries.constantCoeff (bivarSliceX0 1 F.toPowerSeries) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bivarSliceX0,
          Finsupp.single_zero, add_zero, F.coeff_single_zero]; simp
      rw [hf1, one_mul, gysinProjectiveUnivSeries]
    · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
      rw [map_mul, coeff_bivarToIteratedRingHom]
      have hf0 : PowerSeries.constantCoeff (bivarSliceX0 pq.1 F.toPowerSeries) = 0 := by
        have hp1 : pq.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bivarSliceX0,
          Finsupp.single_zero, add_zero, F.coeff_single_zero]; simp [hp1]
      rw [hf0, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  rw [hQ0, zero_add, hprod] at hc; exact hc.symm

end UniversalGysin

/-! ### 3. Localized Gysin Pushforward and Pole Cancellation in $S^{-1} B$ -/

section LocalizedPoleCancellation

/-- Projective bundle Borel series $H_{F, d}(u) \in R\llbracket \sigma \rrbracket$ for $d \ge 1$
(and $0$ at $d = 0$). -/
def gysinProjectiveBorelSeries {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {u : MvPowerSeries σ R} (_hu : PowerSeries.HasSubst u) (d : ℕ) : MvPowerSeries σ R :=
  if d = 0 then 0 else PowerSeries.subst u (gysinProjectiveUnivSeries F (d - 1))

theorem gysinProjectiveBorelSeries_def {R σ : Type*} [CommRing R] (F : FormalGroup R)
    {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u) (d : ℕ) :
    gysinProjectiveBorelSeries F hu d =
      if d = 0 then 0 else PowerSeries.subst u (gysinProjectiveUnivSeries F (d - 1)) := by rfl

/-- Localized univariate formal-addition series $\lambda(X +_F u) \in L\llbracket X \rrbracket$. -/
def localizedFormalAddSeries {R σ L : Type*} [CommRing R] [CommRing L]
    [Algebra (MvPowerSeries σ R) L] (F : FormalGroup R) {u : MvPowerSeries σ R}
    (hu : PowerSeries.HasSubst u) : PowerSeries L :=
  (PowerSeries.map ((algebraMap (MvPowerSeries σ R) L).comp
    (PowerSeries.substAlgHom hu).toRingHom)).comp (bivarToIteratedRingHom R) F.toPowerSeries

theorem localizedFormalAddSeries_def {R σ L : Type*} [CommRing R] [CommRing L]
    [Algebra (MvPowerSeries σ R) L] (F : FormalGroup R) {u : MvPowerSeries σ R}
    (hu : PowerSeries.HasSubst u) :
    localizedFormalAddSeries F hu =
      (PowerSeries.map ((algebraMap (MvPowerSeries σ R) L).comp
        (PowerSeries.substAlgHom hu).toRingHom)).comp
          (bivarToIteratedRingHom R) F.toPowerSeries := by
  rfl

/-- The constant coefficient in $X$ of $\lambda(X +_F u)$ is $\lambda(u)$. -/
theorem constantCoeff_localizedFormalAddSeries {R σ L : Type*} [CommRing R] [CommRing L]
    [Algebra (MvPowerSeries σ R) L] (F : FormalGroup R) {u : MvPowerSeries σ R}
    (hu : PowerSeries.HasSubst u) :
    PowerSeries.constantCoeff (localizedFormalAddSeries F hu) =
      algebraMap (MvPowerSeries σ R) L u := by
  rw [localizedFormalAddSeries, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, coeff_bivarToIteratedRingHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  have hb0 : bivarSliceX0 0 F.toPowerSeries = PowerSeries.X := by
    apply PowerSeries.ext; intro n
    rw [coeff_bivarSliceX0, Finsupp.single_zero, zero_add, F.coeff_single_one, PowerSeries.coeff_X]
  rw [hb0, PowerSeries.subst_X hu]

/-- Canonical Gysin pushforward $[X^{d - 1}]\bigl(\omega_F(X) \cdot \lambda(X +_F u)^{-1}\bigr)
\in L$ along $\mathbb{C}P^{d - 1}$ representing $(S^{-1}\eta)(Y_{V, d})$. -/
def gysinNormalVarLocTarget {R σ L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [Algebra (MvPowerSeries σ R) L]
    (F : FormalGroup R) {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u) (uUnit : Lˣ)
    (d : ℕ) : L :=
  if d = 0 then 0 else PowerSeries.coeff (d - 1)
    (PowerSeries.map (algebraMap R L) F.invariantDifferential *
      PowerSeries.invOfUnit (localizedFormalAddSeries F hu) uUnit)

theorem gysinNormalVarLocTarget_def {R σ L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [Algebra (MvPowerSeries σ R) L]
    (F : FormalGroup R) {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u) (uUnit : Lˣ)
    (d : ℕ) :
    gysinNormalVarLocTarget F hu uUnit d =
      if d = 0 then 0 else PowerSeries.coeff (d - 1)
        (PowerSeries.map (algebraMap R L) F.invariantDifferential *
          PowerSeries.invOfUnit (localizedFormalAddSeries F hu) uUnit) := by rfl

/-- At $d = 1$ ($\mathbb{C}P^0 = \mathrm{pt}$), the Gysin pushforward reduces to $u^{-1}$. -/
@[simp]
theorem gysinNormalVarLocTarget_one {R σ L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [Algebra (MvPowerSeries σ R) L]
    (F : FormalGroup R) {u : MvPowerSeries σ R} (hu : PowerSeries.HasSubst u) (uUnit : Lˣ) :
    gysinNormalVarLocTarget F hu uUnit 1 = (↑uUnit⁻¹ : L) := by
  simp only [gysinNormalVarLocTarget, one_ne_zero, ↓reduceIte, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_invOfUnit]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, F.constantCoeff_invariantDifferential, map_one,
    one_mul]

/-- Exact Miščenko–Gysin projective bundle pole cancellation: for every $d \ge 1$ and units
`uUnit`, `uBarUnit` representing $\lambda(u)$ and $\lambda(i_F(u))$ in $L$,
$$[X^{d - 1}]\bigl(\omega_F(X) \cdot \lambda(X +_F u)^{-1}\bigr) + \lambda(i_F(u))^{-d}
  = \lambda\bigl(H_{F, d}(u)\bigr).$$ -/
theorem gysinNormalVarLocTarget_add_inv_pow_eq_algebraMap {R σ L : Type*} [CommRing R]
    [CommRing L] [Algebra R L] [Algebra (MvPowerSeries σ R) L]
    [IsScalarTower R (MvPowerSeries σ R) L] (F : FormalGroup R) {u : MvPowerSeries σ R}
    (hu : PowerSeries.HasSubst u) (uUnit uBarUnit : Lˣ)
    (huUnit : (uUnit : L) = algebraMap (MvPowerSeries σ R) L u)
    (huBarUnit : (uBarUnit : L) =
      algebraMap (MvPowerSeries σ R) L (PowerSeries.subst u F.addInvX))
    (d : ℕ) (hd : 1 ≤ d) :
    gysinNormalVarLocTarget F hu uUnit d + (↑uBarUnit⁻¹ : L) ^ d =
      algebraMap (MvPowerSeries σ R) L (gysinProjectiveBorelSeries F hu d) := by
  let ψ : PowerSeries R →+* L :=
    (algebraMap (MvPowerSeries σ R) L).comp (PowerSeries.substAlgHom hu).toRingHom
  let Ψ : MvPowerSeries (Fin 2) R →+* PowerSeries L :=
    (PowerSeries.map ψ).comp (bivarToIteratedRingHom R)
  have hΨ_X0 : Ψ (MvPowerSeries.X 0) = PowerSeries.X := by simp [Ψ, bivarToIterated_X0]
  have hΨ_X1 : ∀ f : PowerSeries R, Ψ (PowerSeries.subst (MvPowerSeries.X 1) f) =
      PowerSeries.C (algebraMap (MvPowerSeries σ R) L (PowerSeries.subst u f)) := fun f ↦ by
    simp [Ψ, ψ, bivarToIterated_subst_X1, PowerSeries.coe_substAlgHom]
  have hΨ_ω : Ψ (PowerSeries.subst (MvPowerSeries.X 0) F.invariantDifferential) =
      PowerSeries.map (algebraMap R L) F.invariantDifferential := by
    dsimp only [Ψ]; rw [RingHom.comp_apply, bivarToIterated_subst_X0]
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
      ← PowerSeries.algebraMap_eq]; dsimp only [ψ]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      (PowerSeries.substAlgHom hu).commutes,
      IsScalarTower.algebraMap_apply R (MvPowerSeries σ R) L]
  have hmulQ := congrArg Ψ (mul_formalGroupWeierstrassQuot F)
  rw [map_mul, map_sub, hΨ_X0, hΨ_X1, ← huBarUnit] at hmulQ
  have hω := congrArg Ψ (invariantDifferential_eq_quot_add_mul_gysin F)
  rw [map_add, map_mul, hΨ_ω] at hω
  let ΦL : PowerSeries L := localizedFormalAddSeries F hu
  have hΨ_F : Ψ F.toPowerSeries = ΦL := rfl; rw [hΨ_F] at hmulQ hω
  let Φinv : PowerSeries L := PowerSeries.invOfUnit ΦL uUnit
  have hΦinv : ΦL * Φinv = 1 :=
    PowerSeries.mul_invOfUnit ΦL uUnit
      ((constantCoeff_localizedFormalAddSeries F hu).trans huUnit.symm)
  let geomBar : PowerSeries L := PowerSeries.mk fun m ↦ -((↑uBarUnit⁻¹ : L) ^ (m + 1))
  have hgeom : (PowerSeries.X - PowerSeries.C (uBarUnit : L)) * geomBar = 1 := by
    apply PowerSeries.ext; intro m
    cases m with
    | zero =>
      rw [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, zero_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, pow_one, PowerSeries.coeff_one]; simp [Units.mul_inv]
    | succ m =>
      rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_neg, sub_neg_eq_add]
      rw [pow_succ' _ (m + 1), ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
  have hQ_eq : Ψ (formalGroupWeierstrassQuot F) * Φinv = geomBar := by
    have h1 : ΦL * geomBar = Ψ (formalGroupWeierstrassQuot F) := by
      calc ΦL * geomBar
          = ((PowerSeries.X - PowerSeries.C (uBarUnit : L)) *
              Ψ (formalGroupWeierstrassQuot F)) * geomBar := by rw [hmulQ]
        _ = ((PowerSeries.X - PowerSeries.C (uBarUnit : L)) * geomBar) *
              Ψ (formalGroupWeierstrassQuot F) := by ring
        _ = Ψ (formalGroupWeierstrassQuot F) := by rw [hgeom, one_mul]
    calc Ψ (formalGroupWeierstrassQuot F) * Φinv = (ΦL * geomBar) * Φinv := by rw [h1]
      _ = geomBar * (ΦL * Φinv) := by ring
      _ = geomBar := by rw [hΦinv, mul_one]
  have hmain : PowerSeries.map (algebraMap R L) F.invariantDifferential * Φinv =
      geomBar + Ψ (gysinProjectiveUnivBivar F) := by
    calc PowerSeries.map (algebraMap R L) F.invariantDifferential * Φinv
        = (Ψ (formalGroupWeierstrassQuot F) + ΦL * Ψ (gysinProjectiveUnivBivar F)) * Φinv := by
            rw [hω]
      _ = Ψ (formalGroupWeierstrassQuot F) * Φinv +
            Ψ (gysinProjectiveUnivBivar F) * (ΦL * Φinv) := by ring
      _ = geomBar + Ψ (gysinProjectiveUnivBivar F) := by rw [hQ_eq, hΦinv, mul_one]
  have hd0 : d ≠ 0 := by omega
  have hc := congrArg (PowerSeries.coeff (d - 1)) hmain
  rw [map_add, PowerSeries.coeff_mk, Nat.sub_add_cancel hd] at hc
  have hH_coeff : PowerSeries.coeff (d - 1) (Ψ (gysinProjectiveUnivBivar F)) =
      algebraMap (MvPowerSeries σ R) L (gysinProjectiveBorelSeries F hu d) := by
    simp [gysinProjectiveBorelSeries, hd0, Ψ, ψ, gysinProjectiveUnivSeries,
      PowerSeries.coe_substAlgHom]
  rw [hH_coeff] at hc
  simp only [gysinNormalVarLocTarget, hd0, ↓reduceIte]
  change PowerSeries.coeff (d - 1)
      (PowerSeries.map (algebraMap R L) F.invariantDifferential * Φinv) +
      (↑uBarUnit⁻¹ : L) ^ d = _
  rw [hc]; ring

end LocalizedPoleCancellation

/-! ### 4. Universal Degree-2 Conjugate Asymmetry Over `TauCeti.LazardRing` -/

section LazardAsymmetry

private lemma dualDeform_eps_mul_eps :
    (DualNumber.eps : DualNumber ℤ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps

private def dualDeformFormalGroup : FormalGroup (DualNumber ℤ) :=
  TauCeti.FormalCoordinate.ofStrictCoeffs
    (Pi.single (5 : ℕ+) (DualNumber.eps : DualNumber ℤ)) • FormalGroup.𝔾ₐ

private instance : dualDeformFormalGroup.IsComm := by
  unfold dualDeformFormalGroup; infer_instance

private lemma coeff_monomial_finTwo {R : Type*} [CommRing R] (i j a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
      ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
    if i = a ∧ j = b then 1 else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hij : i = a ∧ j = b
  · rcases hij with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (Finsupp.single 0 i, Finsupp.single 1 j)]
    · simp [MvPowerSeries.coeff_X_pow]
    · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
      rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow]
      by_cases hp : pq.1 = Finsupp.single 0 i
      · have hq : pq.2 = Finsupp.single 1 j := by
          ext s; have hs := congrArg (· s) hpq; rw [hp] at hs
          fin_cases s <;> simp at hs ⊢ <;> omega
        exact False.elim (hne (Prod.ext hp hq))
      · simp [hp]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq; rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow]
    by_cases hp : pq.1 = Finsupp.single 0 a
    · by_cases hq : pq.2 = Finsupp.single 1 b
      · exfalso; apply hij; have h0 := congrArg (· 0) hpq; have h1 := congrArg (· 1) hpq
        rw [hp, hq] at h0 h1; simp at h0 h1; exact ⟨h0.symm, h1.symm⟩
      · simp [hq]
    · simp [hp]

private lemma dualDeform_coeff (i j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
      dualDeformFormalGroup.toPowerSeries =
    (if i = 1 ∧ j = 0 then 1 else 0) + (if i = 0 ∧ j = 1 then 1 else 0) +
      if i + j = 6 ∧ i ≠ 0 ∧ j ≠ 0 then (Nat.choose 6 i : ℤ) • DualNumber.eps else 0 := by
  have hser :=
    FormalGroup.ofStrictCoeffs_single_smul_𝔾ₐ_toPowerSeries (5 : ℕ+) dualDeform_eps_mul_eps
  change MvPowerSeries.coeff _ (TauCeti.FormalCoordinate.ofStrictCoeffs
    (Pi.single (5 : ℕ+) (DualNumber.eps : DualNumber ℤ)) • FormalGroup.𝔾ₐ).toPowerSeries = _
  rw [hser]
  change MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
    ((MvPowerSeries.X 0 + MvPowerSeries.X 1) + MvPowerSeries.C (DualNumber.eps : DualNumber ℤ) *
      ((MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ 6 -
        MvPowerSeries.X 0 ^ 6 - MvPowerSeries.X 1 ^ 6)) = _
  rw [map_add, map_add, MvPowerSeries.coeff_C_mul, map_sub, map_sub,
    MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X_pow,
    MvPowerSeries.coeff_X_pow]
  have hs0 (k : ℕ) : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = Finsupp.single 0 k ↔
      i = k ∧ j = 0 :=
    ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
      by rintro ⟨rfl, rfl⟩; simp⟩
  have hs1 (k : ℕ) : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = Finsupp.single 1 k ↔
      i = 0 ∧ j = k :=
    ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
      by rintro ⟨rfl, rfl⟩; simp⟩
  have hbinom : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
      ((MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (DualNumber ℤ)) ^ 6) =
      if i + j = 6 then (Nat.choose 6 i : DualNumber ℤ) else 0 := by
    rw [Commute.add_pow (Commute.all _ _), map_sum]
    by_cases hij : i + j = 6
    · simp only [hij, ↓reduceIte]; rw [Finset.sum_eq_single i]
      · rw [show 6 - i = j by omega, ← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_mul_C,
          coeff_monomial_finTwo]; simp
      · intro m _ hmi
        rw [← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_mul_C, coeff_monomial_finTwo]
        simp [hmi.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm7 : m < 7 := Finset.mem_range.mp hm
      have hne : ¬ (i = m ∧ j = 6 - m) := fun ⟨_ha, _hb⟩ ↦ hij (by omega)
      rw [← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_mul_C, coeff_monomial_finTwo]
      simp [hne]
  simp only [hs0 1, hs1 1, hs0 6, hs1 6, hbinom]
  by_cases hij : i + j = 6
  · by_cases hi0 : i = 0
    · have hj6 : j = 6 := by omega
      subst hi0; subst hj6; simp
    · by_cases hj0 : j = 0
      · have hi6 : i = 6 := by omega
        subst hj0; subst hi6; simp
      · simp [hij, hi0, hj0, zsmul_eq_mul, mul_comm]
  · simp [hij, show ¬(i = 6 ∧ j = 0) from fun h ↦ hij (by omega),
      show ¬(i = 0 ∧ j = 6) from fun h ↦ hij (by omega)]

/-- Universal conjugate asymmetry of $H_{F, 2}$: over `TauCeti.LazardRing`,
$H_{F_{\mathrm{univ}}, 2}(U) \neq H_{F_{\mathrm{univ}}, 2}(i_F(U))$ in degree $U^3$. -/
theorem lazardGysinTwo_ne_subst_addInvX :
    gysinProjectiveUnivSeries TauCeti.LazardRing.formalGroup 1 ≠
      PowerSeries.subst TauCeti.LazardRing.formalGroup.addInvX
        (gysinProjectiveUnivSeries TauCeti.LazardRing.formalGroup 1) := by
  intro heq
  let φ : TauCeti.LazardRing →+* DualNumber ℤ :=
    TauCeti.LazardRing.lift ⟨dualDeformFormalGroup, inferInstance⟩
  have hF_map : TauCeti.LazardRing.formalGroup.map φ = dualDeformFormalGroup :=
    TauCeti.LazardRing.map_lift ⟨dualDeformFormalGroup, inferInstance⟩
  let Qε := MvPowerSeries.map φ (formalGroupWeierstrassQuot TauCeti.LazardRing.formalGroup)
  let Hε := MvPowerSeries.map φ (gysinProjectiveUnivBivar TauCeti.LazardRing.formalGroup)
  have hmap_uBar : MvPowerSeries.map φ (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2))
      TauCeti.LazardRing.formalGroup.addInvX) =
      PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) dualDeformFormalGroup.addInvX := by
    rw [PowerSeries.map_subst (hasSubst_bivarX TauCeti.LazardRing 1), MvPowerSeries.map_X,
      TauCeti.LazardRing.formalGroup.map_addInvX φ, hF_map]
  have hmap_ω : MvPowerSeries.map φ (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2))
      TauCeti.LazardRing.formalGroup.invariantDifferential) =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 2))
        dualDeformFormalGroup.invariantDifferential := by
    rw [PowerSeries.map_subst (hasSubst_bivarX TauCeti.LazardRing 0), MvPowerSeries.map_X,
      TauCeti.LazardRing.formalGroup.map_invariantDifferential φ, hF_map]
  have eqQ := congrArg (MvPowerSeries.map φ)
    (mul_formalGroupWeierstrassQuot TauCeti.LazardRing.formalGroup)
  rw [map_mul, map_sub, MvPowerSeries.map_X, hmap_uBar] at eqQ
  change (MvPowerSeries.X 0 - PowerSeries.subst (MvPowerSeries.X 1)
      dualDeformFormalGroup.addInvX) * Qε =
    (TauCeti.LazardRing.formalGroup.map φ).toPowerSeries at eqQ; rw [hF_map] at eqQ
  have eqH := congrArg (MvPowerSeries.map φ)
    (invariantDifferential_eq_quot_add_mul_gysin TauCeti.LazardRing.formalGroup)
  rw [map_add, map_mul, hmap_ω] at eqH
  change PowerSeries.subst (MvPowerSeries.X 0) dualDeformFormalGroup.invariantDifferential =
    Qε + (TauCeti.LazardRing.formalGroup.map φ).toPowerSeries * Hε at eqH; rw [hF_map] at eqH
  have huBar_deg : ∀ k ≤ 5, PowerSeries.coeff k dualDeformFormalGroup.addInvX =
      if k = 1 then -1 else 0 := by
    intro k hk
    have h0 := congrArg (PowerSeries.coeff k) dualDeformFormalGroup.subst_addInvX_X_eq_zero
    rw [map_zero] at h0
    have hsub : PowerSeries.coeff k
        (MvPowerSeries.subst ![dualDeformFormalGroup.addInvX, PowerSeries.X]
          dualDeformFormalGroup.toPowerSeries) =
        PowerSeries.coeff k (dualDeformFormalGroup.addInvX + PowerSeries.X) := by
      have hser := FormalGroup.ofStrictCoeffs_single_smul_𝔾ₐ_toPowerSeries
        (5 : ℕ+) dualDeform_eps_mul_eps
      have ha := hasSubst_addInvX_pair dualDeformFormalGroup
      rw [← MvPowerSeries.coe_substAlgHom ha]
      change PowerSeries.coeff k (MvPowerSeries.substAlgHom ha
        (TauCeti.FormalCoordinate.ofStrictCoeffs
          (Pi.single (5 : ℕ+) (DualNumber.eps : DualNumber ℤ)) •
            (FormalGroup.𝔾ₐ : FormalGroup (DualNumber ℤ))).toPowerSeries) = _
      rw [hser, map_add, map_add, map_mul, map_sub, map_sub, map_pow, map_pow, map_pow, map_add]
      simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPowerSeries.subst_C]
      rw [map_add]
      have hpow0 : ∀ (P : PowerSeries (DualNumber ℤ)), PowerSeries.constantCoeff P = 0 →
          PowerSeries.coeff k (PowerSeries.C (DualNumber.eps : DualNumber ℤ) * P ^ 6) = 0 := by
        intro P hP0; rw [PowerSeries.coeff_C_mul]
        rcases pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hP0) 6 with ⟨T, hT⟩
        rw [hT, PowerSeries.coeff_X_pow_mul']; simp [show ¬(6 ≤ k) by omega]
      change PowerSeries.coeff k ((dualDeformFormalGroup.addInvX + PowerSeries.X) +
        PowerSeries.C DualNumber.eps * ((dualDeformFormalGroup.addInvX + PowerSeries.X) ^ 6 -
          dualDeformFormalGroup.addInvX ^ 6 - PowerSeries.X ^ 6)) = _
      rw [map_add, mul_sub, mul_sub, map_sub, map_sub,
        hpow0 _ (by simp [dualDeformFormalGroup.constantCoeff_addInvX]),
        hpow0 _ dualDeformFormalGroup.constantCoeff_addInvX,
        hpow0 _ PowerSeries.constantCoeff_X]; simp
    rw [hsub, map_add, PowerSeries.coeff_X] at h0
    by_cases hk1 : k = 1
    · subst hk1; simp
    · simpa [hk1] using h0
  have hω_deg1 : PowerSeries.coeff 1 dualDeformFormalGroup.invariantDifferential = 0 := by
    have hi := congrArg (PowerSeries.coeff 1)
      dualDeformFormalGroup.invariantDifferential_mul_subst_pderiv
    rw [PowerSeries.coeff_one] at hi; simp only [one_ne_zero, ↓reduceIte] at hi
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, 0)] at hi
    · have hpd0 : PowerSeries.coeff 0
          (MvPowerSeries.subst ![(0 : PowerSeries (DualNumber ℤ)), PowerSeries.X]
            (MvPowerSeries.pderiv (0 : Fin 2) dualDeformFormalGroup.toPowerSeries)) = 1 := by
        rw [MvPowerSeries.coeff_subst_zero_X, MvPowerSeries.coeff_pderiv]
        have hc := dualDeform_coeff 1 0; rw [Finsupp.single_zero, zero_add]; simpa using hc
      rw [hpd0, mul_one] at hi; exact hi
    · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
      have hb1 : ab.2 = 1 := by
        rcases ab with ⟨a, b⟩; cases b with
        | zero => exfalso; exact hne (Prod.ext (by omega) rfl)
        | succ b => simp at hab ⊢; omega
      rw [hb1, MvPowerSeries.coeff_subst_zero_X, MvPowerSeries.coeff_pderiv]
      have hc := dualDeform_coeff 1 1; rw [add_comm] at hc
      have hc0 : MvPowerSeries.coeff (Finsupp.single 1 1 + Finsupp.single 0 1)
          dualDeformFormalGroup.toPowerSeries = 0 := by simpa using hc
      rw [hc0, zero_mul, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  let qSlice := fun m ↦ bivarSliceX0 m Qε
  let hSlice := fun m ↦ bivarSliceX0 m Hε
  let fSlice := fun m ↦ bivarSliceX0 m dualDeformFormalGroup.toPowerSeries
  have hfSlice : ∀ m n, PowerSeries.coeff n (fSlice m) =
      (if m = 1 ∧ n = 0 then 1 else 0) + (if m = 0 ∧ n = 1 then 1 else 0) +
      if m + n = 6 ∧ m ≠ 0 ∧ n ≠ 0 then (Nat.choose 6 m : ℤ) • DualNumber.eps else 0 := by
    intro m n; rw [coeff_bivarSliceX0]; exact dualDeform_coeff m n
  have eqQ_it := congrArg (bivarToIteratedRingHom (DualNumber ℤ)) eqQ
  rw [map_mul, map_sub, bivarToIterated_X0, bivarToIterated_subst_X1] at eqQ_it
  have hrecQ : ∀ m,
      qSlice m - dualDeformFormalGroup.addInvX * qSlice (m + 1) = fSlice (m + 1) := fun m ↦ by
    have hc := congrArg (PowerSeries.coeff (m + 1)) eqQ_it
    rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom,
      coeff_bivarToIteratedRingHom] at hc; exact hc
  have hrecQ0 : -dualDeformFormalGroup.addInvX * qSlice 0 = fSlice 0 := by
    have hc := congrArg (PowerSeries.coeff 0) eqQ_it
    rw [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, zero_sub, PowerSeries.coeff_C_mul,
      coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom, ← neg_mul] at hc; exact hc
  have hmul_uBar : ∀ (P : PowerSeries (DualNumber ℤ)) (n : ℕ), n ≤ 4 →
      PowerSeries.coeff (n + 1) (dualDeformFormalGroup.addInvX * P) =
        -PowerSeries.coeff n P := by
    intro P n hn; rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, n)]
    · rw [huBar_deg 1 (by omega)]; simp
    · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
      have ha1 : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
      rw [huBar_deg ab.1 (by omega)]; simp [ha1]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  have hrec_coeff : ∀ m n, n ≤ 4 →
      PowerSeries.coeff (n + 1) (qSlice m) =
        PowerSeries.coeff (n + 1) (fSlice (m + 1)) - PowerSeries.coeff n (qSlice (m + 1)) := by
    intro m n hn; have hc := congrArg (PowerSeries.coeff (n + 1)) (hrecQ m)
    rw [map_sub, hmul_uBar (qSlice (m + 1)) n hn, sub_neg_eq_add] at hc; linear_combination hc
  have hq0_low : ∀ n ≤ 4, PowerSeries.coeff n (qSlice 0) = if n = 0 then 1 else 0 := by
    intro n hn; have hc := congrArg (PowerSeries.coeff (n + 1)) hrecQ0
    rw [neg_mul, map_neg, hmul_uBar (qSlice 0) n hn, neg_neg, hfSlice 0 (n + 1)] at hc
    by_cases hn0 : n = 0
    · subst hn0; simpa using hc
    · simpa [hn0] using hc
  have hq_const : ∀ m, 1 ≤ m → PowerSeries.coeff 0 (qSlice m) = 0 := by
    intro m hm
    have ha := hasSubst_addInvX_pair TauCeti.LazardRing.formalGroup
    have h0 : ∀ s, MvPowerSeries.constantCoeff
        (![TauCeti.LazardRing.formalGroup.addInvX, PowerSeries.X] s) = 0 := fun s ↦ by
      fin_cases s
      · exact TauCeti.LazardRing.formalGroup.constantCoeff_addInvX
      · exact PowerSeries.constantCoeff_X
    change PowerSeries.coeff 0 (bivarSliceX0 m
      (MvPowerSeries.map φ (formalGroupWeierstrassQuot TauCeti.LazardRing.formalGroup))) = 0
    rw [coeff_bivarSliceX0, MvPowerSeries.coeff_map, formalGroupWeierstrassQuot,
      ← coeff_bivarSliceX0, bivarSliceX0_weierstrassDivAddInv,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have hc0 := MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero ha h0
      (f := (shiftBivarX0^[m + 1]) TauCeti.LazardRing.formalGroup.toPowerSeries)
    have hval : PowerSeries.constantCoeff
        (MvPowerSeries.subst ![TauCeti.LazardRing.formalGroup.addInvX, PowerSeries.X]
          ((shiftBivarX0^[m + 1]) TauCeti.LazardRing.formalGroup.toPowerSeries)) = 0 :=
      hc0.trans (by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftBivarX0_iter, zero_add,
          TauCeti.LazardRing.formalGroup.coeff_single_zero]; simp [show m ≠ 0 by omega])
    rw [hval, map_zero]
  have hq_low : ∀ n m, 1 ≤ m → m + n ≤ 4 → PowerSeries.coeff n (qSlice m) = 0 := by
    intro n; induction n with
    | zero => intro m hm _; exact hq_const m hm
    | succ n ih =>
      intro m hm hmn
      rw [hrec_coeff m n (by omega), ih (m + 1) (by omega) (by omega), sub_zero,
        hfSlice (m + 1) (n + 1)]
      simp [show m + 1 + (n + 1) ≠ 6 by omega]
  have hdiag_step : ∀ m n (c : ℤ), m + n = 4 →
      PowerSeries.coeff n (qSlice (m + 1)) = c • DualNumber.eps →
      PowerSeries.coeff (n + 1) (qSlice m) =
        ((Nat.choose 6 (m + 1) : ℤ) - c) • DualNumber.eps := by
    intro m n c hmn hprev
    rw [hrec_coeff m n (by omega), hprev, hfSlice (m + 1) (n + 1)]
    have h2a : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have h1b : n + 1 ≠ 0 := Nat.succ_ne_zero n
    have h3a : m + 1 + (n + 1) = 6 := by omega
    simp only [h1b, h2a, h3a, ne_eq, not_false_eq_true, and_false, false_and, and_self,
      ↓reduceIte, zero_add]
    exact (sub_smul _ _ _).symm
  have hq4_1 := hdiag_step 4 0 0 rfl (by simpa using hq_const 5 (by omega))
  have hq3_2 := hdiag_step 3 1 6 rfl (by simpa using hq4_1)
  have hq2_3 := hdiag_step 2 2 9 rfl
    (by simpa [show (Nat.choose 6 4 : ℤ) - 6 = 9 by decide] using hq3_2)
  have hq1_4 : PowerSeries.coeff 4 (qSlice 1) = (4 : ℤ) • DualNumber.eps := by
    simpa [show (Nat.choose 6 2 : ℤ) - 11 = 4 by decide] using hdiag_step 1 3 11 rfl
      (by simpa [show (Nat.choose 6 3 : ℤ) - 9 = 11 by decide] using hq2_3)
  have hq0_5 : PowerSeries.coeff 5 (qSlice 0) = (2 : ℤ) • DualNumber.eps := by
    simpa [show (Nat.choose 6 1 : ℤ) - 4 = 2 by decide] using hdiag_step 0 4 4 rfl hq1_4
  have hfSlice0 : fSlice 0 = PowerSeries.X := by
    apply PowerSeries.ext; intro n
    rw [hfSlice 0 n, PowerSeries.coeff_X]; by_cases hn1 : n = 1 <;> simp [*]
  have eqH_it := congrArg (bivarToIteratedRingHom (DualNumber ℤ)) eqH
  rw [map_add, map_mul, bivarToIterated_subst_X0] at eqH_it
  have eqH0 := congrArg (PowerSeries.coeff 0) eqH_it
  have hanti0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
    dualDeformFormalGroup.constantCoeff_invariantDifferential, map_one, map_add,
    coeff_bivarToIteratedRingHom, PowerSeries.coeff_mul, hanti0, Finset.sum_singleton,
    coeff_bivarToIteratedRingHom, coeff_bivarToIteratedRingHom] at eqH0
  change (1 : PowerSeries (DualNumber ℤ)) = qSlice 0 + fSlice 0 * hSlice 0 at eqH0
  rw [hfSlice0] at eqH0
  have hh0_low : ∀ n ≤ 3, PowerSeries.coeff n (hSlice 0) = 0 := fun n hn ↦ by
    have hc := congrArg (PowerSeries.coeff (n + 1)) eqH0
    rw [PowerSeries.coeff_one, map_add, PowerSeries.coeff_succ_X_mul,
      hq0_low (n + 1) (by omega)] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add] at hc; exact hc.symm
  have hh0_4 : PowerSeries.coeff 4 (hSlice 0) = (-2 : ℤ) • DualNumber.eps := by
    have hc := congrArg (PowerSeries.coeff 5) eqH0
    rw [PowerSeries.coeff_one, map_add, PowerSeries.coeff_succ_X_mul, hq0_5] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    have hadd : (2 : ℤ) • (DualNumber.eps : DualNumber ℤ) + (-2 : ℤ) • DualNumber.eps = 0 := by
      rw [← add_smul]; simp
    linear_combination -hc + hadd
  have eqH1 := congrArg (PowerSeries.coeff 1) eqH_it
  rw [PowerSeries.coeff_map, hω_deg1, map_zero, map_add, PowerSeries.coeff_mul,
    coeff_bivarToIteratedRingHom] at eqH1
  have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hanti1, Finset.sum_insert (by decide), Finset.sum_singleton] at eqH1
  simp only [coeff_bivarToIteratedRingHom] at eqH1
  change (0 : PowerSeries (DualNumber ℤ)) =
      qSlice 1 + (fSlice 0 * hSlice 1 + fSlice 1 * hSlice 0) at eqH1; rw [hfSlice0] at eqH1
  have hh1_low : ∀ m ≤ 2, PowerSeries.coeff m (hSlice 1) = 0 := fun m hm ↦ by
    have hc := congrArg (PowerSeries.coeff (m + 1)) eqH1
    rw [map_zero, map_add, map_add, PowerSeries.coeff_succ_X_mul,
      hq_low (m + 1) 1 le_rfl (by omega), zero_add] at hc
    have hprod0 : PowerSeries.coeff (m + 1) (fSlice 1 * hSlice 0) = 0 := by
      rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab; rw [hh0_low ab.2 (by omega), mul_zero]
    rw [hprod0, add_zero] at hc; exact hc.symm
  have hh1_3 : PowerSeries.coeff 3 (hSlice 1) = (-2 : ℤ) • DualNumber.eps := by
    have hc := congrArg (PowerSeries.coeff 4) eqH1
    rw [map_zero, map_add, map_add, PowerSeries.coeff_succ_X_mul, hq1_4] at hc
    have hprod4 : PowerSeries.coeff 4 (fSlice 1 * hSlice 0) = (-2 : ℤ) • DualNumber.eps := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 4)]
      · have hf10 : PowerSeries.coeff 0 (fSlice 1) = 1 := by rw [hfSlice 1 0]; simp
        rw [hf10, hh0_4, one_mul]
      · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
        have hb3 : ab.2 ≤ 3 := by
          by_contra hlt; push Not at hlt; exact hne (Prod.ext (by omega) (by omega))
        rw [hh0_low ab.2 hb3, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
    rw [hprod4] at hc
    have hsum : (4 : ℤ) • (DualNumber.eps : DualNumber ℤ) + (-2 : ℤ) • DualNumber.eps +
        (-2 : ℤ) • DualNumber.eps = 0 := by rw [← add_smul, ← add_smul]; simp
    linear_combination -hc + hsum
  have hmap_eq := congrArg (MvPowerSeries.map φ) heq
  rw [PowerSeries.map_subst TauCeti.LazardRing.formalGroup.hasSubst_addInvX] at hmap_eq
  change PowerSeries.map φ (gysinProjectiveUnivSeries TauCeti.LazardRing.formalGroup 1) =
    PowerSeries.subst (PowerSeries.map φ TauCeti.LazardRing.formalGroup.addInvX)
      (PowerSeries.map φ (gysinProjectiveUnivSeries TauCeti.LazardRing.formalGroup 1)) at hmap_eq
  rw [TauCeti.LazardRing.formalGroup.map_addInvX φ, hF_map] at hmap_eq
  have hmap_H1 : PowerSeries.map φ
      (gysinProjectiveUnivSeries TauCeti.LazardRing.formalGroup 1) = hSlice 1 := by
    apply PowerSeries.ext; intro n; simp [gysinProjectiveUnivSeries, hSlice, Hε]
  rw [hmap_H1] at hmap_eq
  have hrhs_3 : PowerSeries.coeff 3 (PowerSeries.subst dualDeformFormalGroup.addInvX (hSlice 1)) =
      (2 : ℤ) • DualNumber.eps := by
    rw [PowerSeries.coeff_subst' dualDeformFormalGroup.hasSubst_addInvX, finsum_eq_single _ 3]
    · have hu3 : PowerSeries.coeff 3 (dualDeformFormalGroup.addInvX ^ 3) = -1 := by
        rw [show dualDeformFormalGroup.addInvX ^ 3 = dualDeformFormalGroup.addInvX *
          (dualDeformFormalGroup.addInvX * dualDeformFormalGroup.addInvX) by ring,
          hmul_uBar _ 2 (by omega), hmul_uBar _ 1 (by omega), neg_neg,
          huBar_deg 1 (by omega)]; simp
      rw [hh1_3, hu3, smul_eq_mul, mul_neg_one, neg_smul, neg_neg]
    · intro k hk
      by_cases hk2 : k ≤ 2
      · rw [hh1_low k hk2, zero_smul]
      · rcases pow_dvd_pow_of_dvd
            (PowerSeries.X_dvd_iff.mpr dualDeformFormalGroup.constantCoeff_addInvX) k with ⟨T, hT⟩
        rw [hT, PowerSeries.coeff_X_pow_mul']; simp [show ¬(k ≤ 3) by omega]
  have h3 := congrArg (PowerSeries.coeff 3) hmap_eq; rw [hh1_3, hrhs_3] at h3
  have hsnd := congrArg TrivSqZeroExt.snd h3
  simp only [neg_smul, TrivSqZeroExt.snd_neg, zsmul_eq_mul, TrivSqZeroExt.snd_mul,
    DualNumber.fst_eps, DualNumber.snd_eps, mul_one] at hsnd
  change (-2 : ℤ) = 2 at hsnd; omega

end LazardAsymmetry

end PaperLib.AlgebraicTopology
end
