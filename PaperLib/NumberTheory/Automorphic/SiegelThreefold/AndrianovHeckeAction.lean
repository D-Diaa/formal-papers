/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Andrianov Hecke Action on Siegel $q$-Expansions and Coprime Commutativity

Formalizes the parameterized Andrianov genus-$2$ spherical Hecke operators $T(q)$, $q T_1(q^2)$,
$T_1(q^2)$, and $R(q)$ acting on formal half-integral symmetric $2 \times 2$ Siegel $q$-expansions
`SiegelQExp R`, parabolic shear invariance `IsShearInvariant` (strictly weaker than
`SiegelQExp.IsSL2Invariant`), and pairwise commutativity of all coprime spherical Hecke operators
on shear-invariant expansions, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `IsShearInvariant`, `shearInvariantSubmodule`: parabolic shear invariance
  $a(U_k^{\mathsf{T}} T U_k; F) = a(T; F)$ and the invariant $R$-submodule of `SiegelQExp R`.
* `scaleOp`, `divMOp`, `shearDivNOp`, `divAllOp`, `quadZeroCount`, `rankOneExpSum`,
  `rankOneExpOp`: the five elementary component operators arising from the coset strata of $T(q)$
  and $T_1(q^2)$.
* `andrianovHeckeOp`, `klingenWeightHeckeOp`, `klingenWeightT1P2ScaledOp`, `klingenWeightT1P2Op`,
  `klingenWeightROp`: parameterized and weight-$(2m + 2, 3)$ genus-$2$ spherical Hecke operators.

## Main results

* `isShearInvariant_of_isSL2Invariant`, `andrianovHeckeOp_isShearInvariant`,
  `klingenWeightT1P2ScaledOp_isShearInvariant`.
* `coeff_andrianovHeckeOp`, `andrianovHeckeOp_eq_spinorHeckeOp`, `smul_klingenWeightT1P2Op`.
* `andrianovHeckeOp_comm`, `klingenWeightHeckeOp_comm`, `spinorHeckeOp_comm`,
  `klingenWeightHeckeOp_t1P2ScaledOp_comm`, `klingenWeightT1P2ScaledOp_comm`.

## References

* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*, Russian
  Math. Surveys **29** (1974), no. 3, 45–116, doi:10.1070/RM1974v029n03ABEH001285, MR432552,
  Zbl 0303.10025.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-70341-6,
  ISBN 978-3-642-70341-6, MR884891, Zbl 0613.10023.
* G. Shimura, *On modular correspondences for $\mathrm{Sp}(N, \mathbf{Z})$ and their congruence
  relations*, Proc. Nat. Acad. Sci. U.S.A. **49** (1963), no. 6, 824–828,
  doi:10.1073/pnas.49.6.824, MR156888, Zbl 0117.04403.

## Tags

Siegel modular forms, GSp(4), Hecke operators, Andrianov, Fourier expansion, commutativity
-/

public section

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovHeckeAction

/-! ### 2. Genus-$2$ Andrianov Hecke Operators on `SiegelQExp`, Commutativity, and $\Phi$ -/

section HeckeOperators

variable {R : Type*} [CommRing R]

/-- Parabolic shear-invariance predicate on formal genus-$2$ Siegel $q$-expansions:
$a(U_k^{\mathsf{T}} T U_k; F) = a(T; F)$ for all $k \in \mathbb{Z}$, where
$U_k = \bigl(\begin{smallmatrix} 1 & 0 \\ k & 1 \end{smallmatrix}\bigr)$ stabilizes the Klingen
boundary cusp. -/
@[expose]
def IsShearInvariant (F : SiegelQExp R) : Prop :=
  ∀ (k : ℤ) (T : HalfIntSym2Pos), F.coeff (matAct 1 0 k 1 T) = F.coeff T

omit [CommRing R] in
/-- Full $\mathrm{SL}_2(\mathbb{Z})$-invariance implies parabolic shear invariance. -/
theorem isShearInvariant_of_isSL2Invariant {F : SiegelQExp R} (hF : SiegelQExp.IsSL2Invariant F) :
    IsShearInvariant F :=
  fun k T ↦ hF 1 0 k 1 (by ring) T

/-- Scaling component operator $(A_q F)(T) = F(q T)$ arising from the $q^3$ unipotent cosets. -/
@[expose]
def scaleOp (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R where
  toFun F := ⟨fun T ↦ F.coeff (scaleMat q T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Upper-block component operator $(B_q F)(T) = \mathbf{1}_{q \mid T.m}\, F(D_{m,q}(T))$
arising from the $q$ cosets `upper b`. -/
@[expose]
def divMOp (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R where
  toFun F := ⟨fun T ↦ if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0⟩
  map_add' F G := by ext T; simp only [SiegelQExp.coeff_add]; split_ifs <;> simp
  map_smul' a F := by
    ext T; simp only [SiegelQExp.coeff_smul, RingHom.id_apply]; split_ifs <;> simp

/-- Shear-block component operator
$(C_q F)(T) = \sum_{c \in \mathrm{Fin}\;q} \mathbf{1}_{q \mid \mathrm{shearN}\;c\;T}\,
F(\mathrm{shearDivNMat}\;q\;c\;T)$ arising from the $q^2$ cosets `shear c b`. -/
@[expose]
def shearDivNOp (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R where
  toFun F :=
    if hq : 0 < q then
      ⟨fun T ↦ ∑ c : Fin q,
        if hc : (q : ℤ) ∣ shearN c.1 T then F.coeff (shearDivNMat hq c.1 T hc) else 0⟩
    else 0
  map_add' F G := by
    by_cases hq : 0 < q
    · ext T; simp only [hq, ↓reduceDIte, SiegelQExp.coeff_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    · simp [hq]
  map_smul' a F := by
    by_cases hq : 0 < q
    · ext T; simp only [hq, ↓reduceDIte, SiegelQExp.coeff_smul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    · simp [hq]

/-- `shearDivNOp 0` vanishes identically. -/
@[simp] theorem shearDivNOp_zero : shearDivNOp (R := R) 0 = 0 := by
  ext F T; simp [shearDivNOp]

/-- Divisibility component operator $(D_q F)(T) = \mathbf{1}_{q \mid T}\, F(T / q)$ arising from
the single `scale` coset $\mathrm{diag}(q, q, 1, 1)$. -/
@[expose]
def divAllOp (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R where
  toFun F :=
    if hq : 0 < q then
      ⟨fun T ↦
        if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
          F.coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2)
        else 0⟩
    else 0
  map_add' F G := by
    by_cases hq : 0 < q
    · ext T; simp only [hq, ↓reduceDIte, SiegelQExp.coeff_add]; split_ifs <;> simp
    · simp [hq]
  map_smul' a F := by
    by_cases hq : 0 < q
    · ext T; simp only [hq, ↓reduceDIte, SiegelQExp.coeff_smul, RingHom.id_apply]
      split_ifs <;> simp
    · simp [hq]

/-- `divAllOp 0` vanishes identically. -/
@[simp] theorem divAllOp_zero : divAllOp (R := R) 0 = 0 := by
  ext F T; simp [divAllOp]

/-- Number $N_q(T) \in \{0, \dots, q + 1\}$ of $\mathbb{P}^1(\mathbb{F}_q)$-zeros of the binary
quadratic form $Q_T(x, y) = n x^2 + r x y + m y^2 \bmod q$. -/
@[expose]
def quadZeroCount (q : ℕ) (T : HalfIntSym2Pos) : ℕ :=
  (if q ∣ T.m then 1 else 0) +
    ∑ c : Fin q, if (q : ℤ) ∣ shearN c.1 T then 1 else 0

/-- Expansion of `quadZeroCount q T` into the $\infty$-point and affine $\mathrm{Fin}\;q$ sum. -/
theorem quadZeroCount_eq_sum (q : ℕ) (T : HalfIntSym2Pos) :
    quadZeroCount q T = (if q ∣ T.m then 1 else 0) +
      ∑ c : Fin q, if (q : ℤ) ∣ shearN c.1 T then 1 else 0 := rfl

/-- Exact rank-$1$ symmetric exponential sum
$\alpha_q(T) = \sum_{\mathrm{rank}_{\mathbb{F}_q}(B) = 1} e(\mathrm{tr}(TB)/q)
= q \cdot N_q(T) - (q + 1) \in \mathbb{Z}$ arising from the $q^2 - 1$ `rankOneSym` cosets of
$T_1(q^2)$. -/
@[expose]
def rankOneExpSum (q : ℕ) (T : HalfIntSym2Pos) : ℤ :=
  (q : ℤ) * (quadZeroCount q T : ℤ) - ((q : ℤ) + 1)

/-- Explicit formula $\alpha_q(T) = q \cdot N_q(T) - (q + 1)$ for `rankOneExpSum`. -/
theorem rankOneExpSum_eq_mul_sub (q : ℕ) (T : HalfIntSym2Pos) :
    rankOneExpSum q T = (q : ℤ) * (quadZeroCount q T : ℤ) - ((q : ℤ) + 1) := rfl

/-- Diagonal multiplication operator $(M_{\alpha_q} F)(T) = \alpha_q(T) \cdot F(T)$ on
`SiegelQExp R`. -/
@[expose]
def rankOneExpOp (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R where
  toFun F := ⟨fun T ↦ (rankOneExpSum q T : R) * F.coeff T⟩
  map_add' F G := by ext T; simp only [SiegelQExp.coeff_add]; ring
  map_smul' a F := by ext T; simp only [SiegelQExp.coeff_smul, RingHom.id_apply]; ring

/-- Parameterized genus-$2$ Andrianov spherical Hecke operator $T(w_{\mathrm{up}}, w_{\mathrm{sh}},
w_{\mathrm{sc}}; q)$ on `SiegelQExp R`:
$$
(T F)(T) = F(q T) + w_{\mathrm{up}} (B_q F)(T) + w_{\mathrm{sh}} (C_q F)(T) +
  w_{\mathrm{sc}} (D_q F)(T)
$$
for $q > 0$ (and $0$ when $q = 0$). -/
@[expose]
def andrianovHeckeOp (wUp wSh wSc : R) (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R :=
  if 0 < q then
    scaleOp q + wUp • divMOp q + wSh • shearDivNOp q + wSc • divAllOp q
  else 0

/-- `andrianovHeckeOp` vanishes at $q = 0$. -/
@[simp] theorem andrianovHeckeOp_zero (wUp wSh wSc : R) :
    andrianovHeckeOp wUp wSh wSc 0 = 0 := by simp [andrianovHeckeOp]

/-- Decomposition of `andrianovHeckeOp` into the four elementary operators when $q > 0$. -/
theorem andrianovHeckeOp_eq_of_pos {q : ℕ} (hq : 0 < q) (wUp wSh wSc : R) :
    andrianovHeckeOp wUp wSh wSc q =
      scaleOp q + wUp • divMOp q + wSh • shearDivNOp q + wSc • divAllOp q := by
  simp [andrianovHeckeOp, hq]

/-- Explicit coefficient formula for `andrianovHeckeOp` when $q > 0$. -/
theorem coeff_andrianovHeckeOp {q : ℕ} (hq : 0 < q) (wUp wSh wSc : R)
    (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (andrianovHeckeOp wUp wSh wSc q F).coeff T =
      F.coeff (scaleMat q T) +
      wUp * (if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0) +
      wSh * (∑ c : Fin q,
        if hc : (q : ℤ) ∣ shearN c.1 T then F.coeff (shearDivNMat hq c.1 T hc) else 0) +
      wSc * (if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
        F.coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2) else 0) := by
  simp only [andrianovHeckeOp, hq, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
    SiegelQExp.coeff_add, SiegelQExp.coeff_smul, scaleOp, divMOp, shearDivNOp, divAllOp,
    LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]

/-- Exact specialization of `andrianovHeckeOp` to the scalar-weight-$k$ operator
`KlingenFourierIntegral.spinorHeckeOp k χq q`. -/
theorem andrianovHeckeOp_eq_spinorHeckeOp (k : ℕ) (χq : R) (q : ℕ) :
    andrianovHeckeOp ((q : R) ^ (k - 2) * χq) ((q : R) ^ (k - 2) * χq)
      ((q : R) ^ (2 * k - 3) * χq ^ 2) q = spinorHeckeOp k χq q := by
  ext F T
  by_cases hq : 0 < q
  · rw [coeff_andrianovHeckeOp hq, coeff_spinorHeckeOp hq]; split_ifs <;> ring
  · have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq; subst hq0; rfl

/-- Weight-$(2m + 2, 3)$ highest-weight genus-$2$ Andrianov Hecke operator $T(q)$ with Klingen
character value $\psi_q \in R$, whose four coset-family weights $(1, q, q^{2m}\psi_q,
q^{2m + 2}\psi_q)$ arise from $\rho_{(2m + 2, 3)}(D)^{-1} = d_1^{-(2m + 2)} d_2^{-3}$ on the
highest-weight Klingen line. -/
@[expose]
def klingenWeightHeckeOp (m : ℕ) (ψq : R) (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R :=
  andrianovHeckeOp (q : R) ((q : R) ^ (2 * m) * ψq) ((q : R) ^ (2 * m + 2) * ψq) q

/-- Characterization of `klingenWeightHeckeOp` as an `andrianovHeckeOp` specialization. -/
theorem klingenWeightHeckeOp_eq_andrianov (m : ℕ) (ψq : R) (q : ℕ) :
    klingenWeightHeckeOp m ψq q =
      andrianovHeckeOp (q : R) ((q : R) ^ (2 * m) * ψq) ((q : R) ^ (2 * m + 2) * ψq) q := rfl

/-- Denominator-free scaled operator $q \cdot T_1(q^2)$ of weight $(2m + 2, 3)$ and character value
$\psi_q \in R$ acting on `SiegelQExp R`, assembling the five rank-$1$ coset blocks of
`T1CosetIndex q`:
$$
(q T_1(q^2) F)(T) = q (A_q B_q F)(T) + q^{2m}\psi_q (A_q C_q F)(T) +
  q^{2m}\psi_q \alpha_q(T) F(T) + q^{2m + 3}\psi_q (B_q D_q F)(T) +
  q^{4m + 2}\psi_q^2 (C_q D_q F)(T).
$$ -/
@[expose]
def klingenWeightT1P2ScaledOp (m : ℕ) (ψq : R) (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R :=
  if 0 < q then
    (q : R) • ((scaleOp q).comp (divMOp q)) +
    ((q : R) ^ (2 * m) * ψq) • ((scaleOp q).comp (shearDivNOp q)) +
    ((q : R) ^ (2 * m) * ψq) • rankOneExpOp q +
    ((q : R) ^ (2 * m + 3) * ψq) • ((divMOp q).comp (divAllOp q)) +
    ((q : R) ^ (4 * m + 2) * ψq ^ 2) • ((shearDivNOp q).comp (divAllOp q))
  else 0

/-- `klingenWeightT1P2ScaledOp` vanishes at $q = 0$. -/
@[simp] theorem klingenWeightT1P2ScaledOp_zero (m : ℕ) (ψq : R) :
    klingenWeightT1P2ScaledOp m ψq 0 = 0 := by simp [klingenWeightT1P2ScaledOp]

/-- Decomposition of `klingenWeightT1P2ScaledOp` into five composite operators when $q > 0$. -/
theorem klingenWeightT1P2ScaledOp_eq_of_pos {q : ℕ} (hq : 0 < q) (m : ℕ) (ψq : R) :
    klingenWeightT1P2ScaledOp m ψq q =
      (q : R) • ((scaleOp q).comp (divMOp q)) +
      ((q : R) ^ (2 * m) * ψq) • ((scaleOp q).comp (shearDivNOp q)) +
      ((q : R) ^ (2 * m) * ψq) • rankOneExpOp q +
      ((q : R) ^ (2 * m + 3) * ψq) • ((divMOp q).comp (divAllOp q)) +
      ((q : R) ^ (4 * m + 2) * ψq ^ 2) • ((shearDivNOp q).comp (divAllOp q)) := by
  simp [klingenWeightT1P2ScaledOp, hq]

/-- Exact unscaled weight-$(2m + 2, 3)$ operator $T_1(q^2)$ on `SiegelQExp R` whenever $q$ is
invertible in $R$. -/
@[expose]
noncomputable def klingenWeightT1P2Op (m : ℕ) (ψq : R) (q : ℕ) (hq : IsUnit (q : R)) :
    SiegelQExp R →ₗ[R] SiegelQExp R :=
  ((hq.unit⁻¹ : Rˣ) : R) • klingenWeightT1P2ScaledOp m ψq q

/-- Scaling identity $q \cdot T_1(q^2) = \mathrm{klingenWeightT1P2ScaledOp}$. -/
theorem smul_klingenWeightT1P2Op (m : ℕ) (ψq : R) (q : ℕ) (hq : IsUnit (q : R)) :
    (q : R) • klingenWeightT1P2Op m ψq q hq = klingenWeightT1P2ScaledOp m ψq q := by
  dsimp only [klingenWeightT1P2Op]
  rw [smul_smul, hq.mul_val_inv, one_smul]

private lemma isCoprime_dvd_mul_left_iff {a b c : ℤ} (h : IsCoprime a b) :
    a ∣ b * c ↔ a ∣ c :=
  ⟨h.dvd_of_dvd_mul_left, fun hc ↦ dvd_mul_of_dvd_right hc b⟩

-- Private lattice helpers for shear-invariance preservation and coprime commutativity.

private lemma scaleMat_scaleMat (q r : ℕ) (T : HalfIntSym2Pos) :
    scaleMat q (scaleMat r T) = scaleMat (q * r) T := by
  ext <;> simp [Nat.cast_mul, mul_assoc]

private lemma shearN_matAct_shear (c k : ℤ) (T : HalfIntSym2Pos) :
    shearN c (matAct 1 0 k 1 T) = shearN (c + k) T := by
  rw [shearN_eq, shearN_eq, matAct_n_cast, matAct_r, matAct_m_cast]; ring

private lemma shearN_congr_mod {q : ℕ} {c₁ c₂ : ℤ} (hmod : (q : ℤ) ∣ c₁ - c₂)
    (T : HalfIntSym2Pos) : (q : ℤ) ∣ shearN c₁ T ↔ (q : ℤ) ∣ shearN c₂ T := by
  obtain ⟨t, ht⟩ := hmod
  have hdiff : shearN c₁ T - shearN c₂ T = (q : ℤ) * (t * (T.r + (c₁ + c₂) * (T.m : ℤ))) := by
    rw [shearN_eq, shearN_eq]; linear_combination (T.r + (c₁ + c₂) * (T.m : ℤ)) * ht
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [show shearN c₂ T = shearN c₁ T - (q : ℤ) * (t * (T.r + (c₁ + c₂) * (T.m : ℤ))) by
      linarith]; exact dvd_sub h1 (dvd_mul_right _ _)
  · rw [show shearN c₁ T = shearN c₂ T + (q : ℤ) * (t * (T.r + (c₁ + c₂) * (T.m : ℤ))) by
      linarith]; exact dvd_add h2 (dvd_mul_right _ _)

private lemma divMMat_matAct_shear {q : ℕ} (hq : 0 < q) (k : ℤ) (T : HalfIntSym2Pos)
    (hm : q ∣ (matAct 1 0 k 1 T).m) :
    divMMat q (matAct 1 0 k 1 T) hm = matAct 1 0 ((q : ℤ) * k) 1 (divMMat q T (by
      rwa [show (matAct 1 0 k 1 T).m = T.m from Int.natCast_inj.mp (by rw [matAct_m_cast]; ring)]
        at hm)) := by
  apply scaleMat_injective hq
  rw [scaleMat_divMMat, ← matAct_scaleMat, scaleMat_divMMat, matAct_comp, matAct_comp]
  congr 1 <;> ring

private lemma shearDivNMat_matAct_shear {q : ℕ} (hq : 0 < q) (c : ℕ) (k : ℤ)
    (T : HalfIntSym2Pos) (hc : (q : ℤ) ∣ shearN c (matAct 1 0 k 1 T))
    (c' : ℕ) (t : ℤ) (hct : (c : ℤ) + k = (c' : ℤ) + (q : ℤ) * t)
    (hc' : (q : ℤ) ∣ shearN c' T) :
    shearDivNMat hq c (matAct 1 0 k 1 T) hc = matAct 1 0 t 1 (shearDivNMat hq c' T hc') := by
  apply scaleMat_injective hq
  rw [scaleMat_shearDivNMat, ← matAct_scaleMat, scaleMat_shearDivNMat, matAct_comp, matAct_comp]
  congr 1 <;> linarith

private lemma divAllMat_matAct_shear {q : ℕ} (hq : 0 < q) (k : ℤ) (T : HalfIntSym2Pos)
    (h1 : q ∣ (matAct 1 0 k 1 T).n) (h2 : (q : ℤ) ∣ (matAct 1 0 k 1 T).r)
    (h3 : q ∣ (matAct 1 0 k 1 T).m)
    (hn : q ∣ T.n) (hr : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    divAllMat hq (matAct 1 0 k 1 T) h1 h2 h3 =
      matAct 1 0 k 1 (divAllMat hq T hn hr hm) := by
  apply scaleMat_injective hq
  rw [scaleMat_divAllMat, ← matAct_scaleMat, scaleMat_divAllMat]

private lemma divAll_iff_matAct_shear (q : ℕ) (k : ℤ) (T : HalfIntSym2Pos) :
    (q ∣ (matAct 1 0 k 1 T).n ∧ (q : ℤ) ∣ (matAct 1 0 k 1 T).r ∧
        q ∣ (matAct 1 0 k 1 T).m) ↔
      (q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m) := by
  have hm_eq : (matAct 1 0 k 1 T).m = T.m := Int.natCast_inj.mp (by rw [matAct_m_cast]; ring)
  have hr_eq : (matAct 1 0 k 1 T).r = T.r + 2 * k * (T.m : ℤ) := by rw [matAct_r]; ring
  have hn_eq : ((matAct 1 0 k 1 T).n : ℤ) = (T.n : ℤ) + k * T.r + k ^ 2 * (T.m : ℤ) := by
    rw [matAct_n_cast]; ring
  rw [hm_eq, hr_eq]
  constructor
  · rintro ⟨hn1, hr1, hm⟩
    have hmZ : (q : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr hm
    have hr : (q : ℤ) ∣ T.r := by
      have : T.r = (T.r + 2 * k * (T.m : ℤ)) - 2 * k * (T.m : ℤ) := by ring
      rw [this]; exact dvd_sub hr1 (dvd_mul_of_dvd_right hmZ _)
    have hnZ : (q : ℤ) ∣ (T.n : ℤ) := by
      have hn1Z : (q : ℤ) ∣ ((matAct 1 0 k 1 T).n : ℤ) := Int.natCast_dvd_natCast.mpr hn1
      rw [hn_eq] at hn1Z
      have : (T.n : ℤ) = ((T.n : ℤ) + k * T.r + k ^ 2 * (T.m : ℤ)) -
          (k * T.r + k ^ 2 * (T.m : ℤ)) := by ring
      rw [this]
      exact dvd_sub hn1Z (dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hmZ _))
    exact ⟨Int.natCast_dvd_natCast.mp hnZ, hr, hm⟩
  · rintro ⟨hn, hr, hm⟩
    have hmZ : (q : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr hm
    have hnZ : (q : ℤ) ∣ (T.n : ℤ) := Int.natCast_dvd_natCast.mpr hn
    refine ⟨Int.natCast_dvd_natCast.mp ?_, dvd_add hr (dvd_mul_of_dvd_right hmZ _), hm⟩
    rw [hn_eq]
    exact dvd_add (dvd_add hnZ (dvd_mul_of_dvd_right hr _)) (dvd_mul_of_dvd_right hmZ _)

private def shiftFinEquiv {q : ℕ} (hq : 0 < q) (k : ℤ) : Fin q ≃ Fin q where
  toFun c := ⟨(((c.1 : ℤ) + k) % (q : ℤ)).toNat, by
    have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hnn := Int.emod_nonneg ((c.1 : ℤ) + k) (ne_of_gt hq0)
    have hlt := Int.emod_lt_of_pos ((c.1 : ℤ) + k) hq0
    exact (Int.toNat_lt hnn).mpr hlt⟩
  invFun c := ⟨(((c.1 : ℤ) - k) % (q : ℤ)).toNat, by
    have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hnn := Int.emod_nonneg ((c.1 : ℤ) - k) (ne_of_gt hq0)
    have hlt := Int.emod_lt_of_pos ((c.1 : ℤ) - k) hq0
    exact (Int.toNat_lt hnn).mpr hlt⟩
  left_inv c := by
    apply Fin.ext
    have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hnn1 := Int.emod_nonneg ((c.1 : ℤ) + k) (ne_of_gt hq0)
    have hnn2 := Int.emod_nonneg (((((c.1 : ℤ) + k) % (q : ℤ)).toNat : ℤ) - k) (ne_of_gt hq0)
    apply Int.natCast_inj.mp
    dsimp only
    rw [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnn1, Int.sub_emod, Int.emod_emod,
      ← Int.sub_emod, add_sub_cancel_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg c.1) (Int.ofNat_lt.mpr c.2)
  right_inv c := by
    apply Fin.ext
    have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hnn1 := Int.emod_nonneg ((c.1 : ℤ) - k) (ne_of_gt hq0)
    have hnn2 := Int.emod_nonneg (((((c.1 : ℤ) - k) % (q : ℤ)).toNat : ℤ) + k) (ne_of_gt hq0)
    apply Int.natCast_inj.mp
    dsimp only
    rw [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnn1, Int.add_emod, Int.emod_emod,
      ← Int.add_emod, sub_add_cancel]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg c.1) (Int.ofNat_lt.mpr c.2)

private lemma scaleOp_isShearInvariant (q : ℕ) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    IsShearInvariant (scaleOp q F) := fun k T ↦ by
  change F.coeff (scaleMat q (matAct 1 0 k 1 T)) = F.coeff (scaleMat q T)
  rw [← matAct_scaleMat]; exact hF k (scaleMat q T)

private lemma divMOp_isShearInvariant {q : ℕ} (hq : 0 < q) {F : SiegelQExp R}
    (hF : IsShearInvariant F) : IsShearInvariant (divMOp q F) := fun k T ↦ by
  have hm_eq : (matAct 1 0 k 1 T).m = T.m := Int.natCast_inj.mp (by rw [matAct_m_cast]; ring)
  change (if hm : q ∣ (matAct 1 0 k 1 T).m then F.coeff (divMMat q _ hm) else 0) =
    if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0
  split_ifs with h1 h2 h3
  · rw [divMMat_matAct_shear hq k T h1]; exact hF _ _
  · exact (h2 (hm_eq ▸ h1)).elim
  · exact (h1 (hm_eq.symm ▸ h3)).elim
  · rfl

private lemma shearDivNOp_isShearInvariant (q : ℕ) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    IsShearInvariant (shearDivNOp q F) := fun k T ↦ by
  by_cases hq : 0 < q
  · change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff _ =
      (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff _
    simp only [hq, ↓reduceDIte]
    refine Fintype.sum_equiv (shiftFinEquiv hq k) _ _ fun c ↦ ?_
    have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hnn := Int.emod_nonneg ((c.1 : ℤ) + k) (ne_of_gt hq0)
    have hct : (c.1 : ℤ) + k = ((shiftFinEquiv hq k c).1 : ℤ) +
        (q : ℤ) * (((c.1 : ℤ) + k) / (q : ℤ)) := by
      have hdm := Int.emod_add_mul_ediv ((c.1 : ℤ) + k) (q : ℤ)
      change (c.1 : ℤ) + k = ((((c.1 : ℤ) + k) % (q : ℤ)).toNat : ℤ) + _
      rw [Int.toNat_of_nonneg hnn]; linarith
    have hdvd_iff : (q : ℤ) ∣ shearN c.1 (matAct 1 0 k 1 T) ↔
        (q : ℤ) ∣ shearN (shiftFinEquiv hq k c).1 T := by
      rw [shearN_matAct_shear]
      exact shearN_congr_mod ⟨((c.1 : ℤ) + k) / (q : ℤ), by linarith⟩ T
    split_ifs with h1 h2 h3
    · rw [shearDivNMat_matAct_shear hq c.1 k T h1 (shiftFinEquiv hq k c).1
        (((c.1 : ℤ) + k) / (q : ℤ)) hct h2]
      exact hF _ _
    · exact (h2 (hdvd_iff.mp h1)).elim
    · exact (h1 (hdvd_iff.mpr h3)).elim
    · rfl
  · simp [shearDivNOp, hq]

private lemma divAllOp_isShearInvariant (q : ℕ) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    IsShearInvariant (divAllOp q F) := fun k T ↦ by
  by_cases hq : 0 < q
  · change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff _ =
      (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff _
    simp only [hq, ↓reduceDIte]
    have hiff := divAll_iff_matAct_shear q k T
    split_ifs with h1 h2 h3
    · rw [divAllMat_matAct_shear hq k T h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2]
      exact hF k _
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h3)).elim
    · rfl
  · simp [divAllOp, hq]

private lemma quadZeroCount_matAct_shear {q : ℕ} (hq : 0 < q) (k : ℤ) (T : HalfIntSym2Pos) :
    quadZeroCount q (matAct 1 0 k 1 T) = quadZeroCount q T := by
  have hm_eq : (matAct 1 0 k 1 T).m = T.m := Int.natCast_inj.mp (by rw [matAct_m_cast]; ring)
  unfold quadZeroCount
  rw [hm_eq]
  congr 1
  refine Fintype.sum_equiv (shiftFinEquiv hq k) _ _ fun c ↦ ?_
  have hq0 : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hnn := Int.emod_nonneg ((c.1 : ℤ) + k) (ne_of_gt hq0)
  have hct : (c.1 : ℤ) + k - ((shiftFinEquiv hq k c).1 : ℤ) =
      (q : ℤ) * (((c.1 : ℤ) + k) / (q : ℤ)) := by
    have hdm := Int.emod_add_mul_ediv ((c.1 : ℤ) + k) (q : ℤ)
    change (c.1 : ℤ) + k - ((((c.1 : ℤ) + k) % (q : ℤ)).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hnn]; linarith
  have hiff : (q : ℤ) ∣ shearN c.1 (matAct 1 0 k 1 T) ↔
      (q : ℤ) ∣ shearN (shiftFinEquiv hq k c).1 T := by
    rw [shearN_matAct_shear]
    exact shearN_congr_mod ⟨_, hct⟩ T
  simp [hiff]

private lemma rankOneExpOp_isShearInvariant {q : ℕ} (hq : 0 < q) {F : SiegelQExp R}
    (hF : IsShearInvariant F) : IsShearInvariant (rankOneExpOp q F) := fun k T ↦ by
  change (rankOneExpSum q (matAct 1 0 k 1 T) : R) * F.coeff (matAct 1 0 k 1 T) =
    (rankOneExpSum q T : R) * F.coeff T
  rw [rankOneExpSum, quadZeroCount_matAct_shear hq, ← rankOneExpSum, hF k T]

private lemma isShearInvariant_add {F G : SiegelQExp R} (hF : IsShearInvariant F)
    (hG : IsShearInvariant G) : IsShearInvariant (F + G) := fun k T ↦ by
  simp [hF k T, hG k T]

private lemma isShearInvariant_smul (a : R) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    IsShearInvariant (a • F) := fun k T ↦ by
  simp [hF k T]

/-- Every parameterized Andrianov Hecke operator preserves parabolic shear invariance. -/
theorem andrianovHeckeOp_isShearInvariant (wUp wSh wSc : R) (q : ℕ) {F : SiegelQExp R}
    (hF : IsShearInvariant F) : IsShearInvariant (andrianovHeckeOp wUp wSh wSc q F) := by
  by_cases hq : 0 < q
  · simp only [andrianovHeckeOp, hq, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply]
    exact isShearInvariant_add
      (isShearInvariant_add
        (isShearInvariant_add (scaleOp_isShearInvariant q hF)
          (isShearInvariant_smul _ (divMOp_isShearInvariant hq hF)))
        (isShearInvariant_smul _ (shearDivNOp_isShearInvariant q hF)))
      (isShearInvariant_smul _ (divAllOp_isShearInvariant q hF))
  · simp only [andrianovHeckeOp, hq, ↓reduceIte, LinearMap.zero_apply]
    intro _ _; rfl

/-- The scaled weight-$(2m + 2, 3)$ operator $q T_1(q^2)$ preserves parabolic shear invariance. -/
theorem klingenWeightT1P2ScaledOp_isShearInvariant (m : ℕ) (ψq : R) (q : ℕ) {F : SiegelQExp R}
    (hF : IsShearInvariant F) : IsShearInvariant (klingenWeightT1P2ScaledOp m ψq q F) := by
  by_cases hq : 0 < q
  · simp only [klingenWeightT1P2ScaledOp, hq, ↓reduceIte, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    exact isShearInvariant_add
      (isShearInvariant_add
        (isShearInvariant_add
          (isShearInvariant_add
            (isShearInvariant_smul _ (scaleOp_isShearInvariant q (divMOp_isShearInvariant hq hF)))
            (isShearInvariant_smul _
              (scaleOp_isShearInvariant q (shearDivNOp_isShearInvariant q hF))))
          (isShearInvariant_smul _ (rankOneExpOp_isShearInvariant hq hF)))
        (isShearInvariant_smul _ (divMOp_isShearInvariant hq (divAllOp_isShearInvariant q hF))))
      (isShearInvariant_smul _ (shearDivNOp_isShearInvariant q (divAllOp_isShearInvariant q hF)))
  · simp only [klingenWeightT1P2ScaledOp, hq, ↓reduceIte, LinearMap.zero_apply]
    intro _ _; rfl

-- Pairwise coprime commutativity of the 5 elementary operators A_q, B_q, C_q, D_q, M_{α_q}.

private def mulFinEquiv {q r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime q r) : Fin r ≃ Fin r :=
  let inv : ℕ := ((ZMod.unitOfCoprime q hcop)⁻¹ : (ZMod r)ˣ).val.val
  let _ : NeZero r := ⟨hr.ne'⟩
  { toFun := fun d ↦ ⟨(q * d.1) % r, Nat.mod_lt _ hr⟩
    invFun := fun d ↦ ⟨(inv * d.1) % r, Nat.mod_lt _ hr⟩
    left_inv := fun d ↦ by
      apply Fin.ext
      have hmul : ((inv * q : ℕ) : ZMod r) = 1 := by
        have h1 : (inv : ZMod r) * (q : ZMod r) = 1 := by
          have hu : (q : ZMod r) = (ZMod.unitOfCoprime q hcop : ZMod r) :=
            (ZMod.coe_unitOfCoprime q hcop).symm
          have hi : (inv : ZMod r) = ((ZMod.unitOfCoprime q hcop)⁻¹ : (ZMod r)ˣ).val :=
            ZMod.natCast_zmod_val _
          rw [hi, hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        simpa [Nat.cast_mul] using h1
      have hmod : (inv * (q * d.1 % r)) % r = d.1 % r := by
        have hz : ((inv * (q * d.1 % r) : ℕ) : ZMod r) = (d.1 : ZMod r) := by
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, hmul, one_mul]
        exact (ZMod.natCast_eq_natCast_iff' _ _ r).mp hz
      dsimp only; rw [hmod, Nat.mod_eq_of_lt d.2]
    right_inv := fun d ↦ by
      apply Fin.ext
      have hmul : ((q * inv : ℕ) : ZMod r) = 1 := by
        have h1 : (q : ZMod r) * (inv : ZMod r) = 1 := by
          have hu : (q : ZMod r) = (ZMod.unitOfCoprime q hcop : ZMod r) :=
            (ZMod.coe_unitOfCoprime q hcop).symm
          have hi : (inv : ZMod r) = ((ZMod.unitOfCoprime q hcop)⁻¹ : (ZMod r)ˣ).val :=
            ZMod.natCast_zmod_val _
          rw [hi, hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        simpa [Nat.cast_mul] using h1
      have hmod : (q * (inv * d.1 % r)) % r = d.1 % r := by
        have hz : ((q * (inv * d.1 % r) : ℕ) : ZMod r) = (d.1 : ZMod r) := by
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, hmul, one_mul]
        exact (ZMod.natCast_eq_natCast_iff' _ _ r).mp hz
      dsimp only; rw [hmod, Nat.mod_eq_of_lt d.2] }

private lemma scaleOp_scaleOp_comm (q r : ℕ) (F : SiegelQExp R) :
    scaleOp q (scaleOp r F) = scaleOp r (scaleOp q F) := by
  ext T; change F.coeff (scaleMat r (scaleMat q T)) = F.coeff (scaleMat q (scaleMat r T))
  rw [scaleMat_scaleMat, scaleMat_scaleMat, mul_comm]

private lemma scaleOp_divMOp_comm {q r : ℕ} (_hq : 0 < q) (hr : 0 < r) (hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : scaleOp q (divMOp r F) = divMOp r (scaleOp q F) := by
  ext T
  change (if hm : r ∣ (scaleMat q T).m then F.coeff (divMMat r (scaleMat q T) hm) else 0) =
    if hm : r ∣ T.m then F.coeff (scaleMat q (divMMat r T hm)) else 0
  have hiff : r ∣ (scaleMat q T).m ↔ r ∣ T.m := by
    rw [scaleMat_m]; exact hcop.symm.dvd_mul_left
  by_cases h2 : r ∣ T.m
  · have h1 : r ∣ (scaleMat q T).m := hiff.mpr h2
    rw [dite_eq_left h1, dite_eq_left h2]
    congr 1
    apply scaleMat_injective hr
    rw [scaleMat_divMMat, matAct_scaleMat, ← scaleMat_divMMat, scaleMat_scaleMat, mul_comm q r,
      ← scaleMat_scaleMat]
  · have h1 : ¬ r ∣ (scaleMat q T).m := fun h ↦ h2 (hiff.mp h)
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma scaleOp_shearDivNOp_comm {q r : ℕ} (_hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) (F : SiegelQExp R) :
    scaleOp q (shearDivNOp r F) = shearDivNOp r (scaleOp q F) := by
  ext T
  change (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff (scaleMat q T) =
    (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff T
  simp only [hr, ↓reduceDIte]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsn : shearN (d.1 : ℤ) (scaleMat q T) = (q : ℤ) * shearN (d.1 : ℤ) T := by
    rw [shearN_eq, shearN_eq, scaleMat_n, scaleMat_r, scaleMat_m]; push_cast; ring
  have hcopZ : IsCoprime (r : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hiff : (r : ℤ) ∣ shearN (d.1 : ℤ) (scaleMat q T) ↔ (r : ℤ) ∣ shearN (d.1 : ℤ) T := by
    rw [hsn]; exact isCoprime_dvd_mul_left_iff hcopZ
  by_cases h2 : (r : ℤ) ∣ shearN (d.1 : ℤ) T
  · have h1 : (r : ℤ) ∣ shearN (d.1 : ℤ) (scaleMat q T) := hiff.mpr h2
    rw [dite_eq_left h1, dite_eq_left h2]
    change F.coeff _ = F.coeff (scaleMat q _)
    congr 1
    apply scaleMat_injective hr
    rw [scaleMat_shearDivNMat, matAct_scaleMat, ← scaleMat_shearDivNMat, scaleMat_scaleMat,
      mul_comm q r, ← scaleMat_scaleMat]
  · have h1 : ¬ (r : ℤ) ∣ shearN (d.1 : ℤ) (scaleMat q T) := fun h ↦ h2 (hiff.mp h)
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma scaleOp_divAllOp_comm {q r : ℕ} (_hq : 0 < q) (hr : 0 < r) (hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : scaleOp q (divAllOp r F) = divAllOp r (scaleOp q F) := by
  ext T
  change (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff (scaleMat q T) =
    (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff T
  simp only [hr, ↓reduceDIte]
  have hcopZ : IsCoprime (r : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hiff : (r ∣ (scaleMat q T).n ∧ (r : ℤ) ∣ (scaleMat q T).r ∧ r ∣ (scaleMat q T).m) ↔
      (r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m) := by
    rw [scaleMat_n, scaleMat_r, scaleMat_m]
    exact ⟨fun h ↦ ⟨hcop.symm.dvd_mul_left.mp h.1, hcopZ.dvd_of_dvd_mul_left h.2.1,
        hcop.symm.dvd_mul_left.mp h.2.2⟩,
      fun h ↦ ⟨dvd_mul_of_dvd_right h.1 q, dvd_mul_of_dvd_right h.2.1 _,
        dvd_mul_of_dvd_right h.2.2 q⟩⟩
  by_cases h2 : r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m
  · have h1 : r ∣ (scaleMat q T).n ∧ (r : ℤ) ∣ (scaleMat q T).r ∧ r ∣ (scaleMat q T).m :=
      hiff.mpr h2
    rw [dite_eq_left h1, dite_eq_left h2]
    change F.coeff _ = F.coeff (scaleMat q _)
    congr 1
    apply scaleMat_injective hr
    rw [scaleMat_divAllMat, scaleMat_scaleMat, mul_comm r q, ← scaleMat_scaleMat,
      scaleMat_divAllMat]
  · have h1 : ¬ (r ∣ (scaleMat q T).n ∧ (r : ℤ) ∣ (scaleMat q T).r ∧ r ∣ (scaleMat q T).m) :=
      fun h ↦ h2 (hiff.mp h)
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma divMOp_divMOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (_hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : divMOp q (divMOp r F) = divMOp r (divMOp q F) := by
  ext T
  change (if hm1 : q ∣ T.m then
      if hm2 : r ∣ (divMMat q T hm1).m then F.coeff (divMMat r (divMMat q T hm1) hm2) else 0
    else 0) =
    if hm2 : r ∣ T.m then
      if hm1 : q ∣ (divMMat r T hm2).m then F.coeff (divMMat q (divMMat r T hm2) hm1) else 0
    else 0
  by_cases hqr : q * r ∣ T.m
  · have hq1 : q ∣ T.m := dvd_of_mul_right_dvd hqr
    have hr1 : r ∣ T.m := dvd_of_mul_left_dvd hqr
    have hr2 : r ∣ (divMMat q T hq1).m := by
      rw [divMMat_m]; exact (Nat.dvd_div_iff_mul_dvd hq1).mpr hqr
    have hq2 : q ∣ (divMMat r T hr1).m := by
      rw [divMMat_m]; exact (Nat.dvd_div_iff_mul_dvd hr1).mpr (by simpa [mul_comm] using hqr)
    rw [dite_eq_left hq1, dite_eq_left hr2, dite_eq_left hr1, dite_eq_left hq2]
    congr 1
    apply scaleMat_injective (Nat.mul_pos hq hr)
    calc scaleMat (q * r) (divMMat r (divMMat q T hq1) hr2)
        = scaleMat q (scaleMat r (divMMat r (divMMat q T hq1) hr2)) :=
            (scaleMat_scaleMat q r _).symm
      _ = matAct (r : ℤ) 0 0 1 (matAct (q : ℤ) 0 0 1 T) := by
            rw [scaleMat_divMMat, ← matAct_scaleMat, scaleMat_divMMat]
      _ = matAct (q : ℤ) 0 0 1 (matAct (r : ℤ) 0 0 1 T) := by
            rw [matAct_comp, matAct_comp]; congr 1 <;> ring
      _ = scaleMat r (scaleMat q (divMMat q (divMMat r T hr1) hq2)) := by
            rw [scaleMat_divMMat, ← matAct_scaleMat, scaleMat_divMMat]
      _ = scaleMat (q * r) (divMMat q (divMMat r T hr1) hq2) := by
            rw [scaleMat_scaleMat, mul_comm r q]
  · have hL : (if hm1 : q ∣ T.m then
        if hm2 : r ∣ (divMMat q T hm1).m then F.coeff (divMMat r (divMMat q T hm1) hm2) else 0
      else 0) = 0 := by
      split_ifs with hq1 hr2
      · exfalso; rw [divMMat_m] at hr2
        exact hqr ((Nat.dvd_div_iff_mul_dvd hq1).mp hr2)
      · rfl
      · rfl
    have hR : (if hm2 : r ∣ T.m then
        if hm1 : q ∣ (divMMat r T hm2).m then F.coeff (divMMat q (divMMat r T hm2) hm1) else 0
      else 0) = 0 := by
      split_ifs with hr1 hq2
      · exfalso; rw [divMMat_m] at hq2
        exact hqr (by simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd hr1).mp hq2)
      · rfl
      · rfl
    rw [hL, hR]

private lemma divMOp_divAllOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : divMOp q (divAllOp r F) = divAllOp r (divMOp q F) := by
  ext T
  change (if hm : q ∣ T.m then
      (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff (divMMat q T hm) else 0) =
    (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff T
  simp only [hr, ↓reduceDIte]
  have hcond : ∀ (hm : q ∣ T.m),
      (r ∣ (divMMat q T hm).n ∧ (r : ℤ) ∣ (divMMat q T hm).r ∧ r ∣ (divMMat q T hm).m) ↔
        (r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m) := fun hm ↦ by
    rw [divMMat_n, divMMat_r, divMMat_m]
    refine ⟨fun ⟨hn, htr, hm'⟩ ↦ ?_, fun ⟨hn, htr, hrm⟩ ↦ ?_⟩
    · exact ⟨hcop.symm.dvd_mul_left.mp hn, htr,
        dvd_trans hm' (Nat.div_dvd_of_dvd hm)⟩
    · exact ⟨dvd_mul_of_dvd_right hn q, htr,
        (Nat.dvd_div_iff_mul_dvd hm).mpr (hcop.mul_dvd_of_dvd_of_dvd hm hrm)⟩
  by_cases h : q ∣ T.m ∧ r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m
  · rcases h with ⟨hm, hn, htr, hrm⟩
    have h1 : r ∣ (divMMat q T hm).n ∧ (r : ℤ) ∣ (divMMat q T hm).r ∧
        r ∣ (divMMat q T hm).m := (hcond hm).mpr ⟨hn, htr, hrm⟩
    have h2 : q ∣ (divAllMat hr T hn htr hrm).m := by
      rw [divAllMat_m]
      exact (Nat.dvd_div_iff_mul_dvd hrm).mpr (hcop.symm.mul_dvd_of_dvd_of_dvd hrm hm)
    have hall : r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m := ⟨hn, htr, hrm⟩
    rw [dite_eq_left hm, dite_eq_left h1, dite_eq_left hall]
    change F.coeff _ = if hm' : q ∣ (divAllMat hr T hn htr hrm).m then
      F.coeff (divMMat q (divAllMat hr T hn htr hrm) hm') else 0
    rw [dite_eq_left h2]
    congr 1
    apply scaleMat_injective (Nat.mul_pos hq hr)
    calc scaleMat (q * r) (divAllMat hr (divMMat q T hm) h1.1 h1.2.1 h1.2.2)
        = scaleMat q (scaleMat r (divAllMat hr (divMMat q T hm) h1.1 h1.2.1 h1.2.2)) :=
            (scaleMat_scaleMat q r _).symm
      _ = matAct (q : ℤ) 0 0 1 T := by rw [scaleMat_divAllMat, scaleMat_divMMat]
      _ = scaleMat r (scaleMat q (divMMat q (divAllMat hr T hn htr hrm) h2)) := by
            rw [scaleMat_divMMat, ← matAct_scaleMat, scaleMat_divAllMat]
      _ = scaleMat (q * r) (divMMat q (divAllMat hr T hn htr hrm) h2) := by
            rw [scaleMat_scaleMat, mul_comm r q]
  · have hL : (if hm : q ∣ T.m then
        if h1 : r ∣ (divMMat q T hm).n ∧ (r : ℤ) ∣ (divMMat q T hm).r ∧
            r ∣ (divMMat q T hm).m then
          F.coeff (divAllMat hr (divMMat q T hm) h1.1 h1.2.1 h1.2.2) else 0 else 0) = 0 := by
      split_ifs with hm h1
      · exact (h ⟨hm, (hcond hm).mp h1⟩).elim
      · rfl
      · rfl
    have hR : (if hall : r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m then
        (divMOp q F).coeff (divAllMat hr T hall.1 hall.2.1 hall.2.2) else 0) = 0 := by
      split_ifs with hall
      · change (if hm' : q ∣ (divAllMat hr T hall.1 hall.2.1 hall.2.2).m then _ else 0) = 0
        split_ifs with hm'
        · rw [divAllMat_m] at hm'
          exact (h ⟨dvd_trans hm' (Nat.div_dvd_of_dvd hall.2.2), hall⟩).elim
        · rfl
      · rfl
    exact hL.trans hR.symm

private lemma divAllOp_divAllOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : divAllOp q (divAllOp r F) = divAllOp r (divAllOp q F) := by
  ext T
  change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T =
    (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff T
  simp only [hq, hr, ↓reduceDIte]
  have hcopZ : IsCoprime (q : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  by_cases h : (q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m) ∧ (r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m)
  · rcases h with ⟨⟨hqn, hqr, hqm⟩, ⟨hrn, hrr, hrm⟩⟩
    have hq_r : r ∣ (divAllMat hq T hqn hqr hqm).n ∧ (r : ℤ) ∣ (divAllMat hq T hqn hqr hqm).r ∧
        r ∣ (divAllMat hq T hqn hqr hqm).m := by
      rw [divAllMat_n, divAllMat_r, divAllMat_m]
      exact ⟨(Nat.dvd_div_iff_mul_dvd hqn).mpr (hcop.mul_dvd_of_dvd_of_dvd hqn hrn),
        Int.dvd_ediv_of_mul_dvd (by simpa [mul_comm] using hcopZ.mul_dvd hqr hrr),
        (Nat.dvd_div_iff_mul_dvd hqm).mpr (hcop.mul_dvd_of_dvd_of_dvd hqm hrm)⟩
    have hr_q : q ∣ (divAllMat hr T hrn hrr hrm).n ∧ (q : ℤ) ∣ (divAllMat hr T hrn hrr hrm).r ∧
        q ∣ (divAllMat hr T hrn hrr hrm).m := by
      rw [divAllMat_n, divAllMat_r, divAllMat_m]
      exact ⟨(Nat.dvd_div_iff_mul_dvd hrn).mpr (hcop.symm.mul_dvd_of_dvd_of_dvd hrn hqn),
        Int.dvd_ediv_of_mul_dvd (hcopZ.symm.mul_dvd hrr hqr),
        (Nat.dvd_div_iff_mul_dvd hrm).mpr (hcop.symm.mul_dvd_of_dvd_of_dvd hrm hqm)⟩
    have hq_all : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m := ⟨hqn, hqr, hqm⟩
    have hr_all : r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m := ⟨hrn, hrr, hrm⟩
    rw [dite_eq_left hq_all, dite_eq_left hr_all]
    change (if h' : 0 < r then _ else (0 : SiegelQExp R)).coeff _ =
      (if h' : 0 < q then _ else (0 : SiegelQExp R)).coeff _
    rw [dite_eq_left hr, dite_eq_left hq]
    dsimp only
    rw [dite_eq_left hq_r, dite_eq_left hr_q]
    congr 1
    apply scaleMat_injective (Nat.mul_pos hq hr)
    calc scaleMat (q * r) (divAllMat hr (divAllMat hq T hqn hqr hqm) hq_r.1 hq_r.2.1 hq_r.2.2)
        = scaleMat q (scaleMat r (divAllMat hr (divAllMat hq T hqn hqr hqm) _ _ _)) :=
            (scaleMat_scaleMat q r _).symm
      _ = T := by rw [scaleMat_divAllMat, scaleMat_divAllMat]
      _ = scaleMat (q * r)
            (divAllMat hq (divAllMat hr T hrn hrr hrm) hr_q.1 hr_q.2.1 hr_q.2.2) := by
            rw [mul_comm q r, ← scaleMat_scaleMat, scaleMat_divAllMat, scaleMat_divAllMat]
  · have hL : (if h1 : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
        (divAllOp r F).coeff (divAllMat hq T h1.1 h1.2.1 h1.2.2) else 0) = 0 := by
      split_ifs with h1
      · change (if h' : 0 < r then _ else (0 : SiegelQExp R)).coeff _ = 0
        simp only [hr, ↓reduceDIte]
        split_ifs with h2
        · rw [divAllMat_n, divAllMat_r, divAllMat_m] at h2
          exact (h ⟨h1, ⟨dvd_trans h2.1 (Nat.div_dvd_of_dvd h1.1),
            dvd_trans h2.2.1 (Int.ediv_dvd_of_dvd h1.2.1),
            dvd_trans h2.2.2 (Nat.div_dvd_of_dvd h1.2.2)⟩⟩).elim
        · rfl
      · rfl
    have hR : (if h3 : r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m then
        (divAllOp q F).coeff (divAllMat hr T h3.1 h3.2.1 h3.2.2) else 0) = 0 := by
      split_ifs with h3
      · change (if h' : 0 < q then _ else (0 : SiegelQExp R)).coeff _ = 0
        simp only [hq, ↓reduceDIte]
        split_ifs with h4
        · rw [divAllMat_n, divAllMat_r, divAllMat_m] at h4
          exact (h ⟨⟨dvd_trans h4.1 (Nat.div_dvd_of_dvd h3.1),
            dvd_trans h4.2.1 (Int.ediv_dvd_of_dvd h3.2.1),
            dvd_trans h4.2.2 (Nat.div_dvd_of_dvd h3.2.2)⟩, h3⟩).elim
        · rfl
      · rfl
    exact hL.trans hR.symm

private lemma shearDivNOp_divAllOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) (F : SiegelQExp R) :
    shearDivNOp q (divAllOp r F) = divAllOp r (shearDivNOp q F) := by
  ext T
  change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T =
    (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff T
  simp only [hq, hr, ↓reduceDIte]
  have hcopZ : IsCoprime (q : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hstep : ∀ (c : Fin q) (hc : (q : ℤ) ∣ shearN c.1 T),
      (r ∣ (shearDivNMat hq c.1 T hc).n ∧ (r : ℤ) ∣ (shearDivNMat hq c.1 T hc).r ∧
          r ∣ (shearDivNMat hq c.1 T hc).m) ↔
        (r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m) := fun c hc ↦ by
    simp only [shearDivNMat_n, shearDivNMat_r, shearDivNMat_m]
    have hnn := Int.ediv_nonneg (shearN_nonneg c.1 T) (Int.natCast_nonneg q)
    constructor
    · rintro ⟨hn1, hr1, hm1⟩
      have hm : r ∣ T.m := hcop.symm.dvd_mul_left.mp hm1
      have hmZ : (r : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr hm
      have htr : (r : ℤ) ∣ T.r := by
        have : T.r = (T.r + 2 * (c.1 : ℤ) * (T.m : ℤ)) - 2 * (c.1 : ℤ) * (T.m : ℤ) := by ring
        rw [this]; exact dvd_sub hr1 (dvd_mul_of_dvd_right hmZ _)
      have hsn : (r : ℤ) ∣ shearN c.1 T := by
        have hn1Z : (r : ℤ) ∣ shearN c.1 T / (q : ℤ) := by
          have := Int.natCast_dvd_natCast.mpr hn1
          rwa [Int.toNat_of_nonneg hnn] at this
        exact dvd_trans hn1Z (Int.ediv_dvd_of_dvd hc)
      have hnZ : (r : ℤ) ∣ (T.n : ℤ) := by
        have : (T.n : ℤ) = shearN c.1 T - ((c.1 : ℤ) * T.r + (c.1 : ℤ) ^ 2 * (T.m : ℤ)) := by
          rw [shearN_eq]; ring
        rw [this]
        exact dvd_sub hsn (dvd_add (dvd_mul_of_dvd_right htr _) (dvd_mul_of_dvd_right hmZ _))
      exact ⟨Int.natCast_dvd_natCast.mp hnZ, htr, hm⟩
    · rintro ⟨hn, htr, hm⟩
      have hmZ : (r : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr hm
      have hnZ : (r : ℤ) ∣ (T.n : ℤ) := Int.natCast_dvd_natCast.mpr hn
      have hsn : (r : ℤ) ∣ shearN c.1 T := by
        rw [shearN_eq]
        exact dvd_add (dvd_add hnZ (dvd_mul_of_dvd_right htr _)) (dvd_mul_of_dvd_right hmZ _)
      have hdiv : (r : ℤ) ∣ shearN c.1 T / (q : ℤ) :=
        Int.dvd_ediv_of_mul_dvd (by simpa [mul_comm] using hcopZ.mul_dvd hc hsn)
      refine ⟨Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg hnn]),
        dvd_add htr (dvd_mul_of_dvd_right hmZ _), dvd_mul_of_dvd_right hm q⟩
  by_cases hall : r ∣ T.n ∧ (r : ℤ) ∣ T.r ∧ r ∣ T.m
  · rw [dite_eq_left hall]
    change (∑ c : Fin q, if hc : (q : ℤ) ∣ shearN c.1 T then
        (divAllOp r F).coeff (shearDivNMat hq c.1 T hc) else 0) =
      (if h' : 0 < q then _ else (0 : SiegelQExp R)).coeff (divAllMat hr T hall.1 hall.2.1 hall.2.2)
    rw [dite_eq_left hq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsn_eq : (r : ℤ) * shearN c.1 (divAllMat hr T hall.1 hall.2.1 hall.2.2) =
        shearN c.1 T := by
      rw [shearN_eq, shearN_eq, divAllMat_n, divAllMat_r, divAllMat_m]
      have h1 : (r : ℤ) * ((T.n / r : ℕ) : ℤ) = (T.n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hall.1
      have h2 : (r : ℤ) * (T.r / (r : ℤ)) = T.r := Int.mul_ediv_cancel' hall.2.1
      have h3 : (r : ℤ) * ((T.m / r : ℕ) : ℤ) = (T.m : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hall.2.2
      linear_combination h1 + (c.1 : ℤ) * h2 + (c.1 : ℤ) ^ 2 * h3
    have hiff : (q : ℤ) ∣ shearN c.1 T ↔
        (q : ℤ) ∣ shearN c.1 (divAllMat hr T hall.1 hall.2.1 hall.2.2) := by
      rw [← hsn_eq]; exact isCoprime_dvd_mul_left_iff hcopZ
    by_cases h1 : (q : ℤ) ∣ shearN c.1 T
    · have h3 : (q : ℤ) ∣ shearN c.1 (divAllMat hr T hall.1 hall.2.1 hall.2.2) := hiff.mp h1
      have h2 := (hstep c h1).mpr hall
      rw [dite_eq_left h1, dite_eq_left h3]
      change (if h' : 0 < r then _ else (0 : SiegelQExp R)).coeff _ = _
      rw [dite_eq_left hr]
      dsimp only
      rw [dite_eq_left h2]
      congr 1
      apply scaleMat_injective (Nat.mul_pos hq hr)
      calc scaleMat (q * r) (divAllMat hr (shearDivNMat hq c.1 T h1) h2.1 h2.2.1 h2.2.2)
          = scaleMat q (scaleMat r (divAllMat hr (shearDivNMat hq c.1 T h1) _ _ _)) :=
              (scaleMat_scaleMat q r _).symm
        _ = matAct 1 0 (c.1 : ℤ) (q : ℤ) T := by rw [scaleMat_divAllMat, scaleMat_shearDivNMat]
        _ = scaleMat r (scaleMat q
              (shearDivNMat hq c.1 (divAllMat hr T hall.1 hall.2.1 hall.2.2) h3)) := by
              rw [scaleMat_shearDivNMat, ← matAct_scaleMat, scaleMat_divAllMat]
        _ = scaleMat (q * r)
              (shearDivNMat hq c.1 (divAllMat hr T hall.1 hall.2.1 hall.2.2) h3) := by
              rw [scaleMat_scaleMat, mul_comm r q]
    · have h3 : ¬ (q : ℤ) ∣ shearN c.1 (divAllMat hr T hall.1 hall.2.1 hall.2.2) :=
        fun h ↦ h1 (hiff.mpr h)
      rw [dite_eq_right h1, dite_eq_right h3]
  · rw [dite_eq_right hall]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with h1
    · change (if h' : 0 < r then _ else (0 : SiegelQExp R)).coeff _ = 0
      simp only [hr, ↓reduceDIte]
      split_ifs with h2
      · exact (hall ((hstep c h1).mp h2)).elim
      · rfl
    · rfl

private lemma shearDivNOp_shearDivNOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (F : SiegelQExp R) :
    shearDivNOp q (shearDivNOp r F) = shearDivNOp r (shearDivNOp q F) := by
  have hcomp : ∀ (a b : ℕ), 0 < a → 0 < b →
      shearDivNOp a (shearDivNOp b F) = shearDivNOp (a * b) F := fun a b ha hb ↦ by
    have hab : 0 < a * b := Nat.mul_pos ha hb
    ext T
    change (if h : 0 < a then _ else (0 : SiegelQExp R)).coeff T =
      (if h : 0 < a * b then _ else (0 : SiegelQExp R)).coeff T
    simp only [ha, hab, ↓reduceDIte]
    have hinner :
        (∑ c : Fin a,
          if hc : (a : ℤ) ∣ shearN c.1 T then
            (shearDivNOp b F).coeff (shearDivNMat ha c.1 T hc)
          else 0) =
        ∑ p : Fin a × Fin b,
          if hcd : ((a * b : ℕ) : ℤ) ∣ shearN (p.1.1 + a * p.2.1) T then
            F.coeff (shearDivNMat hab (p.1.1 + a * p.2.1) T hcd)
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : (a : ℤ) ∣ shearN c.1 T
      · simp only [hc, ↓reduceDIte]
        change (if h' : 0 < b then _ else (0 : SiegelQExp R)).coeff _ = _
        simp only [hb, ↓reduceDIte]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hsn : (a : ℤ) * shearN d.1 (shearDivNMat ha c.1 T hc) =
            shearN (c.1 + a * d.1) T := by
          rw [shearN_eq, shearN_eq, shearDivNMat_n, shearDivNMat_r, shearDivNMat_m]
          have hnn := Int.ediv_nonneg (shearN_nonneg c.1 T) (Int.natCast_nonneg a)
          rw [Int.toNat_of_nonneg hnn]
          have hmul : (a : ℤ) * (shearN c.1 T / (a : ℤ)) =
              (T.n : ℤ) + (c.1 : ℤ) * T.r + (c.1 : ℤ) ^ 2 * (T.m : ℤ) := by
            rw [Int.mul_ediv_cancel' hc, shearN_eq]
          simp only [Nat.cast_mul]
          linear_combination hmul
        have hiff : (b : ℤ) ∣ shearN d.1 (shearDivNMat ha c.1 T hc) ↔
            ((a * b : ℕ) : ℤ) ∣ shearN (c.1 + a * d.1) T := by
          rw [← hsn, Nat.cast_mul]
          exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr ha.ne')).symm
        by_cases h1 : (b : ℤ) ∣ shearN d.1 (shearDivNMat ha c.1 T hc)
        · have h2 : ((a * b : ℕ) : ℤ) ∣ shearN (c.1 + a * d.1) T := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          congr 1
          apply scaleMat_injective hab
          calc scaleMat (a * b) (shearDivNMat hb d.1 (shearDivNMat ha c.1 T hc) h1)
              = scaleMat a (scaleMat b (shearDivNMat hb d.1 (shearDivNMat ha c.1 T hc) h1)) :=
                  (scaleMat_scaleMat a b _).symm
            _ = matAct 1 0 (d.1 : ℤ) (b : ℤ) (matAct 1 0 (c.1 : ℤ) (a : ℤ) T) := by
                  rw [scaleMat_shearDivNMat, ← matAct_scaleMat, scaleMat_shearDivNMat]
            _ = matAct 1 0 ((c.1 + a * d.1 : ℕ) : ℤ) ((a * b : ℕ) : ℤ) T := by
                  rw [matAct_comp]; push_cast; congr 1 <;> ring
            _ = scaleMat (a * b) (shearDivNMat hab (c.1 + a * d.1) T h2) :=
                  (scaleMat_shearDivNMat hab _ T h2).symm
        · have h2 : ¬ ((a * b : ℕ) : ℤ) ∣ shearN (c.1 + a * d.1) T := fun h ↦ h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
      · simp only [hc, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        split_ifs with hcd
        · exfalso; apply hc
          have hdvd1 : (a : ℤ) ∣ shearN (c.1 + a * d.1) T :=
            dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hcd
          exact (shearN_congr_mod ⟨-(d.1 : ℤ), by ring⟩ T).mpr hdvd1
        · rfl
    rw [hinner]
    let e : Fin a × Fin b ≃ Fin (a * b) :=
      { toFun := fun p ↦ ⟨p.1.1 + a * p.2.1, by nlinarith [p.1.2, p.2.2]⟩
        invFun := fun u ↦ (⟨u.1 % a, Nat.mod_lt _ ha⟩,
          ⟨u.1 / a, (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm b a]; exact u.2)⟩)
        left_inv := fun ⟨c, d⟩ ↦ by
          ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
          · simp [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt c.2]
        right_inv := fun u ↦ by
          apply Fin.ext; exact Nat.mod_add_div u.1 a }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hcomp q r hq hr, hcomp r q hr hq, mul_comm q r]

private lemma divMOp_shearDivNOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    divMOp q (shearDivNOp r F) = shearDivNOp r (divMOp q F) := by
  ext T
  change (if hm : q ∣ T.m then
      (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff (divMMat q T hm) else 0) =
    (if h : 0 < r then _ else (0 : SiegelQExp R)).coeff T
  simp only [hr, ↓reduceDIte]
  have hcopZ : IsCoprime (r : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  by_cases hm : q ∣ T.m
  · simp only [hm, ↓reduceDIte]
    symm
    refine Fintype.sum_equiv (mulFinEquiv hr hcop) _ _ fun d' ↦ ?_
    have hqm : q ∣ r * T.m := dvd_mul_of_dvd_right hm r
    have hqd_eq : (q : ℤ) * (d'.1 : ℤ) =
        ((mulFinEquiv hr hcop d').1 : ℤ) + (r : ℤ) * ((q * d'.1 / r : ℕ) : ℤ) := by
      change (q : ℤ) * (d'.1 : ℤ) = ((q * d'.1 % r : ℕ) : ℤ) + (r : ℤ) * ((q * d'.1 / r : ℕ) : ℤ)
      have hdm := Nat.mod_add_div (q * d'.1) r
      exact_mod_cast hdm.symm
    have hmul_sn : (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) =
        (q : ℤ) ^ 2 * (T.n : ℤ) + (q : ℤ) * ((mulFinEquiv hr hcop d').1 : ℤ) * T.r +
          ((mulFinEquiv hr hcop d').1 : ℤ) ^ 2 * (T.m : ℤ) := by
      rw [shearN_eq, divMMat_n, divMMat_r, divMMat_m]
      have hmq : (q : ℤ) * ((T.m / q : ℕ) : ℤ) = (T.m : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hm
      simp only [Nat.cast_mul]
      linear_combination ((mulFinEquiv hr hcop d').1 : ℤ) ^ 2 * hmq
    have hmod_sn : (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) -
        (q : ℤ) ^ 2 * shearN d'.1 T =
        (r : ℤ) * (-((q * d'.1 / r : ℕ) : ℤ) * ((q : ℤ) * T.r +
          (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ))) := by
      rw [hmul_sn, shearN_eq]
      linear_combination -((q : ℤ) * T.r +
        (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ)) * hqd_eq
    have hiff : (r : ℤ) ∣ shearN d'.1 T ↔
        (r : ℤ) ∣ shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) := by
      have h1 : (r : ℤ) ∣ (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) ↔
          (r : ℤ) ∣ (q : ℤ) ^ 2 * shearN d'.1 T := by
        constructor
        · intro ha
          have : (q : ℤ) ^ 2 * shearN d'.1 T =
              (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) -
                (r : ℤ) * (-((q * d'.1 / r : ℕ) : ℤ) * ((q : ℤ) * T.r +
                  (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ))) := by
            linarith
          rw [this]; exact dvd_sub ha (dvd_mul_right _ _)
        · intro hb
          have : (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) =
              (q : ℤ) ^ 2 * shearN d'.1 T +
                (r : ℤ) * (-((q * d'.1 / r : ℕ) : ℤ) * ((q : ℤ) * T.r +
                  (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ))) := by
            linarith
          rw [this]; exact dvd_add hb (dvd_mul_right _ _)
      rw [isCoprime_dvd_mul_left_iff hcopZ,
        isCoprime_dvd_mul_left_iff (hcopZ.pow_right (n := 2))] at h1
      exact h1.symm
    by_cases h1 : (r : ℤ) ∣ shearN d'.1 T
    · have h2 : (r : ℤ) ∣ shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) := hiff.mp h1
      rw [dite_eq_left h1, dite_eq_left h2]
      change (if hm' : q ∣ (shearDivNMat hr d'.1 T h1).m then
        F.coeff (divMMat q (shearDivNMat hr d'.1 T h1) hm') else 0) = _
      have hqm' : q ∣ (shearDivNMat hr d'.1 T h1).m := by rw [shearDivNMat_m]; exact hqm
      rw [dite_eq_left hqm']
      have hmat : divMMat q (shearDivNMat hr d'.1 T h1) hqm' =
          matAct 1 0 ((q * d'.1 / r : ℕ) : ℤ) 1
            (shearDivNMat hr (mulFinEquiv hr hcop d').1 (divMMat q T hm) h2) := by
        apply scaleMat_injective (Nat.mul_pos hq hr)
        calc scaleMat (q * r) (divMMat q (shearDivNMat hr d'.1 T h1) hqm')
            = scaleMat r (scaleMat q (divMMat q (shearDivNMat hr d'.1 T h1) hqm')) := by
                rw [mul_comm q r, scaleMat_scaleMat]
          _ = matAct (q : ℤ) 0 0 1 (matAct 1 0 (d'.1 : ℤ) (r : ℤ) T) := by
                rw [scaleMat_divMMat, ← matAct_scaleMat, scaleMat_shearDivNMat]
          _ = matAct 1 0 ((q * d'.1 / r : ℕ) : ℤ) 1
                (matAct 1 0 ((mulFinEquiv hr hcop d').1 : ℤ) (r : ℤ)
                  (matAct (q : ℤ) 0 0 1 T)) := by
                rw [matAct_comp, matAct_comp, matAct_comp]
                congr 1
                · ring
                · ring
                · linear_combination hqd_eq
                · ring
          _ = scaleMat q (scaleMat r (matAct 1 0 ((q * d'.1 / r : ℕ) : ℤ) 1
                (shearDivNMat hr (mulFinEquiv hr hcop d').1 (divMMat q T hm) h2))) := by
                symm
                rw [← matAct_scaleMat, scaleMat_shearDivNMat, ← matAct_scaleMat,
                  ← matAct_scaleMat, scaleMat_divMMat]
          _ = scaleMat (q * r) (matAct 1 0 ((q * d'.1 / r : ℕ) : ℤ) 1
                (shearDivNMat hr (mulFinEquiv hr hcop d').1 (divMMat q T hm) h2)) :=
                scaleMat_scaleMat q r _
      rw [hmat]; exact hF _ _
    · have h2 : ¬ (r : ℤ) ∣ shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) :=
        fun h ↦ h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceDIte]
  · simp only [hm, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun d' _ ↦ ?_
    split_ifs with h1
    · change (if hm' : q ∣ (shearDivNMat hr d'.1 T h1).m then _ else 0) = 0
      split_ifs with h2
      · rw [shearDivNMat_m] at h2
        exact (hm (hcop.dvd_mul_left.mp h2)).elim
      · rfl
    · rfl

-- Pointwise invariance of quadZeroCount r (hence rankOneExpSum r) under all q-maps (coprime q r).

private lemma quadZeroCount_scaleMat {q r : ℕ} (hcop : Nat.Coprime q r) (T : HalfIntSym2Pos) :
    quadZeroCount r (scaleMat q T) = quadZeroCount r T := by
  have hcopZ : IsCoprime (r : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  unfold quadZeroCount
  simp only [scaleMat_m, hcop.symm.dvd_mul_left]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsn : shearN (d.1 : ℤ) (scaleMat q T) = (q : ℤ) * shearN (d.1 : ℤ) T := by
    rw [shearN_eq, shearN_eq, scaleMat_n, scaleMat_r, scaleMat_m]; push_cast; ring
  simp [hsn, isCoprime_dvd_mul_left_iff hcopZ]

private lemma quadZeroCount_divAllMat {q r : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q r)
    (T : HalfIntSym2Pos) (hn : q ∣ T.n) (hr' : (q : ℤ) ∣ T.r) (hm : q ∣ T.m) :
    quadZeroCount r (divAllMat hq T hn hr' hm) = quadZeroCount r T := by
  rw [← quadZeroCount_scaleMat hcop, scaleMat_divAllMat]

private lemma quadZeroCount_divMMat {q r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime q r)
    (T : HalfIntSym2Pos) (hm : q ∣ T.m) :
    quadZeroCount r (divMMat q T hm) = quadZeroCount r T := by
  have hcopZ : IsCoprime (r : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hm_iff : r ∣ T.m / q ↔ r ∣ T.m := by
    constructor
    · intro h; exact dvd_trans h (Nat.div_dvd_of_dvd hm)
    · intro h; exact (Nat.dvd_div_iff_mul_dvd hm).mpr (hcop.mul_dvd_of_dvd_of_dvd hm h)
  unfold quadZeroCount
  simp only [divMMat_m, hm_iff]
  congr 1
  symm
  refine Fintype.sum_equiv (mulFinEquiv hr hcop) _ _ fun d' ↦ ?_
  have hqd_eq : (q : ℤ) * (d'.1 : ℤ) =
      ((mulFinEquiv hr hcop d').1 : ℤ) + (r : ℤ) * ((q * d'.1 / r : ℕ) : ℤ) := by
    change (q : ℤ) * (d'.1 : ℤ) = ((q * d'.1 % r : ℕ) : ℤ) + (r : ℤ) * ((q * d'.1 / r : ℕ) : ℤ)
    exact_mod_cast (Nat.mod_add_div (q * d'.1) r).symm
  have hmul_sn : (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) =
      (q : ℤ) ^ 2 * (T.n : ℤ) + (q : ℤ) * ((mulFinEquiv hr hcop d').1 : ℤ) * T.r +
        ((mulFinEquiv hr hcop d').1 : ℤ) ^ 2 * (T.m : ℤ) := by
    rw [shearN_eq, divMMat_n, divMMat_r, divMMat_m]
    have hmq : (q : ℤ) * ((T.m / q : ℕ) : ℤ) = (T.m : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hm
    simp only [Nat.cast_mul]
    linear_combination ((mulFinEquiv hr hcop d').1 : ℤ) ^ 2 * hmq
  have hmod_sn : (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) -
      (q : ℤ) ^ 2 * shearN d'.1 T =
      (r : ℤ) * (-((q * d'.1 / r : ℕ) : ℤ) * ((q : ℤ) * T.r +
        (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ))) := by
    rw [hmul_sn, shearN_eq]
    linear_combination -((q : ℤ) * T.r +
      (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ)) * hqd_eq
  have hiff : (r : ℤ) ∣ shearN d'.1 T ↔
      (r : ℤ) ∣ shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) := by
    have h1 : (r : ℤ) ∣ (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) ↔
        (r : ℤ) ∣ (q : ℤ) ^ 2 * shearN d'.1 T := by
      constructor
      · intro ha
        have : (q : ℤ) ^ 2 * shearN d'.1 T =
            (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) -
              (r : ℤ) * (-((q * d'.1 / r : ℕ) : ℤ) * ((q : ℤ) * T.r +
                (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ))) := by
          linarith
        rw [this]; exact dvd_sub ha (dvd_mul_right _ _)
      · intro hb
        have : (q : ℤ) * shearN (mulFinEquiv hr hcop d').1 (divMMat q T hm) =
            (q : ℤ) ^ 2 * shearN d'.1 T +
              (r : ℤ) * (-((q * d'.1 / r : ℕ) : ℤ) * ((q : ℤ) * T.r +
                (((mulFinEquiv hr hcop d').1 : ℤ) + (q : ℤ) * (d'.1 : ℤ)) * (T.m : ℤ))) := by
          linarith
        rw [this]; exact dvd_add hb (dvd_mul_right _ _)
    rw [isCoprime_dvd_mul_left_iff hcopZ,
      isCoprime_dvd_mul_left_iff (hcopZ.pow_right (n := 2))] at h1
    exact h1.symm
  simp [hiff]

private lemma quadZeroCount_shearDivNMat {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) (c : ℕ) (T : HalfIntSym2Pos) (hc : (q : ℤ) ∣ shearN c T) :
    quadZeroCount r (shearDivNMat hq c T hc) = quadZeroCount r T := by
  have hcopZ : IsCoprime (r : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  unfold quadZeroCount
  simp only [shearDivNMat_m, hcop.symm.dvd_mul_left]
  congr 1
  let e : Fin r ≃ Fin r := (mulFinEquiv hr hcop).trans (shiftFinEquiv hr (c : ℤ))
  refine Fintype.sum_equiv e _ _ fun d ↦ ?_
  have hsn : (q : ℤ) * shearN d.1 (shearDivNMat hq c T hc) = shearN (c + q * d.1) T := by
    rw [shearN_eq, shearN_eq, shearDivNMat_n, shearDivNMat_r, shearDivNMat_m]
    have hnn := Int.ediv_nonneg (shearN_nonneg c T) (Int.natCast_nonneg q)
    rw [Int.toNat_of_nonneg hnn]
    have hmul : (q : ℤ) * (shearN c T / (q : ℤ)) =
        (T.n : ℤ) + (c : ℤ) * T.r + (c : ℤ) ^ 2 * (T.m : ℤ) := by
      rw [Int.mul_ediv_cancel' hc, shearN_eq]
    simp only [Nat.cast_mul]
    linear_combination hmul
  have hmod : (r : ℤ) ∣ ((c + q * d.1 : ℕ) : ℤ) - ((e d).1 : ℤ) := by
    have hr0 : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
    have hnn := Int.emod_nonneg (((q * d.1 % r : ℕ) : ℤ) + (c : ℤ)) (ne_of_gt hr0)
    have hev : ((e d).1 : ℤ) = (((q * d.1 % r : ℕ) : ℤ) + (c : ℤ)) % (r : ℤ) := by
      change (((((q * d.1 % r : ℕ) : ℤ) + (c : ℤ)) % (r : ℤ)).toNat : ℤ) = _
      exact Int.toNat_of_nonneg hnn
    rw [hev]
    refine ⟨((q * d.1 / r : ℕ) : ℤ) + (((q * d.1 % r : ℕ) : ℤ) + (c : ℤ)) / (r : ℤ), ?_⟩
    have h1 : (q : ℤ) * (d.1 : ℤ) =
        ((q * d.1 % r : ℕ) : ℤ) + (r : ℤ) * ((q * d.1 / r : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div (q * d.1) r).symm
    have h2 := Int.emod_add_mul_ediv (((q * d.1 % r : ℕ) : ℤ) + (c : ℤ)) (r : ℤ)
    rw [Nat.cast_add, Nat.cast_mul]; linarith
  have hiff : (r : ℤ) ∣ shearN d.1 (shearDivNMat hq c T hc) ↔ (r : ℤ) ∣ shearN (e d).1 T := by
    rw [← isCoprime_dvd_mul_left_iff hcopZ, hsn]
    exact shearN_congr_mod hmod T
  simp [hiff]

private lemma scaleOp_rankOneExpOp_comm {q r : ℕ} (hcop : Nat.Coprime q r) (F : SiegelQExp R) :
    scaleOp q (rankOneExpOp r F) = rankOneExpOp r (scaleOp q F) := by
  ext T
  change (rankOneExpSum r (scaleMat q T) : R) * F.coeff (scaleMat q T) =
    (rankOneExpSum r T : R) * F.coeff (scaleMat q T)
  rw [rankOneExpSum, quadZeroCount_scaleMat hcop, ← rankOneExpSum]

private lemma divMOp_rankOneExpOp_comm {q r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : divMOp q (rankOneExpOp r F) = rankOneExpOp r (divMOp q F) := by
  ext T
  change (if hm : q ∣ T.m then (rankOneExpSum r (divMMat q T hm) : R) * F.coeff _ else 0) =
    (rankOneExpSum r T : R) * (if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0)
  split_ifs with hm
  · rw [rankOneExpSum, quadZeroCount_divMMat hr hcop, ← rankOneExpSum]
  · ring

private lemma shearDivNOp_rankOneExpOp_comm {q r : ℕ} (hr : 0 < r) (hcop : Nat.Coprime q r)
    (F : SiegelQExp R) : shearDivNOp q (rankOneExpOp r F) = rankOneExpOp r (shearDivNOp q F) := by
  by_cases hq : 0 < q
  · ext T
    change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T =
      (rankOneExpSum r T : R) * (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T
    simp only [hq, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hc
    · change (rankOneExpSum r (shearDivNMat hq c.1 T hc) : R) * _ = _
      rw [rankOneExpSum, quadZeroCount_shearDivNMat hq hr hcop, ← rankOneExpSum]
    · ring
  · ext T; simp [shearDivNOp, rankOneExpOp, hq]

private lemma divAllOp_rankOneExpOp_comm {q r : ℕ} (hcop : Nat.Coprime q r) (F : SiegelQExp R) :
    divAllOp q (rankOneExpOp r F) = rankOneExpOp r (divAllOp q F) := by
  by_cases hq : 0 < q
  · ext T
    change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T =
      (rankOneExpSum r T : R) * (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T
    simp only [hq, ↓reduceDIte]
    split_ifs with hall
    · change (rankOneExpSum r (divAllMat hq T hall.1 hall.2.1 hall.2.2) : R) * _ = _
      rw [rankOneExpSum, quadZeroCount_divAllMat hq hcop, ← rankOneExpSum]
    · ring
  · ext T; simp [divAllOp, rankOneExpOp, hq]

private lemma rankOneExpOp_rankOneExpOp_comm (q r : ℕ) (F : SiegelQExp R) :
    rankOneExpOp q (rankOneExpOp r F) = rankOneExpOp r (rankOneExpOp q F) := by
  ext T
  change (rankOneExpSum q T : R) * ((rankOneExpSum r T : R) * F.coeff T) =
    (rankOneExpSum r T : R) * ((rankOneExpSum q T : R) * F.coeff T)
  ring

/-- **General Commutativity of Genus-$2$ Andrianov Hecke Operators**: for any coprime positive
integers $q, r$, any weight parameters, and any shear-invariant $F \in \mathrm{SiegelQExp}\;R$,
$T(q) \circ T(r) (F) = T(r) \circ T(q) (F)$. -/
theorem andrianovHeckeOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hcop : Nat.Coprime q r)
    (w₁ u₁ v₁ w₂ u₂ v₂ : R) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    andrianovHeckeOp w₁ u₁ v₁ q (andrianovHeckeOp w₂ u₂ v₂ r F) =
      andrianovHeckeOp w₂ u₂ v₂ r (andrianovHeckeOp w₁ u₁ v₁ q F) := by
  simp only [andrianovHeckeOp, hq, hr, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul]
  rw [scaleOp_scaleOp_comm q r F,
    scaleOp_divMOp_comm hq hr hcop F,
    scaleOp_shearDivNOp_comm hq hr hcop F,
    scaleOp_divAllOp_comm hq hr hcop F,
    ← scaleOp_divMOp_comm hr hq hcop.symm F,
    divMOp_divMOp_comm hq hr hcop F,
    divMOp_shearDivNOp_comm hq hr hcop hF,
    divMOp_divAllOp_comm hq hr hcop F,
    ← scaleOp_shearDivNOp_comm hr hq hcop.symm F,
    ← divMOp_shearDivNOp_comm hr hq hcop.symm hF,
    shearDivNOp_shearDivNOp_comm hq hr F,
    shearDivNOp_divAllOp_comm hq hr hcop F,
    ← scaleOp_divAllOp_comm hr hq hcop.symm F,
    ← divMOp_divAllOp_comm hr hq hcop.symm F,
    ← shearDivNOp_divAllOp_comm hr hq hcop.symm F,
    divAllOp_divAllOp_comm hq hr hcop F]
  simp only [smul_add, smul_smul]
  abel_nf
  ext T
  simp only [SiegelQExp.coeff_add, SiegelQExp.coeff_smul]
  ring

/-- **Commutativity of Weight-$(2m + 2, 3)$ Hecke Operators $T(q)$ and $T(r)$** for distinct
unramified primes $q, r \nmid 2L$ on any shear-invariant (in particular $\mathrm{SL}_2(\mathbb{Z})$-
invariant) expansion $F$. -/
theorem klingenWeightHeckeOp_comm (m L : ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) (_hqL : ¬ q ∣ 2 * L) (_hrL : ¬ r ∣ 2 * L) (ψq ψr : R)
    {F : SiegelQExp R} (hF : IsShearInvariant F) :
    klingenWeightHeckeOp m ψq q (klingenWeightHeckeOp m ψr r F) =
      klingenWeightHeckeOp m ψr r (klingenWeightHeckeOp m ψq q F) :=
  andrianovHeckeOp_comm hq.pos hr.pos ((Nat.coprime_primes hq hr).mpr hne) _ _ _ _ _ _ hF

/-- **Commutativity of Scalar-Weight `KlingenFourierIntegral.spinorHeckeOp`** at distinct primes
on any $\mathrm{SL}_2(\mathbb{Z})$-invariant expansion $F$. -/
theorem spinorHeckeOp_comm (k : ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (χq χr : R) {F : SiegelQExp R} (hF : SiegelQExp.IsSL2Invariant F) :
    spinorHeckeOp k χq q (spinorHeckeOp k χr r F) =
      spinorHeckeOp k χr r (spinorHeckeOp k χq q F) := by
  rw [← andrianovHeckeOp_eq_spinorHeckeOp, ← andrianovHeckeOp_eq_spinorHeckeOp]
  exact andrianovHeckeOp_comm hq.pos hr.pos ((Nat.coprime_primes hq hr).mpr hne)
    _ _ _ _ _ _ (isShearInvariant_of_isSL2Invariant hF)

private lemma elemOp_comm_klingenT1P2 {r : ℕ} (hr : 0 < r)
    (m : ℕ) (ψr : R) (E : SiegelQExp R →ₗ[R] SiegelQExp R)
    (hEA : ∀ G, IsShearInvariant G → E (scaleOp r G) = scaleOp r (E G))
    (hEB : ∀ G, IsShearInvariant G → E (divMOp r G) = divMOp r (E G))
    (hEC : ∀ G, IsShearInvariant G → E (shearDivNOp r G) = shearDivNOp r (E G))
    (hED : ∀ G, IsShearInvariant G → E (divAllOp r G) = divAllOp r (E G))
    (hEM : ∀ G, IsShearInvariant G → E (rankOneExpOp r G) = rankOneExpOp r (E G))
    {F : SiegelQExp R} (hF : IsShearInvariant F) :
    E (klingenWeightT1P2ScaledOp m ψr r F) = klingenWeightT1P2ScaledOp m ψr r (E F) := by
  simp only [klingenWeightT1P2ScaledOp, hr, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_add, map_smul]
  rw [hEA _ (divMOp_isShearInvariant hr hF), hEB _ hF,
    hEA _ (shearDivNOp_isShearInvariant r hF), hEC _ hF,
    hEM _ hF,
    hEB _ (divAllOp_isShearInvariant r hF), hED _ hF,
    hEC _ (divAllOp_isShearInvariant r hF), hED _ hF]

/-- **Commutativity of $T(q)$ and $r T_1(r^2)$** for any coprime positive integers $q, r$ on
shear-invariant expansions. -/
theorem klingenWeightHeckeOp_t1P2ScaledOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) (m : ℕ) (ψq ψr : R) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    klingenWeightHeckeOp m ψq q (klingenWeightT1P2ScaledOp m ψr r F) =
      klingenWeightT1P2ScaledOp m ψr r (klingenWeightHeckeOp m ψq q F) := by
  have hA := elemOp_comm_klingenT1P2 hr m ψr (scaleOp q)
    (fun G _ ↦ scaleOp_scaleOp_comm q r G)
    (fun G _ ↦ scaleOp_divMOp_comm hq hr hcop G)
    (fun G _ ↦ scaleOp_shearDivNOp_comm hq hr hcop G)
    (fun G _ ↦ scaleOp_divAllOp_comm hq hr hcop G)
    (fun G _ ↦ scaleOp_rankOneExpOp_comm hcop G) hF
  have hB := elemOp_comm_klingenT1P2 hr m ψr (divMOp q)
    (fun G _ ↦ (scaleOp_divMOp_comm hr hq hcop.symm G).symm)
    (fun G _ ↦ divMOp_divMOp_comm hq hr hcop G)
    (fun G h ↦ divMOp_shearDivNOp_comm hq hr hcop h)
    (fun G _ ↦ divMOp_divAllOp_comm hq hr hcop G)
    (fun G _ ↦ divMOp_rankOneExpOp_comm hr hcop G) hF
  have hC := elemOp_comm_klingenT1P2 hr m ψr (shearDivNOp q)
    (fun G _ ↦ (scaleOp_shearDivNOp_comm hr hq hcop.symm G).symm)
    (fun G h ↦ (divMOp_shearDivNOp_comm hr hq hcop.symm h).symm)
    (fun G _ ↦ shearDivNOp_shearDivNOp_comm hq hr G)
    (fun G _ ↦ shearDivNOp_divAllOp_comm hq hr hcop G)
    (fun G _ ↦ shearDivNOp_rankOneExpOp_comm hr hcop G) hF
  have hD := elemOp_comm_klingenT1P2 hr m ψr (divAllOp q)
    (fun G _ ↦ (scaleOp_divAllOp_comm hr hq hcop.symm G).symm)
    (fun G _ ↦ (divMOp_divAllOp_comm hr hq hcop.symm G).symm)
    (fun G _ ↦ (shearDivNOp_divAllOp_comm hr hq hcop.symm G).symm)
    (fun G _ ↦ divAllOp_divAllOp_comm hq hr hcop G)
    (fun G _ ↦ divAllOp_rankOneExpOp_comm hcop G) hF
  simp only [klingenWeightHeckeOp, andrianovHeckeOp, hq, ↓reduceIte, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, hA, hB, hC, hD]

/-- **Commutativity of $q T_1(q^2)$ and $r T_1(r^2)$** for any coprime positive integers $q, r$ on
shear-invariant expansions. -/
theorem klingenWeightT1P2ScaledOp_comm {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime q r) (m : ℕ) (ψq ψr : R) {F : SiegelQExp R} (hF : IsShearInvariant F) :
    klingenWeightT1P2ScaledOp m ψq q (klingenWeightT1P2ScaledOp m ψr r F) =
      klingenWeightT1P2ScaledOp m ψr r (klingenWeightT1P2ScaledOp m ψq q F) := by
  have hA : ∀ G, IsShearInvariant G →
      scaleOp q (klingenWeightT1P2ScaledOp m ψr r G) =
        klingenWeightT1P2ScaledOp m ψr r (scaleOp q G) := fun G hG ↦
    elemOp_comm_klingenT1P2 hr m ψr (scaleOp q)
      (fun X _ ↦ scaleOp_scaleOp_comm q r X)
      (fun X _ ↦ scaleOp_divMOp_comm hq hr hcop X)
      (fun X _ ↦ scaleOp_shearDivNOp_comm hq hr hcop X)
      (fun X _ ↦ scaleOp_divAllOp_comm hq hr hcop X)
      (fun X _ ↦ scaleOp_rankOneExpOp_comm hcop X) hG
  have hB : ∀ G, IsShearInvariant G →
      divMOp q (klingenWeightT1P2ScaledOp m ψr r G) =
        klingenWeightT1P2ScaledOp m ψr r (divMOp q G) := fun G hG ↦
    elemOp_comm_klingenT1P2 hr m ψr (divMOp q)
      (fun X _ ↦ (scaleOp_divMOp_comm hr hq hcop.symm X).symm)
      (fun X _ ↦ divMOp_divMOp_comm hq hr hcop X)
      (fun X h ↦ divMOp_shearDivNOp_comm hq hr hcop h)
      (fun X _ ↦ divMOp_divAllOp_comm hq hr hcop X)
      (fun X _ ↦ divMOp_rankOneExpOp_comm hr hcop X) hG
  have hC : ∀ G, IsShearInvariant G →
      shearDivNOp q (klingenWeightT1P2ScaledOp m ψr r G) =
        klingenWeightT1P2ScaledOp m ψr r (shearDivNOp q G) := fun G hG ↦
    elemOp_comm_klingenT1P2 hr m ψr (shearDivNOp q)
      (fun X _ ↦ (scaleOp_shearDivNOp_comm hr hq hcop.symm X).symm)
      (fun X h ↦ (divMOp_shearDivNOp_comm hr hq hcop.symm h).symm)
      (fun X _ ↦ shearDivNOp_shearDivNOp_comm hq hr X)
      (fun X _ ↦ shearDivNOp_divAllOp_comm hq hr hcop X)
      (fun X _ ↦ shearDivNOp_rankOneExpOp_comm hr hcop X) hG
  have hD : ∀ G, IsShearInvariant G →
      divAllOp q (klingenWeightT1P2ScaledOp m ψr r G) =
        klingenWeightT1P2ScaledOp m ψr r (divAllOp q G) := fun G hG ↦
    elemOp_comm_klingenT1P2 hr m ψr (divAllOp q)
      (fun X _ ↦ (scaleOp_divAllOp_comm hr hq hcop.symm X).symm)
      (fun X _ ↦ (divMOp_divAllOp_comm hr hq hcop.symm X).symm)
      (fun X _ ↦ (shearDivNOp_divAllOp_comm hr hq hcop.symm X).symm)
      (fun X _ ↦ divAllOp_divAllOp_comm hq hr hcop X)
      (fun X _ ↦ divAllOp_rankOneExpOp_comm hcop X) hG
  have hM : ∀ G, IsShearInvariant G →
      rankOneExpOp q (klingenWeightT1P2ScaledOp m ψr r G) =
        klingenWeightT1P2ScaledOp m ψr r (rankOneExpOp q G) := fun G hG ↦
    elemOp_comm_klingenT1P2 hr m ψr (rankOneExpOp q)
      (fun X _ ↦ (scaleOp_rankOneExpOp_comm hcop.symm X).symm)
      (fun X _ ↦ (divMOp_rankOneExpOp_comm hq hcop.symm X).symm)
      (fun X _ ↦ (shearDivNOp_rankOneExpOp_comm hq hcop.symm X).symm)
      (fun X _ ↦ (divAllOp_rankOneExpOp_comm hcop.symm X).symm)
      (fun X _ ↦ rankOneExpOp_rankOneExpOp_comm q r X) hG
  set T_r := klingenWeightT1P2ScaledOp m ψr r
  have hEq : klingenWeightT1P2ScaledOp m ψq q (T_r F) =
      T_r (klingenWeightT1P2ScaledOp m ψq q F) := by
    simp only [klingenWeightT1P2ScaledOp, hq, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_add, map_smul]
    rw [hB _ hF, hA _ (divMOp_isShearInvariant hq hF),
      hC _ hF, hA _ (shearDivNOp_isShearInvariant q hF),
      hM _ hF,
      hD _ hF, hB _ (divAllOp_isShearInvariant q hF),
      hC _ (divAllOp_isShearInvariant q hF)]
  exact hEq


/-- Central scalar operator $R(q)$ of weight $(2m + 2, 3)$ and character value $\psi_q$ acting on
`SiegelQExp R` as multiplication by $q^{2m} \psi_q$ (corresponding to $q \cdot R(q)$ without
denominators for $m = 0$). -/
@[expose]
def klingenWeightROp (m : ℕ) (ψq : R) (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R :=
  ((q : R) ^ (2 * m) * ψq) • LinearMap.id

/-- The central operator `klingenWeightROp` preserves parabolic shear invariance. -/
theorem klingenWeightROp_isShearInvariant (m : ℕ) (ψq : R) (q : ℕ) {F : SiegelQExp R}
    (hF : IsShearInvariant F) : IsShearInvariant (klingenWeightROp m ψq q F) := fun k T ↦ by
  simp only [klingenWeightROp, LinearMap.smul_apply, LinearMap.id_apply, SiegelQExp.coeff_smul,
    hF k T]

/-- The central operator `klingenWeightROp` commutes with every $R$-linear endomorphism of
`SiegelQExp R`. -/
theorem klingenWeightROp_comm_linearMap (m : ℕ) (ψq : R) (q : ℕ)
    (T : SiegelQExp R →ₗ[R] SiegelQExp R) (F : SiegelQExp R) :
    klingenWeightROp m ψq q (T F) = T (klingenWeightROp m ψq q F) := by
  simp [klingenWeightROp]

end HeckeOperators

/-- The $R$-submodule of parabolic shear-invariant Siegel $q$-expansions in `SiegelQExp R`. -/
@[expose]
def shearInvariantSubmodule (R : Type*) [CommRing R] : Submodule R (SiegelQExp R) where
  carrier := {F | IsShearInvariant F}
  add_mem' {F G} hF hG k T := by simp only [SiegelQExp.coeff_add, hF k T, hG k T]
  zero_mem' _ _ := rfl
  smul_mem' c {F} hF k T := by simp only [SiegelQExp.coeff_smul, hF k T]

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovHeckeAction
