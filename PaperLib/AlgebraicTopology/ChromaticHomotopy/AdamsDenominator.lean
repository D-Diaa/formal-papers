module

public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import Mathlib.Algebra.DualNumber
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Adams Denominators, Kummer Integrality, and the Image of $J$

This module develops Adams eigen-subgroups and difference endomorphisms on pre-$\lambda$-rings and
Adams $\lambda$-rings, constructs the sphere-tangent Adams $\lambda$-ring on `DualNumber ℤ`
($K^0(S^2)$), proves prime-local and global greatest-common-divisor valuation formulas for
$m^{2k} - 1$, and establishes Adams--Kummer $p$-integrality of $(m^{2k} - 1) B_{2k} / (2k)$ and
Adams's unconditional denominator identity $\mathrm{den}(B_{2k} / (4k)) = M_k$:

1. **Adams eigen-subgroups, difference operators, and the sphere-tangent $K^0(S^2)$ model**:
   `PreLambdaRing.adamsEigenAddSubgroup` ($E_w^\psi(R)$) and `PreLambdaRing.adamsDiffAddHom`
   ($\Delta_{m, w}^\psi = \psi^m - m^w \mathrm{id}$) satisfy $1 \in E_0^\psi(R)$,
   $E_u^\psi(R) \cdot E_v^\psi(R) \subseteq E_{u + v}^\psi(R)$,
   $E_w^\psi(R) = \bigcap_{m \ge 1} \ker(\Delta_{m, w}^\psi)$, and
   $\Delta_{m, w}^\psi \circ \Delta_{\ell, w}^\psi = \Delta_{\ell, w}^\psi \circ \Delta_{m, w}^\psi$
   in any `IsAdamsLambdaRing`. `SphereTangentK0` (ring-isomorphic to `DualNumber ℤ`) carries
   $\lambda_t(a + b\varepsilon) = (1 + t)^a \bigl(1 + \frac{t}{1 + t} b\varepsilon\bigr)$, forming a
   nontrivial `IsAdamsLambdaRing` with $\psi^m(a + b\varepsilon) = a + m b\varepsilon$ ($m \ge 1$),
   $E_0^\psi = \mathbb{Z} \cdot 1$, $E_1^\psi = \mathbb{Z} \cdot \varepsilon \ne \{0\}$, and
   $E_w^\psi = \{0\}$ for $w \ge 2$.
2. **Prime-local Adams $J$-exponents and Hensel--Euler divisibility**:
   `AlgebraicTopology.adamsLocalExp` ($e_p(k)$) and `AlgebraicTopology.adamsDenom` ($M_k$) satisfy
   $e_p(k) \le v_p(m^{2k} - 1)$ for $k \ge 1$ and $m \ge 2$ coprime to $p$, attain equality at
   $m = 5$ ($p = 2$) and lifted cyclic generators ($p > 2$), and divide $m^{2k} - 1$ globally when
   $\gcd(m, M_k) = 1$.
3. **Adams--Kummer $p$-integrality and Bernoulli denominators**:
   modular permutation of $\{0, \dots, p^r - 1\}$, Faulhaber's formula, and von Staudt--Clausen
   yield $p$-integrality of $(m^{2k} - 1) B_{2k} / (2k)$ for $\gcd(m, p) = 1$, $p$-integrality of
   $B_{2k} / (2k)$ and $B_{2k} / (4k)$ for primes with $(p - 1) \nmid 2k$,
   $v_p(\mathrm{den}(B_{2k} / (4k))) = e_p(k)$, $\mathrm{den}(B_{2k} / (4k)) = M_k$ for all
   $k \ge 1$, and $M_1 = 24$, $M_2 = 240$, $M_3 = 504$, $M_4 = 480$, $M_5 = 264$, $M_6 = 65520$.

## Main declarations

- `PreLambdaRing.adamsEigenAddSubgroup`, `PreLambdaRing.adamsDiffAddHom`,
  `PreLambdaRing.one_mem_adamsEigenAddSubgroup_zero`, `PreLambdaRing.mul_mem_adamsEigenAddSubgroup`,
  `PreLambdaRing.adamsEigenAddSubgroup_eq_iInf_ker`, `PreLambdaRing.adamsDiffAddHom_comp_comm`
- `AlgebraicTopology.SphereTangentK0`, `AlgebraicTopology.SphereTangentK0.toDualNumber`,
  `AlgebraicTopology.SphereTangentK0.eps`, `AlgebraicTopology.SphereTangentK0.instPreLambdaRing`,
  `AlgebraicTopology.SphereTangentK0.instIsAdamsLambdaRing`,
  `AlgebraicTopology.SphereTangentK0.adamsOp_apply`,
  `AlgebraicTopology.SphereTangentK0.adamsEigenAddSubgroup_zero`,
  `AlgebraicTopology.SphereTangentK0.adamsEigenAddSubgroup_one`,
  `AlgebraicTopology.SphereTangentK0.adamsEigenAddSubgroup_eq_bot_of_two_le`
- `AlgebraicTopology.adamsLocalExp`, `AlgebraicTopology.adamsDenom`,
  `AlgebraicTopology.padicValNat_adamsDenom`,
  `AlgebraicTopology.adamsLocalExp_le_padicValNat_pow_sub_one`,
  `AlgebraicTopology.pow_adamsLocalExp_dvd_pow_sub_one`,
  `AlgebraicTopology.int_pow_adamsLocalExp_dvd_pow_sub_one`,
  `AlgebraicTopology.exists_coprime_padicValNat_pow_sub_one_eq_adamsLocalExp`,
  `AlgebraicTopology.adamsDenom_dvd_pow_sub_one`, `AlgebraicTopology.int_adamsDenom_dvd_pow_sub_one`
- `AlgebraicTopology.not_dvd_den_pow_sub_one_mul_bernoulli_div_two_mul`,
  `AlgebraicTopology.not_dvd_den_bernoulli_div_two_mul_of_not_dvd`,
  `AlgebraicTopology.not_dvd_den_bernoulli_div_four_mul_of_odd_of_not_dvd`,
  `AlgebraicTopology.padicValNat_den_bernoulli_div_four_mul`,
  `AlgebraicTopology.den_bernoulli_div_four_mul_eq_adamsDenom`,
  `AlgebraicTopology.adamsDenom_one`, `AlgebraicTopology.adamsDenom_two`,
  `AlgebraicTopology.adamsDenom_three`, `AlgebraicTopology.adamsDenom_four`,
  `AlgebraicTopology.adamsDenom_five`, `AlgebraicTopology.adamsDenom_six`
-/

public section

namespace PreLambdaRing

section PreLambdaCalculus

variable (R : Type*) [CommRing R] [PreLambdaRing R]

/-- The weight-$w$ Adams eigen-subgroup
$E_w^\psi(R) = \{x \in R : \forall m \ge 1, \psi^m(x) = m^w x\}$ of a pre-$\lambda$-ring $R$. -/
def adamsEigenAddSubgroup (w : ℕ) : AddSubgroup R where
  carrier := {x : R | ∀ m : ℕ, 1 ≤ m → adamsOp m x = (m : R) ^ w * x}
  zero_mem' m _ := by rw [adamsOp_zero_right, mul_zero]
  add_mem' {x y} hx hy m hm := by rw [adamsOp_add, hx m hm, hy m hm, mul_add]
  neg_mem' {x} hx m hm := by rw [adamsOp_neg, hx m hm, mul_neg]

/-- Unfolding lemma for the carrier of `PreLambdaRing.adamsEigenAddSubgroup`. -/
theorem adamsEigenAddSubgroup_def (w : ℕ) :
    (adamsEigenAddSubgroup R w : Set R) =
      {x : R | ∀ m : ℕ, 1 ≤ m → adamsOp m x = (m : R) ^ w * x} := (rfl)

variable {R} in
/-- Membership criterion for the weight-$w$ Adams eigen-subgroup $E_w^\psi(R)$. -/
@[grind =]
theorem mem_adamsEigenAddSubgroup_iff {w : ℕ} {x : R} :
    x ∈ adamsEigenAddSubgroup R w ↔ ∀ m : ℕ, 1 ≤ m → adamsOp m x = (m : R) ^ w * x := Iff.rfl

/-- The weight-$w$ Adams difference endomorphism $\Delta_{m, w}^\psi : R \to+ R$ sending
$x \mapsto \psi^m(x) - m^w x$. -/
noncomputable def adamsDiffAddHom (m w : ℕ) : R →+ R where
  toFun x := adamsOp m x - (m : R) ^ w * x
  map_zero' := by rw [adamsOp_zero_right, mul_zero, sub_zero]
  map_add' x y := by rw [adamsOp_add, mul_add]; ring

/-- Unfolding lemma for `PreLambdaRing.adamsDiffAddHom`. -/
theorem adamsDiffAddHom_def (m w : ℕ) :
    (adamsDiffAddHom R m w : R → R) = fun x ↦ adamsOp m x - (m : R) ^ w * x := (rfl)

variable {R} in
/-- Evaluation formula $\Delta_{m, w}^\psi(x) = \psi^m(x) - m^w x$ for
`PreLambdaRing.adamsDiffAddHom`. -/
@[simp, grind =]
theorem adamsDiffAddHom_apply (m w : ℕ) (x : R) :
    adamsDiffAddHom R m w x = adamsOp m x - (m : R) ^ w * x := (rfl)

/-- The weight-$w$ Adams eigen-subgroup is the intersection of $\ker(\Delta_{m, w}^\psi)$ over
$m \ge 1$. -/
theorem adamsEigenAddSubgroup_eq_iInf_ker (w : ℕ) :
    adamsEigenAddSubgroup R w = ⨅ (m : ℕ) (_ : 1 ≤ m), (adamsDiffAddHom R m w).ker := by
  ext x; simp [mem_adamsEigenAddSubgroup_iff, AddSubgroup.mem_iInf, sub_eq_zero]

end PreLambdaCalculus

section AdamsEigenCalculus

variable {R : Type*} [CommRing R] [PreLambdaRing R] [IsAdamsLambdaRing R]

/-- In an Adams $\lambda$-ring, the multiplicative identity lies in $E_0^\psi(R)$. -/
theorem one_mem_adamsEigenAddSubgroup_zero : (1 : R) ∈ adamsEigenAddSubgroup R 0 := by
  rw [mem_adamsEigenAddSubgroup_iff]; intro m hm; rw [adamsOp_one_right hm, pow_zero, one_mul]

/-- Multiplicative grading of Adams eigen-subgroups: $x \in E_u^\psi(R)$ and $y \in E_v^\psi(R)$
imply $x y \in E_{u + v}^\psi(R)$. -/
theorem mul_mem_adamsEigenAddSubgroup {u v : ℕ} {x y : R}
    (hx : x ∈ adamsEigenAddSubgroup R u) (hy : y ∈ adamsEigenAddSubgroup R v) :
    x * y ∈ adamsEigenAddSubgroup R (u + v) := by
  rw [mem_adamsEigenAddSubgroup_iff] at hx hy ⊢
  intro m hm; rw [adamsOp_mul hm, hx m hm, hy m hm, pow_add]; ring

private lemma adamsOp_natCast_pow_mul {m l w : ℕ} (hm : 1 ≤ m) (z : R) :
    adamsOp m ((l : R) ^ w * z) = (l : R) ^ w * adamsOp m z := by
  rw [adamsOp_mul hm, ← adamsRingHom_apply hm, map_pow, map_natCast]

variable (R) in
/-- In an Adams $\lambda$-ring, $\Delta_{m, w}^\psi$ and $\Delta_{\ell, w}^\psi$ commute for all
$m, \ell \ge 1$ and $w \in \mathbb{N}$. -/
theorem adamsDiffAddHom_comp_comm {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) (w : ℕ) :
    (adamsDiffAddHom R m w).comp (adamsDiffAddHom R l w) =
      (adamsDiffAddHom R l w).comp (adamsDiffAddHom R m w) := by
  ext x
  simp only [AddMonoidHom.comp_apply, adamsDiffAddHom_apply, adamsOp_sub, adamsOp_comp hm hl,
    adamsOp_comp hl hm, Nat.mul_comm m l, adamsOp_natCast_pow_mul hm, adamsOp_natCast_pow_mul hl]
  ring

end AdamsEigenCalculus

end PreLambdaRing

namespace AlgebraicTopology

/-! ### Sphere-Tangent Adams λ-Ring Model $K^0(S^2)$ -/

/-- Type carrier of $K^0(S^2) \cong \mathbb{Z}[\varepsilon]/(\varepsilon^2)$, modeled on
`DualNumber ℤ` with $\lambda_t(a + b\varepsilon) = (1 + t)^a (1 + \frac{t}{1 + t} b\varepsilon)$. -/
@[expose] def SphereTangentK0 : Type := DualNumber ℤ

namespace SphereTangentK0

/-- Commutative ring structure on `SphereTangentK0` inherited from `DualNumber ℤ`. -/
instance instCommRing : CommRing SphereTangentK0 := inferInstanceAs (CommRing (DualNumber ℤ))

/-- `SphereTangentK0` is a nontrivial commutative ring. -/
instance instNontrivial : Nontrivial SphereTangentK0 := inferInstanceAs (Nontrivial (DualNumber ℤ))

/-- Canonical ring isomorphism identifying `SphereTangentK0` with `DualNumber ℤ`. -/
@[expose] def toDualNumber : SphereTangentK0 ≃+* DualNumber ℤ := RingEquiv.refl (DualNumber ℤ)

/-- Left-inverse identity for `SphereTangentK0.toDualNumber`. -/
@[grind =]
theorem toDualNumber_symm_apply_apply (x : SphereTangentK0) :
    toDualNumber.symm (toDualNumber x) = x := (rfl)

/-- Right-inverse identity for `SphereTangentK0.toDualNumber`. -/
@[grind =]
theorem toDualNumber_apply_symm_apply (y : DualNumber ℤ) :
    toDualNumber (toDualNumber.symm y) = y := (rfl)

/-- The reduced Hopf generator $\varepsilon \in K^0(S^2)$ satisfying $\varepsilon^2 = 0$. -/
def eps : SphereTangentK0 := toDualNumber.symm DualNumber.eps

/-- Unfolding lemma for `SphereTangentK0.eps`. -/
theorem eps_def : eps = toDualNumber.symm DualNumber.eps := (rfl)

/-- The isomorphism `SphereTangentK0.toDualNumber` maps `eps` to `DualNumber.eps`. -/
@[simp, grind =] theorem toDualNumber_eps : toDualNumber eps = DualNumber.eps := (rfl)

/-- The degree-$0$ coordinate of `SphereTangentK0.eps` in `DualNumber ℤ` is `0`. -/
@[grind =] theorem fst_toDualNumber_eps : (toDualNumber eps).fst = 0 := (rfl)

/-- The $\varepsilon$-coordinate of `SphereTangentK0.eps` in `DualNumber ℤ` is `1`. -/
@[grind =] theorem snd_toDualNumber_eps : (toDualNumber eps).snd = 1 := (rfl)

/-- The reduced Hopf generator $\varepsilon$ satisfies $\varepsilon \cdot \varepsilon = 0$. -/
@[simp, grind =]
theorem eps_mul_eps : eps * eps = 0 :=
  toDualNumber.injective (by rw [map_mul, map_zero, toDualNumber_eps, DualNumber.eps_mul_eps])

/-- The reduced Hopf generator $\varepsilon$ satisfies $\varepsilon^2 = 0$. -/
@[simp, grind =] theorem eps_sq : eps ^ 2 = 0 := by rw [sq, eps_mul_eps]

/-- The reduced Hopf generator $\varepsilon$ is nonzero in `SphereTangentK0`. -/
theorem eps_ne_zero : eps ≠ 0 := fun h ↦ by
  have hs := congrArg (fun z ↦ (toDualNumber z).snd) h; simp at hs

/-- Coordinate decomposition $x = a + b\varepsilon$ for every $x \in \mathrm{SphereTangentK0}$. -/
theorem eq_fst_add_snd_mul_eps (x : SphereTangentK0) :
    x = ((toDualNumber x).fst : SphereTangentK0) + ((toDualNumber x).snd : SphereTangentK0) * eps :=
  toDualNumber.injective (by ext <;> simp)

/-- The formal line-bundle unit $1 + t \in (\mathbb{Z}[\varepsilon][[t]])^\times$. -/
noncomputable def lineUnit : (PowerSeries (DualNumber ℤ))ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp)
  inv_val := PowerSeries.invOfUnit_mul (1 + PowerSeries.X) 1 (by simp)

/-- The underlying power series of `SphereTangentK0.lineUnit` is $1 + t$. -/
@[simp, grind =]
theorem val_lineUnit : (lineUnit : PowerSeries (DualNumber ℤ)) = 1 + PowerSeries.X := (rfl)

private def epsTail (b : ℤ) : PowerSeries (DualNumber ℤ) :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else (-1 : DualNumber ℤ) ^ (n - 1) * ((b : DualNumber ℤ) * DualNumber.eps)

private lemma epsTail_mul (b₁ b₂ : ℤ) : epsTail b₁ * epsTail b₂ = 0 := by
  apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  simp only [epsTail, PowerSeries.coeff_mk]; split_ifs
  · simp
  · simp
  · simp
  · calc ((-1 : DualNumber ℤ) ^ (p.1 - 1) * ((b₁ : DualNumber ℤ) * DualNumber.eps)) *
        ((-1 : DualNumber ℤ) ^ (p.2 - 1) * ((b₂ : DualNumber ℤ) * DualNumber.eps))
        = (-1 : DualNumber ℤ) ^ (p.1 - 1) * (-1 : DualNumber ℤ) ^ (p.2 - 1) *
            (b₁ : DualNumber ℤ) * (b₂ : DualNumber ℤ) * (DualNumber.eps * DualNumber.eps) := by ring
      _ = 0 := by rw [DualNumber.eps_mul_eps, mul_zero]

/-- Infinitesimal Hopf series $1 + \frac{t}{1 + t} b\varepsilon$ over $\mathbb{Z}[\varepsilon]$. -/
noncomputable def epsSeries (b : ℤ) : PowerSeries (DualNumber ℤ) :=
  1 + PowerSeries.mk fun n ↦
    if n = 0 then 0 else (-1 : DualNumber ℤ) ^ (n - 1) * ((b : DualNumber ℤ) * DualNumber.eps)

/-- Unfolding lemma for `SphereTangentK0.epsSeries`. -/
theorem epsSeries_def (b : ℤ) :
    epsSeries b = 1 + PowerSeries.mk fun n ↦
      if n = 0 then 0 else (-1 : DualNumber ℤ) ^ (n - 1) * ((b : DualNumber ℤ) * DualNumber.eps) :=
  (rfl)

/-- The constant term of `SphereTangentK0.epsSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_epsSeries (b : ℤ) : PowerSeries.constantCoeff (epsSeries b) = 1 := by
  simp [epsSeries_def]

private lemma epsSeries_mul (b₁ b₂ : ℤ) :
    epsSeries b₁ * epsSeries b₂ = epsSeries (b₁ + b₂) := by
  have h1 : epsSeries b₁ * epsSeries b₂ =
      1 + epsTail b₁ + epsTail b₂ + epsTail b₁ * epsTail b₂ := by
    change (1 + epsTail b₁) * (1 + epsTail b₂) = _; ring
  rw [h1, epsTail_mul, add_zero]; apply PowerSeries.ext; intro n
  change PowerSeries.coeff n (1 + epsTail b₁ + epsTail b₂) =
    PowerSeries.coeff n (1 + epsTail (b₁ + b₂))
  simp only [epsTail, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk, Int.cast_add]
  split_ifs <;> ring

private lemma constantCoeff_lineUnit_zpow (a : ℤ) :
    PowerSeries.constantCoeff ((lineUnit ^ a : (PowerSeries (DualNumber ℤ))ˣ) :
      PowerSeries (DualNumber ℤ)) = 1 := by
  let φ : (PowerSeries (DualNumber ℤ))ˣ →* (DualNumber ℤ)ˣ :=
    Units.map (PowerSeries.constantCoeff (R := DualNumber ℤ)).toMonoidHom
  have h1 : φ lineUnit = 1 := by apply Units.ext; simp [φ, lineUnit]
  exact congrArg Units.val (by rw [map_zpow, h1, one_zpow] : φ (lineUnit ^ a) = 1)

private lemma coeff_one_lineUnit_zpow (a : ℤ) :
    PowerSeries.coeff 1 ((lineUnit ^ a : (PowerSeries (DualNumber ℤ))ˣ) :
      PowerSeries (DualNumber ℤ)) = (a : DualNumber ℤ) := by
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_lineUnit,
      PowerSeries.coeff_one_pow]
    simp
  | negSucc n =>
    have hmul : (1 + PowerSeries.X) ^ (n + 1) *
        ((lineUnit ^ Int.negSucc n : (PowerSeries (DualNumber ℤ))ˣ) :
          PowerSeries (DualNumber ℤ)) = 1 := by
      rw [← val_lineUnit, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
        ← zpow_add, show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Units.val_one]
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, constantCoeff_lineUnit_zpow,
      map_pow] at hc
    simp only [map_add, map_one, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte,
      PowerSeries.coeff_X, zero_add, mul_one, PowerSeries.constantCoeff_X, add_zero, one_pow] at hc
    rw [Int.cast_negSucc]
    exact eq_neg_of_add_eq_zero_right hc

/-- Pre-$\lambda$-ring structure on `SphereTangentK0` given by
$\lambda_t(a + b\varepsilon) = (1 + t)^a (1 + \sum_{n \ge 1} (-1)^{n - 1} b\varepsilon t^n)$. -/
noncomputable instance instPreLambdaRing : PreLambdaRing SphereTangentK0 where
  lambda n x := toDualNumber.symm (PowerSeries.coeff n
    (((lineUnit ^ (toDualNumber x).fst : (PowerSeries (DualNumber ℤ))ˣ) :
      PowerSeries (DualNumber ℤ)) * epsSeries (toDualNumber x).snd))
  lambda_zero x := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_lineUnit_zpow,
      constantCoeff_epsSeries, mul_one, map_one]
  lambda_one x := by
    rw [PowerSeries.coeff_one_mul, constantCoeff_epsSeries, constantCoeff_lineUnit_zpow,
      mul_one, mul_one, coeff_one_lineUnit_zpow,
      show PowerSeries.coeff 1 (epsSeries (toDualNumber x).snd) =
        ((toDualNumber x).snd : DualNumber ℤ) * DualNumber.eps by simp [epsSeries],
      show ((toDualNumber x).fst : DualNumber ℤ) +
        ((toDualNumber x).snd : DualNumber ℤ) * DualNumber.eps = toDualNumber x by ext <;> simp,
      RingEquiv.symm_apply_apply]
  lambda_add n x y := by
    rw [show (((lineUnit ^ (toDualNumber (x + y)).fst : (PowerSeries (DualNumber ℤ))ˣ) :
        PowerSeries (DualNumber ℤ)) * epsSeries (toDualNumber (x + y)).snd) =
        (((lineUnit ^ (toDualNumber x).fst : (PowerSeries (DualNumber ℤ))ˣ) :
        PowerSeries (DualNumber ℤ)) * epsSeries (toDualNumber x).snd) *
        (((lineUnit ^ (toDualNumber y).fst : (PowerSeries (DualNumber ℤ))ˣ) :
        PowerSeries (DualNumber ℤ)) * epsSeries (toDualNumber y).snd) by
      rw [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, zpow_add, Units.val_mul,
        ← epsSeries_mul]; ring, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ map_mul toDualNumber.symm _ _

/-- Explicit generating series formula
$\lambda_t(a + b\varepsilon) = (1 + t)^a \bigl(1 + \frac{t}{1 + t} b\varepsilon\bigr)$ in
`PowerSeries (DualNumber ℤ)`. -/
theorem map_toDualNumber_lambdaSeries (a b : ℤ) :
    PowerSeries.map (toDualNumber : SphereTangentK0 →+* DualNumber ℤ)
      (PreLambdaRing.lambdaSeries ((a : SphereTangentK0) + (b : SphereTangentK0) * eps)) =
      ((lineUnit ^ a : (PowerSeries (DualNumber ℤ))ˣ) : PowerSeries (DualNumber ℤ)) *
        epsSeries b := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, PreLambdaRing.coeff_lambdaSeries]
  change toDualNumber (toDualNumber.symm _) = _
  rw [toDualNumber_apply_symm_apply,
    show (toDualNumber ((a : SphereTangentK0) + (b : SphereTangentK0) * eps)).fst = a by simp,
    show (toDualNumber ((a : SphereTangentK0) + (b : SphereTangentK0) * eps)).snd = b by simp]

private lemma lambda_one_eq_zero_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    PreLambdaRing.lambda k (1 : SphereTangentK0) = 0 := by
  change toDualNumber.symm _ = 0
  have he0 : epsSeries 0 = 1 := by apply PowerSeries.ext; intro n; simp [epsSeries]
  rw [show (toDualNumber 1).fst = 1 from rfl, show (toDualNumber 1).snd = 0 from rfl,
    zpow_one, he0, mul_one]
  change toDualNumber.symm (PowerSeries.coeff k (1 + PowerSeries.X)) = 0
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero, map_zero]

private lemma lambda_eps_of_pos {r : ℕ} (hr : 1 ≤ r) :
    PreLambdaRing.lambda r eps = (-1 : SphereTangentK0) ^ (r - 1) * eps := by
  change toDualNumber.symm _ = _
  rw [fst_toDualNumber_eps, snd_toDualNumber_eps, zpow_zero, Units.val_one, one_mul]
  simp only [epsSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk,
    ite_eq_right (show r ≠ 0 by omega), zero_add, Int.cast_one, one_mul, map_mul, map_pow,
    map_neg, map_one]; rfl

/-- On `SphereTangentK0`, $\psi^m(\varepsilon) = m\varepsilon$ for every $m \ge 1$. -/
theorem adamsOp_eps {m : ℕ} (hm : 1 ≤ m) :
    PreLambdaRing.adamsOp m eps = (m : SphereTangentK0) * eps := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp
    · rw [PreLambdaRing.adamsOp_succ_eq (k + 1) eps, lambda_eps_of_pos (by omega)]
      have hsum : ∑ j ∈ Finset.range (k + 1),
          (-1 : SphereTangentK0) ^ (k + 1 - j) * PreLambdaRing.lambda (k + 1 - j) eps *
            PreLambdaRing.adamsOp (j + 1) eps = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          rw [lambda_eps_of_pos (by omega), ih j hj' (by omega)]
          calc (-1 : SphereTangentK0) ^ (k + 1 - j) * ((-1) ^ (k + 1 - j - 1) * eps) *
                ((j + 1 : ℕ) * eps)
              = (-1 : SphereTangentK0) ^ (k + 1 - j) * (-1) ^ (k + 1 - j - 1) *
                  (j + 1 : ℕ) * (eps * eps) := by ring
            _ = 0 := by rw [eps_mul_eps, mul_zero]
      rw [hsum, sub_zero, show k + 1 + 1 - 1 = k + 1 by omega]
      have hsign : (-1 : SphereTangentK0) ^ (k + 1) * (-1 : SphereTangentK0) ^ (k + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : SphereTangentK0) ^ (k + 1) * ((k + 1 + 1 : ℕ) : SphereTangentK0) *
            ((-1 : SphereTangentK0) ^ (k + 1) * eps)
          = ((-1 : SphereTangentK0) ^ (k + 1) * (-1 : SphereTangentK0) ^ (k + 1)) *
              ((k + 1 + 1 : ℕ) : SphereTangentK0) * eps := by ring
        _ = ((k + 1 + 1 : ℕ) : SphereTangentK0) * eps := by rw [hsign, one_mul]

private lemma adamsOp_intCast {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    PreLambdaRing.adamsOp m (a : SphereTangentK0) = (a : SphereTangentK0) := by
  have h1 : PreLambdaRing.adamsOp m (1 : SphereTangentK0) = 1 :=
    (PreLambdaRing.adamsOp_eq_pow_of_lambda_eq_zero lambda_one_eq_zero_of_two_le hm).trans
      (one_pow m)
  simpa [zsmul_one, h1] using map_zsmul (PreLambdaRing.adamsAddHom (R := SphereTangentK0) m) a 1

/-- Explicit formula $\psi^m(a + b\varepsilon) = a + m b\varepsilon$ ($m \ge 1$) on
`SphereTangentK0`. -/
theorem adamsOp_apply {m : ℕ} (hm : 1 ≤ m) (a b : ℤ) :
    PreLambdaRing.adamsOp m ((a : SphereTangentK0) + (b : SphereTangentK0) * eps) =
      (a : SphereTangentK0) + ((m : ℤ) * b : ℤ) * eps := by
  rw [PreLambdaRing.adamsOp_add, adamsOp_intCast hm, show (b : SphereTangentK0) * eps = b • eps by
      rw [zsmul_eq_mul], ← PreLambdaRing.adamsAddHom_apply, map_zsmul,
    PreLambdaRing.adamsAddHom_apply, adamsOp_eps hm, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

/-- `SphereTangentK0` ($K^0(S^2)$) is an Adams $\lambda$-ring. -/
instance instIsAdamsLambdaRing : IsAdamsLambdaRing SphereTangentK0 where
  adamsOp_one_right {n} hn := by simpa using adamsOp_intCast hn 1
  adamsOp_mul {n} hn x y := by
    rw [eq_fst_add_snd_mul_eps x, eq_fst_add_snd_mul_eps y]
    set a₁ := (toDualNumber x).fst; set b₁ := (toDualNumber x).snd
    set a₂ := (toDualNumber y).fst; set b₂ := (toDualNumber y).snd
    have hxy : ((a₁ : SphereTangentK0) + (b₁ : SphereTangentK0) * eps) *
        ((a₂ : SphereTangentK0) + (b₂ : SphereTangentK0) * eps) =
        ((a₁ * a₂ : ℤ) : SphereTangentK0) + ((a₁ * b₂ + b₁ * a₂ : ℤ) : SphereTangentK0) * eps := by
      push_cast
      calc ((a₁ : SphereTangentK0) + b₁ * eps) * (a₂ + b₂ * eps)
          = a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * eps + b₁ * b₂ * (eps * eps) := by ring
        _ = a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * eps := by rw [eps_mul_eps, mul_zero, add_zero]
    rw [hxy, adamsOp_apply hn, adamsOp_apply hn, adamsOp_apply hn]; push_cast
    calc (a₁ : SphereTangentK0) * a₂ + n * (a₁ * b₂ + b₁ * a₂) * eps
        = (a₁ + n * b₁ * eps) * (a₂ + n * b₂ * eps) - n * n * b₁ * b₂ * (eps * eps) := by ring
      _ = (a₁ + n * b₁ * eps) * (a₂ + n * b₂ * eps) := by rw [eps_mul_eps, mul_zero, sub_zero]
  adamsOp_comp {m n} hm hn x := by
    rw [eq_fst_add_snd_mul_eps x, adamsOp_apply hn, adamsOp_apply hm,
      adamsOp_apply (Nat.mul_pos hm hn)]; push_cast; ring

/-- Weight-$0$ Adams eigen-subgroup classification $E_0^\psi(K^0(S^2)) = \mathbb{Z} \cdot 1$. -/
theorem adamsEigenAddSubgroup_zero :
    PreLambdaRing.adamsEigenAddSubgroup SphereTangentK0 0 = AddSubgroup.zmultiples 1 := by
  ext x; rw [PreLambdaRing.mem_adamsEigenAddSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h2 := hx 2 (by omega)
    have hx_eq := eq_fst_add_snd_mul_eps x
    set a := (toDualNumber x).fst; set b := (toDualNumber x).snd
    rw [hx_eq, adamsOp_apply (by omega), pow_zero, one_mul] at h2
    have hs : 2 * b = b := by
      simpa [-Nat.cast_ofNat, -Int.cast_ofNat] using congrArg (fun z ↦ (toDualNumber z).snd) h2
    exact ⟨a, by rw [zsmul_one, hx_eq, show b = 0 by omega, Int.cast_zero, zero_mul, add_zero]⟩
  · rintro ⟨k, rfl⟩ m hm; rw [zsmul_one, adamsOp_intCast hm, pow_zero, one_mul]

/-- Weight-$1$ Adams eigen-subgroup classification
$E_1^\psi(K^0(S^2)) = \mathbb{Z} \cdot \varepsilon$. -/
theorem adamsEigenAddSubgroup_one :
    PreLambdaRing.adamsEigenAddSubgroup SphereTangentK0 1 = AddSubgroup.zmultiples eps := by
  ext x; rw [PreLambdaRing.mem_adamsEigenAddSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h2 := hx 2 (by omega)
    have hx_eq := eq_fst_add_snd_mul_eps x
    set a := (toDualNumber x).fst; set b := (toDualNumber x).snd
    rw [hx_eq, adamsOp_apply (by omega)] at h2
    have hf : a = 2 * a := by
      simpa [-Nat.cast_ofNat] using congrArg (fun z ↦ (toDualNumber z).fst) h2
    exact ⟨b, by rw [zsmul_eq_mul, hx_eq, show a = 0 by omega, Int.cast_zero, zero_add]⟩
  · rintro ⟨k, rfl⟩ m hm
    rw [show k • eps = (0 : ℤ) + (k : SphereTangentK0) * eps by simp [zsmul_eq_mul],
      adamsOp_apply hm, pow_one]; push_cast; ring

/-- The weight-$1$ Adams eigen-subgroup $E_1^\psi(K^0(S^2))$ is nontrivial. -/
theorem adamsEigenAddSubgroup_one_ne_bot :
    PreLambdaRing.adamsEigenAddSubgroup SphereTangentK0 1 ≠ ⊥ := by
  rw [adamsEigenAddSubgroup_one]; intro h
  exact eps_ne_zero (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_zmultiples eps))

/-- Higher-weight vanishing $E_w^\psi(K^0(S^2)) = \{0\}$ for all $w \ge 2$. -/
theorem adamsEigenAddSubgroup_eq_bot_of_two_le {w : ℕ} (hw : 2 ≤ w) :
    PreLambdaRing.adamsEigenAddSubgroup SphereTangentK0 w = ⊥ := by
  ext x; rw [PreLambdaRing.mem_adamsEigenAddSubgroup_iff, AddSubgroup.mem_bot]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h2 := hx 2 (by omega)
    have hx_eq := eq_fst_add_snd_mul_eps x
    set a := (toDualNumber x).fst; set b := (toDualNumber x).snd
    rw [hx_eq, adamsOp_apply (by omega)] at h2
    have hf : a = (2 : ℤ) ^ w * a := by
      simpa [-Nat.cast_ofNat] using congrArg (fun z ↦ (toDualNumber z).fst) h2
    have hs : 2 * b = (2 : ℤ) ^ w * b := by
      simpa [-Nat.cast_ofNat, -Int.cast_ofNat] using congrArg (fun z ↦ (toDualNumber z).snd) h2
    have hpow : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    have h2w : (4 : ℤ) ≤ (2 : ℤ) ^ w := by exact_mod_cast hpow
    rw [hx_eq, show a = 0 by nlinarith, show b = 0 by nlinarith]; simp
  · rintro rfl m _; rw [PreLambdaRing.adamsOp_zero_right, mul_zero]

end SphereTangentK0

/-! ### Prime-Local Adams Exponents and Global Adams Denominators -/

section AdamsDenominators

/-- The local Adams $J$-exponent $e_p(k)$ at $p, k \in \mathbb{N}$: $0$ if $k = 0$,
$2 + v_2(2k)$ if $p = 2$ and $k \ge 1$, $1 + v_p(2k)$ if $p$ is an odd prime with
$(p - 1) \mid 2k$ and $k \ge 1$, and $0$ otherwise. -/
def adamsLocalExp (p k : ℕ) : ℕ :=
  if k = 0 then 0
  else if p = 2 then 2 + padicValNat 2 (2 * k)
  else if p.Prime ∧ (p - 1) ∣ 2 * k then 1 + padicValNat p (2 * k)
  else 0

/-- Unfolding lemma for `AlgebraicTopology.adamsLocalExp`. -/
theorem adamsLocalExp_def (p k : ℕ) :
    adamsLocalExp p k =
      if k = 0 then 0 else if p = 2 then 2 + padicValNat 2 (2 * k)
      else if p.Prime ∧ (p - 1) ∣ 2 * k then 1 + padicValNat p (2 * k) else 0 := (rfl)

/-- At $k = 0$, the local Adams $J$-exponent $e_p(0)$ vanishes. -/
@[simp, grind =] theorem adamsLocalExp_zero_right (p : ℕ) : adamsLocalExp p 0 = 0 := (rfl)

/-- At $p = 2$ and $k \ge 1$, the local Adams $J$-exponent equals $2 + v_2(2k)$. -/
@[simp, grind =]
theorem adamsLocalExp_two {k : ℕ} (hk : 1 ≤ k) :
    adamsLocalExp 2 k = 2 + padicValNat 2 (2 * k) := by
  simp [adamsLocalExp_def, show k ≠ 0 by omega]

/-- At an odd prime $p$ with $(p - 1) \mid 2k$ and $k \ge 1$, the local Adams $J$-exponent equals
$1 + v_p(2k)$. -/
@[simp, grind =]
theorem adamsLocalExp_of_odd_prime_of_dvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hdiv : (p - 1) ∣ 2 * k) : adamsLocalExp p k = 1 + padicValNat p (2 * k) := by
  simp [adamsLocalExp_def, show k ≠ 0 by omega, hp2, hp, hdiv]

/-- Whenever $(p - 1) \nmid 2k$, the local Adams $J$-exponent $e_p(k)$ vanishes. -/
@[simp, grind =]
theorem adamsLocalExp_eq_zero_of_not_dvd {p k : ℕ} (hndiv : ¬ (p - 1) ∣ 2 * k) :
    adamsLocalExp p k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · simp [adamsLocalExp_def, hk0, show p ≠ 2 by rintro rfl; exact hndiv (one_dvd _), hndiv]

/-- Whenever $p$ is not prime, the local Adams $J$-exponent $e_p(k)$ vanishes. -/
@[simp, grind =]
theorem adamsLocalExp_eq_zero_of_not_prime {p k : ℕ} (hnp : ¬ p.Prime) :
    adamsLocalExp p k = 0 := by
  simp [adamsLocalExp_def, show p ≠ 2 from fun h ↦ hnp (h ▸ Nat.prime_two), hnp]

/-- The global Adams $J$-denominator
$M_k = \prod_{p \text{ prime},\, (p - 1) \mid 2k} p^{e_p(k)}$ (with $M_0 = 1$). -/
def adamsDenom (k : ℕ) : ℕ :=
  if k = 0 then 1
  else ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2 * k),
    p ^ adamsLocalExp p k

/-- Unfolding lemma for `AlgebraicTopology.adamsDenom`. -/
theorem adamsDenom_def (k : ℕ) :
    adamsDenom k =
      if k = 0 then 1
      else ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2 * k),
        p ^ adamsLocalExp p k := (rfl)

/-- At $k = 0$, the global Adams $J$-denominator $M_0$ equals $1$. -/
@[simp, grind =] theorem adamsDenom_zero : adamsDenom 0 = 1 := (rfl)

/-- Positivity $M_k > 0$ of the global Adams denominator for every $k \in \mathbb{N}$. -/
theorem adamsDenom_pos (k : ℕ) : 0 < adamsDenom k := by
  rw [adamsDenom_def]; split_ifs
  · omega
  · exact Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.1.pos _

/-- Exact prime valuation $v_p(M_k) = e_p(k)$ for every prime $p$ and integer $k \ge 1$. -/
theorem padicValNat_adamsDenom {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p (adamsDenom k) = adamsLocalExp p k := by
  rw [adamsDenom_def, ite_eq_right (by omega), Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  set S := (Finset.range (2 * k + 2)).filter (fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * k)
  rw [Nat.factorization_prod_apply
      (fun q hq ↦ pow_ne_zero _ (Finset.mem_filter.mp hq).2.1.ne_zero),
    Finset.sum_congr rfl fun q hq ↦ by
      rw [(Finset.mem_filter.mp hq).2.1.factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  split_ifs with hpS
  · rfl
  · refine (adamsLocalExp_eq_zero_of_not_dvd fun hdiv ↦ hpS ?_).symm
    have hp_le : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hdiv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hdiv⟩

end AdamsDenominators

/-! ### Prime-Local Valuation Bounds, Hensel–Euler Attainment, and Global GCD Divisibility -/

section PrimeLocalValuation

/-- Positivity $m^{2k} - 1 > 0$ for every $k \ge 1$ and $m \ge 2$. -/
theorem pow_two_mul_sub_one_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) : 0 < m ^ (2 * k) - 1 := by
  have hlt : 1 < m ^ (2 * k) := one_lt_pow₀ (by omega) (by omega); omega

private lemma int_two_pow_adamsLocalExp_dvd {k : ℕ} {m : ℤ} (hk : 1 ≤ k) (hcop : IsCoprime m 2) :
    (2 : ℤ) ^ adamsLocalExp 2 k ∣ m ^ (2 * k) - 1 := by
  rw [adamsLocalExp_two hk]
  have hm_odd : Odd m := by
    rcases Int.even_or_odd m with ⟨t, ht⟩ | hodd
    · obtain ⟨u, v, huv⟩ := hcop
      have hmul : 2 * (u * t + v) = 1 := by rw [← huv, ht]; ring
      omega
    · exact hodd
  have hsq8 : (8 : ℤ) ∣ m ^ 2 - 1 := by
    obtain ⟨t, rfl⟩ := hm_odd
    obtain ⟨u, hu⟩ : (2 : ℤ) ∣ t * (t + 1) := by
      rcases Int.even_or_odd t with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact ⟨v * (t + 1), by rw [hv]; ring⟩
      · exact ⟨t * (v + 1), by rw [hv]; ring⟩
    exact ⟨u, by calc (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by ring
      _ = 8 * u := by rw [hu]; ring⟩
  have hpow : ∀ r : ℕ, (2 : ℤ) ^ (r + 3) ∣ m ^ (2 ^ (r + 1)) - 1 := fun r ↦ by
    induction r with
    | zero => simpa using hsq8
    | succ r ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hs⟩ : (2 : ℤ) ∣ m ^ (2 ^ (r + 1)) + 1 := by
        rw [show m ^ (2 ^ (r + 1)) + 1 = (m ^ (2 ^ (r + 1)) - 1) + 2 by ring, ht]
        exact dvd_add (dvd_mul_of_dvd_left ⟨(2 : ℤ) ^ (r + 2), by ring⟩ t) dvd_rfl
      refine ⟨t * s, ?_⟩
      calc m ^ (2 ^ (r + 2)) - 1 = (m ^ (2 ^ (r + 1)) - 1) * (m ^ (2 ^ (r + 1)) + 1) := by
            rw [show 2 ^ (r + 2) = 2 ^ (r + 1) * 2 by ring, pow_mul]; ring
        _ = (2 : ℤ) ^ (r + 1 + 3) * (t * s) := by rw [ht, hs]; ring
  set r := padicValNat 2 k
  have hv2k : padicValNat 2 (2 * k) = r + 1 := by
    rw [@Nat.padicValNat_def 2 (2 * k), multiplicity_base_mul (by omega) (by omega),
      ← @Nat.padicValNat_def 2 k]
  obtain ⟨q, hq⟩ : 2 ^ (r + 1) ∣ 2 * k := by
    rw [← hv2k, @Nat.padicValNat_def 2 (2 * k)]; exact pow_multiplicity_dvd 2 (2 * k)
  rw [hv2k, show 2 + (r + 1) = r + 3 by omega, hq, pow_mul]
  exact dvd_trans (hpow r) (sub_one_dvd_pow_sub_one _ q)

private lemma int_odd_pow_adamsLocalExp_dvd {p k : ℕ} {m : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hdiv : (p - 1) ∣ 2 * k) (hcop : IsCoprime m (p : ℤ)) :
    (p : ℤ) ^ adamsLocalExp p k ∣ m ^ (2 * k) - 1 := by
  rw [adamsLocalExp_of_odd_prime_of_dvd hp hp2 hk hdiv]
  set r := padicValNat p (2 * k); set N := p ^ (r + 1)
  have hpr : p ^ r ∣ 2 * k := by
    change p ^ padicValNat p (2 * k) ∣ 2 * k
    rw [@Nat.padicValNat_def p (2 * k)]; exact pow_multiplicity_dvd p (2 * k)
  have hcop_pr : (p ^ r).Coprime (p - 1) := by
    apply Nat.Coprime.pow_left; rw [Nat.coprime_self_sub_right hp.pos]; simp
  obtain ⟨q, hq⟩ : Nat.totient N ∣ 2 * k := by
    rw [Nat.totient_prime_pow_succ hp]; exact hcop_pr.mul_dvd_of_dvd_of_dvd hpr hdiv
  have : NeZero N := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := r + 1)
  have hN0 : (p : ZMod N) ^ (r + 1) = 0 := by
    rw [← Nat.cast_pow, show p ^ (r + 1) = N from rfl, ZMod.natCast_self]
  have hu : IsUnit (m : ZMod N) := IsUnit.of_mul_eq_one (u : ZMod N) (by
    have hc := congrArg (Int.cast : ℤ → ZMod N) huv
    push_cast at hc; rw [hN0, mul_zero, add_zero, mul_comm] at hc; exact hc)
  have hpow : (hu.unit ^ Nat.totient N : (ZMod N)ˣ) = 1 := by
    rw [← ZMod.card_units_eq_totient, pow_card_eq_one]
  have hz : ((m ^ Nat.totient N - 1 : ℤ) : ZMod N) = 0 := by
    push_cast; have hval := congrArg Units.val hpow
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hval; simp [hval]
  have heuler : (N : ℤ) ∣ m ^ Nat.totient N - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [show 1 + r = r + 1 by omega, hq, pow_mul]
  exact dvd_trans (by simpa [N] using heuler) (sub_one_dvd_pow_sub_one _ q)

/-- Integer prime-local divisibility $p^{e_p(k)} \mid (m^{2k} - 1)$ in $\mathbb{Z}$ for every
prime $p$, integer $k \ge 1$, and $m \in \mathbb{Z}$ coprime to $p$. -/
theorem int_pow_adamsLocalExp_dvd_pow_sub_one {p k : ℕ} {m : ℤ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcop : IsCoprime m (p : ℤ)) : (p : ℤ) ^ adamsLocalExp p k ∣ m ^ (2 * k) - 1 := by
  obtain rfl | hp2 := eq_or_ne p 2
  · exact int_two_pow_adamsLocalExp_dvd hk hcop
  · by_cases hdiv : (p - 1) ∣ 2 * k
    · exact int_odd_pow_adamsLocalExp_dvd hp hp2 hk hdiv hcop
    · rw [adamsLocalExp_eq_zero_of_not_dvd hdiv, pow_zero]; exact one_dvd _

/-- Prime-local divisibility $p^{e_p(k)} \mid (m^{2k} - 1)$ for every prime $p$, integer
$k \ge 1$, and $m \ge 2$ coprime to $p$. -/
theorem pow_adamsLocalExp_dvd_pow_sub_one {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm : 2 ≤ m) (hcop : m.Coprime p) : p ^ adamsLocalExp p k ∣ m ^ (2 * k) - 1 :=
  Int.natCast_dvd_natCast.mp (by
    simpa [Int.ofNat_sub (Nat.one_le_pow (2 * k) m (by omega))] using
      int_pow_adamsLocalExp_dvd_pow_sub_one hp hk (Nat.isCoprime_iff_coprime.mpr hcop))

/-- Prime-local $p$-adic valuation lower bound $e_p(k) \le v_p(m^{2k} - 1)$ for every prime $p$,
integer $k \ge 1$, and $m \ge 2$ coprime to $p$. -/
theorem adamsLocalExp_le_padicValNat_pow_sub_one {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm : 2 ≤ m) (hcop : m.Coprime p) :
    adamsLocalExp p k ≤ padicValNat p (m ^ (2 * k) - 1) := by
  rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one
    (pow_two_mul_sub_one_pos hk hm).ne']
  exact pow_adamsLocalExp_dvd_pow_sub_one hp hk hm hcop

private lemma padicValNat_two_five_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 (5 ^ (2 * k) - 1) = adamsLocalExp 2 k := by
  have h5pos : 0 < 5 ^ (2 * k) - 1 := pow_two_mul_sub_one_pos hk (by omega)
  set e := adamsLocalExp 2 k
  have he_def : e = 2 + padicValNat 2 (2 * k) := adamsLocalExp_two hk
  refine le_antisymm ?_
    (adamsLocalExp_le_padicValNat_pow_sub_one Nat.prime_two hk (by omega) (by decide))
  by_contra! hgt
  rw [Nat.padicValNat_def] at hgt
  have hdvd_succ := (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one h5pos.ne').mpr hgt
  have hzmod : ((5 : ZMod (2 ^ (e + 1))) ^ (2 * k)) = 1 := by
    have hcast : ((5 ^ (2 * k) - 1 : ℕ) : ZMod (2 ^ (e + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_succ
    rwa [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at hcast
  have hord_dvd := orderOf_dvd_of_pow_eq_one hzmod
  rw [show e + 1 = (padicValNat 2 (2 * k) + 1) + 2 by omega, ZMod.orderOf_five,
    Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one (by omega), ← Nat.padicValNat_def]
    at hord_dvd
  omega

private lemma units_pow_eq_one_of_dvd_sub_one {N k : ℕ} [NeZero N] (g : (ZMod N)ˣ)
    (hdvd : N ∣ ((g : ZMod N).val + N) ^ (2 * k) - 1) : g ^ (2 * k) = 1 := by
  set m := (g : ZMod N).val + N
  have hm_cast : (m : ZMod N) = (g : ZMod N) := by
    push_cast [m]; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, ← hm_cast]
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hz : ((m ^ (2 * k) - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rwa [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
    sub_eq_zero] at hz

/-- Sharpness of the prime-local Adams exponent: for every prime $p$ and integer $k \ge 1$, there
exists $m \ge 2$ coprime to $p$ with $v_p(m^{2k} - 1) = e_p(k)$. -/
theorem exists_coprime_padicValNat_pow_sub_one_eq_adamsLocalExp {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∃ m : ℕ, 2 ≤ m ∧ m.Coprime p ∧ padicValNat p (m ^ (2 * k) - 1) = adamsLocalExp p k := by
  obtain rfl | hp2 := eq_or_ne p 2
  · exact ⟨5, by omega, by decide, padicValNat_two_five_pow_sub_one hk⟩
  · by_cases hdiv : (p - 1) ∣ 2 * k
    · set r := padicValNat p (2 * k); set N := p ^ (r + 2)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hN_gt : 2 < N := lt_of_lt_of_le (by decide : 2 < 3 ^ 2)
        (le_trans (Nat.pow_le_pow_left hp3 2) (Nat.pow_le_pow_right hp.pos (by omega)))
      have : NeZero N := ⟨by omega⟩
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
        (ZMod.isCyclic_units_of_prime_pow p hp hp2 (r + 2))
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp] at hg
      set m := (g : ZMod N).val + N
      have hm2 : 2 ≤ m := by omega
      have hval_cop : ((g : ZMod N).val).Coprime N := ZMod.val_coe_unit_coprime g
      have hcop_p : m.Coprime p := (by simpa [m] using hval_cop : m.Coprime N).of_dvd_right
        (dvd_pow_self p (by omega))
      refine ⟨m, hm2, hcop_p, le_antisymm ?_
        (adamsLocalExp_le_padicValNat_pow_sub_one hp hk hm2 hcop_p)⟩
      rw [adamsLocalExp_of_odd_prime_of_dvd hp hp2 hk hdiv]
      by_contra! hgt
      have hdvd_N : N ∣ m ^ (2 * k) - 1 :=
        (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (pow_two_mul_sub_one_pos hk hm2).ne').mpr
          (by rw [← Nat.padicValNat_def]; omega)
      have hord_dvd := orderOf_dvd_of_pow_eq_one (units_pow_eq_one_of_dvd_sub_one g hdvd_N)
      rw [hg] at hord_dvd
      have hbad := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp
        (dvd_of_mul_right_dvd hord_dvd)
      rw [← Nat.padicValNat_def] at hbad
      omega
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
      rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
      set m := (g : ZMod p).val + p
      refine ⟨m, by have := hp.two_le; omega, by simpa [m] using ZMod.val_coe_unit_coprime g, ?_⟩
      rw [adamsLocalExp_eq_zero_of_not_dvd hdiv, @Nat.padicValNat_def p _,
        multiplicity_eq_zero_of_not_dvd]
      exact fun hdvd ↦
        hdiv (hg ▸ orderOf_dvd_of_pow_eq_one (units_pow_eq_one_of_dvd_sub_one g hdvd))

/-- Integer global Adams denominator divisibility $M_k \mid (m^{2k} - 1)$ in $\mathbb{Z}$ for
every $k \in \mathbb{N}$ and $m \in \mathbb{Z}$ coprime to $M_k$. -/
theorem int_adamsDenom_dvd_pow_sub_one {k : ℕ} {m : ℤ} (hcop : IsCoprime m (adamsDenom k : ℤ)) :
    (adamsDenom k : ℤ) ∣ m ^ (2 * k) - 1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk : 1 ≤ k := by omega
    rw [adamsDenom_def, ite_eq_right hk0, Nat.cast_prod]
    set S := (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2 * k)
    have hpair : Set.Pairwise (S : Set ℕ)
        (Function.onFun IsCoprime fun p ↦ ((p ^ adamsLocalExp p k : ℕ) : ℤ)) :=
      fun p hpS q hqS hpq ↦ Nat.isCoprime_iff_coprime.mpr
        (((Nat.coprime_primes (Finset.mem_filter.mp hpS).2.1
          (Finset.mem_filter.mp hqS).2.1).mpr hpq).pow _ _)
    refine Finset.prod_dvd_of_coprime hpair fun p hpS ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2.1
    have hdvd_M : ((p : ℤ) ^ adamsLocalExp p k) ∣ (adamsDenom k : ℤ) := by
      rw [adamsDenom_def, ite_eq_right hk0, Nat.cast_prod]
      simpa using Finset.dvd_prod_of_mem (fun q ↦ ((q ^ adamsLocalExp q k : ℕ) : ℤ)) hpS
    have he_ne : adamsLocalExp p k ≠ 0 := by
      obtain ⟨_, _, hp_div⟩ := Finset.mem_filter.mp hpS
      obtain rfl | hp2 := eq_or_ne p 2
      · rw [adamsLocalExp_two hk]; omega
      · rw [adamsLocalExp_of_odd_prime_of_dvd hp_prime hp2 hk hp_div]; omega
    simpa using int_pow_adamsLocalExp_dvd_pow_sub_one hp_prime hk
      (hcop.of_isCoprime_of_dvd_right (dvd_trans (dvd_pow_self (p : ℤ) he_ne) hdvd_M))

/-- Global Adams denominator divisibility $M_k \mid (m^{2k} - 1)$ for every $k \in \mathbb{N}$
and $m \ge 2$ coprime to $M_k$. -/
theorem adamsDenom_dvd_pow_sub_one {k m : ℕ} (hm : 2 ≤ m) (hcop : m.Coprime (adamsDenom k)) :
    adamsDenom k ∣ m ^ (2 * k) - 1 :=
  Int.natCast_dvd_natCast.mp (by
    simpa [Int.ofNat_sub (Nat.one_le_pow (2 * k) m (by omega))] using
      int_adamsDenom_dvd_pow_sub_one (k := k) (m := (m : ℤ)) (Nat.isCoprime_iff_coprime.mpr hcop))

end PrimeLocalValuation

/-! ### Adams–Kummer $p$-Integrality and the Image-of-$J$ Bernoulli Denominator Theorem -/

section KummerAndAdamsTheorem

private lemma pow_div_padicValuation_le_one {p M N : ℕ} [Fact p.Prime] (hM : M ≠ 0)
    (hv : padicValNat p M ≤ N) : Rat.padicValuation p ((p : ℚ) ^ N / M) ≤ 1 := by
  have hp : p.Prime := Fact.out
  set e := M.factorization p
  have hv' : e ≤ N := (show e = padicValNat p M by
    change M.factorization p = padicValNat p M
    rw [Nat.factorization_def M hp, ← @Nat.padicValNat_def p M]) ▸ hv
  set M' := M / p ^ e
  have hM'_cop : M'.Coprime p := (Nat.coprime_ordCompl hp hM).symm
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM_eq : (M : ℚ) = (p : ℚ) ^ e * (M' : ℚ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self M p).symm
  rw [show (p : ℚ) ^ N / M = (p : ℚ) ^ (N - e) / M' by
    rw [hM_eq, div_mul_eq_div_div]; congr 1
    rw [div_eq_iff (pow_ne_zero e hp_ne), ← pow_add, Nat.sub_add_cancel hv'],
    Rat.padicValuation_le_one_iff]
  refine hp.coprime_iff_not_dvd.mp (hM'_cop.coprime_dvd_left ?_).symm
  rw [show ((p : ℚ) ^ (N - e) / (M' : ℚ)) = Rat.divInt (p ^ (N - e) : ℤ) (M' : ℤ) by
    norm_cast; simp]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

private lemma sum_range_mul_mod_pow {N m e : ℕ} (hcop : m.Coprime N) :
    ∑ v ∈ Finset.range N, (((m * v) % N : ℕ) : ℚ) ^ e = ∑ v ∈ Finset.range N, (v : ℚ) ^ e := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have : NeZero N := ⟨hN0⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime m hcop
  refine Finset.sum_bij (fun v _ ↦ (m * v) % N)
    (fun v _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hN0)))
    (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · have hcast : ((m * v₁ : ℕ) : ZMod N) = ((m * v₂ : ℕ) : ZMod N) := by
      rw [← ZMod.natCast_mod (m * v₁) N, ← ZMod.natCast_mod (m * v₂) N, heq]
    have hv : (v₁ : ZMod N) = (v₂ : ZMod N) := u.mul_right_inj.mp (by simpa [u] using hcast)
    rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hv₁),
      ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hv₂), hv]
  · let v₀ : ZMod N := (u⁻¹ : (ZMod N)ˣ) * (w : ZMod N)
    refine ⟨v₀.val, Finset.mem_range.mpr (ZMod.val_lt v₀), ?_⟩
    have hmul : ((m * v₀.val : ℕ) : ZMod N) = (w : ZMod N) := by
      push_cast; change (u : ZMod N) * (v₀.val : ZMod N) = (w : ZMod N)
      rw [ZMod.natCast_zmod_val]; simp [v₀]
    rw [← ZMod.val_natCast, hmul, ZMod.val_natCast_of_lt (Finset.mem_range.mp hw)]

private lemma term_diff_mem_pIntegrals {p k v m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    let r := 2 * k + padicValNat p (2 * k) + 2; let N := p ^ r
    (((m * v : ℚ) ^ (2 * k) - (((m * v) % N : ℕ) : ℚ) ^ (2 * k)) / (2 * k * N)) ∈
      (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out; intro r N
  set q := (m * v) / N; set s := (m * v) % N
  have hmv_rat : (m * v : ℚ) = (s : ℚ) + (N : ℚ) * (q : ℚ) := by
    exact_mod_cast (Nat.mod_add_div (m * v) N).symm
  rw [show (m * v : ℚ) ^ (2 * k) - (s : ℚ) ^ (2 * k) =
      ∑ j ∈ Finset.Ico 1 (2 * k + 1),
        ((2 * k).choose j : ℚ) * (s : ℚ) ^ (2 * k - j) * ((N : ℚ) * (q : ℚ)) ^ j by
    rw [hmv_rat, add_comm (s : ℚ), add_pow, Finset.sum_range_eq_add_Ico _ (by omega)]
    simp [mul_comm, mul_assoc], Finset.sum_div]
  refine (Rat.padicValuation p).map_sum_le fun j hj ↦ ?_
  have hj_mem := Finset.mem_Ico.mp hj
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hN_ne : (N : ℚ) ≠ 0 := by
    rw [show (N : ℚ) = (p : ℚ) ^ r by simp [N]]; exact pow_ne_zero r hp_ne
  have h2k_ne : (2 * (k : ℚ)) ≠ 0 := by exact_mod_cast (show 2 * k ≠ 0 by omega)
  let Rint : Subring ℚ := (Rat.padicValuation p).integer
  rcases eq_or_ne j 1 with rfl | hj1
  · rw [Nat.choose_one_right, pow_one, show ((2 * k : ℕ) : ℚ) * (s : ℚ) ^ (2 * k - 1) *
        ((N : ℚ) * (q : ℚ)) / (2 * (k : ℚ) * (N : ℚ)) = (s : ℚ) ^ (2 * k - 1) * (q : ℚ) by
        push_cast; field_simp [h2k_ne, hN_ne]]
    exact Rint.mul_mem (Rint.pow_mem (natCast_mem Rint s) _) (natCast_mem Rint q)
  · have hexp : r * (j - 1) + r = r * j := by
      have hj_sub : j - 1 + 1 = j := by omega
      calc r * (j - 1) + r = r * (j - 1 + 1) := by ring
        _ = r * j := by rw [hj_sub]
    have hNj : ((N : ℚ) * (q : ℚ)) ^ j = (p : ℚ) ^ (r * (j - 1)) * (N : ℚ) * (q : ℚ) ^ j := by
      rw [mul_pow, show (N : ℚ) = (p : ℚ) ^ r by simp [N], ← pow_mul, ← pow_add, hexp]
    rw [show ((2 * k).choose j : ℚ) * (s : ℚ) ^ (2 * k - j) * ((N : ℚ) * (q : ℚ)) ^ j /
        (2 * (k : ℚ) * (N : ℚ)) =
        (((2 * k).choose j : ℚ) * (s : ℚ) ^ (2 * k - j) * (q : ℚ) ^ j) *
          ((p : ℚ) ^ (r * (j - 1)) / (2 * k : ℕ)) by
      rw [hNj]; push_cast; field_simp [h2k_ne, hN_ne]]
    refine Rint.mul_mem (Rint.mul_mem
      (Rint.mul_mem (natCast_mem Rint _) (Rint.pow_mem (natCast_mem Rint _) _))
      (Rint.pow_mem (natCast_mem Rint _) _)) (pow_div_padicValuation_le_one (by omega) ?_)
    calc padicValNat p (2 * k) ≤ r * 1 := by simp [r]; omega
      _ ≤ r * (j - 1) := Nat.mul_le_mul_left r (by omega)

private lemma prime_mul_bernoulli_mem_pIntegrals {p : ℕ} [Fact p.Prime] (i : ℕ) :
    ((p : ℚ) * bernoulli i) ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  let Rint : Subring ℚ := (Rat.padicValuation p).integer
  rcases i with _ | _ | i
  · simp only [bernoulli_zero, mul_one]; exact natCast_mem Rint p
  · rw [bernoulli_one]
    obtain rfl | hp2 := eq_or_ne p 2
    · change Rat.padicValuation 2 ((2 : ℚ) * (-1 / 2)) ≤ 1; norm_num
    · rw [show (p : ℚ) * (-1 / 2) = -((p : ℚ) ^ 1 / (2 : ℕ)) by push_cast; ring]
      refine Rint.neg_mem (pow_div_padicValuation_le_one (by omega) ?_)
      have hndvd : ¬ p ∣ 2 := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      rw [@Nat.padicValNat_def p 2, multiplicity_eq_zero_of_not_dvd hndvd]; omega
  · rcases Nat.even_or_odd (i + 2) with ⟨j, hj⟩ | hodd
    · have hj_pos : 0 < j := by omega
      rw [show i + 2 = 2 * j by omega]
      by_cases hdiv : (p - 1) ∣ 2 * j
      · change Rat.padicValuation p ((p : ℚ) * bernoulli (2 * j)) ≤ 1
        rw [map_mul, Bernoulli.padicValuation_bernoulli hj_pos hdiv,
          show Rat.padicValuation p (p : ℚ) = WithZero.exp (-1) by simp, ← WithZero.exp_add]; simp
      · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
        set S := ∑ q ∈ (Finset.range (2 * j + 2)).filter (fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * j),
          (1 : ℚ) / q
        have hS : S ∈ Rint := (Rat.padicValuation p).map_sum_le fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hq
          rw [Rat.padicValuation_le_one_iff, show ((1 : ℚ) / q).den = q by simp [hq.2.1.ne_zero]]
          exact fun hd ↦ (fun h : q = p ↦ hdiv (h ▸ hq.2.2))
            ((Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hd).symm
        rw [show bernoulli (2 * j) = (z : ℚ) - S by linarith]
        exact Rint.mul_mem (natCast_mem Rint p) (Rint.sub_mem (intCast_mem Rint z) hS)
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]; exact Rint.zero_mem

private lemma faulhaber_diff_mem_pIntegrals {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    let r := 2 * k + padicValNat p (2 * k) + 2; let N := p ^ r
    ((∑ v ∈ Finset.range N, (v : ℚ) ^ (2 * k)) / (2 * k * N) -
      bernoulli (2 * k) / (2 * k : ℚ)) ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out; intro r N
  let Rint : Subring ℚ := (Rat.padicValuation p).integer
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hN_eq : (N : ℚ) = (p : ℚ) ^ r := by simp [N]
  have hN_ne : (N : ℚ) ≠ 0 := by rw [hN_eq]; exact pow_ne_zero r hp_ne
  have h2k_ne : (2 * (k : ℚ)) ≠ 0 := by exact_mod_cast (show 2 * k ≠ 0 by omega)
  have h2k1_ne : (2 * (k : ℚ) + 1) ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  rw [show (∑ v ∈ Finset.range N, (v : ℚ) ^ (2 * k)) / (2 * (k : ℚ) * (N : ℚ)) -
      bernoulli (2 * k) / (2 * (k : ℚ)) =
      ∑ i ∈ Finset.range (2 * k),
        bernoulli i * ((2 * k + 1).choose i : ℚ) *
          (p : ℚ) ^ (r * (2 * k - i)) / ((2 * k * (2 * k + 1) : ℕ) : ℚ) by
    rw [sum_range_pow N (2 * k), Finset.sum_range_succ, Nat.choose_succ_self_right,
      show 2 * k + 1 - 2 * k = 1 by omega, pow_one,
      show bernoulli (2 * k) * ((2 * k + 1 : ℕ) : ℚ) * (N : ℚ) / ((2 * k : ℕ) + 1) =
        bernoulli (2 * k) * (N : ℚ) by push_cast; field_simp [h2k1_ne],
      add_div, show bernoulli (2 * k) * (N : ℚ) / (2 * (k : ℚ) * (N : ℚ)) =
        bernoulli (2 * k) / (2 * (k : ℚ)) by field_simp [h2k_ne, hN_ne],
      add_sub_cancel_right, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt := Finset.mem_range.mp hi
    rw [hN_eq, show 2 * k + 1 - i = (2 * k - i) + 1 by omega, pow_add, pow_one, ← pow_mul]
    push_cast; field_simp [h2k_ne, h2k1_ne, hp_ne]]
  refine (Rat.padicValuation p).map_sum_le fun i hi ↦ ?_
  have hi_lt := Finset.mem_range.mp hi
  have hr_def : r = 2 * k + padicValNat p (2 * k) + 2 := rfl
  have hpos_exp : 1 ≤ r * (2 * k - i) := Nat.mul_pos (by omega) (by omega)
  rw [show bernoulli i * ((2 * k + 1).choose i : ℚ) *
      (p : ℚ) ^ (r * (2 * k - i)) / ((2 * k * (2 * k + 1) : ℕ) : ℚ) =
      ((p : ℚ) * bernoulli i) * ((2 * k + 1).choose i : ℚ) *
        ((p : ℚ) ^ (r * (2 * k - i) - 1) / ((2 * k * (2 * k + 1) : ℕ) : ℚ)) by
    rw [show (p : ℚ) ^ (r * (2 * k - i)) = (p : ℚ) * (p : ℚ) ^ (r * (2 * k - i) - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hpos_exp]]; ring]
  refine Rint.mul_mem (Rint.mul_mem (prime_mul_bernoulli_mem_pIntegrals i) (natCast_mem Rint _))
    (pow_div_padicValuation_le_one (Nat.mul_ne_zero (by omega) (by omega)) ?_)
  rw [@Nat.padicValNat_def p (2 * k * (2 * k + 1)), Nat.multiplicity_mul (by omega) (by omega),
    ← @Nat.padicValNat_def p (2 * k), ← @Nat.padicValNat_def p (2 * k + 1)]
  have hv2k1 : padicValNat p (2 * k + 1) ≤ 2 * k + 1 := by
    rw [@Nat.padicValNat_def p (2 * k + 1)]; exact Nat.multiplicity_le_self (2 * k + 1)
  have hr_ge : r ≤ r * (2 * k - i) := Nat.le_mul_of_pos_right r (by omega)
  omega

/-- Adams–Kummer $p$-integrality: for every prime $p$, integer $k \ge 1$, and $m \in \mathbb{N}$
coprime to $p$, $((m^{2k} - 1) B_{2k}) / (2k)$ is $p$-integral. -/
theorem not_dvd_den_pow_sub_one_mul_bernoulli_div_two_mul {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcop : m.Coprime p) :
    ¬ p ∣ (((m : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / (2 * k : ℚ))).den := by
  have : Fact p.Prime := ⟨hp⟩; rw [← Rat.padicValuation_le_one_iff]
  let Rint : Subring ℚ := (Rat.padicValuation p).integer
  set r := 2 * k + padicValNat p (2 * k) + 2; set N := p ^ r
  set S := ∑ v ∈ Finset.range N, (v : ℚ) ^ (2 * k)
  have h1 : ((m : ℚ) ^ (2 * k) - 1) * (S / (2 * k * N)) ∈ Rint := by
    rw [show ((m : ℚ) ^ (2 * k) - 1) * (S / (2 * k * N)) =
        ∑ v ∈ Finset.range N,
          ((m * v : ℚ) ^ (2 * k) - (((m * v) % N : ℕ) : ℚ) ^ (2 * k)) / (2 * k * N) by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_range_mul_mod_pow (hcop.pow_right r),
        show ∑ v ∈ Finset.range N, (m * v : ℚ) ^ (2 * k) = (m : ℚ) ^ (2 * k) * S by
          simp only [S, mul_pow, ← Finset.mul_sum]]; ring]
    exact (Rat.padicValuation p).map_sum_le fun v _ ↦ term_diff_mem_pIntegrals (m := m) hk
  have h2 : ((m : ℚ) ^ (2 * k) - 1) *
      (S / (2 * k * N) - bernoulli (2 * k) / (2 * k : ℚ)) ∈ Rint :=
    Rint.mul_mem (Rint.sub_mem (Rint.pow_mem (natCast_mem Rint m) _) Rint.one_mem)
      (faulhaber_diff_mem_pIntegrals hk)
  have hsub := Rint.sub_mem h1 h2
  rwa [show ((m : ℚ) ^ (2 * k) - 1) * (S / (2 * k * N)) -
      ((m : ℚ) ^ (2 * k) - 1) * (S / (2 * k * N) - bernoulli (2 * k) / (2 * k : ℚ)) =
      ((m : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) / (2 * k : ℚ)) by ring] at hsub

/-- Kummer $p$-integrality of $B_{2k} / (2k)$: for every prime $p$ and integer $k \ge 1$ with
$(p - 1) \nmid 2k$, the reduced denominator of $B_{2k} / (2k)$ is not divisible by $p$. -/
theorem not_dvd_den_bernoulli_div_two_mul_of_not_dvd {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hndiv : ¬ (p - 1) ∣ 2 * k) : ¬ p ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den := by
  have : Fact p.Prime := ⟨hp⟩; rw [← Rat.padicValuation_le_one_iff]
  obtain ⟨m, hm2, hcop, hv0⟩ := exists_coprime_padicValNat_pow_sub_one_eq_adamsLocalExp hp hk
  rw [adamsLocalExp_eq_zero_of_not_dvd hndiv] at hv0
  set n := m ^ (2 * k) - 1
  have hn_pos : 0 < n := pow_two_mul_sub_one_pos hk hm2
  have hp_ndvd_n : ¬ p ∣ n := fun hdvd ↦ by
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn_pos.ne').mp (pow_one p ▸ hdvd)
    rw [← Nat.padicValNat_def] at hle; omega
  have hm_rat : (m : ℚ) ^ (2 * k) - 1 = (n : ℚ) := by
    change (m : ℚ) ^ (2 * k) - 1 = ((m ^ (2 * k) - 1 : ℕ) : ℚ)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one]
  have hinv : ((n : ℚ)⁻¹) ∈ (Rat.padicValuation p).integer := by
    change Rat.padicValuation p ((n : ℚ)⁻¹) ≤ 1
    rw [Rat.padicValuation_le_one_iff, show ((n : ℚ)⁻¹).den = n by simp [hn_pos.ne']]
    exact hp_ndvd_n
  have hprod : ((n : ℚ) * (bernoulli (2 * k) / (2 * k : ℚ))) ∈ (Rat.padicValuation p).integer := by
    rw [← hm_rat]
    exact Rat.padicValuation_le_one_iff.mpr
      (not_dvd_den_pow_sub_one_mul_bernoulli_div_two_mul hp hk hcop)
  rw [show bernoulli (2 * k) / (2 * k : ℚ) =
      (n : ℚ)⁻¹ * ((n : ℚ) * (bernoulli (2 * k) / (2 * k : ℚ))) by
      field_simp [show (n : ℚ) ≠ 0 by exact_mod_cast hn_pos.ne']]
  exact (Rat.padicValuation p).integer.mul_mem hinv hprod

/-- Kummer $p$-integrality of $B_{2k} / (4k)$: for every odd prime $p$ and integer $k \ge 1$ with
$(p - 1) \nmid 2k$, the reduced denominator of $B_{2k} / (4k)$ is not divisible by $p$. -/
theorem not_dvd_den_bernoulli_div_four_mul_of_odd_of_not_dvd {p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hndiv : ¬ (p - 1) ∣ 2 * k) :
    ¬ p ∣ (bernoulli (2 * k) / (4 * k : ℚ)).den := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Rat.padicValuation_le_one_iff, show bernoulli (2 * k) / (4 * k : ℚ) =
      (1 / 2 : ℚ) * (bernoulli (2 * k) / (2 * k : ℚ)) by ring]
  have hhalf : (1 / 2 : ℚ) ∈ (Rat.padicValuation p).integer := by
    change Rat.padicValuation p (1 / 2 : ℚ) ≤ 1
    rw [Rat.padicValuation_le_one_iff, show (1 / 2 : ℚ).den = 2 by norm_num]
    exact fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  exact (Rat.padicValuation p).integer.mul_mem hhalf
    (Rat.padicValuation_le_one_iff.mpr (not_dvd_den_bernoulli_div_two_mul_of_not_dvd hp hk hndiv))

private lemma padicValNat_den_of_padicValRat_eq_neg {p e : ℕ} (hp : p.Prime) {q : ℚ}
    (hv : padicValRat p q = -(e : ℤ)) : padicValNat p q.den = e := by
  rw [padicValRat_def, ← @Nat.padicValNat_def p q.den] at hv
  rcases Rat.num_or_den_zero_padicVal q hp with hnum0 | hden0
  · rw [hnum0] at hv; omega
  · rw [← @Nat.padicValNat_def p q.den] at hden0; rw [hden0] at hv; omega

/-- Prime-local Bernoulli denominator valuation $v_p(\mathrm{den}(B_{2k} / (4k))) = e_p(k)$ for
every prime $p$ and integer $k \ge 1$. -/
theorem padicValNat_den_bernoulli_div_four_mul {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p (bernoulli (2 * k) / (4 * k : ℚ)).den = adamsLocalExp p k := by
  have : Fact p.Prime := ⟨hp⟩
  have h4k_eq : (4 * (k : ℚ)) = ((2 * (2 * k) : ℕ) : ℚ) := by push_cast; ring
  have h4k_ne : (4 * (k : ℚ)) ≠ 0 := by exact_mod_cast (show 4 * k ≠ 0 by omega)
  obtain rfl | hp2 := eq_or_ne p 2
  · have hb_val : padicValRat 2 (bernoulli (2 * k)) = -1 :=
      Bernoulli.padicValRat_bernoulli (by omega) (one_dvd _)
    have hb_ne : bernoulli (2 * k) ≠ 0 := fun h0 ↦ by rw [h0, padicValRat.zero] at hb_val; omega
    have h4k_val : padicValRat 2 (4 * (k : ℚ)) = 1 + (padicValNat 2 (2 * k) : ℤ) := by
      rw [h4k_eq, padicValRat.of_nat, multiplicity_base_mul (by omega) (by omega),
        ← @Nat.padicValNat_def 2 (2 * k)]; push_cast; ring
    refine padicValNat_den_of_padicValRat_eq_neg hp ?_
    rw [padicValRat.div hb_ne h4k_ne, hb_val, h4k_val, adamsLocalExp_two hk]; push_cast; ring
  · by_cases hdiv : (p - 1) ∣ 2 * k
    · have hb_val : padicValRat p (bernoulli (2 * k)) = -1 :=
        Bernoulli.padicValRat_bernoulli (by omega) hdiv
      have hb_ne : bernoulli (2 * k) ≠ 0 := fun h0 ↦ by rw [h0, padicValRat.zero] at hb_val; omega
      have hp_ndvd_2 : ¬ p ∣ 2 :=
        fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      have h4k_val : padicValRat p (4 * (k : ℚ)) = (padicValNat p (2 * k) : ℤ) := by
        rw [h4k_eq, padicValRat.of_nat, Nat.multiplicity_mul (by omega) (by omega),
          multiplicity_eq_zero_of_not_dvd hp_ndvd_2, zero_add, ← @Nat.padicValNat_def p (2 * k)]
      refine padicValNat_den_of_padicValRat_eq_neg hp ?_
      rw [padicValRat.div hb_ne h4k_ne, hb_val, h4k_val,
        adamsLocalExp_of_odd_prime_of_dvd hp hp2 hk hdiv]; push_cast; ring
    · rw [adamsLocalExp_eq_zero_of_not_dvd hdiv, @Nat.padicValNat_def p _,
        multiplicity_eq_zero_of_not_dvd
          (not_dvd_den_bernoulli_div_four_mul_of_odd_of_not_dvd hp hp2 hk hdiv)]

/-- Adams's unconditional image-of-$J$ denominator theorem: for every integer $k \ge 1$,
$\mathrm{den}(B_{2k} / (4k)) = M_k$. -/
theorem den_bernoulli_div_four_mul_eq_adamsDenom {k : ℕ} (hk : 1 ≤ k) :
    (bernoulli (2 * k) / (4 * k : ℚ)).den = adamsDenom k := by
  refine (Nat.eq_iff_prime_multiplicity_eq _ _ (Rat.den_nz _) (adamsDenom_pos k).ne').mpr
    fun p hp ↦ ?_
  rw [← @Nat.padicValNat_def p _, ← @Nat.padicValNat_def p _,
    padicValNat_den_bernoulli_div_four_mul hp hk, padicValNat_adamsDenom hp hk]

/-! ### Explicit Low-Stem Evaluations ($M_1, \dots, M_6$) -/

private lemma padicValNat_eval (p n e l : ℕ) (hn : n ≠ 0 := by omega)
    (h : p ^ e * l = n := by omega) (hl : ¬ p ∣ l := by decide) :
    padicValNat p n = e := congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq hn h hl)

/-- Stem-$3$ evaluation $M_1 = 24$ ($\pi_3^{\mathrm{s}}$ image of $J$). -/
@[simp, grind =] theorem adamsDenom_one : adamsDenom 1 = 24 := by
  have hs : (Finset.range 4).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2) = {2, 3} := by decide
  simp [adamsDenom_def, adamsLocalExp_def, hs, Nat.prime_three,
    padicValNat_eval 2 2 1 1, padicValNat_eval 3 2 0 2]

/-- Stem-$7$ evaluation $M_2 = 240$ ($\pi_7^{\mathrm{s}}$ image of $J$). -/
@[simp, grind =] theorem adamsDenom_two : adamsDenom 2 = 240 := by
  have hs : (Finset.range 6).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 4) = {2, 3, 5} := by decide
  simp [adamsDenom_def, adamsLocalExp_def, hs, Nat.prime_three, Nat.prime_five,
    padicValNat_eval 2 4 2 1, padicValNat_eval 3 4 0 4, padicValNat_eval 5 4 0 4]

/-- Stem-$11$ evaluation $M_3 = 504$ ($\pi_{11}^{\mathrm{s}}$ image of $J$). -/
@[simp, grind =] theorem adamsDenom_three : adamsDenom 3 = 504 := by
  have hs : (Finset.range 8).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 6) = {2, 3, 7} := by decide
  simp [adamsDenom_def, adamsLocalExp_def, hs, Nat.prime_three, Nat.prime_seven,
    padicValNat_eval 2 6 1 3, padicValNat_eval 3 6 1 2, padicValNat_eval 7 6 0 6]

/-- Stem-$15$ evaluation $M_4 = 480$ ($\pi_{15}^{\mathrm{s}}$ image of $J$). -/
@[simp, grind =] theorem adamsDenom_four : adamsDenom 4 = 480 := by
  have hs : (Finset.range 10).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 8) = {2, 3, 5} := by decide
  simp [adamsDenom_def, adamsLocalExp_def, hs, Nat.prime_three, Nat.prime_five,
    padicValNat_eval 2 8 3 1, padicValNat_eval 3 8 0 8, padicValNat_eval 5 8 0 8]

/-- Stem-$19$ evaluation $M_5 = 264$ ($\pi_{19}^{\mathrm{s}}$ image of $J$). -/
@[simp, grind =] theorem adamsDenom_five : adamsDenom 5 = 264 := by
  have hs : (Finset.range 12).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 10) = {2, 3, 11} := by decide
  simp [adamsDenom_def, adamsLocalExp_def, hs, Nat.prime_three, show Nat.Prime 11 by decide,
    padicValNat_eval 2 10 1 5, padicValNat_eval 3 10 0 10, padicValNat_eval 11 10 0 10]

/-- Stem-$23$ evaluation $M_6 = 65520$ ($\pi_{23}^{\mathrm{s}}$ image of $J$). -/
@[simp, grind =] theorem adamsDenom_six : adamsDenom 6 = 65520 := by
  have hs : (Finset.range 14).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 12) =
      {2, 3, 5, 7, 13} := by decide
  simp [adamsDenom_def, adamsLocalExp_def, hs, Nat.prime_three, Nat.prime_five, Nat.prime_seven,
    show Nat.Prime 13 by decide, padicValNat_eval 2 12 2 3, padicValNat_eval 3 12 1 4,
    padicValNat_eval 5 12 0 12, padicValNat_eval 7 12 0 12, padicValNat_eval 13 12 0 12]

end KummerAndAdamsTheorem

end AlgebraicTopology
