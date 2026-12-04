module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tempered Satake Parameters, Ramanujan–Petersson Bounds, and Euler Factor Nonvanishing

We develop the unconditional local harmonic-analysis and Langlands-parameter theory connecting
Weil weight purity of Frobenius eigenvalues to unit-circle temperedness of unramified
$\mathrm{GL}_n(E_w)$ Satake parameters, sharp Generalized Ramanujan–Petersson Hecke eigenvalue
bounds, automorphic functorial stability, and quantitative right-half-plane Euler factor bounds.
Following Shin (*Ann. of Math.* 173, 2011, Corollary 1.3 and Section 6), Caraiani (*Duke Math. J.*
161, 2012, Corollary 1.3 and Section 7), and Sarnak (*Notes on the Generalized Ramanujan
Conjectures*, 2005), every theorem in this module is proved unconditionally under standard Lean
axioms.

## Main declarations

* `IsTemperedSatake`, `TemperedSatakeParam`: unit-circle temperedness $\|\alpha_i\| = 1$ for
  rank-$n$ local Satake parameter tuples.
* `weilWeightShift`, `frobeniusSatakeTwist`, `weilWeightShift_purity_iff_isTemperedSatake`,
  `frobenius_purity_iff_isTemperedSatake`: exact equivalence between Weil purity of weight $w$
  (and arithmetic Frobenius normalization $q^{(n-1)/2}$) and `IsTemperedSatake` for $q > 1$.
* `contragredientSatake`, `twistSatake`, `weylPermuteSatake`, `adamsPowerSatake`,
  `rankinSelbergPair`, `rankinSelbergSatake`, `satakeDet`: stability of unit-circle temperedness
  under contragredients ($\alpha_i^{-1} = \overline{\alpha_i}$), unitary character twists, Weyl
  permutations, Adams/base-change power lifts, Rankin–Selberg tensor products on $\mathrm{GL}_{nm}$,
  and exterior/symmetric power monomials.
* `heckeTrace`, `elemSymmHecke`, `rankinSelbergSelfTrace`, `norm_sum_le_rank`,
  `norm_sum_eq_rank_iff_const`, `norm_elemSymmHecke_le_choose`: sharp Generalized
  Ramanujan–Petersson bounds, the Lagrange pairwise-difference variance identity characterizing
  equality $\|\sum_i \alpha_i\| = n$, elementary symmetric Hecke bounds $\le \binom{n}{k}$, and
  Rankin–Selberg self-convolution positivity.
* `eulerDenom`, `localEulerFactor`, `eulerDenom_ne_zero`, `localEulerFactor_ne_zero`,
  `eulerDenom_norm_bounds`, `localEulerFactor_norm_bounds`: strict nonvanishing and sharp
  two-sided norm bounds for unramified local $L$-factors across $\mathrm{Re}(s) > 0$.
* `trivialAngleTuple`, `negAngleTuple`, `cmDihedralTuple`, `cubicRootsTuple`,
  `trivialRepGL2Satake`, `trivialRepGL2_arthur_counterexample`: concrete unit-circle producers
  and the non-cuspidal residual/Arthur $\mathrm{GL}_2$ trivial representation counterexample.

## Source correspondence

* `\label{def:ag05-tsb-tempered}` — `IsTemperedSatake`, `TemperedSatakeParam`.
* `\label{thm:ag05-tsb-weil-bridge}` — `weilWeightShift`, `frobeniusSatakeTwist`,
  `weilWeightShift_purity_iff_isTemperedSatake`, `frobenius_purity_iff_isTemperedSatake`.
* `\label{thm:ag05-tsb-stability}` — `contragredientSatake`, `twistSatake`, `weylPermuteSatake`,
  `adamsPowerSatake`, `rankinSelbergPair`, `rankinSelbergSatake`, `satakeDet`.
* `\label{thm:ag05-tsb-hecke-trace}` — `heckeTrace`, `norm_sum_le_rank`, `sum_pair_norm_sub_sq`,
  `norm_sum_eq_rank_iff_pairwise_eq`, `norm_sum_eq_rank_iff_const`.
* `\label{thm:ag05-tsb-elem-symm}` — `elemSymmHecke`, `norm_elemSymmHecke_le_choose`.
* `\label{thm:ag05-tsb-self-conv}` — `rankinSelbergSelfTrace`, `sum_mul_star_eq_norm_sum_sq`,
  `sum_diag_mul_star_eq_rank`.
* `\label{thm:ag05-tsb-euler-bounds}` — `eulerDenom`, `localEulerFactor`, `eulerDenom_ne_zero`,
  `localEulerFactor_ne_zero`, `eulerDenom_norm_bounds`, `localEulerFactor_norm_bounds`.
* `\label{ex:ag05-tsb-producers}` — `trivialAngleTuple`, `negAngleTuple`, `cmDihedralTuple`,
  `cubicRootsTuple`.
* `\label{thm:ag05-tsb-arthur-counterexample}` — `trivialRepGL2Satake`,
  `trivialRepGL2_arthur_counterexample`.
-/

@[expose] public section

namespace GaloisRepresentations.RamanujanWeightPurity.TemperedSatakeBound

/-!
### 1. Unit-Circle Temperedness and Bundled Satake Tuples
-/

/-- An $n$-tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ of local $\mathrm{GL}_n(E_w)$ Satake
parameters is tempered if every parameter lies on the complex unit circle $\|\alpha_i\| = 1$. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖α i‖ = 1

/-- Definitional unfolding of `IsTemperedSatake`. -/
theorem isTemperedSatake_def {n : ℕ} (α : Fin n → ℂ) :
    IsTemperedSatake α ↔ ∀ i : Fin n, ‖α i‖ = 1 := Iff.rfl

/-- Every rank-$0$ Satake parameter tuple is vacuously tempered. -/
@[simp] theorem isTemperedSatake_zero_rank (α : Fin 0 → ℂ) : IsTemperedSatake α :=
  fun i ↦ Fin.elim0 i

/-- Pointwise unit-modulus projection from `IsTemperedSatake`. -/
theorem IsTemperedSatake.norm_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : ‖α i‖ = 1 := hα i

/-- Every coordinate of a tempered Satake parameter tuple is nonzero. -/
theorem IsTemperedSatake.ne_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : α i ≠ 0 := by
  intro h0
  have hnorm : ‖α i‖ = 1 := hα i
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every coordinate of a tempered Satake parameter tuple has squared modulus `normSq = 1`. -/
theorem IsTemperedSatake.normSq_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : Complex.normSq (α i) = 1 := by
  rw [Complex.normSq_eq_norm_sq, hα i, one_pow]

/-- Unit-circle identity $\alpha_i \overline{\alpha_i} = 1$ for tempered Satake parameters. -/
theorem IsTemperedSatake.mul_star_self {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : α i * star (α i) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hα.normSq_eq_one i, Complex.ofReal_one]

/-- Commuted unit-circle identity $\overline{\alpha_i} \alpha_i = 1$ for tempered parameters. -/
theorem IsTemperedSatake.star_mul_self {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : star (α i) * α i = 1 := by
  rw [mul_comm, hα.mul_star_self i]

/-- Multiplicative inverse equals complex conjugate on tempered parameters:
$(\alpha_i)^{-1} = \overline{\alpha_i}$. -/
theorem IsTemperedSatake.inv_eq_star {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : (α i)⁻¹ = star (α i) :=
  inv_eq_of_mul_eq_one_right (hα.mul_star_self i)

/-- Characterization of `IsTemperedSatake` by nonvanishing and unitary inversion
$(\alpha_i)^{-1} = \overline{\alpha_i}$. -/
theorem isTemperedSatake_iff_ne_zero_and_inv_eq_star {n : ℕ} (α : Fin n → ℂ) :
    IsTemperedSatake α ↔ ∀ i : Fin n, α i ≠ 0 ∧ (α i)⁻¹ = star (α i) := by
  refine ⟨fun hα i ↦ ⟨hα.ne_zero i, hα.inv_eq_star i⟩, fun h i ↦ ?_⟩
  obtain ⟨hne, hinv⟩ := h i
  have hmul : α i * star (α i) = 1 := hinv ▸ mul_inv_cancel₀ hne
  have hsq : (‖α i‖ ^ 2 : ℝ) = 1 := by
    refine Complex.ofReal_inj.mp ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    exact hmul
  have hnn : 0 ≤ ‖α i‖ := norm_nonneg (α i)
  nlinarith [sq_nonneg (‖α i‖ - 1)]

/-- Every tempered Satake parameter has real and imaginary parts bounded by $1$ in modulus. -/
theorem IsTemperedSatake.abs_re_and_im_le_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (i : Fin n) : |(α i).re| ≤ 1 ∧ |(α i).im| ≤ 1 :=
  ⟨(Complex.abs_re_le_norm (α i)).trans_eq (hα i),
    (Complex.abs_im_le_norm (α i)).trans_eq (hα i)⟩

/-- A bundled rank-$n$ tuple of tempered local Satake parameters on the unit circle. -/
structure TemperedSatakeParam (n : ℕ) where
  /-- The underlying $n$-tuple of complex Satake parameters. -/
  params : Fin n → ℂ
  /-- Proof that every Satake parameter has complex modulus $1$. -/
  is_tempered : IsTemperedSatake params

/-- Extensionality for `TemperedSatakeParam`. -/
@[ext] theorem TemperedSatakeParam.ext {n : ℕ} {T₁ T₂ : TemperedSatakeParam n}
    (h : ∀ i : Fin n, T₁.params i = T₂.params i) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [mk.injEq]
  exact funext h

/-- Every coordinate of a `TemperedSatakeParam` has norm $1$. -/
theorem TemperedSatakeParam.norm_params {n : ℕ} (T : TemperedSatakeParam n) (i : Fin n) :
    ‖T.params i‖ = 1 := T.is_tempered i

/-- Every coordinate of a `TemperedSatakeParam` is nonzero. -/
theorem TemperedSatakeParam.params_ne_zero {n : ℕ} (T : TemperedSatakeParam n) (i : Fin n) :
    T.params i ≠ 0 := T.is_tempered.ne_zero i

/-- Inverse-conjugate identity on coordinates of a `TemperedSatakeParam`. -/
theorem TemperedSatakeParam.inv_params_eq_star {n : ℕ} (T : TemperedSatakeParam n) (i : Fin n) :
    (T.params i)⁻¹ = star (T.params i) := T.is_tempered.inv_eq_star i

/-!
### 2. Exact Weil-Purity to Temperedness Bridge
-/

/-- Twist of a Satake tuple $\alpha$ by the real Weil weight factor $q^{w/2}$. -/
noncomputable def weilWeightShift {n : ℕ} (q w : ℝ) (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ ((q ^ (w / 2) : ℝ) : ℂ) * α i

/-- Definitional unfolding of `weilWeightShift`. -/
theorem weilWeightShift_def {n : ℕ} (q w : ℝ) (α : Fin n → ℂ) :
    weilWeightShift q w α = fun i ↦ ((q ^ (w / 2) : ℝ) : ℂ) * α i := rfl

/-- Coordinate evaluation of `weilWeightShift`. -/
@[simp] theorem weilWeightShift_apply {n : ℕ} (q w : ℝ) (α : Fin n → ℂ) (i : Fin n) :
    weilWeightShift q w α i = ((q ^ (w / 2) : ℝ) : ℂ) * α i := rfl

/-- Shifting by weight $w = 0$ leaves any Satake parameter tuple unchanged. -/
@[simp] theorem weilWeightShift_zero {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    weilWeightShift q 0 α = α := by
  ext i
  simp [weilWeightShift]

/-- Motivic/cohomological Frobenius twist $\beta_i = q^{(n-1)/2} \alpha_i$ linking unitary Satake
parameters of regular algebraic cuspidal automorphic representations of $\mathrm{GL}_n$ to pure
Weil numbers of weight $n - 1$. -/
noncomputable def frobeniusSatakeTwist {n : ℕ} (q : ℝ) (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i

/-- Definitional unfolding of `frobeniusSatakeTwist`. -/
theorem frobeniusSatakeTwist_def {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    frobeniusSatakeTwist q α = fun i ↦ ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i := rfl

/-- Coordinate evaluation of `frobeniusSatakeTwist`. -/
@[simp] theorem frobeniusSatakeTwist_apply {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (i : Fin n) :
    frobeniusSatakeTwist q α i = ((q ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * α i := rfl

/-- `frobeniusSatakeTwist` is the specialization of `weilWeightShift` to weight $w = n - 1$. -/
theorem frobeniusSatakeTwist_eq_weilWeightShift {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    frobeniusSatakeTwist q α = weilWeightShift q ((n : ℝ) - 1) α := rfl

/-- For $q > 0$, the complex norm of a weight-$w$ Weil-shifted parameter scales by $q^{w/2}$. -/
theorem norm_weilWeightShift {n : ℕ} {q : ℝ} (hq : 0 < q) (w : ℝ) (α : Fin n → ℂ) (i : Fin n) :
    ‖weilWeightShift q w α i‖ = q ^ (w / 2) * ‖α i‖ := by
  rw [weilWeightShift_apply, norm_mul, Complex.norm_of_nonneg (Real.rpow_pos_of_pos hq (w / 2)).le]

/-- Exact Weil-purity bridge for arbitrary real weight $w$: when $q > 1$, every shifted eigenvalue
$\beta_i = q^{w/2}\alpha_i$ has complex norm $q^{w/2}$ if and only if $\alpha$ is tempered. -/
theorem weilWeightShift_purity_iff_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 1 < q) (w : ℝ)
    (α : Fin n → ℂ) :
    (∀ i : Fin n, ‖weilWeightShift q w α i‖ = q ^ (w / 2)) ↔ IsTemperedSatake α := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hpow_ne : q ^ (w / 2) ≠ 0 := (Real.rpow_pos_of_pos hqpos (w / 2)).ne'
  refine ⟨fun hβ i ↦ mul_left_cancel₀ hpow_ne ?_, fun hα i ↦ ?_⟩
  · rw [← norm_weilWeightShift hqpos w α i, hβ i, mul_one]
  · rw [norm_weilWeightShift hqpos w α i, hα i, mul_one]

/-- Exact Frobenius Weil-purity bridge in weight $n - 1$: for $q > 1$, the Frobenius eigenvalues
$\beta_i = q^{(n-1)/2}\alpha_i$ satisfy $\|\beta_i\| = q^{(n-1)/2}$ for all $i$ if and only if
`IsTemperedSatake α` holds. -/
theorem frobenius_purity_iff_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 1 < q) (α : Fin n → ℂ) :
    (∀ i : Fin n, ‖frobeniusSatakeTwist q α i‖ = q ^ (((n : ℝ) - 1) / 2)) ↔
      IsTemperedSatake α := by
  simpa only [frobeniusSatakeTwist_eq_weilWeightShift] using
    weilWeightShift_purity_iff_isTemperedSatake hq ((n : ℝ) - 1) α

/-- Complex-power variant of the Frobenius Weil-purity bridge using
`(q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)` directly. -/
theorem cpow_frob_purity_iff_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 1 < q) (α : Fin n → ℂ) :
    (∀ i : Fin n, ‖(q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) * α i‖ =
      q ^ (((n : ℝ) - 1) / 2)) ↔ IsTemperedSatake α := by
  have hqnn : 0 ≤ q := (lt_trans zero_lt_one hq).le
  have hcast : (((q : ℝ) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) =
      (q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) :=
    Complex.ofReal_cpow hqnn (((n : ℝ) - 1) / 2)
  simpa only [← hcast, frobeniusSatakeTwist_apply] using frobenius_purity_iff_isTemperedSatake hq α

/-!
### 3. Automorphic and Functorial Stability of Tempered Satake Parameters
-/

/-- Contragredient Satake tuple $\alpha^\vee_i = \alpha_i^{-1}$, corresponding to the smooth dual
representation $\Pi^\vee$ on $\mathrm{GL}_n(E_w)$. -/
noncomputable def contragredientSatake {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ := fun i ↦ (α i)⁻¹

/-- Definitional unfolding of `contragredientSatake`. -/
theorem contragredientSatake_def {n : ℕ} (α : Fin n → ℂ) :
    contragredientSatake α = fun i ↦ (α i)⁻¹ := rfl

/-- Coordinate evaluation of `contragredientSatake`. -/
@[simp] theorem contragredientSatake_apply {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    contragredientSatake α i = (α i)⁻¹ := rfl

/-- Double contragredient is involutive on all Satake tuples in `ℂ`. -/
@[simp] theorem contragredientSatake_contragredient {n : ℕ} (α : Fin n → ℂ) :
    contragredientSatake (contragredientSatake α) = α :=
  funext fun i ↦ inv_inv (α i)

/-- For a tempered Satake tuple, the contragredient coincides pointwise with complex conjugation:
$\alpha^\vee = \overline{\alpha}$. -/
theorem contragredientSatake_eq_star {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    contragredientSatake α = star α := funext fun i ↦ hα.inv_eq_star i

/-- Exact invariance of `IsTemperedSatake` under taking the contragredient. -/
theorem isTemperedSatake_contragredient_iff {n : ℕ} (α : Fin n → ℂ) :
    IsTemperedSatake (contragredientSatake α) ↔ IsTemperedSatake α := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi : ‖(α i)⁻¹‖ = 1 := h i
    rw [norm_inv] at hi
    exact inv_eq_one.mp hi
  · change ‖(α i)⁻¹‖ = 1
    rw [norm_inv, h i, inv_one]

/-- Stability of `IsTemperedSatake` under contragredient inversion. -/
theorem IsTemperedSatake.contragredient {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) : IsTemperedSatake (contragredientSatake α) :=
  (isTemperedSatake_contragredient_iff α).mpr hα

/-- Stability of `IsTemperedSatake` under coordinatewise complex conjugation `star α`. -/
theorem IsTemperedSatake.star_comp {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) : IsTemperedSatake (star α) := by
  rw [← contragredientSatake_eq_star hα]
  exact hα.contragredient

/-- Bundled contragredient operation on `TemperedSatakeParam`. -/
noncomputable def TemperedSatakeParam.contragredient {n : ℕ}
    (T : TemperedSatakeParam n) : TemperedSatakeParam n :=
  ⟨contragredientSatake T.params, T.is_tempered.contragredient⟩

/-- Definitional unfolding of `TemperedSatakeParam.contragredient`. -/
theorem TemperedSatakeParam.contragredient_def {n : ℕ} (T : TemperedSatakeParam n) :
    T.contragredient = ⟨contragredientSatake T.params, T.is_tempered.contragredient⟩ := rfl

/-- Twist of a Satake parameter tuple by an unramified character scalar $\chi \in \mathbb{C}$. -/
def twistSatake {n : ℕ} (χ : ℂ) (α : Fin n → ℂ) : Fin n → ℂ := fun i ↦ χ * α i

/-- Definitional unfolding of `twistSatake`. -/
theorem twistSatake_def {n : ℕ} (χ : ℂ) (α : Fin n → ℂ) :
    twistSatake χ α = fun i ↦ χ * α i := rfl

/-- Coordinate evaluation of `twistSatake`. -/
@[simp] theorem twistSatake_apply {n : ℕ} (χ : ℂ) (α : Fin n → ℂ) (i : Fin n) :
    twistSatake χ α i = χ * α i := rfl

/-- Twisting by the trivial character $1$ is the identity on Satake tuples. -/
@[simp] theorem twistSatake_one {n : ℕ} (α : Fin n → ℂ) : twistSatake 1 α = α :=
  funext fun i ↦ one_mul (α i)

/-- Associativity of successive character twists on Satake parameters. -/
theorem twistSatake_mul {n : ℕ} (χ₁ χ₂ : ℂ) (α : Fin n → ℂ) :
    twistSatake (χ₁ * χ₂) α = twistSatake χ₁ (twistSatake χ₂ α) :=
  funext fun i ↦ mul_assoc χ₁ χ₂ (α i)

/-- Stability of `IsTemperedSatake` under twisting by a unitary character $\|\chi\| = 1$. -/
theorem IsTemperedSatake.twist {n : ℕ} {α : Fin n → ℂ} {χ : ℂ}
    (hχ : ‖χ‖ = 1) (hα : IsTemperedSatake α) : IsTemperedSatake (twistSatake χ α) := by
  intro i
  rw [twistSatake_apply, norm_mul, hχ, hα i, mul_one]

/-- In positive rank $n \ge 1$, twisting a tempered Satake tuple by $\chi$ preserves temperedness
if and only if $\|\chi\| = 1$. -/
theorem isTemperedSatake_twist_iff {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (χ : ℂ) : IsTemperedSatake (twistSatake χ α) ↔ ‖χ‖ = 1 := by
  refine ⟨fun htw ↦ ?_, fun hχ ↦ hα.twist hχ⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hi : ‖twistSatake χ α i₀‖ = 1 := htw i₀
  rw [twistSatake_apply, norm_mul, hα i₀, mul_one] at hi
  exact hi

/-- Bundled unitary character twist on `TemperedSatakeParam`. -/
def TemperedSatakeParam.twist {n : ℕ} (χ : ℂ) (hχ : ‖χ‖ = 1)
    (T : TemperedSatakeParam n) : TemperedSatakeParam n :=
  ⟨twistSatake χ T.params, T.is_tempered.twist hχ⟩

/-- Definitional unfolding of `TemperedSatakeParam.twist`. -/
theorem TemperedSatakeParam.twist_def {n : ℕ} (χ : ℂ) (hχ : ‖χ‖ = 1) (T : TemperedSatakeParam n) :
    T.twist χ hχ = ⟨twistSatake χ T.params, T.is_tempered.twist hχ⟩ := rfl

/-- Action of the Weyl group $\mathfrak{S}_n = \mathrm{Perm}(\mathrm{Fin}\,n)$ on Satake tuples,
reflecting the Satake isomorphism into $\mathbb{C}[X_*(T)]^W$. -/
def weylPermuteSatake {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) : Fin n → ℂ := α ∘ σ

/-- Definitional unfolding of `weylPermuteSatake`. -/
theorem weylPermuteSatake_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) :
    weylPermuteSatake σ α = α ∘ σ := rfl

/-- Coordinate evaluation of `weylPermuteSatake`. -/
@[simp] theorem weylPermuteSatake_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ)
    (i : Fin n) : weylPermuteSatake σ α i = α (σ i) := rfl

/-- Identity Weyl permutation acts trivially on Satake tuples. -/
@[simp] theorem weylPermuteSatake_refl {n : ℕ} (α : Fin n → ℂ) :
    weylPermuteSatake (Equiv.refl (Fin n)) α = α := rfl

/-- Exact Weyl-permutation invariance of `IsTemperedSatake`. -/
theorem isTemperedSatake_weylPermute_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) :
    IsTemperedSatake (weylPermuteSatake σ α) ↔ IsTemperedSatake α :=
  ⟨fun h i ↦ by simpa only [weylPermuteSatake_apply, Equiv.apply_symm_apply] using h (σ.symm i),
    fun h i ↦ h (σ i)⟩

/-- Stability of `IsTemperedSatake` under any Weyl group permutation. -/
theorem IsTemperedSatake.weylPermute {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (σ : Equiv.Perm (Fin n)) :
    IsTemperedSatake (weylPermuteSatake σ α) :=
  (isTemperedSatake_weylPermute_iff σ α).mpr hα

/-- Bundled Weyl permutation on `TemperedSatakeParam`. -/
def TemperedSatakeParam.weylPermute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : TemperedSatakeParam n) : TemperedSatakeParam n :=
  ⟨weylPermuteSatake σ T.params, T.is_tempered.weylPermute σ⟩

/-- Definitional unfolding of `TemperedSatakeParam.weylPermute`. -/
theorem TemperedSatakeParam.weylPermute_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : TemperedSatakeParam n) :
    T.weylPermute σ = ⟨weylPermuteSatake σ T.params, T.is_tempered.weylPermute σ⟩ := rfl

/-- Adams / unramified cyclic base-change power lift $i \mapsto \alpha_i^r$ of degree
$r \in \mathbb{N}$ corresponding to inertia-degree-$r$ unramified base change $E'_{w'} / E_w$. -/
def adamsPowerSatake {n : ℕ} (r : ℕ) (α : Fin n → ℂ) : Fin n → ℂ := fun i ↦ (α i) ^ r

/-- Definitional unfolding of `adamsPowerSatake`. -/
theorem adamsPowerSatake_def {n : ℕ} (r : ℕ) (α : Fin n → ℂ) :
    adamsPowerSatake r α = fun i ↦ (α i) ^ r := rfl

/-- Coordinate evaluation of `adamsPowerSatake`. -/
@[simp] theorem adamsPowerSatake_apply {n : ℕ} (r : ℕ) (α : Fin n → ℂ) (i : Fin n) :
    adamsPowerSatake r α i = (α i) ^ r := rfl

/-- Degree-$0$ Adams power lift yields the constant tuple $1$. -/
@[simp] theorem adamsPowerSatake_zero {n : ℕ} (α : Fin n → ℂ) :
    adamsPowerSatake 0 α = fun _ ↦ 1 := funext fun i ↦ pow_zero (α i)

/-- Degree-$1$ Adams power lift is the identity on Satake tuples. -/
@[simp] theorem adamsPowerSatake_one {n : ℕ} (α : Fin n → ℂ) :
    adamsPowerSatake 1 α = α := funext fun i ↦ pow_one (α i)

/-- Stability of `IsTemperedSatake` under every Adams / base-change lift $r \in \mathbb{N}$. -/
theorem IsTemperedSatake.adamsPower {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (r : ℕ) : IsTemperedSatake (adamsPowerSatake r α) := by
  intro i
  rw [adamsPowerSatake_apply, norm_pow, hα i, one_pow]

/-- Exact base-change descent of temperedness: for $r \ne 0$, the $r$-th power lift $\alpha^r$ is
tempered if and only if $\alpha$ itself is tempered. -/
theorem isTemperedSatake_adamsPower_iff {n r : ℕ} (hr : r ≠ 0) (α : Fin n → ℂ) :
    IsTemperedSatake (adamsPowerSatake r α) ↔ IsTemperedSatake α := by
  constructor
  · intro h i
    have hi : ‖α i‖ ^ r = 1 ^ r := by
      rw [← norm_pow, ← adamsPowerSatake_apply, h i, one_pow]
    exact (pow_left_inj₀ (norm_nonneg (α i)) zero_le_one hr).mp hi
  · exact fun h ↦ h.adamsPower r

/-- Stability of `IsTemperedSatake` under arbitrary integer powers $k \in \mathbb{Z}$. -/
theorem IsTemperedSatake.zpow {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (k : ℤ) : IsTemperedSatake (fun i ↦ (α i) ^ k) := by
  intro i
  change ‖(α i) ^ k‖ = 1
  rw [norm_zpow, hα i, one_zpow]

/-- Bundled Adams / base-change power lift on `TemperedSatakeParam`. -/
def TemperedSatakeParam.adamsPower {n : ℕ} (r : ℕ)
    (T : TemperedSatakeParam n) : TemperedSatakeParam n :=
  ⟨adamsPowerSatake r T.params, T.is_tempered.adamsPower r⟩

/-- Definitional unfolding of `TemperedSatakeParam.adamsPower`. -/
theorem TemperedSatakeParam.adamsPower_def {n : ℕ} (r : ℕ) (T : TemperedSatakeParam n) :
    T.adamsPower r = ⟨adamsPowerSatake r T.params, T.is_tempered.adamsPower r⟩ := rfl

/-- Unindexed Rankin–Selberg pairwise tensor-product parameters $(i, j) \mapsto \alpha_i \gamma_j$
for representations $\Pi_1$ on $\mathrm{GL}_n(E_w)$ and $\Pi_2$ on $\mathrm{GL}_m(E_w)$. -/
def rankinSelbergPair {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ) : Fin n × Fin m → ℂ :=
  fun p ↦ α p.1 * γ p.2

/-- Definitional unfolding of `rankinSelbergPair`. -/
theorem rankinSelbergPair_def {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ) :
    rankinSelbergPair α γ = fun p ↦ α p.1 * γ p.2 := rfl

/-- Evaluation of `rankinSelbergPair` on a pair `p`. -/
@[simp]
theorem rankinSelbergPair_apply {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ) (p : Fin n × Fin m) :
    rankinSelbergPair α γ p = α p.1 * γ p.2 := rfl

/-- Every pairwise Rankin–Selberg eigenvalue $\alpha_i \gamma_j$ has unit modulus when $\alpha$
and $\gamma$ are tempered. -/
theorem norm_rankinSelbergPair_eq_one {n m : ℕ} {α : Fin n → ℂ} {γ : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hγ : IsTemperedSatake γ) (p : Fin n × Fin m) :
    ‖rankinSelbergPair α γ p‖ = 1 := by
  rw [rankinSelbergPair_apply, norm_mul, hα p.1, hγ p.2, mul_one]

/-- Exact trace factorization of `rankinSelbergPair` as the product of the individual Hecke
sums. -/
theorem sum_rankinSelbergPair_eq_mul_sum {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ) :
    ∑ p : Fin n × Fin m, rankinSelbergPair α γ p = (∑ i : Fin n, α i) * (∑ j : Fin m, γ j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  rfl

/-- Sharp trace bound $\|\sum_{i,j} \alpha_i \gamma_j\| \le n m$ for the unindexed Rankin–Selberg
tensor product of tempered Satake parameters. -/
theorem norm_sum_rankinSelbergPair_le {n m : ℕ} {α : Fin n → ℂ} {γ : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hγ : IsTemperedSatake γ) :
    ‖∑ p : Fin n × Fin m, rankinSelbergPair α γ p‖ ≤ (n * m : ℕ) := by
  calc
    ‖∑ p : Fin n × Fin m, rankinSelbergPair α γ p‖
        ≤ ∑ p : Fin n × Fin m, ‖rankinSelbergPair α γ p‖ :=
          norm_sum_le Finset.univ (rankinSelbergPair α γ)
    _ = ∑ _p : Fin n × Fin m, (1 : ℝ) :=
          Finset.sum_congr rfl fun p _ ↦ norm_rankinSelbergPair_eq_one hα hγ p
    _ = (n * m : ℕ) := by simp [Fintype.card_prod]

/-- Flattened $\mathrm{GL}_{nm}(E_w)$ Rankin–Selberg tensor-product Satake tuple indexed by
$\mathrm{Fin}\,(n \cdot m)$ via `finProdFinEquiv.symm`. -/
def rankinSelbergSatake {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ) : Fin (n * m) → ℂ :=
  fun k ↦ rankinSelbergPair α γ (finProdFinEquiv.symm k)

/-- Definitional unfolding of `rankinSelbergSatake`. -/
theorem rankinSelbergSatake_def {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ) :
    rankinSelbergSatake α γ = fun k ↦ rankinSelbergPair α γ (finProdFinEquiv.symm k) := rfl

/-- Coordinate evaluation of `rankinSelbergSatake`. -/
@[simp]
theorem rankinSelbergSatake_apply {n m : ℕ} (α : Fin n → ℂ) (γ : Fin m → ℂ)
    (k : Fin (n * m)) :
    rankinSelbergSatake α γ k = α (finProdFinEquiv.symm k).1 * γ (finProdFinEquiv.symm k).2 := rfl

/-- Rankin–Selberg tensor stability: if $\Pi_1$ on $\mathrm{GL}_n(E_w)$ and $\Pi_2$ on
$\mathrm{GL}_m(E_w)$ have tempered Satake parameters, then $\Pi_1 \times \Pi_2$ on
$\mathrm{GL}_{nm}(E_w)$ has tempered Satake parameters. -/
theorem IsTemperedSatake.rankinSelberg {n m : ℕ} {α : Fin n → ℂ} {γ : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hγ : IsTemperedSatake γ) :
    IsTemperedSatake (rankinSelbergSatake α γ) :=
  fun k ↦ norm_rankinSelbergPair_eq_one hα hγ (finProdFinEquiv.symm k)

/-- Trace factorization and $\le n m$ bound for `rankinSelbergSatake` on $\mathrm{GL}_{nm}$. -/
theorem sum_rankinSelbergSatake_and_norm_le {n m : ℕ} {α : Fin n → ℂ} {γ : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hγ : IsTemperedSatake γ) :
    ∑ k : Fin (n * m), rankinSelbergSatake α γ k = (∑ i : Fin n, α i) * (∑ j : Fin m, γ j) ∧
      ‖∑ k : Fin (n * m), rankinSelbergSatake α γ k‖ ≤ (n * m : ℕ) := by
  have hsum : ∑ k : Fin (n * m), rankinSelbergSatake α γ k =
      ∑ p : Fin n × Fin m, rankinSelbergPair α γ p :=
    Equiv.sum_comp finProdFinEquiv.symm (rankinSelbergPair α γ)
  refine ⟨hsum.trans (sum_rankinSelbergPair_eq_mul_sum α γ), ?_⟩
  rw [hsum]
  exact norm_sum_rankinSelbergPair_le hα hγ

/-- Bundled Rankin–Selberg tensor product on `TemperedSatakeParam`. -/
def TemperedSatakeParam.rankinSelberg {n m : ℕ}
    (T₁ : TemperedSatakeParam n) (T₂ : TemperedSatakeParam m) : TemperedSatakeParam (n * m) :=
  ⟨rankinSelbergSatake T₁.params T₂.params, T₁.is_tempered.rankinSelberg T₂.is_tempered⟩

/-- Definitional unfolding of `TemperedSatakeParam.rankinSelberg`. -/
theorem TemperedSatakeParam.rankinSelberg_def {n m : ℕ}
    (T₁ : TemperedSatakeParam n) (T₂ : TemperedSatakeParam m) :
    T₁.rankinSelberg T₂ =
      ⟨rankinSelbergSatake T₁.params T₂.params, T₁.is_tempered.rankinSelberg T₂.is_tempered⟩ := rfl

/-- Local Satake determinant $\det(\alpha) = \prod_{i=1}^n \alpha_i$, encoding the unramified
central character value $\omega_\Pi(\varpi_w)$. -/
def satakeDet {n : ℕ} (α : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, α i

/-- Definitional unfolding of `satakeDet`. -/
theorem satakeDet_def {n : ℕ} (α : Fin n → ℂ) : satakeDet α = ∏ i : Fin n, α i := rfl

/-- In rank $0$, the Satake determinant is $1$. -/
@[simp]
theorem satakeDet_zero_rank (α : Fin 0 → ℂ) : satakeDet α = 1 := rfl

/-- Weyl-permutation invariance of `satakeDet`. -/
theorem satakeDet_weylPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) :
    satakeDet (weylPermuteSatake σ α) = satakeDet α := Equiv.prod_comp σ α

/-- Exterior-power monomial unit-circle stability: for any subset $S \subseteq \mathrm{Fin}\,n$,
the exterior-power weight $\prod_{i \in S} \alpha_i$ has complex norm $1$. -/
theorem IsTemperedSatake.norm_prod_subset_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (S : Finset (Fin n)) : ‖∏ i ∈ S, α i‖ = 1 := by
  rw [Complex.norm_prod]
  exact (Finset.prod_congr rfl fun i _ ↦ hα i).trans Finset.prod_const_one

/-- Unitarity of the unramified central character: $\|\det(\alpha)\| = 1$ for tempered $\alpha$. -/
theorem IsTemperedSatake.norm_satakeDet_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) : ‖satakeDet α‖ = 1 :=
  hα.norm_prod_subset_eq_one Finset.univ

/-- Symmetric-power monomial unit-circle stability: for any multi-index
$e : \mathrm{Fin}\,n \to \mathbb{N}$, the monomial $\prod_i \alpha_i^{e_i}$ has norm $1$. -/
theorem IsTemperedSatake.norm_prod_pow_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (e : Fin n → ℕ) : ‖∏ i : Fin n, (α i) ^ (e i)‖ = 1 := by
  rw [Complex.norm_prod]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans Finset.prod_const_one
  rw [norm_pow, hα i, one_pow]

/-!
### 4. Sharp Generalized Ramanujan–Petersson Hecke Eigenvalue Bounds
-/

/-- Standard normalized Hecke eigenvalue trace $\mathrm{tr}(\alpha) = \sum_{i=1}^n \alpha_i$. -/
def heckeTrace {n : ℕ} (α : Fin n → ℂ) : ℂ := ∑ i : Fin n, α i

/-- Definitional unfolding of `heckeTrace`. -/
theorem heckeTrace_def {n : ℕ} (α : Fin n → ℂ) : heckeTrace α = ∑ i : Fin n, α i := rfl

/-- In rank $0$, `heckeTrace` vanishes. -/
@[simp] theorem heckeTrace_zero_rank (α : Fin 0 → ℂ) : heckeTrace α = 0 := rfl

/-- `heckeTrace` is invariant under Weyl group permutations. -/
theorem heckeTrace_weylPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) :
    heckeTrace (weylPermuteSatake σ α) = heckeTrace α := Equiv.sum_comp σ α

/-- `heckeTrace` is $\mathbb{C}$-homogeneous with respect to `twistSatake`. -/
theorem heckeTrace_twist {n : ℕ} (χ : ℂ) (α : Fin n → ℂ) :
    heckeTrace (twistSatake χ α) = χ * heckeTrace α := by
  simpa only [heckeTrace_def, twistSatake_apply] using (Finset.mul_sum Finset.univ α χ).symm

/-- For tempered Satake parameters, the Hecke trace of the contragredient equals the complex
conjugate of the Hecke trace. -/
theorem heckeTrace_contragredient_eq_star {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    heckeTrace (contragredientSatake α) = star (heckeTrace α) := by
  simp only [contragredientSatake_eq_star hα, heckeTrace_def, Pi.star_apply, star_sum]

/-- Sharp Generalized Ramanujan–Petersson standard Hecke trace bound: if `IsTemperedSatake α`
holds, then $\|\sum_{i=1}^n \alpha_i\| \le n$. -/
theorem norm_sum_le_rank {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ‖∑ i : Fin n, α i‖ ≤ n := by
  calc
    ‖∑ i : Fin n, α i‖ ≤ ∑ i : Fin n, ‖α i‖ := norm_sum_le Finset.univ α
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hα i
    _ = n := by simp

/-- Reformulation of `norm_sum_le_rank` in terms of `heckeTrace`. -/
theorem norm_heckeTrace_le {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ‖heckeTrace α‖ ≤ n := norm_sum_le_rank hα

/-- Generalized Ramanujan–Petersson bound for all $r$-th Adams/Frobenius power-sum traces
$\|\sum_{i=1}^n \alpha_i^r\| \le n$. -/
theorem norm_sum_pow_le_rank {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) (r : ℕ) :
    ‖∑ i : Fin n, (α i) ^ r‖ ≤ n := norm_sum_le_rank (hα.adamsPower r)

/-- Rankin–Selberg self-convolution trace $\sum_{i=1}^n \sum_{j=1}^n \alpha_i \overline{\alpha_j}$,
representing the normalized Hecke eigenvalue of $\Pi \times \Pi^\vee$ at an unramified place. -/
def rankinSelbergSelfTrace {n : ℕ} (α : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, α i * star (α j)

/-- Definitional unfolding of `rankinSelbergSelfTrace`. -/
theorem rankinSelbergSelfTrace_def {n : ℕ} (α : Fin n → ℂ) :
    rankinSelbergSelfTrace α = ∑ i : Fin n, ∑ j : Fin n, α i * star (α j) := rfl

/-- Factorization of `rankinSelbergSelfTrace` as `heckeTrace α * star (heckeTrace α)`. -/
theorem rankinSelbergSelfTrace_eq_mul_star {n : ℕ} (α : Fin n → ℂ) :
    rankinSelbergSelfTrace α = heckeTrace α * star (heckeTrace α) := by
  rw [rankinSelbergSelfTrace_def, heckeTrace_def]
  simp only [Complex.star_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Exact algebraic identity identifying the Rankin–Selberg self-convolution double sum with the
squared complex norm of the Hecke trace:
$\sum_{i,j} \alpha_i \overline{\alpha_j} = (\|\sum_i \alpha_i\|^2 : \mathbb{C})$. -/
theorem sum_mul_star_eq_norm_sum_sq {n : ℕ} (α : Fin n → ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, α i * star (α j) = ((‖∑ i : Fin n, α i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← rankinSelbergSelfTrace_def, rankinSelbergSelfTrace_eq_mul_star, heckeTrace_def]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Positivity and real-valuedness of `rankinSelbergSelfTrace`: its imaginary part vanishes and
its real part equals $\|\sum_i \alpha_i\|^2 \ge 0$. -/
theorem rankinSelbergSelfTrace_re_nonneg_and_im_zero {n : ℕ} (α : Fin n → ℂ) :
    (rankinSelbergSelfTrace α).re = ‖∑ i : Fin n, α i‖ ^ 2 ∧
      0 ≤ (rankinSelbergSelfTrace α).re ∧
      (rankinSelbergSelfTrace α).im = 0 := by
  have hre : (rankinSelbergSelfTrace α).re = ‖∑ i : Fin n, α i‖ ^ 2 := by
    rw [rankinSelbergSelfTrace_def, sum_mul_star_eq_norm_sum_sq, Complex.ofReal_re]
  have him : (rankinSelbergSelfTrace α).im = 0 := by
    rw [rankinSelbergSelfTrace_def, sum_mul_star_eq_norm_sum_sq, Complex.ofReal_im]
  exact ⟨hre, hre ▸ sq_nonneg _, him⟩

/-- Sharp modulus bound $\|\sum_{i,j} \alpha_i \overline{\alpha_j}\| \le n^2$ for tempered Satake
tuples. -/
theorem norm_rankinSelbergSelfTrace_le_sq {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ‖∑ i : Fin n, ∑ j : Fin n, α i * star (α j)‖ ≤ (n : ℝ) ^ 2 := by
  rw [sum_mul_star_eq_norm_sum_sq, Complex.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_rank hα) 2

/-- Diagonal self-convolution identity: for tempered Satake parameters,
$\sum_{i=1}^n \alpha_i \overline{\alpha_i} = n$. -/
theorem sum_diag_mul_star_eq_rank {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ∑ i : Fin n, α i * star (α i) = n := by
  calc
    (∑ i : Fin n, α i * star (α i))
        = ∑ _i : Fin n, (1 : ℂ) := Finset.sum_congr rfl fun i _ ↦ hα.mul_star_self i
    _ = n := by simp

/-- Pointwise polarization identity on $\mathbb{C}$:
$\|z - w\|^2 = \|z\|^2 + \|w\|^2 - 2\,\mathrm{Re}(z \overline{w})$. -/
private lemma norm_sub_sq_eq_re (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- General finite Lagrange pairwise-difference identity on $\mathbb{C}^n$:
$\sum_{i,j} \|\alpha_i - \alpha_j\|^2 = 2 n \sum_i \|\alpha_i\|^2 - 2 \|\sum_i \alpha_i\|^2$. -/
theorem sum_pair_norm_sub_sq_general {n : ℕ} (α : Fin n → ℂ) :
    ∑ i : Fin n, ∑ j : Fin n, ‖α i - α j‖ ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, ‖α i‖ ^ 2) - 2 * ‖∑ i : Fin n, α i‖ ^ 2 := by
  have hpol : ∑ i : Fin n, ∑ j : Fin n, ‖α i - α j‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (‖α i‖ ^ 2 + ‖α j‖ ^ 2 - 2 * (α i * star (α j)).re) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ norm_sub_sq_eq_re (α i) (α j)
  have hre : ∑ i : Fin n, ∑ j : Fin n, (α i * star (α j)).re = ‖∑ i : Fin n, α i‖ ^ 2 := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, α i * star (α j)).re =
        ∑ i : Fin n, ∑ j : Fin n, (α i * star (α j)).re := by simp only [Complex.re_sum]
    rw [← h1, sum_mul_star_eq_norm_sum_sq, Complex.ofReal_re]
  rw [hpol]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hre]
  ring

/-- Unit-circle Lagrange variance identity: for tempered Satake parameters,
$\sum_{i,j} \|\alpha_i - \alpha_j\|^2 = 2 (n^2 - \|\sum_i \alpha_i\|^2)$. -/
theorem sum_pair_norm_sub_sq {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ∑ i : Fin n, ∑ j : Fin n, ‖α i - α j‖ ^ 2 = 2 * ((n : ℝ) ^ 2 - ‖∑ i : Fin n, α i‖ ^ 2) := by
  rw [sum_pair_norm_sub_sq_general]
  have hsq : ∑ i : Fin n, ‖α i‖ ^ 2 = (n : ℝ) := by
    calc
      (∑ i : Fin n, ‖α i‖ ^ 2) = ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hα i, one_pow]
      _ = n := by simp
  rw [hsq]
  ring

/-- Equality characterization in the Generalized Ramanujan–Petersson trace bound (arbitrary rank):
for tempered $\alpha$, $\|\sum_{i=1}^n \alpha_i\| = n$ holds if and only if all coordinates
$\alpha_i$ are pairwise equal. -/
theorem norm_sum_eq_rank_iff_pairwise_eq {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α) :
    ‖∑ i : Fin n, α i‖ = n ↔ ∀ i j : Fin n, α i = α j := by
  have hlag := sum_pair_norm_sub_sq hα
  constructor
  · intro heq i j
    have hzero : ∑ a : Fin n, ∑ b : Fin n, ‖α a - α b‖ ^ 2 = 0 := by
      rw [hlag, heq, sub_self, mul_zero]
    have hrow : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        ∑ b : Fin n, ‖α a - α b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖α a - α b‖).mp hzero
    have hcol : ∀ b ∈ (Finset.univ : Finset (Fin n)), ‖α i - α b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg ‖α i - α b‖).mp
        (hrow i (Finset.mem_univ i))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hcol j (Finset.mem_univ j))))
  · intro hpair
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let i₀ : Fin n := ⟨0, hn⟩
      have hconst : (∑ i : Fin n, α i) = (n : ℂ) * α i₀ := by
        calc
          (∑ i : Fin n, α i) = ∑ _i : Fin n, α i₀ := Finset.sum_congr rfl fun i _ ↦ hpair i i₀
          _ = (n : ℂ) * α i₀ := by simp
      rw [hconst, norm_mul, Complex.norm_natCast, hα i₀, mul_one]

/-- Equality characterization in positive rank $n \ge 1$: under `IsTemperedSatake α`, equality
$\|\sum_{i=1}^n \alpha_i\| = n$ holds if and only if $\alpha$ is a constant tuple $i \mapsto z$
for some $z \in \mathbb{C}$ with $\|z\| = 1$. -/
theorem norm_sum_eq_rank_iff_const {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) :
    ‖∑ i : Fin n, α i‖ = n ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ α = fun _ ↦ z := by
  rw [norm_sum_eq_rank_iff_pairwise_eq hα]
  constructor
  · intro hpair
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨α i₀, hα i₀, ?_⟩
    ext i
    exact hpair i i₀
  · rintro ⟨_, _, rfl⟩ _ _
    rfl

/-- $k$-th elementary symmetric Hecke eigenvalue
$e_k(\alpha) = \sum_{S \in \binom{\mathrm{Fin}\,n}{k}} \prod_{i \in S} \alpha_i$, encoding the
normalized unramified Hecke operator on $\bigwedge^k \mathbb{C}^n$. -/
def elemSymmHecke {n : ℕ} (k : ℕ) (α : Fin n → ℂ) : ℂ :=
  ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, α i

/-- Definitional unfolding of `elemSymmHecke`. -/
theorem elemSymmHecke_def {n : ℕ} (k : ℕ) (α : Fin n → ℂ) :
    elemSymmHecke k α = ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, α i := rfl

/-- Zeroth elementary symmetric Hecke eigenvalue equals $1$. -/
@[simp]
theorem elemSymmHecke_zero {n : ℕ} (α : Fin n → ℂ) : elemSymmHecke 0 α = 1 := by
  simp [elemSymmHecke]

/-- First elementary symmetric Hecke eigenvalue equals `heckeTrace α`. -/
theorem elemSymmHecke_one_eq_heckeTrace {n : ℕ} (α : Fin n → ℂ) :
    elemSymmHecke 1 α = heckeTrace α := by
  simp [elemSymmHecke, heckeTrace, Finset.powersetCard_one]

/-- Top-degree $n$-th elementary symmetric Hecke eigenvalue equals `satakeDet α`. -/
theorem elemSymmHecke_rank_eq_satakeDet {n : ℕ} (α : Fin n → ℂ) :
    elemSymmHecke n α = satakeDet α := by
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [elemSymmHecke_def, hpow, Finset.sum_singleton, satakeDet_def]

/-- Elementary symmetric Hecke eigenvalues vanish in degrees $k > n$. -/
theorem elemSymmHecke_eq_zero_of_lt {n k : ℕ} (hk : n < k) (α : Fin n → ℂ) :
    elemSymmHecke k α = 0 := by
  have hempty : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa using hk
  simp [elemSymmHecke, hempty]

/-- Sharp Generalized Ramanujan–Petersson bound for all elementary symmetric Hecke eigenvalues:
under `IsTemperedSatake α`,
$\|\sum_{S \in \binom{\mathrm{Fin}\,n}{k}} \prod_{i \in S} \alpha_i\| \le \binom{n}{k}$. -/
theorem norm_elemSymmHecke_sum_le_choose {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (k : ℕ) :
    ‖∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, α i‖ ≤ Nat.choose n k := by
  calc
    ‖∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, α i‖
        ≤ ∑ S ∈ Finset.powersetCard k Finset.univ, ‖∏ i ∈ S, α i‖ :=
          norm_sum_le (Finset.powersetCard k Finset.univ) (fun S ↦ ∏ i ∈ S, α i)
    _ = ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (1 : ℝ) :=
          Finset.sum_congr rfl fun S _ ↦ hα.norm_prod_subset_eq_one S
    _ = Nat.choose n k := by simp [Finset.card_powersetCard]

/-- Named `elemSymmHecke` form of the $\binom{n}{k}$ Ramanujan–Petersson bound. -/
theorem norm_elemSymmHecke_le_choose {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedSatake α) (k : ℕ) :
    ‖elemSymmHecke k α‖ ≤ Nat.choose n k := norm_elemSymmHecke_sum_le_choose hα k

/-!
### 5. Local Euler Factor Nonvanishing and Two-Sided Bounds on $\mathrm{Re}(s) > 0$
-/

/-- Reciprocal polynomial denominator $\prod_{i=1}^n (1 - \alpha_i q^{-s})$ of the unramified
local $\mathrm{GL}_n(E_w)$ Euler factor at residue cardinality $q$. -/
noncomputable def eulerDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - α i * (q : ℂ) ^ (-s))

/-- Definitional unfolding of `eulerDenom`. -/
theorem eulerDenom_def {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom α q s = ∏ i : Fin n, (1 - α i * (q : ℂ) ^ (-s)) := rfl

/-- In rank $0$, `eulerDenom` equals $1$. -/
@[simp] theorem eulerDenom_zero_rank (α : Fin 0 → ℂ) (q : ℝ) (s : ℂ) : eulerDenom α q s = 1 := rfl

/-- Weyl-permutation invariance of `eulerDenom`. -/
theorem eulerDenom_weylPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    eulerDenom (weylPermuteSatake σ α) q s = eulerDenom α q s :=
  Equiv.prod_comp σ (fun i ↦ 1 - α i * (q : ℂ) ^ (-s))

/-- Unramified local Langlands Euler factor
$L_w(s, \Pi) = \prod_{i=1}^n (1 - \alpha_i q^{-s})^{-1}$, inverse to `eulerDenom α q s`. -/
noncomputable def localEulerFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (eulerDenom α q s)⁻¹

/-- Definitional unfolding of `localEulerFactor`. -/
theorem localEulerFactor_def {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    localEulerFactor α q s = (eulerDenom α q s)⁻¹ := rfl

/-- In rank $0$, `localEulerFactor` equals $1$. -/
@[simp] theorem localEulerFactor_zero_rank (α : Fin 0 → ℂ) (q : ℝ) (s : ℂ) :
    localEulerFactor α q s = 1 := by simp [localEulerFactor]

/-- Weyl-permutation invariance of `localEulerFactor`. -/
theorem localEulerFactor_weylPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) (q : ℝ)
    (s : ℂ) : localEulerFactor (weylPermuteSatake σ α) q s = localEulerFactor α q s := by
  rw [localEulerFactor_def, localEulerFactor_def, eulerDenom_weylPermute]

/-- Exact single-parameter modulus identity: for $q > 1$ and tempered $\alpha$,
$\|\alpha_i q^{-s}\| = q^{-\mathrm{Re}(s)}$. -/
theorem norm_satake_mul_q_cpow_neg {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) (s : ℂ) (i : Fin n) : ‖α i * (q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
  rw [norm_mul, hα i, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hq) (-s), Complex.neg_re]

/-- Strict contraction $q^{-\mathrm{Re}(s)} < 1$ on $\mathrm{Re}(s) > 0$ when $q > 1$. -/
private lemma q_rpow_neg_re_lt_one {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : q ^ (-s.re) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)

/-- For $q > 1$, tempered $\alpha$, and $\mathrm{Re}(s) > 0$, $\|\alpha_i q^{-s}\| < 1$. -/
theorem norm_satake_mul_q_cpow_neg_lt_one {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) (i : Fin n) : ‖α i * (q : ℂ) ^ (-s)‖ < 1 :=
  (norm_satake_mul_q_cpow_neg hα hq s i).trans_lt (q_rpow_neg_re_lt_one hq hs)

/-- Sharp reverse-triangle lower bound $1 - q^{-\mathrm{Re}(s)} \le \|1 - \alpha_i q^{-s}\|$ for
tempered Satake parameters and $q > 1$. -/
theorem one_sub_q_rpow_le_norm_euler_term {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) (s : ℂ) (i : Fin n) :
    1 - q ^ (-s.re) ≤ ‖1 - α i * (q : ℂ) ^ (-s)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (α i * (q : ℂ) ^ (-s))
  rwa [norm_one, norm_satake_mul_q_cpow_neg hα hq s i] at h

/-- Sharp triangle upper bound $\|1 - \alpha_i q^{-s}\| \le 1 + q^{-\mathrm{Re}(s)}$ for tempered
Satake parameters and $q > 1$. -/
theorem norm_euler_term_le_one_add_q_rpow {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) (s : ℂ) (i : Fin n) :
    ‖1 - α i * (q : ℂ) ^ (-s)‖ ≤ 1 + q ^ (-s.re) := by
  have h := norm_sub_le (1 : ℂ) (α i * (q : ℂ) ^ (-s))
  rwa [norm_one, norm_satake_mul_q_cpow_neg hα hq s i] at h

/-- Every linear factor $1 - \alpha_i q^{-s}$ is nonzero for $\mathrm{Re}(s) > 0$. -/
theorem euler_term_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) (i : Fin n) :
    1 - α i * (q : ℂ) ^ (-s) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr (q_rpow_neg_re_lt_one hq hs)).trans_le
    (one_sub_q_rpow_le_norm_euler_term hα hq s i))

/-- Strict nonvanishing of `eulerDenom α q s` across $\mathrm{Re}(s) > 0$ for tempered $\alpha$. -/
theorem eulerDenom_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : eulerDenom α q s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ euler_term_ne_zero hα hq hs i

/-- Strict nonvanishing of `localEulerFactor α q s` across $\mathrm{Re}(s) > 0$. -/
theorem localEulerFactor_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) : localEulerFactor α q s ≠ 0 :=
  inv_ne_zero (eulerDenom_ne_zero hα hq hs)

/-- Exact cancellation `eulerDenom α q s * localEulerFactor α q s = 1` on $\mathrm{Re}(s) > 0$. -/
theorem eulerDenom_mul_localEulerFactor {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    eulerDenom α q s * localEulerFactor α q s = 1 :=
  mul_inv_cancel₀ (eulerDenom_ne_zero hα hq hs)

/-- Quantitative two-sided product inequality for `eulerDenom` on $\mathrm{Re}(s) > 0$:
$(1 - q^{-\mathrm{Re}(s)})^n \le \|\mathrm{eulerDenom}\,\alpha\,q\,s\|
\le (1 + q^{-\mathrm{Re}(s)})^n$. -/
theorem eulerDenom_norm_bounds {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    (1 - q ^ (-s.re)) ^ n ≤ ‖eulerDenom α q s‖ ∧
      ‖eulerDenom α q s‖ ≤ (1 + q ^ (-s.re)) ^ n := by
  have hlow_nn : 0 ≤ 1 - q ^ (-s.re) := (sub_pos.mpr (q_rpow_neg_re_lt_one hq hs)).le
  rw [eulerDenom_def, Complex.norm_prod]
  refine ⟨?_, ?_⟩
  · simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ hlow_nn)
      (fun i _ ↦ one_sub_q_rpow_le_norm_euler_term hα hq s i)
  · simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
      (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ norm_euler_term_le_one_add_q_rpow hα hq s i)

/-- Quantitative two-sided norm bounds for `localEulerFactor` on $\mathrm{Re}(s) > 0$:
$((1 + q^{-\mathrm{Re}(s)})^n)^{-1} \le \|L_w(s, \Pi)\| \le ((1 - q^{-\mathrm{Re}(s)})^n)^{-1}$. -/
theorem localEulerFactor_norm_bounds {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ((1 + q ^ (-s.re)) ^ n)⁻¹ ≤ ‖localEulerFactor α q s‖ ∧
      ‖localEulerFactor α q s‖ ≤ ((1 - q ^ (-s.re)) ^ n)⁻¹ := by
  obtain ⟨hlow, hupp⟩ := eulerDenom_norm_bounds hα hq hs
  have hsub_pos : 0 < (1 - q ^ (-s.re)) ^ n :=
    pow_pos (sub_pos.mpr (q_rpow_neg_re_lt_one hq hs)) n
  have hdenom_pos : 0 < ‖eulerDenom α q s‖ := lt_of_lt_of_le hsub_pos hlow
  rw [localEulerFactor_def, norm_inv]
  exact ⟨inv_anti₀ hdenom_pos hupp, inv_anti₀ hsub_pos hlow⟩

/-- Real-exponent formulation of the two-sided norm bounds for `localEulerFactor` on
$\mathrm{Re}(s) > 0$ using $(1 \pm q^{-\mathrm{Re}(s)})^{-n}$. -/
theorem localEulerFactor_norm_rpow_bounds {n : ℕ} {α : Fin n → ℂ} (hα : IsTemperedSatake α)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    (1 + q ^ (-s.re)) ^ (-(n : ℝ)) ≤ ‖localEulerFactor α q s‖ ∧
      ‖localEulerFactor α q s‖ ≤ (1 - q ^ (-s.re)) ^ (-(n : ℝ)) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hadd_nn : 0 ≤ 1 + q ^ (-s.re) :=
    add_nonneg zero_le_one (Real.rpow_pos_of_pos hqpos (-s.re)).le
  have hsub_nn : 0 ≤ 1 - q ^ (-s.re) := (sub_pos.mpr (q_rpow_neg_re_lt_one hq hs)).le
  rw [Real.rpow_neg hadd_nn, Real.rpow_natCast, Real.rpow_neg hsub_nn, Real.rpow_natCast]
  exact localEulerFactor_norm_bounds hα hq hs

/-- Rankin–Selberg local Euler factor nonvanishing: if $\alpha$ and $\gamma$ are tempered and
$q > 1$, then both `eulerDenom (rankinSelbergSatake α γ) q s` and
`localEulerFactor (rankinSelbergSatake α γ) q s` are nonzero throughout $\mathrm{Re}(s) > 0$. -/
theorem rankinSelberg_localEulerFactor_ne_zero {n m : ℕ} {α : Fin n → ℂ} {γ : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hγ : IsTemperedSatake γ)
    {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    eulerDenom (rankinSelbergSatake α γ) q s ≠ 0 ∧
      localEulerFactor (rankinSelbergSatake α γ) q s ≠ 0 :=
  ⟨eulerDenom_ne_zero (hα.rankinSelberg hγ) hq hs,
    localEulerFactor_ne_zero (hα.rankinSelberg hγ) hq hs⟩

/-!
### 6. Concrete Unit-Circle Producers and the Non-Cuspidal Arthur Sharpness Counterexample
-/

/-- Concrete rank-$n$ Satake tuple with trivial Satake angles $\alpha_i = 1$ for all $i$. -/
def trivialAngleSatake (n : ℕ) : Fin n → ℂ := fun _ ↦ 1

/-- Definitional unfolding of `trivialAngleSatake`. -/
theorem trivialAngleSatake_def (n : ℕ) : trivialAngleSatake n = fun _ ↦ 1 := rfl

/-- Coordinate evaluation of `trivialAngleSatake`. -/
@[simp] theorem trivialAngleSatake_apply (n : ℕ) (i : Fin n) : trivialAngleSatake n i = 1 := rfl

/-- The trivial-angle Satake tuple `(1, ..., 1)` is tempered for every $n \in \mathbb{N}$. -/
theorem isTemperedSatake_trivialAngle (n : ℕ) : IsTemperedSatake (trivialAngleSatake n) :=
  fun _ ↦ norm_one

/-- Bundled concrete `TemperedSatakeParam` producer `(1, ..., 1)` in every rank $n$. -/
def trivialAngleTuple (n : ℕ) : TemperedSatakeParam n :=
  ⟨trivialAngleSatake n, isTemperedSatake_trivialAngle n⟩

/-- Definitional unfolding of `trivialAngleTuple`. -/
theorem trivialAngleTuple_def (n : ℕ) :
    trivialAngleTuple n = ⟨trivialAngleSatake n, isTemperedSatake_trivialAngle n⟩ := rfl

/-- Sharpness of the Ramanujan–Petersson Hecke bounds: `trivialAngleSatake n` achieves equality
$\|\mathrm{heckeTrace}\| = n$ and $\|e_k\| = \binom{n}{k}$ simultaneously. -/
theorem norm_hecke_and_elemSymm_trivialAngle (n k : ℕ) :
    ‖heckeTrace (trivialAngleSatake n)‖ = n ∧
      ‖elemSymmHecke k (trivialAngleSatake n)‖ = Nat.choose n k :=
  ⟨by simp [heckeTrace, trivialAngleSatake],
    by simp [elemSymmHecke, trivialAngleSatake, Finset.card_powersetCard]⟩

/-- Sharpness of the lower `eulerDenom` bound on the positive real axis $s = \sigma > 0$:
`trivialAngleSatake n` attains $(1 - q^{-\sigma})^n$ identically. -/
theorem norm_eulerDenom_trivialAngle_real (n : ℕ) {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 0 < σ) :
    ‖eulerDenom (trivialAngleSatake n) q (σ : ℂ)‖ = (1 - q ^ (-σ)) ^ n := by
  have hqnn : 0 ≤ q := (lt_trans zero_lt_one hq).le
  have hsub_nn : 0 ≤ 1 - q ^ (-σ) :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hσ))).le
  have hcast : (q : ℂ) ^ (-(σ : ℂ)) = ((q ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]
    exact (Complex.ofReal_cpow hqnn (-σ)).symm
  rw [eulerDenom_def, Complex.norm_prod]
  suffices (∏ i : Fin n, ‖1 - trivialAngleSatake n i * (q : ℂ) ^ (-(σ : ℂ))‖) =
      ∏ _i : Fin n, (1 - q ^ (-σ)) by simpa using this
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [trivialAngleSatake_apply, one_mul, hcast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg hsub_nn]

/-- Concrete rank-$n$ Satake tuple with half-turn Satake angles $\alpha_i = -1$ for all $i$. -/
def negAngleSatake (n : ℕ) : Fin n → ℂ := fun _ ↦ -1

/-- Definitional unfolding of `negAngleSatake`. -/
theorem negAngleSatake_def (n : ℕ) : negAngleSatake n = fun _ ↦ -1 := rfl

/-- Coordinate evaluation of `negAngleSatake`. -/
@[simp] theorem negAngleSatake_apply (n : ℕ) (i : Fin n) : negAngleSatake n i = -1 := rfl

/-- The half-turn Satake tuple `(-1, ..., -1)` is tempered for every $n \in \mathbb{N}$. -/
theorem isTemperedSatake_negAngle (n : ℕ) : IsTemperedSatake (negAngleSatake n) :=
  fun _ ↦ by simp [negAngleSatake]

/-- Bundled concrete `TemperedSatakeParam` producer `(-1, ..., -1)` in every rank $n$. -/
def negAngleTuple (n : ℕ) : TemperedSatakeParam n :=
  ⟨negAngleSatake n, isTemperedSatake_negAngle n⟩

/-- Definitional unfolding of `negAngleTuple`. -/
theorem negAngleTuple_def (n : ℕ) :
    negAngleTuple n = ⟨negAngleSatake n, isTemperedSatake_negAngle n⟩ := rfl

/-- Sharpness of the upper `eulerDenom` bound on the positive real axis $s = \sigma$:
`negAngleSatake n` attains $(1 + q^{-\sigma})^n$ identically. -/
theorem norm_eulerDenom_negAngle_real (n : ℕ) {q : ℝ} (hq : 1 < q) (σ : ℝ) :
    ‖eulerDenom (negAngleSatake n) q (σ : ℂ)‖ = (1 + q ^ (-σ)) ^ n := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hadd_nn : 0 ≤ 1 + q ^ (-σ) := add_nonneg zero_le_one (Real.rpow_pos_of_pos hqpos (-σ)).le
  have hcast : (q : ℂ) ^ (-(σ : ℂ)) = ((q ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]
    exact (Complex.ofReal_cpow hqpos.le (-σ)).symm
  rw [eulerDenom_def, Complex.norm_prod]
  suffices (∏ i : Fin n, ‖1 - negAngleSatake n i * (q : ℂ) ^ (-(σ : ℂ))‖) =
      ∏ _i : Fin n, (1 + q ^ (-σ)) by simpa using this
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : (1 : ℂ) - (-1) * ((q ^ (-σ) : ℝ) : ℂ) = ((1 + q ^ (-σ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [negAngleSatake_apply, hcast, hsub, Complex.norm_of_nonneg hadd_nn]

/-- Concrete dihedral/CM $\mathrm{GL}_2$ Satake pair $(i, -i)$ at an inert supersingular place. -/
def cmDihedralSatake : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Definitional unfolding of `cmDihedralSatake`. -/
theorem cmDihedralSatake_def : cmDihedralSatake = ![Complex.I, -Complex.I] := rfl

/-- The dihedral/CM Satake pair $(i, -i)$ on $\mathrm{Fin}\,2$ is tempered. -/
theorem isTemperedSatake_cmDihedral : IsTemperedSatake cmDihedralSatake := by
  intro i
  fin_cases i
  · simp [cmDihedralSatake]
  · simp [cmDihedralSatake]

/-- Bundled concrete dihedral/CM `TemperedSatakeParam 2`. -/
def cmDihedralTuple : TemperedSatakeParam 2 := ⟨cmDihedralSatake, isTemperedSatake_cmDihedral⟩

/-- Definitional unfolding of `cmDihedralTuple`. -/
theorem cmDihedralTuple_def :
    cmDihedralTuple = ⟨cmDihedralSatake, isTemperedSatake_cmDihedral⟩ := rfl

/-- The supersingular dihedral/CM Satake pair $(i, -i)$ has vanishing Hecke trace and trivial
central character $\det(i, -i) = 1$. -/
theorem cmDihedralSatake_trace_and_det :
    heckeTrace cmDihedralSatake = 0 ∧ satakeDet cmDihedralSatake = 1 :=
  ⟨by simp [heckeTrace, cmDihedralSatake, Fin.sum_univ_two],
    by simp [satakeDet, cmDihedralSatake, Fin.prod_univ_two]⟩

/-- Concrete $\mathrm{GL}_3$ Satake triple consisting of the three cube roots of unity
$(1, \zeta_3, \zeta_3^2)$ in $\mathbb{C}$. -/
noncomputable def cubicRootsSatake : Fin 3 → ℂ :=
  ![1, (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2, (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2]

/-- Definitional unfolding of `cubicRootsSatake`. -/
theorem cubicRootsSatake_def : cubicRootsSatake =
    ![1, (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2, (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2] := rfl

/-- Every coordinate of `cubicRootsSatake` satisfies $z^3 = 1$. -/
theorem cubicRootsSatake_pow_three_eq_one (i : Fin 3) : (cubicRootsSatake i) ^ 3 = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  let ζ : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  let ζ' : ℂ := (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2
  have hzeta_sq : ζ ^ 2 = ζ' := by
    have h1 : ζ ^ 2 =
        (1 - 2 * (Real.sqrt 3 : ℂ) * Complex.I + ((Real.sqrt 3 : ℂ)) ^ 2 * Complex.I ^ 2) / 4 := by
      dsimp [ζ]
      ring
    rw [h1, hsq3, Complex.I_sq]
    dsimp [ζ']
    ring
  have hzetabar_sq : ζ' ^ 2 = ζ := by
    have h1 : ζ' ^ 2 =
        (1 + 2 * (Real.sqrt 3 : ℂ) * Complex.I + ((Real.sqrt 3 : ℂ)) ^ 2 * Complex.I ^ 2) / 4 := by
      dsimp [ζ']
      ring
    rw [h1, hsq3, Complex.I_sq]
    dsimp [ζ]
    ring
  have hprod : ζ' * ζ = 1 := by
    have h1 : ζ' * ζ = (1 - ((Real.sqrt 3 : ℂ)) ^ 2 * Complex.I ^ 2) / 4 := by
      dsimp [ζ, ζ']
      ring
    rw [h1, hsq3, Complex.I_sq]
    ring
  fin_cases i
  · simp [cubicRootsSatake]
  · change ζ ^ 3 = 1
    rw [pow_succ, hzeta_sq]
    exact hprod
  · change ζ' ^ 3 = 1
    rw [pow_succ, hzetabar_sq, mul_comm]
    exact hprod

/-- The cube-roots-of-unity Satake triple on $\mathrm{Fin}\,3$ is tempered. -/
theorem isTemperedSatake_cubicRoots : IsTemperedSatake cubicRootsSatake :=
  fun i ↦ Complex.norm_eq_one_of_pow_eq_one (cubicRootsSatake_pow_three_eq_one i) (by norm_num)

/-- Bundled concrete cyclotomic `TemperedSatakeParam 3`. -/
noncomputable def cubicRootsTuple : TemperedSatakeParam 3 :=
  ⟨cubicRootsSatake, isTemperedSatake_cubicRoots⟩

/-- Definitional unfolding of `cubicRootsTuple`. -/
theorem cubicRootsTuple_def :
    cubicRootsTuple = ⟨cubicRootsSatake, isTemperedSatake_cubicRoots⟩ := rfl

/-- The cube-roots-of-unity Satake triple has vanishing Hecke trace and unit Satake determinant. -/
theorem cubicRootsSatake_trace_and_det :
    heckeTrace cubicRootsSatake = 0 ∧ satakeDet cubicRootsSatake = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hc0 : cubicRootsSatake 0 = 1 := rfl
  have hc1 : cubicRootsSatake 1 = (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := rfl
  have hc2 : cubicRootsSatake 2 = (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := rfl
  constructor
  · rw [heckeTrace_def, Fin.sum_univ_three, hc0, hc1, hc2]
    ring
  · rw [satakeDet_def, Fin.prod_univ_three, hc0, hc1, hc2]
    have h1 : (1 : ℂ) * ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) *
        ((-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2) =
        (1 - ((Real.sqrt 3 : ℂ)) ^ 2 * Complex.I ^ 2) / 4 := by ring
    rw [h1, hsq3, Complex.I_sq]
    ring

/-- Canonical non-cuspidal Satake parameter pair $(\sqrt{q}, (\sqrt{q})^{-1})$ of the residual
trivial representation $\mathbf{1}_{\mathrm{GL}_2(E_w)}$ in its Arthur packet. -/
noncomputable def trivialRepGL2Satake (q : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹]

/-- Definitional unfolding of `trivialRepGL2Satake`. -/
theorem trivialRepGL2Satake_def (q : ℝ) :
    trivialRepGL2Satake q = ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] := rfl

/-- First Satake parameter of `trivialRepGL2Satake q` is $\sqrt{q}$. -/
@[simp]
theorem trivialRepGL2Satake_zero (q : ℝ) :
    trivialRepGL2Satake q 0 = (Real.sqrt q : ℂ) := rfl

/-- Second Satake parameter of `trivialRepGL2Satake q` is $(\sqrt{q})^{-1}$. -/
@[simp]
theorem trivialRepGL2Satake_one (q : ℝ) :
    trivialRepGL2Satake q 1 = ((Real.sqrt q : ℂ))⁻¹ := rfl

/-- Despite being non-tempered for $q > 1$, `trivialRepGL2Satake q` has unit central character
$\alpha_0 \alpha_1 = 1$. -/
theorem trivialRepGL2Satake_unit_central_char {q : ℝ} (hq : 1 < q) :
    trivialRepGL2Satake q 0 * trivialRepGL2Satake q 1 = 1 := by
  have hsqrt_ne : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_trans zero_lt_one hq)).ne'
  rw [trivialRepGL2Satake_zero, trivialRepGL2Satake_one]
  exact mul_inv_cancel₀ hsqrt_ne

/-- `trivialRepGL2Satake q` is self-contragredient up to the nontrivial Weyl transposition
$\mathrm{swap}(0, 1)$ on $\mathrm{Fin}\,2$, so $\{\alpha_0, \alpha_1\} = \{\alpha_0^{-1},
\alpha_1^{-1}\}$. -/
theorem trivialRepGL2Satake_self_contragredient (q : ℝ) :
    contragredientSatake (trivialRepGL2Satake q) =
        weylPermuteSatake (Equiv.swap 0 1) (trivialRepGL2Satake q) ∧
      ({trivialRepGL2Satake q 0, trivialRepGL2Satake q 1} : Set ℂ) =
        {(trivialRepGL2Satake q 0)⁻¹, (trivialRepGL2Satake q 1)⁻¹} := by
  constructor
  · ext i
    fin_cases i
    · simp [contragredientSatake, weylPermuteSatake, trivialRepGL2Satake]
    · simp [contragredientSatake, weylPermuteSatake, trivialRepGL2Satake]
  · simp only [trivialRepGL2Satake_zero, trivialRepGL2Satake_one, inv_inv]
    exact Set.pair_comm _ _

/-- For $q > 1$, the non-cuspidal trivial-representation Satake pair $(\sqrt{q}, 1/\sqrt{q})$ is
not tempered. -/
theorem not_isTemperedSatake_trivialRepGL2 {q : ℝ} (hq : 1 < q) :
    ¬ IsTemperedSatake (trivialRepGL2Satake q) := by
  intro htemp
  have h0 : ‖trivialRepGL2Satake q 0‖ = 1 := htemp 0
  rw [trivialRepGL2Satake_zero, Complex.norm_of_nonneg (Real.sqrt_nonneg q)] at h0
  have hgt : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hq
  linarith

/-- For $q > 1$, the non-cuspidal trivial representation of $\mathrm{GL}_2(E_w)$ strictly violates
the Ramanujan–Petersson Hecke bound: $2 < \|\sqrt{q} + 1/\sqrt{q}\|$. -/
theorem ramanujan_bound_violated_trivialRepGL2 {q : ℝ} (hq : 1 < q) :
    2 < ‖trivialRepGL2Satake q 0 + trivialRepGL2Satake q 1‖ := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hsqrt_gt : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hq
  have hsum_nn : 0 ≤ Real.sqrt q + (Real.sqrt q)⁻¹ := by positivity
  have hdiff_pos : 0 < (Real.sqrt q - 1) ^ 2 / Real.sqrt q :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hsqrt_gt)) hsqrt_pos
  have halg : Real.sqrt q + (Real.sqrt q)⁻¹ - 2 = (Real.sqrt q - 1) ^ 2 / Real.sqrt q := by
    field_simp [hsqrt_pos.ne']
    ring
  rw [trivialRepGL2Satake_zero, trivialRepGL2Satake_one, ← Complex.ofReal_inv,
    ← Complex.ofReal_add, Complex.norm_of_nonneg hsum_nn]
  linarith

/-- The special point $s = 1/2 \in \mathbb{C}$ lies strictly inside the open right half-plane
$\mathrm{Re}(s) > 0$. -/
theorem half_re_pos : 0 < (1 / 2 : ℂ).re := by norm_num

/-- For $q > 1$, the Euler denominator of `trivialRepGL2Satake q` vanishes at $s = 1/2$ inside
$\mathrm{Re}(s) > 0$, producing a right-half-plane pole of the local $L$-factor. -/
theorem eulerDenom_trivialRepGL2_half_eq_zero {q : ℝ} (hq : 1 < q) :
    eulerDenom (trivialRepGL2Satake q) q (1 / 2 : ℂ) = 0 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
  have hcpow : (q : ℂ) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt q)⁻¹ : ℝ) : ℂ) := by
    have hexp : (-(1 / 2 : ℂ)) = ((-(1 / (2 : ℝ)) : ℝ) : ℂ) := by norm_num
    rw [hexp, ← Complex.ofReal_cpow hqpos.le, Real.rpow_neg hqpos.le, ← Real.sqrt_eq_rpow]
  have hfactor0 : 1 - trivialRepGL2Satake q 0 * (q : ℂ) ^ (-(1 / 2 : ℂ)) = 0 := by
    rw [trivialRepGL2Satake_zero, hcpow, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_ne,
      Complex.ofReal_one, sub_self]
  rw [eulerDenom_def, Fin.prod_univ_two, hfactor0, zero_mul]

/-- Complete sharpness theorem for the residual/Arthur $\mathrm{GL}_2$ trivial representation:
for $q > 1$, `trivialRepGL2Satake q` has unit central character and Weyl self-contragredient
symmetry, yet fails `IsTemperedSatake`, violates the Ramanujan–Petersson trace bound $2$, and has
a zero of `eulerDenom` at $s = 1/2$ inside $\mathrm{Re}(s) > 0$. -/
theorem trivialRepGL2_arthur_counterexample {q : ℝ} (hq : 1 < q) :
    trivialRepGL2Satake q 0 * trivialRepGL2Satake q 1 = 1 ∧
      ({trivialRepGL2Satake q 0, trivialRepGL2Satake q 1} : Set ℂ) =
        {(trivialRepGL2Satake q 0)⁻¹, (trivialRepGL2Satake q 1)⁻¹} ∧
      ¬ IsTemperedSatake (trivialRepGL2Satake q) ∧
      2 < ‖trivialRepGL2Satake q 0 + trivialRepGL2Satake q 1‖ ∧
      eulerDenom (trivialRepGL2Satake q) q (1 / 2 : ℂ) = 0 :=
  ⟨trivialRepGL2Satake_unit_central_char hq,
    (trivialRepGL2Satake_self_contragredient q).2,
    not_isTemperedSatake_trivialRepGL2 hq,
    ramanujan_bound_violated_trivialRepGL2 hq,
    eulerDenom_trivialRepGL2_half_eq_zero hq⟩

end GaloisRepresentations.RamanujanWeightPurity.TemperedSatakeBound

end
