/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceBase
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.MomentZeta

/-!
# Hasse–Weil Zeta Functions, Curve $L$-Functions, Ground Realizations, and Sharpness

Hasse–Weil zeta rationality and algebraic/complex Poincaré-duality functional equations,
affine-curve local-system $L$-function rationality and pole-free discs, and concrete ground
realizations on `ℙ¹`, `ℙ¹ × ℙ¹`, and `U = ℙ¹ \ {0, ∞}` with drop-one sharpness refutations
for non-proper `𝔸¹` and wrong multiplier `λ = 1 ≠ q` (under standard Lean axioms).

## References
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS **43** (1974), 273–307.
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980.
-/

public noncomputable section

open Polynomial PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceBase
open Module (finrank finBasis)
open Finset (mem_filter mem_range mem_Icc sum_congr prod_congr range Icc sum_range_succ
  sum_eq_zero sum_eq_single prod_pair prod_singleton prod_union mem_union)
open LinearMap (trace det toMatrix mem_ker mem_range range_zero ker_zero)
open PowerSeries (constantCoeff coeff_mk coeff_succ_X_mul
  coeff_zero_eq_constantCoeff coeff_zero_eq_constantCoeff_apply)
open Multiset (map_cons prod_cons mem_cons_self mem_cons_of_mem)
open Submodule (range_subtype ker_mkQ mem_span_singleton)
open _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators Matrix FiniteEtaleCohomMod ProjCohomMod
open scoped PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceBase

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceFormula

universe u v w

section AuxHelpers
variable {K : Type*} [Field K]
private lemma linearMap_pow_comp {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (g : V →ₗ[K] W) (T₁ : V →ₗ[K] V) (T₂ : W →ₗ[K] W)
    (hc : T₂.comp g = g.comp T₁) (m : ℕ) : (T₂ ^ m).comp g = g.comp (T₁ ^ m) := by
  induction m with
  | zero => ext _; rfl
  | succ k ih =>
    ext x; simp only [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
    rw [show (T₂ ^ k) (g x) = g ((T₁ ^ k) x) from congr($ih x), ← LinearMap.comp_apply, hc]; rfl
private lemma trace_subsingleton {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hsub : Subsingleton W) (T : W →ₗ[K] W) : trace K W T = 0 := by
  let b := finBasis K W; rw [LinearMap.trace_eq_matrix_trace K b T, Matrix.trace]
  exact sum_eq_zero fun i _ ↦ by simp [LinearMap.toMatrix_apply, hsub.elim (T (b i)) 0]
private lemma charpoly_subsingleton {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hfr : finrank K W = 0) (T : W →ₗ[K] W) : T.charpoly = 1 := by
  rw [← LinearMap.charpoly_toMatrix T (finBasis K W)]
  exact @Matrix.charpoly_isEmpty _ _ _ _ _ (isEmpty_iff.mpr fun x ↦ by have := x.2; omega) _
private lemma trace_smul_id_pow {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (c : K) (m : ℕ) : trace K W ((c • (LinearMap.id : W →ₗ[K] W)) ^ m) = c ^ m * finrank K W := by
  change trace K W ((c • (1 : Module.End K W)) ^ m) = _
  rw [_root_.smul_pow, one_pow, map_smul, smul_eq_mul, LinearMap.trace_one]
private lemma charpoly_smul_id_one {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hfr : finrank K W = 1) (c : K) : (c • (LinearMap.id : W →ₗ[K] W)).charpoly = X - C c := by
  let b := (finBasis K W).reindex (finCongr hfr)
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly, Matrix.charmatrix]; simp [map_smul]
end AuxHelpers

/-! ### 3. Hasse–Weil Zeta Rationality, Functional Equation, and Curve `L`-Function Disc -/

section ZetaAndLFunctions
variable {K : Type u} [Field K]

private lemma X_mul_derivative_one_sub_C_mul_X {R : Type*} [CommRing R] (α : R) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X) =
      PowerSeries.mk (fun m ↦ if m = 0 then 0 else -(α ^ m)) *
        (1 - PowerSeries.C α * PowerSeries.X) := by
  let f : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else -(α ^ m)
  change _ = f * _; rw [show f * (1 - PowerSeries.C α * PowerSeries.X) =
    f - PowerSeries.C α * (PowerSeries.X * f) by ring]
  ext k; rcases k with _ | _ | s
  · simp [coeff_zero_eq_constantCoeff, f]
  · simp [coeff_succ_X_mul, f]
  · simp [coeff_succ_X_mul, PowerSeries.coeff_X, f, pow_succ]; ring
/-- Recursive coefficients of `exp(∑_{m ≥ 1} (N_m / m) t^m)` over an arbitrary field `K`. -/
@[expose] def expSeriesCoeffField (N : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : K)⁻¹ * ∑ j : Fin (n + 1), N (j.1 + 1) * expSeriesCoeffField N (n - j.1)
termination_by n => n
/-- Exact agreement of `expSeriesCoeffField` over `ℚ` with `Dwork.expSeriesCoeff`. -/
theorem expSeriesCoeffField_rat_eq_dwork (M : ℕ → ℤ) (n : ℕ) :
    expSeriesCoeffField (fun m ↦ (M m : ℚ)) n = Dwork.expSeriesCoeff M n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [expSeriesCoeffField, Dwork.expSeriesCoeff_zero]
    | succ r =>
      rw [expSeriesCoeffField, Dwork.expSeriesCoeff_succ]
      congr 1; exact sum_congr rfl fun j _ ↦ by rw [ih (r - j.1) (by omega)]
/-- Formal exponential zeta series `Z_N(t) = exp(∑_{m ≥ 1} (N_m / m) t^m) ∈ K⟦t⟧`. -/
@[expose] def formalZetaSeries (N : ℕ → K) : PowerSeries K := PowerSeries.mk (expSeriesCoeffField N)
/-- Constant coefficient of `formalZetaSeries N` is `1`. -/
@[simp] theorem constantCoeff_formalZetaSeries (N : ℕ → K) :
    constantCoeff (formalZetaSeries N) = 1 := by
  rw [formalZetaSeries, PowerSeries.constantCoeff_mk, expSeriesCoeffField]
/-- Logarithmic-derivative ODE `X * Z'(X) = (∑_{m ≥ 1} N_m X^m) * Z(X)` for `formalZetaSeries`. -/
theorem X_mul_derivative_formalZetaSeries [CharZero K] (N : ℕ → K) :
    PowerSeries.X * PowerSeries.derivative (formalZetaSeries N) =
      PowerSeries.mk (fun m ↦ if m = 0 then 0 else N m) * formalZetaSeries N := by
  ext m; cases m with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [coeff_mk, ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false,
      formalZetaSeries]
    rw [expSeriesCoeffField, mul_comm, ← Nat.cast_succ,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Fin.sum_univ_eq_sum_range (fun j ↦ N (j + 1) * expSeriesCoeffField N (r - j)) (r + 1)]
    exact sum_congr rfl fun j _ ↦ by congr 2; omega
/-- ODE uniqueness in `PowerSeries K` over `CharZero K`. -/
theorem powerSeries_eq_of_X_mul_derivative [CharZero K] {F G L : PowerSeries K}
    (h0 : constantCoeff F = constantCoeff G) (hL0 : constantCoeff L = 0)
    (hF : PowerSeries.X * PowerSeries.derivative F = L * F)
    (hG : PowerSeries.X * PowerSeries.derivative G = L * G) : F = G := by
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using h0
    | succ r =>
      have hF' := congrArg (PowerSeries.coeff (r + 1)) hF
      have hG' := congrArg (PowerSeries.coeff (r + 1)) hG
      rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hF' hG'
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
          PowerSeries.coeff p.1 L * PowerSeries.coeff p.2 F =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
          PowerSeries.coeff p.1 L * PowerSeries.coeff p.2 G := sum_congr rfl fun p hp ↦ by
        by_cases hp1 : p.1 = 0
        · rw [hp1, coeff_zero_eq_constantCoeff_apply, hL0, zero_mul, zero_mul]
        · rw [ih p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      rw [hsum, ← hG'] at hF'; exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero r) hF'

section HasseWeilZeta
/-- Index set of degrees in `0..2d` with parity `r` mod `2`. -/
abbrev degSet (d r : ℕ) : Finset ℕ := (range (2 * d + 1)).filter (· % 2 = r)
variable {d : ℕ} {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
  [∀ i, FiniteDimensional K (H i)] {P : PoincareCupSpace K d H} {lam : Kˣ}
/-- Alternating Lefschetz trace count `N_m(F) = ∑_{i=0}^{2d} (-1)^i Tr(F_i^m)`. -/
@[expose] def lefschetzPointCount (F : GradedCupEndo P lam) (m : ℕ) : K :=
  ∑ i ∈ range (2 * d + 1), (-1 : K) ^ i * trace K (H i) ((F.map i) ^ m)
/-- Even-degree product `∏_{i even} det(1 - t F_i) ∈ K[t]`. -/
@[expose] def zetaEvenPoly (F : GradedCupEndo P lam) : Polynomial K :=
  ∏ i ∈ degSet d 0, revCharpoly (F.map i)
/-- Odd-degree product `∏_{i odd} det(1 - t F_i) ∈ K[t]`. -/
@[expose] def zetaOddPoly (F : GradedCupEndo P lam) : Polynomial K :=
  ∏ i ∈ degSet d 1, revCharpoly (F.map i)
/-- Cohomological Euler characteristic `χ(H) = ∑_{i=0}^{2d} (-1)^i dim_K H^i ∈ ℤ`. -/
@[expose] def eulerChar (d : ℕ) (H : ℕ → Type v) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] :
    ℤ :=
  ∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (finrank K (H i) : ℤ)
private lemma sum_filter_even_odd {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    (∑ i ∈ range n, (-1 : R) ^ i * f i) =
      (∑ i ∈ (range n).filter (· % 2 = 0), f i) - (∑ i ∈ (range n).filter (· % 2 = 1), f i) := by
  rw [← Finset.sum_filter_add_sum_filter_not (range n) (· % 2 = 0),
    show (range n).filter (fun i ↦ ¬ i % 2 = 0) = (range n).filter (· % 2 = 1) by
      ext i; simp only [mem_filter, mem_range]; omega,
    sum_congr rfl fun i hi ↦ by
      rw [show i = 2 * (i / 2) by have := (mem_filter.mp hi).2; omega, pow_mul, neg_one_sq,
        one_pow, one_mul], sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; exact sum_congr rfl fun i hi ↦ by
    rw [show i = 2 * (i / 2) + 1 by have := (mem_filter.mp hi).2; omega,
      pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
private lemma prod_filter_reflect {M : Type*} [CommMonoid M] (d r : ℕ) (hr : r < 2) (g : ℕ → M) :
    ∏ i ∈ degSet d r, g i = ∏ i ∈ degSet d r, g (2 * d - i) :=
  Finset.prod_bij (fun i _ ↦ 2 * d - i)
    (fun i hi ↦ mem_filter.mpr ⟨mem_range.mpr (by omega), by
      have := mem_range.mp (mem_filter.mp hi).1; have := (mem_filter.mp hi).2; omega⟩)
    (fun _ h₁ _ h₂ _ ↦ by
      have := mem_range.mp (mem_filter.mp h₁).1; have := mem_range.mp (mem_filter.mp h₂).1; omega)
    (fun j hj ↦ ⟨2 * d - j, mem_filter.mpr ⟨mem_range.mpr (by omega), by
      have := mem_range.mp (mem_filter.mp hj).1; have := (mem_filter.mp hj).2; omega⟩,
      by have := mem_range.mp (mem_filter.mp hj).1; omega⟩)
    (fun i hi ↦ congrArg g (by have := mem_range.mp (mem_filter.mp hi).1; omega))
omit [∀ i, FiniteDimensional K (H i)] in
private lemma eulerChar_eq_even_sub_odd :
    eulerChar (K := K) d H = ((∑ i ∈ degSet d 0, finrank K (H i) : ℕ) : ℤ) -
      ((∑ i ∈ degSet d 1, finrank K (H i) : ℕ) : ℤ) := by
  unfold eulerChar degSet; rw [sum_filter_even_odd, Nat.cast_sum, Nat.cast_sum]
/-- Functional equation scalar `C_FE(F) = (-1)^χ * (∏_{even} det F_i) / (∏_{odd} det F_i) ∈ Kˣ`. -/
@[expose] def functionalEqConst (F : GradedCupEndo P lam) : Kˣ :=
  ((-1 : Kˣ) ^ eulerChar (K := K) d H) * (∏ i ∈ degSet d 0, (F.mapEquiv i).isUnit_det'.unit) *
    (∏ i ∈ degSet d 1, (F.mapEquiv i).isUnit_det'.unit)⁻¹
private lemma coe_det_unit_prod (F : GradedCupEndo P lam) (s : Finset ℕ) :
    ((∏ i ∈ s, (F.mapEquiv i).isUnit_det'.unit : Kˣ) : K) = ∏ i ∈ s, det (F.map i) := by
  rw [← Units.coeHom_apply, map_prod]; rfl
/-- Exact square identity `(functionalEqConst F)^2 = λ ^ χ` in `K`. -/
theorem functionalEqConst_sq (F : GradedCupEndo P lam) :
    ((functionalEqConst F : Kˣ) : K) ^ 2 = (lam : K) ^ eulerChar (K := K) d H := by
  have hpair : ∀ r < 2, (∏ i ∈ degSet d r, det (F.map i)) ^ 2 =
      (lam : K) ^ (∑ i ∈ degSet d r, finrank K (H i)) := fun r hr ↦ by
    rw [sq, ← Finset.prod_pow_eq_pow_sum]
    conv_lhs => rhs; rw [prod_filter_reflect d r hr (fun i ↦ det (F.map i))]
    rw [← Finset.prod_mul_distrib]; exact prod_congr rfl fun i hi ↦ F.det_mul_det_eq_pow
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)))
  have hneg_sq : (((-1 : Kˣ) ^ eulerChar (K := K) d H : Kˣ) : K) ^ 2 = 1 := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, show (-1 : K) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, one_zpow]
  simp only [functionalEqConst, Units.val_mul, Units.val_inv_eq_inv_val, coe_det_unit_prod,
    mul_pow, inv_pow, hneg_sq, one_mul]
  rw [hpair 0 (by omega), hpair 1 (by omega), eulerChar_eq_even_sub_odd (K := K) (d := d) (H := H),
    zpow_sub₀ lam.ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]
end HasseWeilZeta

/-- **Pole-Free Disc Theorem**: `∀ α ∈ roots(T.charpoly), ‖α‖ ≤ R⁻¹` implies `revCharpoly T`
is normalized (`coeff 0 = 1`) and nonzero on `{t ∈ ℂ | ‖t‖ < R}`. -/
theorem revCharpoly_ne_zero_of_norm_lt {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (ι : K →+* ℂ) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ α ∈ (T.charpoly.map ι).roots, ‖α‖ ≤ R⁻¹) :
    (revCharpoly T).coeff 0 = 1 ∧ ∀ t : ℂ, ‖t‖ < R → (revCharpoly T).eval₂ ι t ≠ 0 := by
  refine ⟨revCharpoly_coeff_zero T, fun t ht h0 ↦ ?_⟩
  rw [← eval_map, revCharpoly_map_eq_prod_roots T ι, eval_multiset_prod] at h0
  obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hp
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hp0
  have hlt : ‖α * t‖ < 1 := by
    rw [norm_mul, ← inv_mul_cancel₀ hR.ne']
    exact (mul_le_mul_of_nonneg_right (hbound α hα) (norm_nonneg t)).trans_lt
      (mul_lt_mul_of_pos_left ht (inv_pos.mpr hR))
  rw [← hp0, norm_one] at hlt; exact lt_irrefl 1 hlt

section CurveLFunction
variable {Pts : ℕ → Type w} [∀ r, Fintype (Pts r)] {Stalk : ∀ r, Pts r → Type v}
  [∀ r x, AddCommGroup (Stalk r x)] [∀ r x, Module K (Stalk r x)]
  [∀ r x, FiniteDimensional K (Stalk r x)] (frobLocal : ∀ r x, Stalk r x →ₗ[K] Stalk r x)
/-- Inverse local Euler factor `det(1 - t^r T)⁻¹` in `PowerSeries K`. -/
abbrev localEulerInv {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (r : ℕ) : PowerSeries K :=
  (((revCharpoly T).comp (X ^ r) : Polynomial K) : PowerSeries K)⁻¹
/-- Partial Euler product `∏_{1 ≤ deg x ≤ N} det(1 - t^{deg x} Frob_x)⁻¹` in `PowerSeries K`. -/
@[expose] def partialEulerProduct (N : ℕ) : PowerSeries K :=
  ∏ r ∈ Icc 1 N, ∏ x : Pts r, localEulerInv (frobLocal r x) r
/-- Canonical infinite Euler product `L(U, ℱ, t) = ∏_x det(1 - t^{deg x} Frob_x)⁻¹ ∈ K⟦t⟧`. -/
@[expose] def eulerProductSeries : PowerSeries K :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff k (partialEulerProduct frobLocal k)
private lemma poly_comp_X_pow_coe (p : Polynomial K) {r : ℕ} (hr : r ≠ 0) :
    ((p.comp (X ^ r) : Polynomial K) : PowerSeries K) =
      (p : PowerSeries K).subst (PowerSeries.X ^ r : PowerSeries K) := by
  rw [PowerSeries.subst_coe (PowerSeries.HasSubst.X_pow hr)]
  induction p using Polynomial.induction_on' with
  | add _ _ hf hg => rw [Polynomial.add_comp, Polynomial.coe_add, map_add, hf, hg]
  | monomial n a => simp only [monomial_comp, C_mul_X_pow_eq_monomial, coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow, aeval_monomial, PowerSeries.C_eq_algebraMap, ← pow_mul]
private lemma coeff_eq_one_trunc_mul {F G : PowerSeries K} {k : ℕ}
    (hG : ∀ j ≤ k, PowerSeries.coeff j G = if j = 0 then 1 else 0) :
    PowerSeries.coeff k (F * G) = PowerSeries.coeff k F := by
  rw [PowerSeries.coeff_mul, sum_eq_single (k, 0)]
  · rw [hG 0 (Nat.zero_le k), ite_eq_left rfl, mul_one]
  · intro p hp hne
    have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega) h0)
    rw [hG p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega),
      ite_eq_right hp2, mul_zero]
  · exact fun h ↦ (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k))).elim
private lemma prod_coeff_trunc {ι : Type*} (s : Finset ι) (F : ι → PowerSeries K)
    (k : ℕ) (hF : ∀ a ∈ s, ∀ j ≤ k, PowerSeries.coeff j (F a) = if j = 0 then 1 else 0) :
    ∀ j ≤ k, PowerSeries.coeff j (∏ a ∈ s, F a) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [PowerSeries.coeff_one]
  | insert a s has ih =>
    intro j hj; rw [Finset.prod_insert has, mul_comm,
      coeff_eq_one_trunc_mul fun i hi ↦ hF a (Finset.mem_insert_self a s) i (hi.trans hj)]
    exact ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) j hj

section RatDisc
variable {H0 H1 H2 : Type v} [AddCommGroup H0] [Module K H0] [FiniteDimensional K H0]
  [AddCommGroup H1] [Module K H1] [FiniteDimensional K H1]
  [AddCommGroup H2] [Module K H2] [FiniteDimensional K H2]
  (F0 : H0 →ₗ[K] H0) (F1 : H1 →ₗ[K] H1) (F2 : H2 →ₗ[K] H2)
  (hGL : ∀ m : ℕ, 1 ≤ m → ∑ r ∈ (Icc 1 m).filter (· ∣ m), ∑ x : Pts r,
      (r : K) * trace K (Stalk r x) ((frobLocal r x) ^ (m / r)) =
    trace K H0 (F0 ^ m) - trace K H1 (F1 ^ m) + trace K H2 (F2 ^ m))
include hGL
end RatDisc
end CurveLFunction
end ZetaAndLFunctions

/-! ### 4. Concrete Ground Realizations and Drop-One Sharpness Refutations -/

section RealizationsAndSharpness
variable (K : Type u) [Field K]
private lemma revCharpoly_smul_id {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hfr : finrank K V = 1) (c : K) :
    revCharpoly (c • (LinearMap.id : V →ₗ[K] V)) = 1 - C c * X := by
  rw [revCharpoly_eq_det_one_sub ((finBasis K V).reindex (finCongr hfr))]
  simp only [Matrix.det_fin_one, map_smul, LinearMap.toMatrix_id, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, Matrix.sub_apply, mul_one, mul_comm]
/-- Ground Realization 2 (`ℙ¹ × ℙ¹`): Betti `(1, 0, 2, 0, 1)`, `χ = 4`, `N_m = (1 + q^m)^2`. -/
theorem projLineSq_realization (q : Kˣ) (m : ℕ) :
    (finrank K (ProjLinePowMod K 2 0), finrank K (ProjLinePowMod K 2 1),
      finrank K (ProjLinePowMod K 2 2), finrank K (ProjLinePowMod K 2 3),
      finrank K (ProjLinePowMod K 2 4)) = (1, 0, 2, 0, 1) ∧
    eulerChar (K := K) 2 (ProjLinePowMod K 2) = 4 ∧
    lefschetzPointCount (projLinePowFrobEndo K 2 q) m = (1 + (q : K) ^ m) ^ 2 := by
  have hb0 := projLinePowMod_finrank_even K 2 0; have hb2 := projLinePowMod_finrank_even K 2 1
  have hb4 := projLinePowMod_finrank_even K 2 2
  have hbodd (r : ℕ) : finrank K (ProjLinePowMod K 2 (2 * r + 1)) = 0 := by
    have : Subsingleton (ProjLinePowMod K 2 (2 * r + 1)) :=
      ⟨fun _ _ ↦ _root_.funext fun ⟨_, h⟩ ↦ by omega⟩
    exact Module.finrank_zero_of_subsingleton
  refine ⟨by rw [hb0, hbodd 0, hb2, hbodd 1, hb4]; norm_num [Nat.choose],
    by unfold eulerChar; simp only [sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hb0, hbodd 0, hb2, hbodd 1, hb4]; norm_num [Nat.choose],
    by unfold lefschetzPointCount; rw [← (projLinePowFrobEndo K 2 q).lefschetz_trace_formula m]
       exact projLinePow_lefschetz_trace K 2 q m⟩
/-- Compactly supported cohomology carrier of `U = ℙ¹ \ {0, ∞}` (`H^1_c = H^2_c = K`). -/
abbrev PuncturedLineMod (i : ℕ) : Type u := PLift (i = 1 ∨ i = 2) → K
/-- Explicit excision long exact sequence `LocalSupportComplex` for `U = ℙ¹ \ {0, ∞} ⊂ ℙ¹`. -/
@[expose] def puncturedProjLineComplex :
    LocalSupportComplex K (PuncturedLineMod K) (ProjCohomMod K 1) (FiniteEtaleCohomMod K 2) where
  forgetSupport i := if hi : i = 2 then
      { toFun := fun u ↦ ⟨u ⟨Or.inr hi⟩, fun h ↦ False.elim (h ⟨by omega, by omega⟩)⟩
        map_add' := fun _ _ ↦ ProjCohomMod.ext rfl, map_smul' := fun _ _ ↦ ProjCohomMod.ext rfl }
    else 0
  restrictOpen i := if hi : i = 0 then
      { toFun := fun x ↦ ⟨fun _ ↦ x.coeff, fun h ↦ False.elim (h hi)⟩
        map_add' := fun _ _ ↦ FiniteEtaleCohomMod.ext rfl
        map_smul' := fun _ _ ↦ FiniteEtaleCohomMod.ext rfl }
    else 0
  excisionConnecting i := if hi : i = 0 then
      { toFun := fun z _ ↦ z.vec 0 - z.vec 1
        map_add' := fun a b ↦ _root_.funext fun _ ↦ by
          simp only [Pi.add_apply]; change (a.vec 0 + b.vec 0) - (a.vec 1 + b.vec 1) = _; ring
        map_smul' := fun c a ↦ _root_.funext fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          change c * a.vec 0 - c * a.vec 1 = c * (a.vec 0 - a.vec 1); ring }
    else 0
  injective_forget_zero _ _ _ := _root_.funext fun ⟨h⟩ ↦ by omega
  exact_ambient i := by
    ext x; rcases i with _ | _ | _ | i
    · simp only [show (0 : ℕ) ≠ 2 by omega, dite_false, dite_true, range_zero, Submodule.mem_bot,
        mem_ker]
      exact ⟨fun hx ↦ hx ▸ FiniteEtaleCohomMod.ext rfl, fun hx ↦ ProjCohomMod.ext
        (congrArg (fun z : FiniteEtaleCohomMod K 2 0 ↦ z.vec 0) hx)⟩
    · have := ProjCohomMod.subsingleton_of_not_even_le (R := K) (d := 1) (i := 1) (by omega)
      simp [Subsingleton.elim x 0]
    · simp only [show (2 : ℕ) ≠ 0 by omega, dite_true, dite_false, ker_zero, Submodule.mem_top,
        iff_true]
      exact ⟨fun _ ↦ x.coeff, ProjCohomMod.ext rfl⟩
    · have := ProjCohomMod.subsingleton_of_not_even_le (R := K) (d := 1) (i := i + 3) (by omega)
      simp [Subsingleton.elim x 0]
  exact_open i := by
    ext z; rcases i with _ | i
    · simp only [dite_true, mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ _root_.funext fun _ ↦ sub_self _, fun hz ↦ ?_⟩
      refine ⟨⟨z.vec 0, fun h ↦ False.elim (h ⟨by omega, by omega⟩)⟩, FiniteEtaleCohomMod.ext ?_⟩
      ext s; fin_cases s
      · rfl
      · exact sub_eq_zero.mp (congrFun hz ⟨Or.inl rfl⟩)
    · have : Subsingleton (FiniteEtaleCohomMod K 2 (i + 1)) :=
        ⟨fun a b ↦ FiniteEtaleCohomMod.ext ((a.vanish (by omega)).trans (b.vanish (by omega)).symm)⟩
      simp [Subsingleton.elim z 0]
  exact_local i := by
    refine Submodule.ext fun u ↦ ?_; rcases i with _ | _ | i
    · simp only [dite_true, show (1 : ℕ) ≠ 2 by omega, dite_false, ker_zero, Submodule.mem_top,
        iff_true]
      exact ⟨⟨fun s ↦ if s.1 = 0 then u ⟨Or.inl rfl⟩ else 0, fun h ↦ False.elim (h rfl)⟩,
        _root_.funext fun ⟨_⟩ ↦ sub_zero _⟩
    · simp only [show (1 : ℕ) ≠ 0 by omega, dite_false, dite_true, range_zero, Submodule.mem_bot,
        mem_ker]
      exact ⟨fun hu ↦ hu ▸ ProjCohomMod.ext rfl,
        fun hu ↦ _root_.funext fun ⟨_⟩ ↦ congrArg ProjCohomMod.coeff hu⟩
    · have hsub : Subsingleton (PuncturedLineMod K (i + 2 + 1)) :=
        ⟨fun _ _ ↦ _root_.funext fun ⟨h⟩ ↦ by omega⟩
      rw [dite_eq_right (show i + 1 + 1 ≠ 0 by omega),
        dite_eq_right (show i + 1 + 1 + 1 ≠ 2 by omega), range_zero, ker_zero]
      simp [Subsingleton.elim u 0]
/-- Ground Realization 3 (`U = ℙ¹ \ {0, ∞}`): `N_m = q^m - 1`, `L(U,t)(1-qt) = 1-t`, pole disc. -/
theorem puncturedProjLine_realization [CharZero K] (q : Kˣ) (ι : K →+* ℂ) :
    (∀ m : ℕ, (∑ i ∈ range 3, (-1 : K) ^ i * trace K (PuncturedLineMod K i)
        ((if i = 2 then ((q : K) • LinearMap.id) else LinearMap.id) ^ m)) = (q : K) ^ m - 1) ∧
    formalZetaSeries (fun m ↦ (q : K) ^ m - 1) *
        ((1 - C (q : K) * X : Polynomial K) : PowerSeries K) =
      ((1 - X : Polynomial K) : PowerSeries K) ∧
    (∀ t : ℂ, ‖t‖ < ‖ι q‖⁻¹ → (1 - C (q : K) * X).eval₂ ι t ≠ 0) ∧
    (∀ t : ℂ, (1 - C (q : K) * X).eval₂ ι t = 0 ↔ t = (ι q)⁻¹) := by
  let fU : ∀ i, PuncturedLineMod K i →ₗ[K] PuncturedLineMod K i :=
    fun i ↦ if i = 2 then (q : K) • LinearMap.id else LinearMap.id
  let fX := (projSpaceFrobEndo K 1 q).map
  let fZ : ∀ i, FiniteEtaleCohomMod K 2 i →ₗ[K] FiniteEtaleCohomMod K 2 i := fun _ ↦ LinearMap.id
  have hNm (m : ℕ) : (∑ i ∈ range 3, (-1 : K) ^ i *
      trace K (PuncturedLineMod K i) ((fU i) ^ m)) = (q : K) ^ m - 1 := by
    have hvan : Subsingleton (PuncturedLineMod K 3) := ⟨fun _ _ ↦ _root_.funext fun ⟨h⟩ ↦ by omega⟩
    have hadd := alternatingTrace_add_of_localSupportComplex (puncturedProjLineComplex K) fU fX fZ
      (fun i ↦ LinearMap.ext fun u ↦ by
        by_cases hi : i = 2
        · subst hi; dsimp only [fU, fX]; rw [projSpaceFrobEndo_map]; apply ProjCohomMod.ext
          dsimp [puncturedProjLineComplex]; rw [pow_one]
        · simp [puncturedProjLineComplex, hi])
      (fun i ↦ LinearMap.ext fun x ↦ by
        by_cases hi : i = 0
        · subst hi; dsimp only [fX, fZ]; rw [projSpaceFrobEndo_map]
          apply FiniteEtaleCohomMod.ext; ext _; dsimp [puncturedProjLineComplex]; simp
        · simp [puncturedProjLineComplex, hi])
      (fun i ↦ LinearMap.ext fun z ↦ by
        by_cases hi : i = 0
        · subst hi; dsimp [puncturedProjLineComplex, fU, fZ]
        · simp [puncturedProjLineComplex, hi]) hvan m
    have hX : ∑ i ∈ range 3, (-1 : K) ^ i * trace K (ProjCohomMod K 1 i) ((fX i) ^ m) =
        1 + (q : K) ^ m := by
      rw [← (projSpaceFrobEndo K 1 q).lefschetz_trace_formula m]
      exact projLine_lefschetz_trace K q m
    have hZ :
        ∑ i ∈ range 3, (-1 : K) ^ i * trace K (FiniteEtaleCohomMod K 2 i) ((fZ i) ^ m) = 2 := by
      have hsub (i : ℕ) (hi : i ≠ 0) : Subsingleton (FiniteEtaleCohomMod K 2 i) :=
        ⟨fun a b ↦ FiniteEtaleCohomMod.ext ((a.vanish hi).trans (b.vanish hi).symm)⟩
      simp only [sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        trace_subsingleton (hsub 1 (by omega)), trace_subsingleton (hsub 2 (by omega)), mul_zero,
        add_zero, show fZ 0 ^ m = LinearMap.id from one_pow m, LinearMap.trace_id,
        (FiniteEtaleCohomMod.degZeroEquiv K 2).finrank_eq, Module.finrank_fin_fun]; norm_num
    rw [hX, hZ] at hadd; linear_combination -hadd
  have hode_K (c : K) : PowerSeries.X * PowerSeries.derivative
      ((1 - C c * X : Polynomial K) : PowerSeries K) = PowerSeries.mk (fun m ↦ if m = 0 then 0
        else -(c ^ m)) * ((1 - C c * X : Polynomial K) : PowerSeries K) := by
    simpa [coe_sub, coe_one, coe_mul, coe_C, coe_X] using X_mul_derivative_one_sub_C_mul_X c
  have h1' := hode_K 1; simp only [map_one, one_mul, one_pow] at h1'
  have hLHS := Dwork.X_mul_derivative_mul_eq
    (X_mul_derivative_formalZetaSeries (fun m ↦ (q : K) ^ m - 1)) (hode_K (q : K))
  rw [show PowerSeries.mk (fun m ↦ if m = 0 then 0 else (q : K) ^ m - 1) +
      PowerSeries.mk (fun m ↦ if m = 0 then 0 else -((q : K) ^ m)) =
      PowerSeries.mk (fun m ↦ if m = 0 then 0 else -(1 : K)) by
    ext m; simp only [map_add, coeff_mk]; split_ifs <;> ring] at hLHS
  have hq_ne : ι q ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr q.ne_zero
  have hroot (t : ℂ) : (1 - C (q : K) * X).eval₂ ι t = 0 ↔ t = (ι q)⁻¹ := by
    simp only [eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, sub_eq_zero]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_right h.symm, fun h ↦ by rw [h, mul_inv_cancel₀ hq_ne]⟩
  refine ⟨hNm, powerSeries_eq_of_X_mul_derivative (by simp) (by simp) hLHS h1',
    fun t ht h0 ↦ ?_, hroot⟩
  rw [(hroot t).mp h0, norm_inv] at ht; exact lt_irrefl _ ht
/-- **Drop-One Sharpness 1 (Non-Proper `𝔸¹`)**: ordinary cohomology of `𝔸¹` admits NO Poincaré
duality pairing, and `Z_{𝔸¹}(t) = (1 - q t)⁻¹` violates the `d = 1` functional equation. -/
theorem affineLine_sharpness_refutation {ℓ n : ℕ} [NeZero ℓ] (hcard : 1 < ℓ ^ n) (q : ℂ)
    (hq1 : q ≠ 1) :
    (∀ (B : ZMod (ℓ ^ n) →ₗ[ZMod (ℓ ^ n)] PUnit →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)),
      (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ y, (∀ x, B x y = 0) → y = 0) → False) ∧
    ¬ ∃ (ε c : ℂ), (ε = 1 ∨ ε = -1) ∧ ∀ t : ℂ, t ≠ 0 → 1 - q * t ≠ 0 → 1 - t⁻¹ ≠ 0 →
      (1 - t⁻¹)⁻¹ = ε * c * t * (1 - q * t)⁻¹ := by
  refine ⟨fun B hL hR ↦ affineLine_no_ordinary_poincare_duality hcard B hL hR, ?_⟩
  rintro ⟨ε, c, _, hfe⟩
  have hpoly : ∀ t : ℂ, t ≠ 0 → 1 - q * t ≠ 0 → 1 - t⁻¹ ≠ 0 → -(1 - q * t) = ε * c * (1 - t) := by
    intro t ht hqt hti; have h := hfe t ht hqt hti
    have h1t : 1 - t ≠ 0 := fun h0 ↦ hti (by rw [(sub_eq_zero.mp h0).symm, inv_one, sub_self])
    have htq : 1 - t * q ≠ 0 := fun h0 ↦ hqt (by linear_combination h0)
    rw [show 1 - t⁻¹ = -(1 - t) * t⁻¹ by field_simp [ht]; ring] at h
    field_simp [ht, htq, h1t] at h; linear_combination h
  have hpick (S : Finset ℂ) : ∃ t : ℂ, t ∉ S ∧ -(1 - q * t) = ε * c * (1 - t) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, q⁻¹, 1} ∪ S)
    simp only [mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨t, ht.2, hpoly t ht.1.1
      (fun h ↦ ht.1.2.1 (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm))
      (fun h ↦ ht.1.2.2 (inv_eq_one.mp (sub_eq_zero.mp h).symm))⟩
  obtain ⟨t₁, _, e1⟩ := hpick ∅; obtain ⟨t₂, ht₂, e2⟩ := hpick {t₁}
  have hslope : q = -ε * c := mul_right_cancel₀ (sub_ne_zero.mpr (by simpa using ht₂))
    (by linear_combination e2 - e1)
  have hint : -1 = ε * c := by linear_combination e1 - t₁ * hslope
  exact hq1 (by linear_combination hslope + hint)
/-- **Drop-One Sharpness 2 (Wrong Multiplier `λ = 1 ≠ q` on `ℙ¹`)**: breaks reciprocity,
`λ = 1` cup-endomorphism existence, and the `λ = 1` Hasse–Weil functional equation. -/
theorem projLine_wrong_multiplier_refutation (q : Kˣ) (hq : (q : K) ^ 2 ≠ 1) (ι : K →+* ℂ) :
    (ι q ∈ (((projSpaceFrobEndo K 1 q).map 2).charpoly.map ι).roots ∧
      (ι (1 : Kˣ) * (ι q)⁻¹) ∉ (((projSpaceFrobEndo K 1 q).map 0).charpoly.map ι).roots) ∧
    (¬ ∃ G : GradedCupEndo (projSpacePoincare K 1) 1,
      G.map 2 = (projSpaceFrobEndo K 1 q).map 2) ∧
    (¬ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℂ, t ≠ 0 → 1 - t ≠ 0 → 1 - ι q * t ≠ 0 →
      1 - t⁻¹ ≠ 0 → 1 - ι q * t⁻¹ ≠ 0 →
      ((1 - t⁻¹) * (1 - ι q * t⁻¹))⁻¹ = ε * t ^ 2 * ((1 - t) * (1 - ι q * t))⁻¹) := by
  have hq1 : (q : K) ≠ 1 := fun h ↦ hq (by rw [h, one_pow])
  have hchar (i : ℕ) (hfr : finrank K (ProjCohomMod K 1 i) = 1) (c : K) :
      ((c • (LinearMap.id : ProjCohomMod K 1 i →ₗ[K] _)).charpoly.map ι).roots = {ι c} := by
    rw [charpoly_smul_id_one hfr c, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      roots_X_sub_C]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change ι q ∈ (((((q : K) ^ 1) • (LinearMap.id : ProjCohomMod K 1 2 →ₗ[K] _)).charpoly).map
      ι).roots
    rw [hchar 2 (projCohom_finrank_even K 1 1 le_rfl), pow_one]; exact Multiset.mem_singleton_self _
  · change ι 1 * (ι q)⁻¹ ∉
      (((((q : K) ^ 0) • (LinearMap.id : ProjCohomMod K 1 0 →ₗ[K] _)).charpoly).map ι).roots
    rw [hchar 0 (projCohom_finrank_even K 1 0 (by omega)), pow_zero, Multiset.mem_singleton,
      map_one, one_mul]
    exact fun hinv ↦ hq1 (ι.injective (by rw [map_one]; exact inv_eq_one.mp hinv))
  · rintro ⟨G, hG2⟩
    have htr := G.trace_map_top ⟨1, fun h ↦ False.elim (h ⟨by omega, le_rfl⟩)⟩
    rw [hG2] at htr; change (q : K) ^ 1 * 1 = 1 * 1 at htr; simp only [pow_one, mul_one] at htr
    exact hq1 htr
  · rintro ⟨ε, hε, hfe⟩
    have hlin (t : ℂ) (ht : t ≠ 0) (h1t : 1 - t ≠ 0) (hqt : 1 - ι q * t ≠ 0)
        (h1ti : 1 - t⁻¹ ≠ 0) (hqti : 1 - ι q * t⁻¹ ≠ 0) : 1 - ι q * t = -ε * (t - ι q) := by
      have h := hfe t ht h1t hqt h1ti hqti
      have hfac : (1 - t⁻¹) * (1 - ι q * t⁻¹) = (-(1 - t)) * (t - ι q) * (t ^ 2)⁻¹ := by
        field_simp [ht]; ring
      rw [hfac] at h
      have htq : t - ι q ≠ 0 := fun h0 ↦ hqti (by
        rw [sub_eq_zero.mp h0, mul_inv_cancel₀ ((map_ne_zero_iff ι ι.injective).mpr q.ne_zero),
          sub_self])
      have htq' : 1 - t * ι q ≠ 0 := fun h0 ↦ hqt (by linear_combination h0)
      field_simp [ht, h1t, hqt, htq, htq'] at h; linear_combination -h
    have hpick (S : Finset ℂ) : ∃ t : ℂ, t ∉ S ∧ 1 - ι q * t = -ε * (t - ι q) := by
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1, ι q, (ι q)⁻¹} ∪ S)
      simp only [mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hq0 : ι q ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr q.ne_zero
      exact ⟨t, ht.2, hlin t ht.1.1 (sub_ne_zero.mpr (Ne.symm ht.1.2.1))
        (fun h ↦ ht.1.2.2.2 (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm))
        (fun h ↦ ht.1.2.1 (inv_eq_one.mp (sub_eq_zero.mp h).symm))
        (fun h ↦ ht.1.2.2.1 (by
          have h1 : ι q = t := by field_simp [ht.1.1] at h; linear_combination -h
          exact h1.symm))⟩
    obtain ⟨t₁, _, e1⟩ := hpick ∅; obtain ⟨t₂, ht₂, e2⟩ := hpick {t₁}
    have hslope : ι q = ε := mul_right_cancel₀ (sub_ne_zero.mpr (by simpa using ht₂))
      (by linear_combination e1 - e2)
    have hsq : (ι q) ^ 2 = 1 := by rcases hε with rfl | rfl <;> simp [hslope]
    exact hq (ι.injective (by rwa [map_pow, map_one]))
end RealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceFormula
