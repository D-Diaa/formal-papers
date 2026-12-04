module

public import PaperLib.InformationTheory.EntanglementAssistedCode.UnitExtendedGRS
public import PaperLib.InformationTheory.EntanglementAssistedCode.LinearCodeHull
import Mathlib.Tactic.LinearCombination

/-!
# Euclidean and Hermitian Hull Dimensions of Twisted GRS and Extended GRS Codes

This module establishes polynomial root-vanishing dimension formulas and the eight master hull
dimension theorems for twisted Generalized Reed–Solomon (`grsCode`) and unit-infinity extended
Generalized Reed–Solomon (`unitExtGrsCode`) codes under both Euclidean and Galois/Hermitian inner
products.

## Main declarations

* `TauCeti.LinearCode.restrictEvalLinearMap`: evaluation restriction map
  `Polynomial.degreeLT F m →ₗ[F] (S → F)` on a coordinate subset `S : Finset ι`.
* `TauCeti.LinearCode.vanishingDegreeLT`: submodule of polynomials in `Polynomial.degreeLT F m`
  vanishing at `α i` for all `i ∈ S`.
* `TauCeti.LinearCode.twistMultiplier`: subset-rescaled multiplier family
  `i ↦ if i ∈ S then γ * v i else v i`.

* `TauCeti.LinearCode.exists_monic_natDegree_eval_ne_zero`: for any proper subset `A ≠ univ` of a
  field `F` and any `ℓ : ℕ`, there exists a monic polynomial of degree `ℓ` rootless on `A`.
* `TauCeti.LinearCode.finrank_vanishingDegreeLT`: exact dimension `m - S.card` when `S.card ≤ m`.
* `TauCeti.LinearCode.finrank_euclideanHull_grsCode_twist`,
  `TauCeti.LinearCode.finrank_euclideanHull_unitExtGrsCode_even`, and
  `TauCeti.LinearCode.finrank_euclideanHull_unitExtGrsCode_odd`: Euclidean hull dimension formulas.
* `TauCeti.LinearCode.finrank_galoisHull_grsCode_fixedLocus`,
  `TauCeti.LinearCode.finrank_galoisHull_grsCode_pow_twist`,
  `TauCeti.LinearCode.finrank_galoisHull_unitExtGrsCode_pow_twist`,
  `TauCeti.LinearCode.finrank_galoisHull_grsCode_coordInv_twist`, and
  `TauCeti.LinearCode.finrank_galoisHull_unitExtGrsCode_neg_one`: Galois and Hermitian hull
  dimension formulas.
-/

public section

noncomputable section

namespace TauCeti

namespace LinearCode

open Module Polynomial

/-! ### 1. Rootless Monic Polynomials and Vanishing-Subspace Dimension -/

section PolynomialHelpers

/-- Over any field `F`, if `A : Set F` is a proper subset (`A ≠ Set.univ`), then for every `ℓ : ℕ`
there exists a monic polynomial `π : F[X]` of `natDegree` equal to `ℓ` with `π.eval a ≠ 0` for all
`a ∈ A`. -/
theorem exists_monic_natDegree_eval_ne_zero {F : Type*} [Field F] {A : Set F}
    (hA : A ≠ Set.univ) (ℓ : ℕ) :
    ∃ π : F[X], π.Monic ∧ π.natDegree = ℓ ∧ ∀ a ∈ A, π.eval a ≠ 0 := by
  have hex : ∃ δ : F, δ ∉ A := by
    by_contra h
    push Not at h
    exact hA (Set.eq_univ_of_forall h)
  obtain ⟨δ, hδ⟩ := hex
  refine ⟨(X - C δ) ^ ℓ, (Polynomial.monic_X_sub_C δ).pow ℓ, ?_, fun a ha ↦ ?_⟩
  · rw [(Polynomial.monic_X_sub_C δ).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero ℓ (sub_ne_zero.mpr fun heq ↦ hδ (heq ▸ ha))

/-- Evaluation of `Polynomial.degreeLT F m` restricted to a coordinate subset `S : Finset ι`. -/
def restrictEvalLinearMap {F ι : Type*} [Field F] (α : ι → F) (S : Finset ι) (m : ℕ) :
    Polynomial.degreeLT F m →ₗ[F] (S → F) where
  toFun f j := (f : F[X]).eval (α j.1)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

/-- Defining formula for `restrictEvalLinearMap`. -/
theorem restrictEvalLinearMap_def {F ι : Type*} [Field F] (α : ι → F) (S : Finset ι) (m : ℕ)
    (f : Polynomial.degreeLT F m) (j : S) :
    restrictEvalLinearMap α S m f j = (f : F[X]).eval (α j.1) := by
  rfl

/-- Coordinatewise evaluation of `restrictEvalLinearMap`. -/
@[simp, grind =]
theorem restrictEvalLinearMap_apply {F ι : Type*} [Field F] (α : ι → F) (S : Finset ι) (m : ℕ)
    (f : Polynomial.degreeLT F m) (j : S) :
    restrictEvalLinearMap α S m f j = (f : F[X]).eval (α j.1) := by
  rfl

/-- The submodule of polynomials in `Polynomial.degreeLT F m` vanishing at `α i` for all `i ∈ S`. -/
def vanishingDegreeLT {F ι : Type*} [Field F] (α : ι → F) (S : Finset ι) (m : ℕ) :
    Submodule F (Polynomial.degreeLT F m) :=
  LinearMap.ker (restrictEvalLinearMap α S m)

/-- Defining equation `vanishingDegreeLT α S m = LinearMap.ker (restrictEvalLinearMap α S m)`. -/
theorem vanishingDegreeLT_def {F ι : Type*} [Field F] (α : ι → F) (S : Finset ι) (m : ℕ) :
    vanishingDegreeLT α S m = LinearMap.ker (restrictEvalLinearMap α S m) := by
  rfl

/-- Membership characterization for `vanishingDegreeLT α S m`. -/
@[simp, grind =]
theorem mem_vanishingDegreeLT {F ι : Type*} [Field F] {α : ι → F} {S : Finset ι} {m : ℕ}
    {f : Polynomial.degreeLT F m} :
    f ∈ vanishingDegreeLT α S m ↔ ∀ i ∈ S, (f : F[X]).eval (α i) = 0 := by
  rw [vanishingDegreeLT_def, LinearMap.mem_ker, funext_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h ⟨i, hi⟩ ↦ h i hi⟩

/-- By Lagrange interpolation, `restrictEvalLinearMap α S m` is surjective whenever `α` is injective
and `S.card ≤ m`. -/
theorem surjective_restrictEvalLinearMap {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (S : Finset ι) {m : ℕ} (hS : S.card ≤ m) :
    Function.Surjective (restrictEvalLinearMap α S m) := by
  classical
  intro y
  let y' : ι → F := fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else 0
  let p : F[X] := Lagrange.interpolate S α y'
  have hp_deg : p.degree < ↑m :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt y' hα.injOn) (Nat.cast_le.mpr hS)
  refine ⟨⟨p, Polynomial.mem_degreeLT.mpr hp_deg⟩, ?_⟩
  ext ⟨i, hi⟩
  rw [restrictEvalLinearMap_apply, Lagrange.eval_interpolate_at_node y' hα.injOn hi]
  simp [y', hi]

/-- **Root-vanishing subspace dimension formula**: if `α : ι → F` is injective and `S.card ≤ m`,
then `finrank F (vanishingDegreeLT α S m) = m - S.card`. -/
@[simp]
theorem finrank_vanishingDegreeLT {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (S : Finset ι) {m : ℕ} (hS : S.card ≤ m) :
    finrank F (vanishingDegreeLT α S m) = m - S.card := by
  let _ : Module.Finite F (Polynomial.degreeLT F m) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F m).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (restrictEvalLinearMap α S m)
  rw [LinearMap.range_eq_top.mpr (surjective_restrictEvalLinearMap hα S hS), finrank_top,
    Module.finrank_pi, Fintype.card_coe, (Polynomial.degreeLTEquiv F m).finrank_eq,
    Module.finrank_fin_fun, ← vanishingDegreeLT_def] at hrn
  omega

/-- If `E : M →ₗ[F] N` is injective, `H ≤ LinearMap.range E`, and `E x ∈ H ↔ x ∈ U`, then
`finrank F H = finrank F U`. -/
theorem finrank_eq_of_le_range_and_mem_iff {F M N : Type*} [Field F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] {E : M →ₗ[F] N} (hE : Function.Injective E)
    {H : Submodule F N} (hH : H ≤ LinearMap.range E) {U : Submodule F M}
    (hiff : ∀ x : M, E x ∈ H ↔ x ∈ U) :
    finrank F H = finrank F U := by
  have hEq : H = U.map E := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hH hy
      exact ⟨x, (hiff x).mp hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hiff x).mpr hx
  rw [hEq]
  exact (LinearEquiv.finrank_eq (U.equivMapOfInjective E hE)).symm

/-- Polynomial identity criterion on the complement `Sᶜ`: if `P ∈ Polynomial.degreeLT F d` vanishes
at `α i` for all `i ∉ S` and `d ≤ Fintype.card ι - S.card`, then `P = 0`. -/
theorem eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (S : Finset ι) {d : ℕ}
    (hd : d ≤ Fintype.card ι - S.card) {P : F[X]} (hP : P ∈ Polynomial.degreeLT F d)
    (heval : ∀ i : ι, i ∉ S → P.eval (α i) = 0) :
    P = 0 := by
  classical
  have hcard : Sᶜ.card = Fintype.card ι - S.card := Finset.card_compl S
  have hlt : P.degree < ↑Sᶜ.card := by
    rw [hcard]
    exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hP) (Nat.cast_le.mpr hd)
  exact Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Sᶜ hα.injOn hlt
    fun i hi ↦ heval i (Finset.mem_compl.mp hi)

/-- For `1 ≤ d`, `1 ≤ q`, and `f ∈ Polynomial.degreeLT F d`, `f ^ q` lies in
`degreeLT F (q * (d - 1) + 1)` with `(f ^ q).coeff (q * (d - 1)) = f.coeff (d - 1) ^ q`. -/
theorem mem_degreeLT_and_coeff_pow {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F d) {q : ℕ} (hq : 1 ≤ q) :
    f ^ q ∈ Polynomial.degreeLT F (q * (d - 1) + 1) ∧
      (f ^ q).coeff (q * (d - 1)) = (f.coeff (d - 1)) ^ q := by
  have hf' : f ∈ Polynomial.degreeLT F ((d - 1) + 1) := by
    convert hf using 2; omega
  refine Nat.le_induction ?_ ?_ q hq
  · simpa [one_mul, pow_one] using hf'
  · intro m hm ⟨hm_mem, hm_coeff⟩
    have hmul_deg : f ^ (m + 1) ∈ Polynomial.degreeLT F ((m + 1) * (d - 1) + 1) := by
      rw [pow_succ, Polynomial.mem_degreeLT]
      by_cases h0 : f ^ m * f = 0
      · rw [h0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have h1 : f ^ m ≠ 0 := left_ne_zero_of_mul h0
        have h2 : f ≠ 0 := right_ne_zero_of_mul h0
        have hd1 : (f ^ m).natDegree < m * (d - 1) + 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt h1).mpr (Polynomial.mem_degreeLT.mp hm_mem)
        have hd2 : f.natDegree < (d - 1) + 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt h2).mpr (Polynomial.mem_degreeLT.mp hf')
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul h1 h2]
        exact Nat.cast_lt.mpr (by rw [Nat.add_mul, one_mul]; omega)
    refine ⟨hmul_deg, ?_⟩
    have hidx : (m + 1) * (d - 1) = m * (d - 1) + (d - 1) := by rw [Nat.add_mul, one_mul]
    rw [pow_succ, hidx, coeff_mul_of_mem_degreeLT hm_mem hf', hm_coeff, pow_succ]

/-- Subset-twisted GRS multiplier family: scales `v i` by `γ` on `S` and leaves `v i` unchanged
outside `S`. -/
def twistMultiplier {K ι : Type*} [Monoid K] [DecidableEq ι] (v : ι → K) (S : Finset ι)
    (γ : K) (i : ι) : K :=
  if i ∈ S then γ * v i else v i

/-- Defining formula for `twistMultiplier`. -/
theorem twistMultiplier_def {K ι : Type*} [Monoid K] [DecidableEq ι] (v : ι → K) (S : Finset ι)
    (γ : K) (i : ι) :
    twistMultiplier v S γ i = if i ∈ S then γ * v i else v i := by
  rfl

/-- Value of `twistMultiplier` at `i ∈ S`. -/
@[simp, grind =]
theorem twistMultiplier_of_mem {K ι : Type*} [Monoid K] [DecidableEq ι] (v : ι → K)
    {S : Finset ι} (γ : K) {i : ι} (hi : i ∈ S) :
    twistMultiplier v S γ i = γ * v i := by
  simp [twistMultiplier_def, hi]

/-- Value of `twistMultiplier` at `i ∉ S`. -/
@[simp, grind =]
theorem twistMultiplier_of_notMem {K ι : Type*} [Monoid K] [DecidableEq ι] (v : ι → K)
    {S : Finset ι} (γ : K) {i : ι} (hi : i ∉ S) :
    twistMultiplier v S γ i = v i := by
  simp [twistMultiplier_def, hi]

end PolynomialHelpers

/-! ### 2. Master Euclidean Hull Dimension Theorems -/

section EuclideanHullDimensions

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private lemma eq_smul_of_compl_twist_sq {α : ι → K} (hα : Function.Injective α)
    {v : ι → Kˣ} {ε : Kˣ}
    (hv : ∀ i : ι, (v i : K) ^ 2 = (ε : K) * (grsNodalUnit hα i : K))
    {γ : Kˣ} {S : Finset ι} {d : ℕ} (hd : d ≤ Fintype.card ι - S.card)
    {f g : K[X]} (hf : (ε : K) • f ∈ Polynomial.degreeLT K d) (hg : g ∈ Polynomial.degreeLT K d)
    (hfg : ∀ i : ι, ((twistMultiplier v S γ i : Kˣ) : K) ^ 2 * f.eval (α i) =
      (grsNodalUnit hα i : K) * g.eval (α i)) :
    g = (ε : K) • f := by
  have hdiff_zero : (ε : K) • f - g = 0 := by
    refine eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero hα S hd
      (Submodule.sub_mem _ hf hg) fun i hi ↦ ?_
    have hi_eq := hfg i
    rw [twistMultiplier_of_notMem v γ hi, hv i] at hi_eq
    have hu : (grsNodalUnit hα i : K) ≠ 0 := Units.ne_zero _
    have h1 : (ε : K) * f.eval (α i) = g.eval (α i) :=
      mul_left_cancel₀ hu (by linear_combination hi_eq)
    rw [Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul, h1, sub_self]
  exact (sub_eq_zero.mp hdiff_zero).symm

private lemma eval_eq_zero_of_mem_twist_sq {α : ι → K} (hα : Function.Injective α)
    {v : ι → Kˣ} {ε : Kˣ}
    (hv : ∀ i : ι, (v i : K) ^ 2 = (ε : K) * (grsNodalUnit hα i : K))
    {γ : Kˣ} (hγ : (γ : K) ^ 2 ≠ 1) {S : Finset ι} {f : K[X]} {i : ι} (hi : i ∈ S)
    (hfg : ((twistMultiplier v S γ i : Kˣ) : K) ^ 2 * f.eval (α i) =
      (grsNodalUnit hα i : K) * ((ε : K) • f).eval (α i)) :
    f.eval (α i) = 0 := by
  rw [twistMultiplier_of_mem v γ hi, Units.val_mul, mul_pow, hv i,
    Polynomial.eval_smul, smul_eq_mul] at hfg
  have hsub : ((γ : K) ^ 2 - 1) * ((ε : K) * (grsNodalUnit hα i : K)) * f.eval (α i) = 0 := by
    linear_combination hfg
  have hnz : ((γ : K) ^ 2 - 1) * ((ε : K) * (grsNodalUnit hα i : K)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hγ) (mul_ne_zero (Units.ne_zero ε) (Units.ne_zero _))
  exact (mul_eq_zero.mp hsub).resolve_left hnz

/-- **Euclidean hull dimension of twisted GRS codes**: if `(v i)² = ε * u_i` for all `i`,
`γ² ≠ 1`, `2 * k ≤ |ι|`, and `S.card ≤ k`, then
`finrank K (Submodule.euclideanHull (grsCode α (twistMultiplier v S γ) k)) = k - S.card`. -/
theorem finrank_euclideanHull_grsCode_twist {α : ι → K} (hα : Function.Injective α)
    (v : ι → Kˣ) (ε : Kˣ)
    (hv : ∀ i : ι, (v i : K) ^ 2 = (ε : K) * (grsNodalUnit hα i : K))
    (γ : Kˣ) (hγ : (γ : K) ^ 2 ≠ 1) (S : Finset ι)
    {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) (hS : S.card ≤ k) :
    finrank K (Submodule.euclideanHull (grsCode α (twistMultiplier v S γ) k)) =
      k - S.card := by
  let v' := twistMultiplier v S γ
  have hk_le : k ≤ Fintype.card ι := by omega
  refine (finrank_eq_of_le_range_and_mem_iff (injective_grsEvalLinearMap hα v' hk_le)
    (by rw [← grsCode_def]; exact Submodule.euclideanHull_le_self _)
    (U := vanishingDegreeLT α S k) fun f ↦ ?_).trans (finrank_vanishingDegreeLT hα S hS)
  rw [Submodule.mem_euclideanHull,
    and_iff_right (grsCode_def α v' k ▸ LinearMap.mem_range_self _ f),
    mem_euclideanDual_grsCode_eval_iff hα v' hk_le f, mem_vanishingDegreeLT]
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hf_deg : (ε : K) • (f : K[X]) ∈ Polynomial.degreeLT K (Fintype.card ι - k) :=
      Submodule.smul_mem _ _ (Polynomial.degreeLT_mono (by omega) f.2)
    have hg_eq := eq_smul_of_compl_twist_sq hα hv (by omega) hf_deg hg hfg
    intro i hi
    exact eval_eq_zero_of_mem_twist_sq hα hv hγ hi (by simpa [hg_eq] using hfg i)
  · intro hvan
    refine ⟨(ε : K) • (f : K[X]),
      Submodule.smul_mem _ _ (Polynomial.degreeLT_mono (by omega) f.2), fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · simp [hvan i hi]
    · dsimp only [v'] at *
      rw [twistMultiplier_of_notMem v γ hi, hv i, Polynomial.eval_smul, smul_eq_mul]
      ring

/-- **Euclidean hull dimension of unit-extended GRS codes of even base length**: if `Even |ι|`,
`(v i)² = ε * u_i`, `γ² ≠ 1`, `1 ≤ k`, `2 * k ≤ |ι|`, and `S.card ≤ k - 1`, then
`finrank K (Submodule.euclideanHull (unitExtGrsCode α (twistMultiplier v S γ) k))`
`= k - 1 - S.card`. -/
theorem finrank_euclideanHull_unitExtGrsCode_even {α : ι → K} (hα : Function.Injective α)
    (heven : Even (Fintype.card ι)) (v : ι → Kˣ) (ε : Kˣ)
    (hv : ∀ i : ι, (v i : K) ^ 2 = (ε : K) * (grsNodalUnit hα i : K))
    (γ : Kˣ) (hγ : (γ : K) ^ 2 ≠ 1) (S : Finset ι)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ Fintype.card ι) (hS : S.card ≤ k - 1) :
    finrank K (Submodule.euclideanHull (unitExtGrsCode α (twistMultiplier v S γ) k)) =
      k - 1 - S.card := by
  let v' := twistMultiplier v S γ
  have hk_le : k ≤ Fintype.card ι := by omega
  let incl : Polynomial.degreeLT K (k - 1) →ₗ[K] Polynomial.degreeLT K k :=
    Submodule.inclusion (Polynomial.degreeLT_mono (by omega))
  have hincl_inj : Function.Injective incl := Submodule.inclusion_injective _
  let U : Submodule K (Polynomial.degreeLT K k) := (vanishingDegreeLT α S (k - 1)).map incl
  have hU_dim : finrank K U = k - 1 - S.card :=
    (LinearEquiv.finrank_eq
      ((vanishingDegreeLT α S (k - 1)).equivMapOfInjective incl hincl_inj)).symm.trans
      (finrank_vanishingDegreeLT hα S hS)
  refine (finrank_eq_of_le_range_and_mem_iff (injective_unitExtGrsEval hα v' (by omega))
    (by rw [← unitExtGrsCode_def]; exact Submodule.euclideanHull_le_self _)
    (U := U) fun f ↦ ?_).trans hU_dim
  rw [Submodule.mem_euclideanHull,
    and_iff_right (unitExtGrsCode_def α v' k ▸ LinearMap.mem_range_self _ f),
    mem_euclideanDual_unitExtGrsCode_eval_iff hα v' hk1 hk_le f]
  have hk_lt_nk : k - 1 < Fintype.card ι - k := by
    rcases heven with ⟨m, hm⟩
    omega
  constructor
  · rintro ⟨g, hg, hfg, hcoeff⟩
    have hf_deg : (ε : K) • (f : K[X]) ∈ Polynomial.degreeLT K (Fintype.card ι + 1 - k) :=
      Submodule.smul_mem _ _ (Polynomial.degreeLT_mono (by omega) f.2)
    have hg_eq := eq_smul_of_compl_twist_sq hα hv (by omega) hf_deg hg hfg
    have hf_nk : (f : K[X]).coeff (Fintype.card ι - k) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.2) (Nat.cast_le.mpr (by omega)))
    have hf_top : (f : K[X]).coeff (k - 1) = 0 := by
      rw [hcoeff, hg_eq, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hf_nk, mul_zero, neg_zero]
    have hf_pred : (f : K[X]) ∈ Polynomial.degreeLT K (k - 1) :=
      mem_degreeLT_pred_of_coeff_eq_zero hk1 f.2 hf_top
    refine ⟨⟨(f : K[X]), hf_pred⟩, mem_vanishingDegreeLT.mpr fun i hi ↦ ?_, rfl⟩
    exact eval_eq_zero_of_mem_twist_sq hα hv hγ hi (by simpa [hg_eq] using hfg i)
  · rintro ⟨f₀, hf₀, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingDegreeLT] at hf₀
    have hf_nk : (f₀ : K[X]).coeff (Fintype.card ι - k) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f₀.2) (Nat.cast_le.mpr (by omega)))
    have hf_top : (f₀ : K[X]).coeff (k - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp f₀.2)
    refine ⟨(ε : K) • (f₀ : K[X]),
      Submodule.smul_mem _ _ (Polynomial.degreeLT_mono (by omega) f₀.2), fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ S
      · change (v' i : K) ^ 2 * (f₀ : K[X]).eval (α i) =
          (grsNodalUnit hα i : K) * ((ε : K) • (f₀ : K[X])).eval (α i)
        simp [hf₀ i hi]
      · change (v' i : K) ^ 2 * (f₀ : K[X]).eval (α i) =
          (grsNodalUnit hα i : K) * ((ε : K) • (f₀ : K[X])).eval (α i)
        dsimp only [v'] at *
        rw [twistMultiplier_of_notMem v γ hi, hv i, Polynomial.eval_smul, smul_eq_mul]
        ring
    · change (f₀ : K[X]).coeff (k - 1) = -((ε : K) • (f₀ : K[X])).coeff (Fintype.card ι - k)
      rw [hf_top, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hf_nk, mul_zero, neg_zero]

/-- **Euclidean hull dimension of unit-extended GRS codes of odd base length**: if `Odd |ι|`,
`(v i)² = - u_i`, `π` is monic of `natDegree = (|ι| + 1 - 2k) / 2` with `π(α i) ≠ 0`,
`w i = v i * π(α i)`, `γ² ≠ 1`, `1 ≤ k`, `2 * k ≤ |ι| + 1`, and `S.card ≤ k`, then
`finrank K (Submodule.euclideanHull (unitExtGrsCode α (twistMultiplier w S γ) k))`
`= k - S.card`. -/
theorem finrank_euclideanHull_unitExtGrsCode_odd {α : ι → K} (hα : Function.Injective α)
    (hodd : Odd (Fintype.card ι)) (v : ι → Kˣ)
    (hv : ∀ i : ι, (v i : K) ^ 2 = -(grsNodalUnit hα i : K))
    {π : K[X]} (hπ_monic : π.Monic)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ Fintype.card ι + 1)
    (hπ_deg : π.natDegree = (Fintype.card ι + 1 - 2 * k) / 2)
    (hπ_nz : ∀ i : ι, π.eval (α i) ≠ 0)
    (γ : Kˣ) (hγ : (γ : K) ^ 2 ≠ 1) (S : Finset ι) (hS : S.card ≤ k) :
    let w : ι → Kˣ := fun i ↦ v i * Units.mk0 (π.eval (α i)) (hπ_nz i)
    finrank K (Submodule.euclideanHull (unitExtGrsCode α (twistMultiplier w S γ) k)) =
      k - S.card := by
  intro w
  let w' := twistMultiplier w S γ
  have hk_le : k ≤ Fintype.card ι := by
    rcases hodd with ⟨m, hm⟩
    omega
  have h2deg : 2 * π.natDegree = Fintype.card ι + 1 - 2 * k := by
    rw [hπ_deg]
    rcases hodd with ⟨m, hm⟩
    omega
  have hπ2_monic : (π ^ 2).Monic := hπ_monic.pow 2
  have hπ2_deg : (π ^ 2).natDegree = Fintype.card ι + 1 - 2 * k := by
    rw [hπ_monic.natDegree_pow]
    omega
  have hπ2_mem : π ^ 2 ∈ Polynomial.degreeLT K ((Fintype.card ι + 1 - 2 * k) + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hπ2_monic.ne_zero, hπ2_deg]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have hπ2_top : (π ^ 2).coeff (Fintype.card ι + 1 - 2 * k) = 1 := by
    rw [← hπ2_deg]
    exact hπ2_monic
  refine (finrank_eq_of_le_range_and_mem_iff (injective_unitExtGrsEval hα w' (by omega))
    (by rw [← unitExtGrsCode_def]; exact Submodule.euclideanHull_le_self _)
    (U := vanishingDegreeLT α S k) fun f ↦ ?_).trans (finrank_vanishingDegreeLT hα S hS)
  rw [Submodule.mem_euclideanHull,
    and_iff_right (unitExtGrsCode_def α w' k ▸ LinearMap.mem_range_self _ f),
    mem_euclideanDual_unitExtGrsCode_eval_iff hα w' hk1 hk_le f, mem_vanishingDegreeLT]
  have hπ2f_mem : π ^ 2 * (f : K[X]) ∈ Polynomial.degreeLT K (Fintype.card ι + 1 - k) := by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : π ^ 2 * (f : K[X]) = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hf0 : (f : K[X]) ≠ 0 := right_ne_zero_of_mul h0
      have hdf : (f : K[X]).natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hπ2_monic.ne_zero hf0,
        hπ2_deg]
      exact Nat.cast_lt.mpr (by omega)
  have hπ2f_coeff : (π ^ 2 * (f : K[X])).coeff (Fintype.card ι - k) = (f : K[X]).coeff (k - 1) := by
    have hf_mem : (f : K[X]) ∈ Polynomial.degreeLT K ((k - 1) + 1) := by
      convert f.2 using 2; omega
    have hidx : (Fintype.card ι + 1 - 2 * k) + (k - 1) = Fintype.card ι - k := by omega
    rw [← hidx, coeff_mul_of_mem_degreeLT hπ2_mem hf_mem, hπ2_top, one_mul]
  constructor
  · rintro ⟨g, hg, hfg, hcoeff⟩
    have hsum_mem : π ^ 2 * (f : K[X]) + g ∈ Polynomial.degreeLT K (Fintype.card ι + 1 - k) :=
      Submodule.add_mem _ hπ2f_mem hg
    have hsum_top : (π ^ 2 * (f : K[X]) + g).coeff (Fintype.card ι - k) = 0 := by
      rw [Polynomial.coeff_add, hπ2f_coeff, hcoeff, neg_add_cancel]
    have hsum_pred : π ^ 2 * (f : K[X]) + g ∈ Polynomial.degreeLT K (Fintype.card ι - k) := by
      have hsub_eq : Fintype.card ι + 1 - k - 1 = Fintype.card ι - k := by omega
      have hp := mem_degreeLT_pred_of_coeff_eq_zero (by omega) hsum_mem (by rwa [hsub_eq])
      rwa [hsub_eq] at hp
    have hsum_zero : π ^ 2 * (f : K[X]) + g = 0 := by
      refine eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero hα S (by omega) hsum_pred fun i hi ↦ ?_
      have hi_eq := hfg i
      dsimp only [w'] at *
      rw [twistMultiplier_of_notMem w γ hi] at hi_eq
      simp only [w, Units.val_mul, Units.val_mk0, mul_pow] at hi_eq
      rw [hv i] at hi_eq
      have hu : (grsNodalUnit hα i : K) ≠ 0 := Units.ne_zero _
      have h1 : π.eval (α i) ^ 2 * (f : K[X]).eval (α i) + g.eval (α i) = 0 :=
        mul_left_cancel₀ hu (by linear_combination -hi_eq)
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] using h1
    have hg_eq : g = -(π ^ 2 * (f : K[X])) := eq_neg_of_add_eq_zero_right hsum_zero
    intro i hi
    have hi_eq := hfg i
    dsimp only [w'] at *
    rw [twistMultiplier_of_mem w γ hi, hg_eq] at hi_eq
    simp only [w, Units.val_mul, Units.val_mk0, mul_pow, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_pow] at hi_eq
    rw [hv i] at hi_eq
    have hsub : ((γ : K) ^ 2 - 1) * ((grsNodalUnit hα i : K) * π.eval (α i) ^ 2) *
        (f : K[X]).eval (α i) = 0 := by linear_combination -hi_eq
    have hnz : ((γ : K) ^ 2 - 1) * ((grsNodalUnit hα i : K) * π.eval (α i) ^ 2) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hγ)
        (mul_ne_zero (Units.ne_zero _) (pow_ne_zero 2 (hπ_nz i)))
    exact (mul_eq_zero.mp hsub).resolve_left hnz
  · intro hvan
    refine ⟨-(π ^ 2 * (f : K[X])), Submodule.neg_mem _ hπ2f_mem, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ S
      · simp [hvan i hi]
      · dsimp only [w'] at *
        rw [twistMultiplier_of_notMem w γ hi]
        simp only [w, Units.val_mul, Units.val_mk0, mul_pow, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_pow]
        rw [hv i]
        ring
    · rw [Polynomial.coeff_neg, neg_neg, hπ2f_coeff]

end EuclideanHullDimensions

/-! ### 3. Master Galois and Hermitian Hull Dimension Theorems -/

section GaloisHullDimensions

private lemma nat_mul_pred_add_add (q : ℕ) {k : ℕ} (hk1 : 1 ≤ k) :
    q * (k - 1) + k + q = (q + 1) * k := by
  rcases Nat.exists_eq_add_of_le hk1 with ⟨k₀, rfl⟩
  have hsub : 1 + k₀ - 1 = k₀ := by omega
  rw [hsub]
  ring

variable {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]

private lemma eq_smul_pow_of_compl_twist {q : ℕ} {α : ι → E} (hα : Function.Injective α)
    {v : ι → Eˣ} {ε : Eˣ}
    (hv : ∀ i : ι, (v i : E) ^ (q + 1) = (ε : E) * (grsNodalUnit hα i : E))
    {γ : Eˣ} {S : Finset ι} {d : ℕ} (hd : d ≤ Fintype.card ι - S.card)
    {f g : E[X]} (hf : (ε : E) • (f ^ q) ∈ Polynomial.degreeLT E d)
    (hg : g ∈ Polynomial.degreeLT E d)
    (hfg : ∀ i : ι, ((twistMultiplier v S γ i : Eˣ) : E) ^ (q + 1) * (f ^ q).eval (α i) =
      (grsNodalUnit hα i : E) * g.eval (α i)) :
    g = (ε : E) • (f ^ q) := by
  have hdiff_zero : (ε : E) • (f ^ q) - g = 0 := by
    refine eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero hα S hd
      (Submodule.sub_mem _ hf hg) fun i hi ↦ ?_
    have hi_eq := hfg i
    rw [twistMultiplier_of_notMem v γ hi, hv i] at hi_eq
    have h1 : (ε : E) * (f ^ q).eval (α i) = g.eval (α i) :=
      mul_left_cancel₀ (Units.ne_zero (grsNodalUnit hα i)) (by linear_combination hi_eq)
    rw [Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul, h1, sub_self]
  exact (sub_eq_zero.mp hdiff_zero).symm

private lemma eval_eq_zero_of_mem_twist_pow {q : ℕ} {α : ι → E} (hα : Function.Injective α)
    {v : ι → Eˣ} {ε : Eˣ}
    (hv : ∀ i : ι, (v i : E) ^ (q + 1) = (ε : E) * (grsNodalUnit hα i : E))
    {γ : Eˣ} (hγ : (γ : E) ^ (q + 1) ≠ 1) {S : Finset ι} {f : E[X]} {i : ι} (hi : i ∈ S)
    (hfg : ((twistMultiplier v S γ i : Eˣ) : E) ^ (q + 1) * (f ^ q).eval (α i) =
      (grsNodalUnit hα i : E) * ((ε : E) • (f ^ q)).eval (α i)) :
    f.eval (α i) = 0 := by
  rw [twistMultiplier_of_mem v γ hi, Units.val_mul, mul_pow, hv i,
    Polynomial.eval_smul, smul_eq_mul] at hfg
  have hsub : ((γ : E) ^ (q + 1) - 1) * ((ε : E) * (grsNodalUnit hα i : E)) *
      (f ^ q).eval (α i) = 0 := by
    linear_combination hfg
  have hnz : ((γ : E) ^ (q + 1) - 1) * ((ε : E) * (grsNodalUnit hα i : E)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hγ) (mul_ne_zero (Units.ne_zero ε) (Units.ne_zero _))
  have hpow0 : (f.eval (α i)) ^ q = 0 := by
    rw [← Polynomial.eval_pow]
    exact (mul_eq_zero.mp hsub).resolve_left hnz
  exact eq_zero_of_pow_eq_zero hpow0

/-- **Galois/Hermitian hull dimension of twisted GRS codes on fixed-subfield evaluation loci**:
if `σ (α i) = α i` and `(v i) * σ (v i) = u_i` for all `i`, `(γ : E) * σ γ ≠ 1`, `2 * k ≤ |ι|`,
and `S.card ≤ k`, then
`finrank E (PaperLib.LinearCode.galoisHull σ (grsCode α (twistMultiplier v S γ) k)) =`
`k - S.card`. -/
theorem finrank_galoisHull_grsCode_fixedLocus (σ : E ≃+* E) {α : ι → E}
    (hα : Function.Injective α) (hα_fix : ∀ i : ι, σ (α i) = α i)
    (v : ι → Eˣ) (hv : ∀ i : ι, (v i : E) * σ (v i : E) = (grsNodalUnit hα i : E))
    (γ : Eˣ) (hγ : (γ : E) * σ (γ : E) ≠ 1) (S : Finset ι)
    {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) (hS : S.card ≤ k) :
    finrank E (PaperLib.LinearCode.galoisHull σ (grsCode α (twistMultiplier v S γ) k)) =
      k - S.card := by
  let v' := twistMultiplier v S γ
  have hk_le : k ≤ Fintype.card ι := by omega
  refine (finrank_eq_of_le_range_and_mem_iff (injective_grsEvalLinearMap hα v' hk_le)
    (by rw [← grsCode_def]; exact PaperLib.LinearCode.galoisHull_le_self σ _)
    (U := vanishingDegreeLT α S k) fun f ↦ ?_).trans (finrank_vanishingDegreeLT hα S hS)
  rw [PaperLib.LinearCode.mem_galoisHull,
    and_iff_right (grsCode_def α v' k ▸ LinearMap.mem_range_self _ f),
    mem_galoisDual_grsCode_eval_iff σ hα v' hk_le f, mem_vanishingDegreeLT]
  let Fp : E[X] := (f : E[X]).map (σ : E →+* E)
  have hFp_mem : Fp ∈ Polynomial.degreeLT E (Fintype.card ι - k) := by
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_map_le
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.2) (Nat.cast_le.mpr (by omega)))
  have hFp_eval (i : ι) : Fp.eval (α i) = σ ((f : E[X]).eval (α i)) := by
    conv_lhs => rw [← hα_fix i]
    exact Polynomial.eval_map_apply (σ : E →+* E) (α i)
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hdiff_zero : Fp - g = 0 := by
      refine eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero hα S (by omega)
        (Submodule.sub_mem _ hFp_mem hg) fun i hi ↦ ?_
      have hi_eq := hfg i
      dsimp only [v'] at *
      rw [twistMultiplier_of_notMem v γ hi, hv i, ← hFp_eval i] at hi_eq
      have h1 : Fp.eval (α i) = g.eval (α i) :=
        mul_left_cancel₀ (Units.ne_zero _) hi_eq
      rw [Polynomial.eval_sub, h1, sub_self]
    have hg_eq : g = Fp := (sub_eq_zero.mp hdiff_zero).symm
    intro i hi
    have hi_eq := hfg i
    dsimp only [v'] at *
    rw [twistMultiplier_of_mem v γ hi, Units.val_mul, map_mul, hg_eq, hFp_eval i] at hi_eq
    have hrew : ((γ : E) * (v i : E)) * (σ (γ : E) * σ (v i : E)) =
        ((γ : E) * σ (γ : E)) * ((v i : E) * σ (v i : E)) := by ring
    rw [hrew, hv i] at hi_eq
    have hsub : ((γ : E) * σ (γ : E) - 1) * (grsNodalUnit hα i : E) *
        σ ((f : E[X]).eval (α i)) = 0 := by linear_combination hi_eq
    have hnz : ((γ : E) * σ (γ : E) - 1) * (grsNodalUnit hα i : E) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hγ) (Units.ne_zero _)
    exact σ.map_eq_zero_iff.mp ((mul_eq_zero.mp hsub).resolve_left hnz)
  · intro hvan
    refine ⟨Fp, hFp_mem, fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · rw [hFp_eval i, hvan i hi, map_zero, mul_zero, mul_zero]
    · dsimp only [v'] at *
      rw [twistMultiplier_of_notMem v γ hi, hv i, hFp_eval i]

/-- **Hermitian hull dimension of `q`-power twisted GRS codes**: if `σ x = x ^ q` (`1 ≤ q`),
`(v i)^(q + 1) = ε * u_i`, `γ^(q + 1) ≠ 1`, `1 ≤ k`, `(q + 1) * k ≤ |ι| - 1 + q`, and
`S.card ≤ k`, then
`finrank E (PaperLib.LinearCode.galoisHull σ (grsCode α (twistMultiplier v S γ) k)) =`
`k - S.card`. -/
theorem finrank_galoisHull_grsCode_pow_twist {σ : E ≃+* E} {q : ℕ} (hq : 1 ≤ q)
    (hσ : ∀ x : E, σ x = x ^ q) {α : ι → E} (hα : Function.Injective α)
    (v : ι → Eˣ) (ε : Eˣ)
    (hv : ∀ i : ι, (v i : E) ^ (q + 1) = (ε : E) * (grsNodalUnit hα i : E))
    (γ : Eˣ) (hγ : (γ : E) ^ (q + 1) ≠ 1) (S : Finset ι)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (q + 1) * k ≤ Fintype.card ι - 1 + q) (hS : S.card ≤ k) :
    finrank E (PaperLib.LinearCode.galoisHull σ (grsCode α (twistMultiplier v S γ) k)) =
      k - S.card := by
  let v' := twistMultiplier v S γ
  have hmul_id := nat_mul_pred_add_add q hk1
  have hk_le : k ≤ Fintype.card ι := by omega
  have hqk : q * (k - 1) + 1 ≤ Fintype.card ι - k := by omega
  refine (finrank_eq_of_le_range_and_mem_iff (injective_grsEvalLinearMap hα v' hk_le)
    (by rw [← grsCode_def]; exact PaperLib.LinearCode.galoisHull_le_self σ _)
    (U := vanishingDegreeLT α S k) fun f ↦ ?_).trans (finrank_vanishingDegreeLT hα S hS)
  rw [PaperLib.LinearCode.mem_galoisHull,
    and_iff_right (grsCode_def α v' k ▸ LinearMap.mem_range_self _ f),
    mem_galoisDual_grsCode_eval_pow_iff hσ hα v' hk_le f, mem_vanishingDegreeLT]
  have hfq_mem : (ε : E) • ((f : E[X]) ^ q) ∈ Polynomial.degreeLT E (Fintype.card ι - k) :=
    Submodule.smul_mem _ _
      (Polynomial.degreeLT_mono hqk (mem_degreeLT_and_coeff_pow hk1 f.2 hq).1)
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hg_eq := eq_smul_pow_of_compl_twist hα hv (by omega) hfq_mem hg hfg
    intro i hi
    exact eval_eq_zero_of_mem_twist_pow hα hv hγ hi (by simpa [hg_eq] using hfg i)
  · intro hvan
    refine ⟨(ε : E) • ((f : E[X]) ^ q), hfq_mem, fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, hvan i hi,
        zero_pow (by omega), mul_zero, mul_zero, mul_zero]
    · dsimp only [v'] at *
      rw [twistMultiplier_of_notMem v γ hi, hv i, Polynomial.eval_smul, smul_eq_mul]
      ring

/-- **Hermitian hull dimension of `q`-power twisted unit-extended GRS codes**: if `σ x = x ^ q`
(`1 ≤ q`), `(v i)^(q + 1) = ε * u_i`, `γ^(q + 1) ≠ 1`, `1 ≤ k`, `(q + 1) * k ≤ |ι| - 1 + q`,
and `S.card ≤ k - 1`, then
`finrank E (PaperLib.LinearCode.galoisHull σ (unitExtGrsCode α (twistMultiplier v S γ) k)) =`
`k - 1 - S.card`. -/
theorem finrank_galoisHull_unitExtGrsCode_pow_twist {σ : E ≃+* E} {q : ℕ} (hq : 1 ≤ q)
    (hσ : ∀ x : E, σ x = x ^ q) {α : ι → E} (hα : Function.Injective α)
    (v : ι → Eˣ) (ε : Eˣ)
    (hv : ∀ i : ι, (v i : E) ^ (q + 1) = (ε : E) * (grsNodalUnit hα i : E))
    (γ : Eˣ) (hγ : (γ : E) ^ (q + 1) ≠ 1) (S : Finset ι)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (q + 1) * k ≤ Fintype.card ι - 1 + q) (hS : S.card ≤ k - 1) :
    finrank E
        (PaperLib.LinearCode.galoisHull σ (unitExtGrsCode α (twistMultiplier v S γ) k)) =
      k - 1 - S.card := by
  let v' := twistMultiplier v S γ
  have hmul_id := nat_mul_pred_add_add q hk1
  have hk_le : k ≤ Fintype.card ι := by omega
  have hqk : q * (k - 1) + 1 ≤ Fintype.card ι - k := by omega
  let incl : Polynomial.degreeLT E (k - 1) →ₗ[E] Polynomial.degreeLT E k :=
    Submodule.inclusion (Polynomial.degreeLT_mono (by omega))
  have hincl_inj : Function.Injective incl := Submodule.inclusion_injective _
  let U : Submodule E (Polynomial.degreeLT E k) := (vanishingDegreeLT α S (k - 1)).map incl
  have hU_dim : finrank E U = k - 1 - S.card :=
    (LinearEquiv.finrank_eq
      ((vanishingDegreeLT α S (k - 1)).equivMapOfInjective incl hincl_inj)).symm.trans
      (finrank_vanishingDegreeLT hα S hS)
  refine (finrank_eq_of_le_range_and_mem_iff (injective_unitExtGrsEval hα v' (by omega))
    (by rw [← unitExtGrsCode_def]; exact PaperLib.LinearCode.galoisHull_le_self σ _)
    (U := U) fun f ↦ ?_).trans hU_dim
  rw [PaperLib.LinearCode.mem_galoisHull,
    and_iff_right (unitExtGrsCode_def α v' k ▸ LinearMap.mem_range_self _ f),
    mem_galoisDual_unitExtGrsCode_eval_pow_iff hσ hα v' hk1 hk_le f]
  have hfq_sub : (ε : E) • ((f : E[X]) ^ q) ∈ Polynomial.degreeLT E (Fintype.card ι - k) :=
    Submodule.smul_mem _ _
      (Polynomial.degreeLT_mono hqk (mem_degreeLT_and_coeff_pow hk1 f.2 hq).1)
  have hfq_mem : (ε : E) • ((f : E[X]) ^ q) ∈ Polynomial.degreeLT E (Fintype.card ι + 1 - k) :=
    Polynomial.degreeLT_mono (by omega) hfq_sub
  constructor
  · rintro ⟨g, hg, hfg, hcoeff⟩
    have hg_eq := eq_smul_pow_of_compl_twist hα hv (by omega) hfq_mem hg hfg
    have hg_nk : g.coeff (Fintype.card ι - k) = 0 := by
      rw [hg_eq]
      exact Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hfq_sub)
    have hf_top : (f : E[X]).coeff (k - 1) = 0 := by
      rw [hg_nk, neg_zero] at hcoeff
      exact eq_zero_of_pow_eq_zero hcoeff
    have hf_pred : (f : E[X]) ∈ Polynomial.degreeLT E (k - 1) :=
      mem_degreeLT_pred_of_coeff_eq_zero hk1 f.2 hf_top
    refine ⟨⟨(f : E[X]), hf_pred⟩, mem_vanishingDegreeLT.mpr fun i hi ↦ ?_, rfl⟩
    exact eval_eq_zero_of_mem_twist_pow hα hv hγ hi (by simpa [hg_eq] using hfg i)
  · rintro ⟨f₀, hf₀, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingDegreeLT] at hf₀
    have hf_top : (f₀ : E[X]).coeff (k - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp f₀.2)
    have hfq0_sub : (ε : E) • ((f₀ : E[X]) ^ q) ∈ Polynomial.degreeLT E (Fintype.card ι - k) :=
      Submodule.smul_mem _ _
        (Polynomial.degreeLT_mono hqk
          (mem_degreeLT_and_coeff_pow hk1 (Polynomial.degreeLT_mono (by omega) f₀.2) hq).1)
    have hg_nk : ((ε : E) • ((f₀ : E[X]) ^ q)).coeff (Fintype.card ι - k) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hfq0_sub)
    refine ⟨(ε : E) • ((f₀ : E[X]) ^ q), Polynomial.degreeLT_mono (by omega) hfq0_sub,
      fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ S
      · change (v' i : E) ^ (q + 1) * ((f₀ : E[X]) ^ q).eval (α i) =
          (grsNodalUnit hα i : E) * ((ε : E) • ((f₀ : E[X]) ^ q)).eval (α i)
        rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, hf₀ i hi,
          zero_pow (by omega), mul_zero, mul_zero, mul_zero]
      · change (v' i : E) ^ (q + 1) * ((f₀ : E[X]) ^ q).eval (α i) =
          (grsNodalUnit hα i : E) * ((ε : E) • ((f₀ : E[X]) ^ q)).eval (α i)
        dsimp only [v'] at *
        rw [twistMultiplier_of_notMem v γ hi, hv i, Polynomial.eval_smul, smul_eq_mul]
        ring
    · change ((f₀ : E[X]).coeff (k - 1)) ^ q =
        -((ε : E) • ((f₀ : E[X]) ^ q)).coeff (Fintype.card ι - k)
      rw [hf_top, zero_pow (by omega), hg_nk, neg_zero]

private lemma exists_X_mul_eq_pow_of_eval_zero {q k n : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k)
    (hk : (q + 1) * k ≤ n + q) {f : Polynomial.degreeLT E k} (h0 : (f : E[X]).eval 0 = 0) :
    ∃ g ∈ Polynomial.degreeLT E (n - k), X * g = (f : E[X]) ^ q := by
  have hmul_id := nat_mul_pred_add_add q hk1
  have hdvd : X ∣ (f : E[X]) := by
    simpa [sub_zero] using (Polynomial.dvd_iff_isRoot (a := (0 : E))).mpr h0
  obtain ⟨f₀, hf₀⟩ := hdvd
  let g : E[X] := X ^ (q - 1) * f₀ ^ q
  have hXg : X * g = (f : E[X]) ^ q := by
    rw [hf₀, mul_pow]
    calc X * (X ^ (q - 1) * f₀ ^ q) = (X * X ^ (q - 1)) * f₀ ^ q := by ring
      _ = X ^ q * f₀ ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]
  refine ⟨g, ?_, hXg⟩
  rw [Polynomial.mem_degreeLT]
  by_cases hg0 : g = 0
  · rw [hg0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hq0 : q ≠ 0 := by omega
    have hf₀0 : f₀ ≠ 0 := fun h ↦ hg0 (by simp [g, h, zero_pow hq0])
    have hf_nz : (f : E[X]) ≠ 0 := by
      rw [hf₀]; exact mul_ne_zero Polynomial.X_ne_zero hf₀0
    have hdf : (f : E[X]).natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hf_nz).mpr (Polynomial.mem_degreeLT.mp f.2)
    rw [hf₀, Polynomial.natDegree_mul Polynomial.X_ne_zero hf₀0, Polynomial.natDegree_X] at hdf
    have hnd : 1 + g.natDegree = q * (1 + f₀.natDegree) := by
      have h1 := congrArg Polynomial.natDegree hXg
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg0, Polynomial.natDegree_X,
        hf₀, Polynomial.natDegree_pow' (by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
          exact pow_ne_zero q (Polynomial.leadingCoeff_ne_zero.mpr hf₀0)),
        Polynomial.natDegree_mul Polynomial.X_ne_zero hf₀0, Polynomial.natDegree_X] at h1
      exact h1
    have hmul_le : q * (1 + f₀.natDegree) ≤ q * (k - 1) := Nat.mul_le_mul_left q (by omega)
    rw [Polynomial.degree_eq_natDegree hg0]
    exact Nat.cast_lt.mpr (by omega)

/-- **Hermitian hull dimension of coordinate-inverse twisted GRS codes** (for nonzero loci where
`(v i)^(q + 1) = (α i)⁻¹ * u_i`): if `σ x = x ^ q` (`1 ≤ q`), `α i ≠ 0`, `γ^(q + 1) ≠ 1`,
`1 ≤ k`, `(q + 1) * k ≤ |ι| + q`, and `S.card ≤ k - 1`, then
`finrank E (PaperLib.LinearCode.galoisHull σ (grsCode α (twistMultiplier v S γ) k)) =`
`k - 1 - S.card`. -/
theorem finrank_galoisHull_grsCode_coordInv_twist {σ : E ≃+* E} {q : ℕ} (hq : 1 ≤ q)
    (hσ : ∀ x : E, σ x = x ^ q) {α : ι → E} (hα : Function.Injective α)
    (hα0 : ∀ i : ι, α i ≠ 0) (v : ι → Eˣ)
    (hv : ∀ i : ι, (v i : E) ^ (q + 1) = (α i)⁻¹ * (grsNodalUnit hα i : E))
    (γ : Eˣ) (hγ : (γ : E) ^ (q + 1) ≠ 1) (S : Finset ι)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : (q + 1) * k ≤ Fintype.card ι + q) (hS : S.card ≤ k - 1) :
    finrank E (PaperLib.LinearCode.galoisHull σ (grsCode α (twistMultiplier v S γ) k)) =
      k - 1 - S.card := by
  let v' := twistMultiplier v S γ
  have hmul_id := nat_mul_pred_add_add q hk1
  have hk_le : k ≤ Fintype.card ι := by omega
  have hqk : q * (k - 1) + 1 ≤ Fintype.card ι + 1 - k := by omega
  let α' : Option ι → E := fun o ↦ Option.elim o 0 α
  have hα' : Function.Injective α' := by
    intro o₁ o₂ h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j => exact absurd h.symm (hα0 j)
    | some i =>
      cases o₂ with
      | none => exact absurd h (hα0 i)
      | some j => exact congrArg some (hα h)
  let S' : Finset (Option ι) := insert none (S.map ⟨some, Option.some_injective ι⟩)
  have hS'_card : S'.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have hS'_le : S'.card ≤ k := by omega
  refine (finrank_eq_of_le_range_and_mem_iff (injective_grsEvalLinearMap hα v' hk_le)
    (by rw [← grsCode_def]; exact PaperLib.LinearCode.galoisHull_le_self σ _)
    (U := vanishingDegreeLT α' S' k) fun f ↦ ?_).trans
    ((finrank_vanishingDegreeLT hα' S' hS'_le).trans (by omega))
  rw [PaperLib.LinearCode.mem_galoisHull,
    and_iff_right (grsCode_def α v' k ▸ LinearMap.mem_range_self _ f),
    mem_galoisDual_grsCode_eval_pow_iff hσ hα v' hk_le f, mem_vanishingDegreeLT]
  have hfq_mem : (f : E[X]) ^ q ∈ Polynomial.degreeLT E (Fintype.card ι + 1 - k) :=
    Polynomial.degreeLT_mono hqk (mem_degreeLT_and_coeff_pow hk1 f.2 hq).1
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hXg_mem : X * g ∈ Polynomial.degreeLT E (Fintype.card ι + 1 - k) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hg0 : g = 0
      · rw [hg0, mul_zero, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hdg : g.natDegree < Fintype.card ι - k :=
          (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
        have hXg0 : X * g ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hg0
        rw [Polynomial.degree_eq_natDegree hXg0,
          Polynomial.natDegree_mul Polynomial.X_ne_zero hg0, Polynomial.natDegree_X]
        exact Nat.cast_lt.mpr (by omega)
    have hdiff_zero : (f : E[X]) ^ q - X * g = 0 := by
      refine eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero hα S (by omega)
        (Submodule.sub_mem _ hfq_mem hXg_mem) fun i hi ↦ ?_
      have hi_eq := hfg i
      dsimp only [v'] at *
      rw [twistMultiplier_of_notMem v γ hi, hv i] at hi_eq
      have hmul_α := congrArg (α i * ·) hi_eq
      have hα_inv : α i * (α i)⁻¹ = 1 := mul_inv_cancel₀ (hα0 i)
      have h1 : (grsNodalUnit hα i : E) * ((f : E[X]) ^ q).eval (α i) =
          (grsNodalUnit hα i : E) * (α i * g.eval (α i)) := by
        calc (grsNodalUnit hα i : E) * ((f : E[X]) ^ q).eval (α i)
            = (α i * (α i)⁻¹) * ((grsNodalUnit hα i : E) * ((f : E[X]) ^ q).eval (α i)) := by
                rw [hα_inv, one_mul]
          _ = α i * (((α i)⁻¹ * (grsNodalUnit hα i : E)) * ((f : E[X]) ^ q).eval (α i)) := by ring
          _ = α i * ((grsNodalUnit hα i : E) * g.eval (α i)) := hmul_α
          _ = (grsNodalUnit hα i : E) * (α i * g.eval (α i)) := by ring
      have h2 := mul_left_cancel₀ (Units.ne_zero _) h1
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h2]
    have hfq_eq : (f : E[X]) ^ q = X * g := sub_eq_zero.mp hdiff_zero
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · have hev0 := congrArg (Polynomial.eval 0) hfq_eq
      rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev0
      exact eq_zero_of_pow_eq_zero hev0
    · rcases Finset.mem_map.mp ho' with ⟨i, hi, rfl⟩
      have hi_eq := hfg i
      have h_eval_g : ((f : E[X]) ^ q).eval (α i) = α i * g.eval (α i) := by
        simpa [Polynomial.eval_mul, Polynomial.eval_X] using
          congrArg (Polynomial.eval (α i)) hfq_eq
      dsimp only [v'] at *
      rw [twistMultiplier_of_mem v γ hi, Units.val_mul, mul_pow, hv i] at hi_eq
      have hmul_α := congrArg (α i * ·) hi_eq
      have hα_inv : α i * (α i)⁻¹ = 1 := mul_inv_cancel₀ (hα0 i)
      have hsub : ((γ : E) ^ (q + 1) - 1) * (grsNodalUnit hα i : E) *
          ((f : E[X]) ^ q).eval (α i) = 0 := by
        have hrew : (γ : E) ^ (q + 1) * (grsNodalUnit hα i : E) *
            ((f : E[X]) ^ q).eval (α i) =
            (grsNodalUnit hα i : E) * (α i * g.eval (α i)) := by
          calc (γ : E) ^ (q + 1) * (grsNodalUnit hα i : E) * ((f : E[X]) ^ q).eval (α i)
              = (α i * (α i)⁻¹) * ((γ : E) ^ (q + 1) * (grsNodalUnit hα i : E) *
                  ((f : E[X]) ^ q).eval (α i)) := by rw [hα_inv, one_mul]
            _ = α i * (((γ : E) ^ (q + 1) * ((α i)⁻¹ * (grsNodalUnit hα i : E))) *
                  ((f : E[X]) ^ q).eval (α i)) := by ring
            _ = α i * ((grsNodalUnit hα i : E) * g.eval (α i)) := hmul_α
            _ = (grsNodalUnit hα i : E) * (α i * g.eval (α i)) := by ring
        rw [← h_eval_g] at hrew
        linear_combination hrew
      have hnz : ((γ : E) ^ (q + 1) - 1) * (grsNodalUnit hα i : E) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hγ) (Units.ne_zero _)
      have hpow0 : ((f : E[X]).eval (α i)) ^ q = 0 := by
        rw [← Polynomial.eval_pow]
        exact (mul_eq_zero.mp hsub).resolve_left hnz
      exact eq_zero_of_pow_eq_zero hpow0
  · intro hvan
    obtain ⟨g, hg_mem, hXg⟩ :=
      exists_X_mul_eq_pow_of_eval_zero hq hk1 hk (hvan none (Finset.mem_insert_self _ _))
    refine ⟨g, hg_mem, fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · have hi' : some i ∈ S' :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      have hev_i : (f : E[X]).eval (α i) = 0 := hvan (some i) hi'
      have hg_i : g.eval (α i) = 0 := by
        have h1 := congrArg (Polynomial.eval (α i)) hXg
        rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, hev_i,
          zero_pow (by omega)] at h1
        exact (mul_eq_zero.mp h1).resolve_left (hα0 i)
      rw [Polynomial.eval_pow, hev_i, zero_pow (by omega), hg_i, mul_zero, mul_zero]
    · dsimp only [v'] at *
      rw [twistMultiplier_of_notMem v γ hi, hv i]
      have h1 := congrArg (Polynomial.eval (α i)) hXg
      rw [Polynomial.eval_mul, Polynomial.eval_X] at h1
      rw [← h1]
      have hα_inv : (α i)⁻¹ * α i = 1 := inv_mul_cancel₀ (hα0 i)
      calc ((α i)⁻¹ * (grsNodalUnit hα i : E)) * (α i * g.eval (α i))
          = ((α i)⁻¹ * α i) * ((grsNodalUnit hα i : E) * g.eval (α i)) := by ring
        _ = (grsNodalUnit hα i : E) * g.eval (α i) := by rw [hα_inv, one_mul]

omit [DecidableEq ι] in
/-- **Hermitian hull dimension of full-field unit-extended GRS codes of dimension `q`**: if
`σ x = x ^ q` (`1 ≤ q`), `|ι| = q ^ 2`, `grsNodalUnit hα i = -1` for all `i`, `(v i)^(q + 1) = 1`
outside `S`, `(v i)^(q + 1) ≠ 1` on `S`, and `S.card ≤ q`, then
`finrank E (PaperLib.LinearCode.galoisHull σ (unitExtGrsCode α v q)) = q - S.card`. -/
theorem finrank_galoisHull_unitExtGrsCode_neg_one {σ : E ≃+* E} {q : ℕ} (hq : 1 ≤ q)
    (hσ : ∀ x : E, σ x = x ^ q) {α : ι → E} (hα : Function.Injective α)
    (hcard : Fintype.card ι = q ^ 2)
    (hu : ∀ i : ι, (grsNodalUnit hα i : E) = -1)
    (v : ι → Eˣ) (S : Finset ι) (hS : S.card ≤ q)
    (hv_mem : ∀ i ∈ S, (v i : E) ^ (q + 1) ≠ 1)
    (hv_notMem : ∀ i : ι, i ∉ S → (v i : E) ^ (q + 1) = 1) :
    finrank E (PaperLib.LinearCode.galoisHull σ (unitExtGrsCode α v q)) = q - S.card := by
  classical
  have hq_le : q ≤ Fintype.card ι := by rw [hcard]; nlinarith
  have hmul_eq : q * (q - 1) = Fintype.card ι - q := by
    rw [hcard]
    zify [hq, show q ≤ q ^ 2 by nlinarith]
    ring
  refine (finrank_eq_of_le_range_and_mem_iff (injective_unitExtGrsEval hα v (by omega))
    (by rw [← unitExtGrsCode_def]; exact PaperLib.LinearCode.galoisHull_le_self σ _)
    (U := vanishingDegreeLT α S q) fun f ↦ ?_).trans (finrank_vanishingDegreeLT hα S hS)
  rw [PaperLib.LinearCode.mem_galoisHull,
    and_iff_right (unitExtGrsCode_def α v q ▸ LinearMap.mem_range_self _ f),
    mem_galoisDual_unitExtGrsCode_eval_pow_iff hσ hα v hq hq_le f, mem_vanishingDegreeLT]
  obtain ⟨hfq_deg, hfq_top⟩ := mem_degreeLT_and_coeff_pow hq f.2 hq
  have hfq_mem : (f : E[X]) ^ q ∈ Polynomial.degreeLT E (Fintype.card ι + 1 - q) := by
    convert hfq_deg using 2; omega
  rw [hmul_eq] at hfq_top
  constructor
  · rintro ⟨g, hg, hfg, hcoeff⟩
    have hsum_mem : (f : E[X]) ^ q + g ∈ Polynomial.degreeLT E (Fintype.card ι + 1 - q) :=
      Submodule.add_mem _ hfq_mem hg
    have hsum_top : ((f : E[X]) ^ q + g).coeff (Fintype.card ι - q) = 0 := by
      rw [Polynomial.coeff_add, hfq_top, hcoeff, neg_add_cancel]
    have hsum_pred : (f : E[X]) ^ q + g ∈ Polynomial.degreeLT E (Fintype.card ι - q) := by
      have hsub_eq : Fintype.card ι + 1 - q - 1 = Fintype.card ι - q := by omega
      have hp := mem_degreeLT_pred_of_coeff_eq_zero (by omega) hsum_mem (by rwa [hsub_eq])
      rwa [hsub_eq] at hp
    have hsum_zero : (f : E[X]) ^ q + g = 0 := by
      refine eq_zero_of_mem_degreeLT_of_eval_compl_eq_zero hα S (by omega) hsum_pred fun i hi ↦ ?_
      have hi_eq := hfg i
      rw [hv_notMem i hi, one_mul, hu i, neg_one_mul] at hi_eq
      rw [Polynomial.eval_add, hi_eq, neg_add_cancel]
    have hg_eq : g = -((f : E[X]) ^ q) := eq_neg_of_add_eq_zero_right hsum_zero
    intro i hi
    have hi_eq := hfg i
    rw [hu i, hg_eq, Polynomial.eval_neg, neg_one_mul, neg_neg] at hi_eq
    have hsub : ((v i : E) ^ (q + 1) - 1) * ((f : E[X]) ^ q).eval (α i) = 0 := by
      linear_combination hi_eq
    have hpow0 : ((f : E[X]).eval (α i)) ^ q = 0 := by
      rw [← Polynomial.eval_pow]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hv_mem i hi))
    exact eq_zero_of_pow_eq_zero hpow0
  · intro hvan
    refine ⟨-((f : E[X]) ^ q), Submodule.neg_mem _ hfq_mem, fun i ↦ ?_, ?_⟩
    · rw [hu i, Polynomial.eval_neg, neg_one_mul, neg_neg]
      by_cases hi : i ∈ S
      · rw [Polynomial.eval_pow, hvan i hi, zero_pow (by omega), mul_zero]
      · rw [hv_notMem i hi, one_mul]
    · rw [Polynomial.coeff_neg, neg_neg, hfq_top]

end GaloisHullDimensions

end LinearCode

end TauCeti

end
