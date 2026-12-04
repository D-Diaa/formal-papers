module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.MarkedRescaling
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded.StrictTransform
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing

import TauCeti.RingTheory.Derivation.Localization

/-!
# Giraud's Persistence of Maximal Contact Under Smooth-Center Blowups

This module formalizes the affine coordinate-chart blowup calculus along smooth coordinate centers
`C = ⟨X_0, …, X_{r-1}⟩` contained in a coordinate maximal-contact hyperplane `H = V(X_h)` and
proves Giraud's persistence of maximal contact in characteristic zero across every blowup chart:
1. On the transverse chart `D_+(X_h)`, the `(b - 1)`-st order weighted Euler operator sends
   `weierstrassChartZeroTransform` to `(-1)^(b - 1) * b!`, forcing `orderAt < b` (Kollár 2007).
2. On every strict-transform chart `D_+(X_j)` (`j ≠ h`), the `b`-controlled transform remains
   depressed Weierstrass in `z' = X_h / X_j`, confining points of order `≥ b` to `H'_j`.

## Main declarations
* `AlgebraicGeometry.MaximalContactBlowup.BlowupTransform`: `centerDeg`, `chartSubst`,
  `weierstrassPoly`, `IsWeierstrassAlongCenter`, `IsDepressedWeierstrassAlongCenter`,
  `chartZeroEulerOp_weierstrassChartZeroTransform`, `orderAt_weierstrassChartZeroTransform_lt`,
  `orderAt_controlledTransform_chart_self_lt`,
  `orderAt_controlledTransform_chart_ne_mem_hyperplane`.
-/
@[expose] public section
universe u
open CategoryTheory IsLocalRing
open AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling
open TauCeti.AlgebraicGeometry TauCeti.Localization
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.MaximalContactBlowup.BlowupTransform
/-! ### 1. Smooth Coordinate-Center Blowup Charts and Weierstrass Presentations -/
section CoordBlowupMaximalContact
private lemma end_mul_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl
private lemma end_one_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (x : M) : (1 : Module.End R M) x = x := rfl
private lemma mem_coordCenterIdeal_X (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n) (j : Fin r) :
    MvPolynomial.X (R := K) (Fin.castLE hr j) ∈ coordCenterIdeal K hr := by
  rw [coordCenterIdeal_def]
  exact Ideal.subset_span ⟨j, rfl⟩
private lemma map_ringEquiv_localOrder_aux {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) (I : Ideal A) :
    (I.map e.toRingHom).localOrder = I.localOrder := by
  have hmax : (maximalIdeal A).map e.toRingHom = maximalIdeal B :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [Ideal.natCast_le_localOrder_iff, Ideal.natCast_le_localOrder_iff, ← hmax, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
private lemma map_ringEquiv_orderAt_aux {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (q : PrimeSpectrum B) :
    (I.map e.toRingHom).orderAt q = I.orderAt (PrimeSpectrum.comap e.toRingHom q) := by
  let p := PrimeSpectrum.comap e.toRingHom q
  have hsub : p.asIdeal.primeCompl.map e.toMonoidHom = q.asIdeal.primeCompl := by
    ext b
    refine ⟨fun ⟨a, ha, hab⟩ hbq ↦ ha ?_,
      fun hbq ↦ ⟨e.symm b, fun hap ↦ hbq ?_, e.apply_symm_apply b⟩⟩
    · exact show e a ∈ q.asIdeal from (hab : e a = b).symm ▸ hbq
    · have hb : e (e.symm b) ∈ q.asIdeal := hap
      rwa [e.apply_symm_apply] at hb
  let fLoc := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime q.asIdeal) e hsub
  have hf : fLoc.toRingHom.comp (algebraMap A (Localization.AtPrime p.asIdeal)) =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp e.toRingHom :=
    RingHom.ext (IsLocalization.ringEquivOfRingEquiv_eq hsub)
  rw [Ideal.orderAt_def, Ideal.orderAt_def, Ideal.map_map, ← hf, ← Ideal.map_map,
    map_ringEquiv_localOrder_aux fLoc]
private lemma map_ringEquiv_colon_aux {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I J : Ideal A) :
    (I.colon (J : Set A)).map e.toRingHom =
      (I.map e.toRingHom).colon (J.map e.toRingHom : Set B) := by
  ext b
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective, Submodule.mem_colon]
  refine ⟨fun ⟨a, ha, hab⟩ y hy ↦ ?_, fun hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩⟩
  · obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
    rw [smul_eq_mul, ← hab, ← hxy, ← map_mul]
    exact Ideal.mem_map_of_mem e.toRingHom (Submodule.mem_colon.mp ha x hx)
  · rw [Submodule.mem_colon]
    intro x hx
    have hmem : b * e x ∈ I.map e.toRingHom := by
      simpa only [smul_eq_mul, mul_comm] using hb (e x) (Ideal.mem_map_of_mem e.toRingHom hx)
    obtain ⟨c, hc, hce⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem
    have hcx : c = e.symm b * x := e.injective (by simpa [map_mul, e.apply_symm_apply] using hce)
    simpa only [smul_eq_mul, mul_comm, hcx] using hc
private lemma colon_span_singleton_mul_of_mem_nonZeroDivisors {R : Type*} [CommRing R]
    {x f : R} (hx : x ∈ nonZeroDivisors R) :
    (Ideal.span {x * f}).colon (Ideal.span {x} : Set R) = Ideal.span {f} := by
  ext r
  rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hx).2 (r - f * q) ?_)⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
  · linear_combination hq
  · rw [hq]
    ring
/-- Total degree `∑ j : Fin r, d (Fin.castLE hr j)` of `d` along `coordCenterIdeal K hr`. -/
def centerDeg {n r : ℕ} (hr : r ≤ n) (d : Fin n →₀ ℕ) : ℕ :=
  ∑ j : Fin r, d (Fin.castLE hr j)
/-- Definitional unfolding of `centerDeg`. -/
theorem centerDeg_def {n r : ℕ} (hr : r ≤ n) (d : Fin n →₀ ℕ) :
    centerDeg hr d = ∑ j : Fin r, d (Fin.castLE hr j) := rfl
private lemma centerDeg_add {n r : ℕ} (hr : r ≤ n) (d₁ d₂ : Fin n →₀ ℕ) :
    centerDeg hr (d₁ + d₂) = centerDeg hr d₁ + centerDeg hr d₂ := by
  simp [centerDeg_def, Finset.sum_add_distrib]
private lemma centerDeg_single_castLE {n r : ℕ} (hr : r ≤ n) (j : Fin r) (m : ℕ) :
    centerDeg hr (Finsupp.single (Fin.castLE hr j) m) = m := by
  rw [centerDeg_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : Fin.castLE hr i ≠ Fin.castLE hr j := fun h ↦ hij (Fin.castLE_injective hr h)
    simp [hne.symm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
/-- Polynomial pullback substitution `chartSubst K hr i₀` representing the `i₀`-th affine blowup
chart `D_+(X_{i₀})` of `coordCenterIdeal K hr`. -/
noncomputable def chartSubst (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (i₀ : Fin r) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun k : Fin n ↦
    if (k : ℕ) < r then
      if k = Fin.castLE hr i₀ then MvPolynomial.X (Fin.castLE hr i₀)
      else MvPolynomial.X (Fin.castLE hr i₀) * MvPolynomial.X k
    else MvPolynomial.X k
/-- Definitional unfolding of `chartSubst`. -/
theorem chartSubst_def (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (i₀ : Fin r) :
    chartSubst K hr i₀ = MvPolynomial.aeval fun k : Fin n ↦
      if (k : ℕ) < r then
        if k = Fin.castLE hr i₀ then MvPolynomial.X (Fin.castLE hr i₀)
        else MvPolynomial.X (Fin.castLE hr i₀) * MvPolynomial.X k
      else MvPolynomial.X k := rfl
/-- Evaluation of `chartSubst K hr i₀` on `X (Fin.castLE hr i₀)`. -/
@[simp] theorem chartSubst_X_self (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (i₀ : Fin r) :
    chartSubst K hr i₀ (MvPolynomial.X (Fin.castLE hr i₀)) = MvPolynomial.X (Fin.castLE hr i₀) := by
  rw [chartSubst_def, MvPolynomial.aeval_X]
  simp [i₀.2]
/-- Evaluation of `chartSubst K hr i₀` on a center variable `X (Fin.castLE hr j)` (`j ≠ i₀`). -/
theorem chartSubst_X_of_ne (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (i₀ j : Fin r)
    (hj : j ≠ i₀) : chartSubst K hr i₀ (MvPolynomial.X (Fin.castLE hr j)) =
      MvPolynomial.X (Fin.castLE hr i₀) * MvPolynomial.X (Fin.castLE hr j) := by
  have hjne : Fin.castLE hr j ≠ Fin.castLE hr i₀ := fun h ↦ hj (Fin.castLE_injective hr h)
  rw [chartSubst_def, MvPolynomial.aeval_X]
  simp [j.2, hjne]
/-- Evaluation of `chartSubst K hr i₀` on a non-center variable `X m` (`¬ (m : ℕ) < r`). -/
theorem chartSubst_X_of_not_lt (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (i₀ : Fin r)
    {m : Fin n} (hm : ¬ (m : ℕ) < r) :
    chartSubst K hr i₀ (MvPolynomial.X m) = MvPolynomial.X m := by
  rw [chartSubst_def, MvPolynomial.aeval_X]
  simp [hm]
/-- Compatibility with `coordBlowupAlgEquiv`: `coordBlowupAlgEquiv K hr i₀ (chartSubst K hr i₀ p) =
algebraMap _ _ p`. -/
theorem coordBlowupAlgEquiv_chartSubst (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (i₀ : Fin r) (p : MvPolynomial (Fin n) K) :
    coordBlowupAlgEquiv K hr i₀ (chartSubst K hr i₀ p) =
      algebraMap (MvPolynomial (Fin n) K) _ p := by
  have hhom : (coordBlowupAlgEquiv K hr i₀).toAlgHom.comp (chartSubst K hr i₀) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) _ := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    change coordBlowupAlgEquiv K hr i₀ (chartSubst K hr i₀ (MvPolynomial.X k)) =
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X k)
    by_cases hkr : (k : ℕ) < r
    · let j : Fin r := ⟨k.1, hkr⟩
      rw [show k = Fin.castLE hr j from Fin.ext rfl]
      by_cases hji : j = i₀
      · subst hji
        rw [chartSubst_X_self, coordBlowupAlgEquiv_apply_X_eq_of_eq]
      · rw [chartSubst_X_of_ne K hr i₀ j hji, map_mul, coordBlowupAlgEquiv_apply_X_eq_of_eq,
          coordBlowupAlgEquiv_apply_X_eq_divBy K hr i₀ j hji]
        ext
        exact algebraMap_mul_divBy _ _
    · rw [chartSubst_X_of_not_lt K hr i₀ hkr, coordBlowupAlgEquiv_apply_X_eq_of_not_lt K hr i₀ hkr]
  exact AlgHom.congr_fun hhom p
/-- Inverse chart formula: `(coordBlowupAlgEquiv K hr i₀).symm (algebraMap _ _ p) =
chartSubst K hr i₀ p`. -/
@[scoped simp] theorem coordBlowupAlgEquiv_symm_algebraMap (K : Type u) [Field K] {n r : ℕ}
    (hr : r ≤ n) (i₀ : Fin r) (p : MvPolynomial (Fin n) K) :
    (coordBlowupAlgEquiv K hr i₀).symm (algebraMap (MvPolynomial (Fin n) K) _ p) =
      chartSubst K hr i₀ p := by
  rw [← coordBlowupAlgEquiv_chartSubst K hr i₀ p]
  exact (coordBlowupAlgEquiv K hr i₀).symm_apply_apply _
/-- Monic Weierstrass polynomial `X_{h_idx}^b + ∑_{k < b} a_k X_{h_idx}^k`. -/
noncomputable def weierstrassPoly (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  MvPolynomial.X (Fin.castLE hr h_idx) ^ b +
    ∑ k ∈ Finset.range b, a k * MvPolynomial.X (Fin.castLE hr h_idx) ^ k
/-- Definitional unfolding of `weierstrassPoly`. -/
theorem weierstrassPoly_def (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (h_idx : Fin r)
    (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) :
    weierstrassPoly K hr h_idx b a = MvPolynomial.X (Fin.castLE hr h_idx) ^ b +
      ∑ k ∈ Finset.range b, a k * MvPolynomial.X (Fin.castLE hr h_idx) ^ k := rfl
/-- `IsWeierstrassAlongCenter K hr h_idx b a` states that for every `k < b`, `a k` is independent of
`X_{h_idx}` and lies in `coordCenterIdeal K hr ^ (b - k)`. -/
def IsWeierstrassAlongCenter (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n) (h_idx : Fin r)
    (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) : Prop :=
  (∀ k < b, ∀ d ∈ (a k).support, d (Fin.castLE hr h_idx) = 0) ∧
    ∀ k < b, a k ∈ coordCenterIdeal K hr ^ (b - k)
/-- Definitional unfolding of `IsWeierstrassAlongCenter`. -/
theorem isWeierstrassAlongCenter_def (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) :
    IsWeierstrassAlongCenter K hr h_idx b a =
      ((∀ k < b, ∀ d ∈ (a k).support, d (Fin.castLE hr h_idx) = 0) ∧
        ∀ k < b, a k ∈ coordCenterIdeal K hr ^ (b - k)) := rfl
/-- Characterization of `IsWeierstrassAlongCenter`. -/
theorem isWeierstrassAlongCenter_iff {K : Type u} [Field K] {n r : ℕ} {hr : r ≤ n}
    {h_idx : Fin r} {b : ℕ} {a : ℕ → MvPolynomial (Fin n) K} :
    IsWeierstrassAlongCenter K hr h_idx b a ↔
      (∀ k < b, ∀ d ∈ (a k).support, d (Fin.castLE hr h_idx) = 0) ∧
        ∀ k < b, a k ∈ coordCenterIdeal K hr ^ (b - k) := Iff.rfl
/-- `IsDepressedWeierstrassAlongCenter K hr h_idx b a` adds Tschirnhaus centering `a (b - 1) = 0`.
-/
def IsDepressedWeierstrassAlongCenter (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) : Prop :=
  IsWeierstrassAlongCenter K hr h_idx b a ∧ a (b - 1) = 0
/-- Definitional unfolding of `IsDepressedWeierstrassAlongCenter`. -/
theorem isDepressedWeierstrassAlongCenter_def (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) :
    IsDepressedWeierstrassAlongCenter K hr h_idx b a =
      (IsWeierstrassAlongCenter K hr h_idx b a ∧ a (b - 1) = 0) := rfl
/-- Characterization of `IsDepressedWeierstrassAlongCenter`. -/
theorem isDepressedWeierstrassAlongCenter_iff {K : Type u} [Field K] {n r : ℕ} {hr : r ≤ n}
    {h_idx : Fin r} {b : ℕ} {a : ℕ → MvPolynomial (Fin n) K} :
    IsDepressedWeierstrassAlongCenter K hr h_idx b a ↔
      IsWeierstrassAlongCenter K hr h_idx b a ∧ a (b - 1) = 0 := Iff.rfl
/-- Explicit `b`-controlled transform polynomial on Chart `h_idx` (`D_+(X_{h_idx})`). -/
noncomputable def weierstrassChartZeroTransform (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  1 + ∑ k ∈ Finset.range b, ∑ d ∈ (a k).support,
    MvPolynomial.X (Fin.castLE hr h_idx) ^ (centerDeg hr d - (b - k)) *
      MvPolynomial.monomial d ((a k).coeff d)
/-- Definitional unfolding of `weierstrassChartZeroTransform`. -/
theorem weierstrassChartZeroTransform_def (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) :
    weierstrassChartZeroTransform K hr h_idx b a = 1 + ∑ k ∈ Finset.range b, ∑ d ∈ (a k).support,
      MvPolynomial.X (Fin.castLE hr h_idx) ^ (centerDeg hr d - (b - k)) *
        MvPolynomial.monomial d ((a k).coeff d) := rfl
/-- Transformed Weierstrass coefficients `a'_k` on a strict-transform chart `D_+(X_j)`. -/
noncomputable def weierstrassChartCoeff (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (j : Fin r) (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) (k : ℕ) : MvPolynomial (Fin n) K :=
  if k < b then ∑ d ∈ (a k).support,
    MvPolynomial.X (Fin.castLE hr j) ^ (centerDeg hr d - (b - k)) *
      MvPolynomial.monomial (d.erase (Fin.castLE hr j)) ((a k).coeff d)
  else 0
/-- Definitional unfolding of `weierstrassChartCoeff`. -/
theorem weierstrassChartCoeff_def (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (j : Fin r)
    (b : ℕ) (a : ℕ → MvPolynomial (Fin n) K) (k : ℕ) :
    weierstrassChartCoeff K hr j b a k = if k < b then ∑ d ∈ (a k).support,
      MvPolynomial.X (Fin.castLE hr j) ^ (centerDeg hr d - (b - k)) *
        MvPolynomial.monomial (d.erase (Fin.castLE hr j)) ((a k).coeff d) else 0 := rfl
/-- The Chart-`h_idx` weighted Euler derivation
`L = (∑_{j ≠ h_idx} X_j ∂_{X_j}) - X_{h_idx} ∂_{X_{h_idx}}` on `MvPolynomial (Fin n) K`. -/
noncomputable def chartZeroEulerDer (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  (∑ j ∈ Finset.univ.erase h_idx,
      (MvPolynomial.X (R := K) (Fin.castLE hr j)) •
        MvPolynomial.pderiv (R := K) (Fin.castLE hr j)) -
    (MvPolynomial.X (R := K) (Fin.castLE hr h_idx)) •
      MvPolynomial.pderiv (R := K) (Fin.castLE hr h_idx)
/-- Definitional unfolding of `chartZeroEulerDer`. -/
theorem chartZeroEulerDer_def (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (h_idx : Fin r) :
    chartZeroEulerDer K hr h_idx =
      (∑ j ∈ Finset.univ.erase h_idx,
          (MvPolynomial.X (R := K) (Fin.castLE hr j)) •
            MvPolynomial.pderiv (R := K) (Fin.castLE hr j)) -
        (MvPolynomial.X (R := K) (Fin.castLE hr h_idx)) •
          MvPolynomial.pderiv (R := K) (Fin.castLE hr h_idx) := rfl
/-- The `(b - 1)`-st order Euler annihilation operator
`P_b = ∏_{k < b - 1} (L - (b - k) • id)` in `Module.End K (MvPolynomial (Fin n) K)`. -/
noncomputable def chartZeroEulerOp (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) : Module.End K (MvPolynomial (Fin n) K) :=
  (List.ofFn fun k : Fin (b - 1) ↦
    ((chartZeroEulerDer K hr h_idx).toLinearMap -
      ((b - k.1 : ℕ) : K) • LinearMap.id : Module.End K (MvPolynomial (Fin n) K))).prod
/-- Definitional unfolding of `chartZeroEulerOp`. -/
theorem chartZeroEulerOp_def (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n) (h_idx : Fin r)
    (b : ℕ) : chartZeroEulerOp K hr h_idx b =
      (List.ofFn fun k : Fin (b - 1) ↦
        ((chartZeroEulerDer K hr h_idx).toLinearMap -
          ((b - k.1 : ℕ) : K) • LinearMap.id : Module.End K (MvPolynomial (Fin n) K))).prod := rfl
/-! ### 2. Monomial Center-Degree Criterion and Chart-0 Giraud Annihilation -/
/-- **Monomial criterion for powers of `coordCenterIdeal`**: `p ∈ coordCenterIdeal K hr ^ m` iff
every `d ∈ p.support` satisfies `m ≤ centerDeg hr d`. -/
theorem mem_coordCenterIdeal_pow_iff (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n) (m : ℕ)
    (p : MvPolynomial (Fin n) K) :
    p ∈ coordCenterIdeal K hr ^ m ↔ ∀ d ∈ p.support, m ≤ centerDeg hr d := by
  classical
  constructor
  · intro hp
    have hpow : ∀ (k : ℕ) (q : MvPolynomial (Fin n) K),
        q ∈ coordCenterIdeal K hr ^ k → ∀ d ∈ q.support, k ≤ centerDeg hr d := by
      intro k
      induction k with
      | zero => exact fun _ _ _ _ ↦ Nat.zero_le _
      | succ k ih =>
        intro q hq
        rw [pow_succ] at hq
        refine Submodule.mul_induction_on hq (fun u hu v hv d hd ↦ ?_) (fun u v hu hv d hd ↦ ?_)
        · have hv_deg : ∀ e ∈ v.support, 1 ≤ centerDeg hr e := by
            rw [coordCenterIdeal_def] at hv
            refine Submodule.span_induction (p := fun w _ ↦ ∀ e ∈ w.support, 1 ≤ centerDeg hr e)
              (fun w hw e he ↦ ?_) (fun e he ↦ by simp at he)
              (fun w₁ w₂ _ _ hw₁ hw₂ e he ↦ ?_) (fun s w _ hw e he ↦ ?_) hv
            · obtain ⟨j, rfl⟩ := hw
              rw [Finset.mem_singleton.mp (MvPolynomial.support_X (R := K).le he),
                centerDeg_single_castLE]
            · exact (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (hw₁ e) (hw₂ e)
            · rw [smul_eq_mul] at he
              obtain ⟨e₁, _, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s w he)
              rw [centerDeg_add]
              exact (hw e₂ he₂).trans (Nat.le_add_left _ _)
          obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul u v hd)
          rw [centerDeg_add]
          exact Nat.add_le_add (ih u hu d₁ hd₁) (hv_deg d₂ hd₂)
        · exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hu d) (hv d)
    exact hpow m p hp
  · intro hdeg
    rw [p.as_sum]
    refine sum_mem fun d hd ↦ ?_
    let dC : Fin n →₀ ℕ := ∑ j : Fin r, Finsupp.single (Fin.castLE hr j) (d (Fin.castLE hr j))
    let dR : Fin n →₀ ℕ := d - dC
    have hdC_apply (k : Fin n) : dC k = if (k : ℕ) < r then d k else 0 := by
      dsimp only [dC]
      rw [Finset.sum_apply']
      by_cases hkr : (k : ℕ) < r
      · simp only [hkr, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨k.1, hkr⟩]
        · simp
        · intro j _ hj
          simp [show Fin.castLE hr j ≠ k from fun h ↦
            hj (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · simp only [hkr, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [show Fin.castLE hr j ≠ k from fun h ↦ hkr (h ▸ j.2)]
    have hd_split : dC + dR = d := by
      ext k
      simp only [Finsupp.add_apply, dR, Finsupp.tsub_apply, hdC_apply]
      split_ifs
      · omega
      · omega
    have hprod : (∏ j : Fin r, MvPolynomial.X (R := K) (Fin.castLE hr j) ^ d (Fin.castLE hr j)) =
        MvPolynomial.monomial dC (1 : K) := by
      dsimp only [dC]
      induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
      | empty => simp
      | cons j s _ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have hmon_eq : MvPolynomial.monomial d (p.coeff d) =
        (∏ j : Fin r, MvPolynomial.X (Fin.castLE hr j) ^ d (Fin.castLE hr j)) *
          MvPolynomial.monomial dR (p.coeff d) := by
      rw [hprod, MvPolynomial.monomial_mul_monomial, one_mul, hd_split]
    rw [hmon_eq]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (hdeg d hd) ?_)
    rw [centerDeg_def]
    have hmem_prod : ∀ s : Finset (Fin r),
        (∏ j ∈ s, MvPolynomial.X (R := K) (Fin.castLE hr j) ^ d (Fin.castLE hr j)) ∈
          coordCenterIdeal K hr ^ (∑ j ∈ s, d (Fin.castLE hr j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s _ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_coordCenterIdeal_X K hr j) _) ih
    exact hmem_prod Finset.univ
/-- Every Weierstrass polynomial along `C` lies in `coordCenterIdeal K hr ^ b`. -/
theorem weierstrassPoly_mem_coordCenterIdeal_pow (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) {a : ℕ → MvPolynomial (Fin n) K}
    (hw : IsWeierstrassAlongCenter K hr h_idx b a) :
    weierstrassPoly K hr h_idx b a ∈ coordCenterIdeal K hr ^ b := by
  have hx₀ := mem_coordCenterIdeal_X K hr h_idx
  rw [weierstrassPoly_def]
  refine add_mem (Ideal.pow_mem_pow hx₀ b) (sum_mem fun k hk ↦ ?_)
  have hklt : k < b := Finset.mem_range.mp hk
  rw [← Nat.sub_add_cancel hklt.le, pow_add]
  exact Ideal.mul_mem_mul (hw.2 k hklt) (Ideal.pow_mem_pow hx₀ k)
/-- **Maximal-contact hyperplane transform on Chart `h_idx`**: the `1`-controlled transform of
`H = ⟨X_{h_idx}⟩` on `B = K[X][C / X_{h_idx}]` is the unit ideal `⊤`. -/
theorem controlledTransform_hyperplane_chart_self (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) :
    let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr h_idx))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr h_idx)))
    ((Ideal.span {MvPolynomial.X (R := K) (Fin.castLE hr h_idx)}).map
      (algebraMap (MvPolynomial (Fin n) K) B)).colon
        ((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) : Set B) = ⊤ := by
  intro B
  rw [Ideal.map_algebraMap_affineBlowup (mem_coordCenterIdeal_X K hr h_idx), Ideal.map_span,
    Set.image_singleton, Ideal.eq_top_iff_one]
  exact Submodule.mem_colon.mpr fun y hy ↦ by simpa using hy
private lemma chartSubst_monomial_erase (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (i₀ : Fin r) (d : Fin n →₀ ℕ) (c : K) :
    chartSubst K hr i₀ (MvPolynomial.monomial d c) =
      MvPolynomial.X (Fin.castLE hr i₀) ^ centerDeg hr d *
        MvPolynomial.monomial (d.erase (Fin.castLE hr i₀)) c := by
  classical
  let x₀ := Fin.castLE hr i₀
  let d' := d.erase x₀
  have hd_split : d' + Finsupp.single x₀ (d x₀) = d := by
    ext k
    by_cases hk : k = x₀
    · subst hk
      simp [d']
    · simp [d', hk]
  have hmon_split : MvPolynomial.monomial d c =
      MvPolynomial.monomial d' c * MvPolynomial.X x₀ ^ d x₀ := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hd_split]
  have hd'0 : d' x₀ = 0 := Finsupp.erase_same
  have hsub_d' : chartSubst K hr i₀ (MvPolynomial.monomial d' c) =
      MvPolynomial.X x₀ ^ centerDeg hr d' * MvPolynomial.monomial d' c := by
    rw [chartSubst_def, MvPolynomial.aeval_monomial]
    have hmon' := MvPolynomial.aeval_monomial (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) d' c
    rw [MvPolynomial.aeval_X_left_apply] at hmon'
    rw [hmon', ← mul_assoc, mul_comm (MvPolynomial.X x₀ ^ centerDeg hr d'), mul_assoc]
    congr 1
    have hprod_split : d'.prod (fun k m ↦ (if (k : ℕ) < r then
          if k = x₀ then MvPolynomial.X (R := K) x₀ else MvPolynomial.X x₀ * MvPolynomial.X k
        else MvPolynomial.X k) ^ m) = d'.prod (fun k m ↦
          (if (k : ℕ) < r then MvPolynomial.X (R := K) x₀ ^ m else 1) * MvPolynomial.X k ^ m) := by
      refine Finsupp.prod_congr fun k hk ↦ ?_
      by_cases hkr : (k : ℕ) < r
      · simp only [hkr, ↓reduceIte]
        by_cases hki : k = x₀
        · subst hki
          exact absurd (Finsupp.mem_support_iff.mp hk) (not_not.mpr hd'0)
        · simp only [hki, ↓reduceIte, mul_pow]
      · simp only [hkr, ↓reduceIte, one_mul]
    rw [hprod_split, Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod]
    have hpow_sum : (∏ k ∈ d'.support,
        (if (k : ℕ) < r then MvPolynomial.X (R := K) x₀ ^ d' k else 1)) =
        MvPolynomial.X (R := K) x₀ ^ (∑ k ∈ d'.support, if (k : ℕ) < r then d' k else 0) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs
      · rfl
      · simp
    rw [hpow_sum]
    congr 1
    have hsum_univ : (∑ k ∈ d'.support, if (k : ℕ) < r then d' k else 0) =
        ∑ k : Fin n, if (k : ℕ) < r then d' k else 0 :=
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        simp [Finsupp.notMem_support_iff.mp hk]
    rw [hsum_univ, ← Finset.sum_filter, centerDeg_def]
    symm
    exact Finset.sum_bij (fun (j : Fin r) _ ↦ Fin.castLE hr j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hmon_split, map_mul, hsub_d', map_pow, chartSubst_X_self]
  have hdeg_eq : centerDeg hr d' + d x₀ = centerDeg hr d := by
    conv_rhs => rw [← hd_split]
    rw [centerDeg_add, centerDeg_single_castLE]
  rw [← hdeg_eq, pow_add]
  ring
/-- **Chart-`h_idx` Weierstrass factorization**: `chartSubst K hr h_idx f =
X_{h_idx}^b * weierstrassChartZeroTransform K hr h_idx b a`. -/
theorem chartSubst_weierstrassPoly_self (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) (b : ℕ) {a : ℕ → MvPolynomial (Fin n) K}
    (hw : IsWeierstrassAlongCenter K hr h_idx b a) :
    chartSubst K hr h_idx (weierstrassPoly K hr h_idx b a) =
      MvPolynomial.X (Fin.castLE hr h_idx) ^ b * weierstrassChartZeroTransform K hr h_idx b a := by
  let x₀ := Fin.castLE hr h_idx
  rw [weierstrassPoly_def, weierstrassChartZeroTransform_def, map_add, map_pow,
    chartSubst_X_self, map_sum, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < b := Finset.mem_range.mp hk
  have hdeg_k := (mem_coordCenterIdeal_pow_iff K hr (b - k) (a k)).mp (hw.2 k hklt)
  rw [map_mul, map_pow, chartSubst_X_self]
  conv_lhs => rw [(a k).as_sum]
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [chartSubst_monomial_erase K hr h_idx d ((a k).coeff d)]
  have hd_erase : d.erase x₀ = d := by
    ext m
    by_cases hm : m = x₀
    · subst hm
      simp [x₀, hw.1 k hklt d hd]
    · simp [hm]
  rw [hd_erase]
  have hpow_eq : b + (centerDeg hr d - (b - k)) = centerDeg hr d + k := by
    have hle := hdeg_k d hd
    omega
  calc
    (MvPolynomial.X x₀ ^ centerDeg hr d * MvPolynomial.monomial d ((a k).coeff d)) *
        MvPolynomial.X x₀ ^ k
      = MvPolynomial.X x₀ ^ (centerDeg hr d + k) * MvPolynomial.monomial d ((a k).coeff d) := by
          rw [pow_add]
          ring
    _ = MvPolynomial.X x₀ ^ b * (MvPolynomial.X x₀ ^ (centerDeg hr d - (b - k)) *
          MvPolynomial.monomial d ((a k).coeff d)) := by rw [← hpow_eq, pow_add, mul_assoc]
/-- On `B = K[X][C / X_{h_idx}]`, the `b`-controlled transform of `⟨f⟩` is spanned by
`coordBlowupAlgEquiv` of `weierstrassChartZeroTransform K hr h_idx b a`. -/
theorem controlledTransform_weierstrassPoly_chart_self (K : Type u) [Field K] {n r : ℕ}
    (hr : r ≤ n) (h_idx : Fin r) (b : ℕ) {a : ℕ → MvPolynomial (Fin n) K}
    (hw : IsWeierstrassAlongCenter K hr h_idx b a) :
    let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr h_idx))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr h_idx)))
    let g := coordBlowupAlgEquiv K hr h_idx (weierstrassChartZeroTransform K hr h_idx b a)
    (((Ideal.span {weierstrassPoly K hr h_idx b a}).map
      (algebraMap (MvPolynomial (Fin n) K) B)).colon
        ((((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ b : Ideal B) :
          Set B)) = Ideal.span {g} := by
  intro B g
  let x₀ := MvPolynomial.X (R := K) (Fin.castLE hr h_idx)
  let f₀ := weierstrassChartZeroTransform K hr h_idx b a
  let e := (coordBlowupAlgEquiv K hr h_idx).toRingEquiv
  have hE : (coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) ^ b =
      (Ideal.span {x₀ ^ b}).map e.toRingHom := by
    rw [Ideal.map_algebraMap_affineBlowup (mem_coordCenterIdeal_X K hr h_idx),
      Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
    congr 3
    exact (coordBlowupAlgEquiv_apply_X_eq_of_eq K hr h_idx).symm
  have htot : (Ideal.span {weierstrassPoly K hr h_idx b a}).map
      (algebraMap (MvPolynomial (Fin n) K) B) = (Ideal.span {x₀ ^ b * f₀}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [← coordBlowupAlgEquiv_chartSubst K hr h_idx,
      chartSubst_weierstrassPoly_self K hr h_idx b hw]
    rfl
  have hnz : x₀ ^ b ∈ nonZeroDivisors (MvPolynomial (Fin n) K) :=
    Submonoid.pow_mem _ (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _)) b
  rw [htot, hE, ← map_ringEquiv_colon_aux e, colon_span_singleton_mul_of_mem_nonZeroDivisors hnz,
    Ideal.map_span, Set.image_singleton]
  rfl
private lemma chartZeroEulerDer_apply_term (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) {d : Fin n →₀ ℕ} (hd0 : d (Fin.castLE hr h_idx) = 0) {m : ℕ}
    (hm : m ≤ centerDeg hr d) (c : K) :
    chartZeroEulerDer K hr h_idx
        (MvPolynomial.X (Fin.castLE hr h_idx) ^ (centerDeg hr d - m) * MvPolynomial.monomial d c) =
      (m : K) • (MvPolynomial.X (Fin.castLE hr h_idx) ^ (centerDeg hr d - m) *
        MvPolynomial.monomial d c) := by
  let x₀ := Fin.castLE hr h_idx
  let e : Fin n →₀ ℕ := Finsupp.single x₀ (centerDeg hr d - m) + d
  have hmon : MvPolynomial.X x₀ ^ (centerDeg hr d - m) * MvPolynomial.monomial d c =
      MvPolynomial.monomial e c := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have he_x₀ : e x₀ = centerDeg hr d - m := by
    change Finsupp.single x₀ (centerDeg hr d - m) x₀ + d x₀ = _
    rw [Finsupp.single_eq_same, hd0, add_zero]
  have he_other (j : Fin r) (hj : j ≠ h_idx) : e (Fin.castLE hr j) = d (Fin.castLE hr j) := by
    have hne : Fin.castLE hr j ≠ x₀ := fun h ↦ hj (Fin.castLE_injective hr h)
    change Finsupp.single x₀ (centerDeg hr d - m) (Fin.castLE hr j) + d (Fin.castLE hr j) = _
    simp [hne.symm]
  rw [hmon, chartZeroEulerDer_def, ← Derivation.coeFn_coe, Derivation.coe_sub_linearMap,
    LinearMap.sub_apply, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp only [Derivation.coeFn_coe]
  have hsum : (∑ j ∈ Finset.univ.erase h_idx,
      ((MvPolynomial.X (R := K) (Fin.castLE hr j)) •
        MvPolynomial.pderiv (R := K) (Fin.castLE hr j)) (MvPolynomial.monomial e c)) =
      (centerDeg hr d : K) • MvPolynomial.monomial e c := by
    have hterm : ∀ j ∈ Finset.univ.erase h_idx,
        ((MvPolynomial.X (R := K) (Fin.castLE hr j)) •
          MvPolynomial.pderiv (R := K) (Fin.castLE hr j)) (MvPolynomial.monomial e c) =
          (d (Fin.castLE hr j) : K) • MvPolynomial.monomial e c := by
      intro j hj
      change MvPolynomial.X (Fin.castLE hr j) *
        MvPolynomial.pderiv (Fin.castLE hr j) (MvPolynomial.monomial e c) = _
      rw [MvPolynomial.X_mul_pderiv_monomial, he_other j (Finset.ne_of_mem_erase hj),
        ← Nat.cast_smul_eq_nsmul K]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hcd : (∑ j ∈ Finset.univ.erase h_idx, (d (Fin.castLE hr j) : K)) =
        (centerDeg hr d : K) := by
      rw [centerDeg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ h_idx), hd0, zero_add,
        Nat.cast_sum]
    rw [hcd]
  have hx₀_term : ((MvPolynomial.X (R := K) (Fin.castLE hr h_idx)) •
      MvPolynomial.pderiv (R := K) (Fin.castLE hr h_idx)) (MvPolynomial.monomial e c) =
      ((centerDeg hr d - m : ℕ) : K) • MvPolynomial.monomial e c := by
    change MvPolynomial.X x₀ * MvPolynomial.pderiv x₀ (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.X_mul_pderiv_monomial, he_x₀, ← Nat.cast_smul_eq_nsmul K]
  rw [hsum, hx₀_term, ← sub_smul, Nat.cast_sub hm, sub_sub_cancel]
private lemma list_prod_sub_scalar_id_apply_one {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (L : Module.End K A) (hL1 : L 1 = 0) (cs : List K) :
    (cs.map fun c : K ↦ (L - c • LinearMap.id : Module.End K A)).prod 1 =
      ((-1 : K) ^ cs.length * cs.prod) • (1 : A) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, end_mul_apply, ih, map_smul,
      LinearMap.sub_apply, hL1, LinearMap.smul_apply, LinearMap.id_apply, zero_sub,
      smul_neg, ← neg_smul, ← mul_smul, List.length_cons, List.prod_cons, pow_succ]
    congr 1
    ring
private lemma commute_sub_smul_id_prod {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (L : Module.End K A) (c : K) (cs : List K) :
    Commute (L - c • LinearMap.id : Module.End K A)
      (cs.map fun d : K ↦ (L - d • LinearMap.id : Module.End K A)).prod := by
  refine Commute.list_prod_right _ _ fun M hM ↦ ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hM
  ext x
  simp only [end_mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm c d]
  abel
private lemma list_prod_sub_scalar_id_eq_zero_of_mem {K A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] (L : Module.End K A) (cs : List K) {c₀ : K} (hc₀ : c₀ ∈ cs) {v : A}
    (hv : L v = c₀ • v) :
    (cs.map fun c : K ↦ (L - c • LinearMap.id : Module.End K A)).prod v = 0 := by
  induction cs with
  | nil => cases hc₀
  | cons c cs ih =>
    rw [List.mem_cons] at hc₀
    rcases hc₀ with rfl | hmem
    · rw [List.map_cons, List.prod_cons, (commute_sub_smul_id_prod L c₀ cs).eq, end_mul_apply,
        LinearMap.sub_apply, hv, LinearMap.smul_apply, LinearMap.id_apply, sub_self, map_zero]
    · rw [List.map_cons, List.prod_cons, end_mul_apply, ih hmem, map_zero]
private lemma prod_ofFn_b_sub_eq_factorial : ∀ b : ℕ, 1 ≤ b →
    (List.ofFn fun k : Fin (b - 1) ↦ b - k.1).prod = b.factorial
  | 0, hb => absurd hb (by omega)
  | 1, _ => rfl
  | b + 2, _ => by
    change (List.ofFn fun k : Fin (b + 1) ↦ b + 2 - k.1).prod = (b + 2).factorial
    rw [List.prod_ofFn, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    have ih := prod_ofFn_b_sub_eq_factorial (b + 1) (by omega)
    change (List.ofFn fun k : Fin b ↦ b + 1 - k.1).prod = (b + 1).factorial at ih
    rw [← List.prod_ofFn, ih, Nat.factorial_succ (b + 1)]
/-- **Giraud's Euler-operator identity on Chart `h_idx`**: for every depressed Weierstrass
polynomial of degree `b ≥ 1` and order `≥ b` along `coordCenterIdeal K hr`,
`chartZeroEulerOp K hr h_idx b (weierstrassChartZeroTransform K hr h_idx b a) =
((-1 : K) ^ (b - 1) * (b.factorial : K)) • 1` (Kollár 2007, Lemma 3.69). -/
theorem chartZeroEulerOp_weierstrassChartZeroTransform (K : Type u) [Field K] {n r : ℕ}
    (hr : r ≤ n) (h_idx : Fin r) {b : ℕ} (hb : 1 ≤ b) {a : ℕ → MvPolynomial (Fin n) K}
    (hdw : IsDepressedWeierstrassAlongCenter K hr h_idx b a) :
    chartZeroEulerOp K hr h_idx b (weierstrassChartZeroTransform K hr h_idx b a) =
      ((-1 : K) ^ (b - 1) * (b.factorial : K)) • 1 := by
  let L : Module.End K (MvPolynomial (Fin n) K) := (chartZeroEulerDer K hr h_idx).toLinearMap
  let cs : List K := List.ofFn fun k : Fin (b - 1) ↦ ((b - k.1 : ℕ) : K)
  have hop : chartZeroEulerOp K hr h_idx b =
      (cs.map fun c : K ↦ (L - c • LinearMap.id : Module.End K (MvPolynomial (Fin n) K))).prod := by
    rw [chartZeroEulerOp_def]
    dsimp only [cs, L]
    rw [List.map_ofFn]
    rfl
  rw [hop, weierstrassChartZeroTransform_def, map_add, map_sum]
  have h1 : (cs.map fun c : K ↦ (L - c • LinearMap.id : Module.End K _)).prod 1 =
      ((-1 : K) ^ (b - 1) * (b.factorial : K)) • (1 : MvPolynomial (Fin n) K) := by
    rw [list_prod_sub_scalar_id_apply_one L (Derivation.map_one_eq_zero _) cs]
    have hcast : cs = (List.ofFn fun k : Fin (b - 1) ↦ b - k.1).map (Nat.cast : ℕ → K) := by
      dsimp only [cs]
      rw [List.map_ofFn]
      rfl
    rw [List.length_ofFn, hcast, ← Nat.cast_list_prod, prod_ofFn_b_sub_eq_factorial b hb]
  have hsum_zero : (∑ k ∈ Finset.range b,
      (cs.map fun c : K ↦ (L - c • LinearMap.id : Module.End K _)).prod
        (∑ d ∈ (a k).support, MvPolynomial.X (Fin.castLE hr h_idx) ^ (centerDeg hr d - (b - k)) *
          MvPolynomial.monomial d ((a k).coeff d))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < b := Finset.mem_range.mp hk
    by_cases hkb : k = b - 1
    · subst hkb
      rw [hdw.2]
      simp
    · have hc_mem : ((b - k : ℕ) : K) ∈ cs := List.mem_ofFn.mpr ⟨⟨k, by omega⟩, rfl⟩
      have hdeg := (mem_coordCenterIdeal_pow_iff K hr (b - k) (a k)).mp (hdw.1.2 k hklt)
      refine list_prod_sub_scalar_id_eq_zero_of_mem L cs hc_mem ?_
      change chartZeroEulerDer K hr h_idx _ = _
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun d hd ↦
        chartZeroEulerDer_apply_term K hr h_idx (hdw.1.1 k hklt d hd) (hdeg d hd) ((a k).coeff d)
  rw [h1, hsum_zero, add_zero]
private lemma list_prod_derivation_sub_mem_ideal_pow {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (D : Derivation K R R) (I : Ideal R) :
    ∀ (cs : List K) {x : R}, x ∈ I ^ (cs.length + 1) →
      (cs.map fun c : K ↦ (D.toLinearMap - c • LinearMap.id : Module.End K R)).prod x ∈ I
  | [], _, hx => by
    simpa only [List.length_nil, zero_add, pow_one, List.map_nil, List.prod_nil,
      end_one_apply] using hx
  | c :: cs, x, hx => by
    rw [List.length_cons] at hx
    have hstep : ∀ {m : ℕ} {y : R}, y ∈ I ^ (m + 1) →
        (D.toLinearMap - c • LinearMap.id : Module.End K R) y ∈ I ^ m := by
      intro m y hy
      rw [LinearMap.sub_apply, Derivation.coeFn_coe, LinearMap.smul_apply, LinearMap.id_apply]
      have hDy : D y ∈ I ^ m := by
        simpa only [smul_eq_mul, Ideal.mul_top] using D.apply_mem_pow_smul_top_of_mem_pow_succ hy
      exact sub_mem hDy (Submodule.smul_of_tower_mem _ c
        (Ideal.pow_le_pow_right (Nat.le_succ m) hy))
    rw [List.map_cons, List.prod_cons, (commute_sub_smul_id_prod D.toLinearMap c cs).eq,
      end_mul_apply]
    exact list_prod_derivation_sub_mem_ideal_pow D I cs (hstep hx)
private lemma list_prod_commutes_algebraMap {K A R : Type*} [CommRing K] [CommRing A]
    [CommRing R] [Algebra K A] [Algebra K R] [Algebra A R] [IsScalarTower K A R]
    (D_A : Derivation K A A) (D_R : Derivation K R R)
    (hcomm : ∀ f : A, D_R (algebraMap A R f) = algebraMap A R (D_A f)) :
    ∀ (cs : List K) (f : A),
      (cs.map fun c : K ↦ (D_R.toLinearMap - c • LinearMap.id : Module.End K R)).prod
          (algebraMap A R f) = algebraMap A R
          ((cs.map fun c : K ↦ (D_A.toLinearMap - c • LinearMap.id : Module.End K A)).prod f)
  | [], _ => by simp
  | c :: cs, f => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, end_mul_apply,
      end_mul_apply, list_prod_commutes_algebraMap D_A D_R hcomm cs f,
      LinearMap.sub_apply, LinearMap.sub_apply, Derivation.coeFn_coe, Derivation.coeFn_coe,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
      map_sub, hcomm]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K A R]
/-- **Giraud's Chart-`h_idx` vanishing-order theorem**: in characteristic zero, for every depressed
Weierstrass polynomial of degree `b ≥ 1` and order `≥ b` along `coordCenterIdeal K hr`,
`(Ideal.span {weierstrassChartZeroTransform K hr h_idx b a}).orderAt q < b` at **every** prime `q`
(Bierstone–Milman 1997, Proposition 4.7, Kollár 2007, Lemma 3.69). -/
theorem orderAt_weierstrassChartZeroTransform_lt (K : Type u) [Field K] [CharZero K] {n r : ℕ}
    (hr : r ≤ n) (h_idx : Fin r) {b : ℕ} (hb : 1 ≤ b) {a : ℕ → MvPolynomial (Fin n) K}
    (hdw : IsDepressedWeierstrassAlongCenter K hr h_idx b a)
    (q : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    (Ideal.span {weierstrassChartZeroTransform K hr h_idx b a}).orderAt q < b := by
  by_contra hnot
  let A := MvPolynomial (Fin n) K
  let R := Localization.AtPrime q.asIdeal
  let f₀ := weierstrassChartZeroTransform K hr h_idx b a
  have hge : (b : ℕ∞) ≤ (Ideal.span {f₀}).orderAt q := not_lt.mp hnot
  rw [Ideal.natCast_le_orderAt_iff, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem] at hge
  let D_A := chartZeroEulerDer K hr h_idx
  let D_R : Derivation K R R :=
    ((Algebra.linearMap A R).compDer D_A).extendOfIsLocalization q.asIdeal.primeCompl
  have hcomm_D (g : A) : D_R (algebraMap A R g) = algebraMap A R (D_A g) :=
    ((Algebra.linearMap A R).compDer D_A).extendOfIsLocalization_algebraMap q.asIdeal.primeCompl g
  let cs : List K := List.ofFn fun k : Fin (b - 1) ↦ ((b - k.1 : ℕ) : K)
  have hlen : cs.length + 1 = b := by
    rw [List.length_ofFn]
    omega
  have hmem_max := list_prod_derivation_sub_mem_ideal_pow D_R (maximalIdeal R) cs (hlen.symm ▸ hge)
  rw [list_prod_commutes_algebraMap D_A D_R hcomm_D cs f₀] at hmem_max
  have hop_eq : (cs.map fun c : K ↦ (D_A.toLinearMap - c • LinearMap.id : Module.End K A)).prod f₀ =
      chartZeroEulerOp K hr h_idx b f₀ := by
    rw [chartZeroEulerOp_def]
    dsimp only [cs, D_A]
    rw [List.map_ofFn]
    rfl
  rw [hop_eq, chartZeroEulerOp_weierstrassChartZeroTransform K hr h_idx hb hdw, Algebra.smul_def,
    mul_one, ← IsScalarTower.algebraMap_apply K A R] at hmem_max
  have hne : (-1 : K) ^ (b - 1) * (b.factorial : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem_max ((IsUnit.mk0 _ hne).map (algebraMap K R)))
/-- **Affine-blowup Chart-`h_idx` resolution theorem**: on `B = K[X][C / X_{h_idx}]`, in
characteristic zero, the `b`-controlled transform of `⟨weierstrassPoly K hr h_idx b a⟩` has
`orderAt q < b` at every `q : PrimeSpectrum B`. -/
theorem orderAt_controlledTransform_chart_self_lt (K : Type u) [Field K] [CharZero K] {n r : ℕ}
    (hr : r ≤ n) (h_idx : Fin r) {b : ℕ} (hb : 1 ≤ b) {a : ℕ → MvPolynomial (Fin n) K}
    (hdw : IsDepressedWeierstrassAlongCenter K hr h_idx b a) :
    let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr h_idx))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr h_idx)))
    ∀ q : PrimeSpectrum B, (((Ideal.span {weierstrassPoly K hr h_idx b a}).map
      (algebraMap (MvPolynomial (Fin n) K) B)).colon
        ((((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ b : Ideal B) :
          Set B)).orderAt q < b := by
  intro B q
  let e := (coordBlowupAlgEquiv K hr h_idx).toRingEquiv
  let f₀ := weierstrassChartZeroTransform K hr h_idx b a
  have hspan : Ideal.span {coordBlowupAlgEquiv K hr h_idx f₀} =
      (Ideal.span {f₀}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [controlledTransform_weierstrassPoly_chart_self K hr h_idx b hdw.1, hspan,
    map_ringEquiv_orderAt_aux e]
  exact orderAt_weierstrassChartZeroTransform_lt K hr h_idx hb hdw _
/-! ### 3. Strict-Transform Charts (`j ≠ h_idx`) and Persistence of Maximal Contact -/
/-- **Strict-transform hyperplane on Chart `j ≠ h_idx`**: on `B_j = K[X][C / X_j]`, the
`1`-controlled transform of `H = ⟨X_{h_idx}⟩` is spanned by `coordBlowupAlgEquiv K hr j X_{h_idx}`.
-/
theorem controlledTransform_hyperplane_chart_ne (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx j : Fin r) (hj : j ≠ h_idx) :
    let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr j))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr j)))
    let z' := coordBlowupAlgEquiv K hr j (MvPolynomial.X (Fin.castLE hr h_idx))
    (((Ideal.span {MvPolynomial.X (R := K) (Fin.castLE hr h_idx)}).map
      (algebraMap (MvPolynomial (Fin n) K) B)).colon
        ((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) : Set B)) =
      Ideal.span {z'} := by
  intro B z'
  let e := (coordBlowupAlgEquiv K hr j).toRingEquiv
  have hE : (coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) =
      (Ideal.span {MvPolynomial.X (Fin.castLE hr j)}).map e.toRingHom := by
    rw [Ideal.map_algebraMap_affineBlowup (mem_coordCenterIdeal_X K hr j), Ideal.map_span,
      Set.image_singleton]
    congr 2
    exact (coordBlowupAlgEquiv_apply_X_eq_of_eq K hr j).symm
  have hH : (Ideal.span {MvPolynomial.X (R := K) (Fin.castLE hr h_idx)}).map
      (algebraMap (MvPolynomial (Fin n) K) B) =
      (Ideal.span {MvPolynomial.X (Fin.castLE hr j) *
        MvPolynomial.X (Fin.castLE hr h_idx)}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [← coordBlowupAlgEquiv_chartSubst K hr j, chartSubst_X_of_ne K hr j h_idx hj.symm]
    rfl
  have hnz : MvPolynomial.X (R := K) (Fin.castLE hr j) ∈
      nonZeroDivisors (MvPolynomial (Fin n) K) :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _)
  rw [hH, hE, ← map_ringEquiv_colon_aux e, colon_span_singleton_mul_of_mem_nonZeroDivisors hnz,
    Ideal.map_span, Set.image_singleton]
  rfl
/-- **Weierstrass factorization on Chart `j ≠ h_idx`**: `chartSubst K hr j f = X_j^b *
weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a)`. -/
theorem chartSubst_weierstrassPoly_of_ne (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx j : Fin r) (hj : j ≠ h_idx) (b : ℕ) {a : ℕ → MvPolynomial (Fin n) K}
    (hw : IsWeierstrassAlongCenter K hr h_idx b a) :
    chartSubst K hr j (weierstrassPoly K hr h_idx b a) =
      MvPolynomial.X (Fin.castLE hr j) ^ b *
        weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a) := by
  let x₀ := Fin.castLE hr h_idx
  let xⱼ := Fin.castLE hr j
  rw [weierstrassPoly_def, weierstrassPoly_def, map_add, map_pow,
    chartSubst_X_of_ne K hr j h_idx hj.symm, mul_pow, map_sum, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < b := Finset.mem_range.mp hk
  have hdeg_k := (mem_coordCenterIdeal_pow_iff K hr (b - k) (a k)).mp (hw.2 k hklt)
  rw [weierstrassChartCoeff_def]
  simp only [hklt, ↓reduceIte]
  rw [map_mul, map_pow, chartSubst_X_of_ne K hr j h_idx hj.symm, mul_pow]
  conv_lhs => rw [(a k).as_sum]
  rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [chartSubst_monomial_erase K hr j d ((a k).coeff d)]
  have hpow_eq : b + (centerDeg hr d - (b - k)) = centerDeg hr d + k := by
    have hle := hdeg_k d hd
    omega
  calc
    (MvPolynomial.X xⱼ ^ centerDeg hr d * MvPolynomial.monomial (d.erase xⱼ) ((a k).coeff d)) *
        (MvPolynomial.X xⱼ ^ k * MvPolynomial.X x₀ ^ k)
      = MvPolynomial.X xⱼ ^ (centerDeg hr d + k) *
          (MvPolynomial.monomial (d.erase xⱼ) ((a k).coeff d) * MvPolynomial.X x₀ ^ k) := by
          rw [pow_add]
          ring
    _ = MvPolynomial.X xⱼ ^ b * (MvPolynomial.X xⱼ ^ (centerDeg hr d - (b - k)) *
          MvPolynomial.monomial (d.erase xⱼ) ((a k).coeff d) * MvPolynomial.X x₀ ^ k) := by
          rw [← hpow_eq, pow_add]
          ring
/-- On `B_j = K[X][C / X_j]` (`j ≠ h_idx`), the `b`-controlled transform of `⟨f⟩` is spanned by
`coordBlowupAlgEquiv` of `weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a)`. -/
theorem controlledTransform_weierstrassPoly_chart_ne (K : Type u) [Field K] {n r : ℕ}
    (hr : r ≤ n) (h_idx j : Fin r) (hj : j ≠ h_idx) (b : ℕ) {a : ℕ → MvPolynomial (Fin n) K}
    (hw : IsWeierstrassAlongCenter K hr h_idx b a) :
    let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr j))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr j)))
    let g := coordBlowupAlgEquiv K hr j
      (weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a))
    (((Ideal.span {weierstrassPoly K hr h_idx b a}).map
      (algebraMap (MvPolynomial (Fin n) K) B)).colon
        ((((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ b : Ideal B) :
          Set B)) = Ideal.span {g} := by
  intro B g
  let xⱼ := MvPolynomial.X (R := K) (Fin.castLE hr j)
  let f_j := weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a)
  let e := (coordBlowupAlgEquiv K hr j).toRingEquiv
  have hE : (coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) ^ b =
      (Ideal.span {xⱼ ^ b}).map e.toRingHom := by
    rw [Ideal.map_algebraMap_affineBlowup (mem_coordCenterIdeal_X K hr j), Ideal.span_singleton_pow,
      Ideal.map_span, Set.image_singleton, map_pow]
    congr 3
    exact (coordBlowupAlgEquiv_apply_X_eq_of_eq K hr j).symm
  have htot : (Ideal.span {weierstrassPoly K hr h_idx b a}).map
      (algebraMap (MvPolynomial (Fin n) K) B) = (Ideal.span {xⱼ ^ b * f_j}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [← coordBlowupAlgEquiv_chartSubst K hr j,
      chartSubst_weierstrassPoly_of_ne K hr h_idx j hj b hw]
    rfl
  have hnz : xⱼ ^ b ∈ nonZeroDivisors (MvPolynomial (Fin n) K) :=
    Submonoid.pow_mem _ (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _)) b
  rw [htot, hE, ← map_ringEquiv_colon_aux e, colon_span_singleton_mul_of_mem_nonZeroDivisors hnz,
    Ideal.map_span, Set.image_singleton]
  rfl
/-- **Persistence of depressed Weierstrass coefficients on Chart `j ≠ h_idx`**. -/
theorem weierstrassChartCoeff_indep_and_depressed (K : Type u) [Field K] {n r : ℕ} (hr : r ≤ n)
    (h_idx j : Fin r) (hj : j ≠ h_idx) (b : ℕ) {a : ℕ → MvPolynomial (Fin n) K}
    (hdw : IsDepressedWeierstrassAlongCenter K hr h_idx b a) :
    (∀ k < b, ∀ d' ∈ (weierstrassChartCoeff K hr j b a k).support,
      d' (Fin.castLE hr h_idx) = 0) ∧ weierstrassChartCoeff K hr j b a (b - 1) = 0 := by
  classical
  have hjne : Fin.castLE hr h_idx ≠ Fin.castLE hr j := fun h ↦ hj (Fin.castLE_injective hr h.symm)
  refine ⟨fun k hk d' hd' ↦ ?_, ?_⟩
  · rw [weierstrassChartCoeff_def] at hd'
    simp only [hk, ↓reduceIte] at hd'
    obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial] at hmem
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmem), Finsupp.add_apply,
      Finsupp.erase_ne hjne, hdw.1.1 k hk d hd, add_zero]
    simp [hjne.symm]
  · rw [weierstrassChartCoeff_def]
    split_ifs
    · rw [hdw.2]
      simp
    · rfl
private lemma linearMap_iterate_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) : ∀ m : ℕ, (f^[m]) (0 : M) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', linearMap_iterate_zero f m, map_zero]
private lemma linearMap_iterate_add {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) : ∀ (m : ℕ) (x y : M), (f^[m]) (x + y) = (f^[m] x) + (f^[m] y)
  | 0, _, _ => rfl
  | m + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      linearMap_iterate_add f m x y, map_add]
private lemma linearMap_iterate_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) : ∀ (m : ℕ) (c : R) (x : M), (f^[m]) (c • x) = c • (f^[m] x)
  | 0, _, _ => rfl
  | m + 1, c, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      linearMap_iterate_smul f m c x, map_smul]
private lemma pderiv_eq_zero_of_support_eq_zero {K : Type u} [CommRing K] {n : ℕ} (i : Fin n)
    {p : MvPolynomial (Fin n) K} (hp : ∀ d ∈ p.support, d i = 0) :
    MvPolynomial.pderiv i p = 0 := by
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [MvPolynomial.pderiv_monomial, hp d hd, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero]
private lemma derivation_iterate_mul_of_apply_eq_zero {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) {c : A} (hc : D c = 0) :
    ∀ (m : ℕ) (y : A), (D^[m]) (c * y) = c * (D^[m] y)
  | 0, _ => rfl
  | m + 1, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      derivation_iterate_mul_of_apply_eq_zero D hc m y, D.leibniz, smul_eq_mul, smul_eq_mul,
      hc, mul_zero, add_zero]
private lemma pderiv_X_pow_succ {K : Type u} [CommRing K] {n : ℕ} (i : Fin n) (k : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.X (R := K) i ^ (k + 1)) =
      ((k + 1 : ℕ) : K) • MvPolynomial.X i ^ k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.pderiv_monomial, Finsupp.single_eq_same]
  have hsub : Finsupp.single i (k + 1) - Finsupp.single i 1 = Finsupp.single i k := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hsub, one_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]
private lemma pderiv_iterate_X_pow_eq_zero_of_lt {K : Type u} [CommRing K] {n : ℕ} (i : Fin n) :
    ∀ {m k : ℕ}, k < m → (MvPolynomial.pderiv i)^[m] (MvPolynomial.X (R := K) i ^ k) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, 0, _ => by
    rw [pow_zero, Function.iterate_succ_apply, MvPolynomial.pderiv_one]
    exact linearMap_iterate_zero (MvPolynomial.pderiv i).toLinearMap m
  | m + 1, k + 1, hk => by
    rw [Function.iterate_succ_apply, pderiv_X_pow_succ]
    change ((MvPolynomial.pderiv i).toLinearMap^[m]) (((k + 1 : ℕ) : K) • MvPolynomial.X i ^ k) = 0
    rw [linearMap_iterate_smul]
    change ((k + 1 : ℕ) : K) • ((MvPolynomial.pderiv i)^[m] (MvPolynomial.X i ^ k)) = 0
    rw [pderiv_iterate_X_pow_eq_zero_of_lt i (Nat.lt_of_succ_lt_succ hk), smul_zero]
private lemma pderiv_iterate_X_pow_succ {K : Type u} [CommRing K] {n : ℕ} (i : Fin n) :
    ∀ m : ℕ, (MvPolynomial.pderiv i)^[m] (MvPolynomial.X (R := K) i ^ (m + 1)) =
      ((m + 1).factorial : K) • MvPolynomial.X i
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply, pderiv_X_pow_succ]
    change ((MvPolynomial.pderiv i).toLinearMap^[m])
      (((m + 2 : ℕ) : K) • MvPolynomial.X i ^ (m + 1)) = _
    rw [linearMap_iterate_smul]
    change ((m + 2 : ℕ) : K) • ((MvPolynomial.pderiv i)^[m] (MvPolynomial.X i ^ (m + 1))) = _
    rw [pderiv_iterate_X_pow_succ i m, smul_smul, Nat.factorial_succ (m + 1), Nat.cast_mul]
/-- **Iterated partial-derivative recovery of the maximal-contact variable**: for any depressed
Weierstrass polynomial `f` (`1 ≤ b`, `a' (b - 1) = 0`, `a' k` independent of `X_{h_idx}`),
`(∂_{X_{h_idx}})^{[b - 1]} f = (b! : K) • X_{h_idx}`. -/
theorem iterate_pderiv_depressed_weierstrassPoly (K : Type u) [CommRing K] {n r : ℕ} (hr : r ≤ n)
    (h_idx : Fin r) {b : ℕ} (hb : 1 ≤ b) {a' : ℕ → MvPolynomial (Fin n) K}
    (hindep : ∀ k < b, ∀ d ∈ (a' k).support, d (Fin.castLE hr h_idx) = 0)
    (hdep : a' (b - 1) = 0) :
    (MvPolynomial.pderiv (Fin.castLE hr h_idx))^[b - 1] (weierstrassPoly K hr h_idx b a') =
      (b.factorial : K) • MvPolynomial.X (Fin.castLE hr h_idx) := by
  let x₀ := Fin.castLE hr h_idx
  let D := (MvPolynomial.pderiv (R := K) x₀).toLinearMap
  change (D^[b - 1]) (weierstrassPoly K hr h_idx b a') =
    (b.factorial : K) • MvPolynomial.X (R := K) x₀
  rw [weierstrassPoly_def, linearMap_iterate_add]
  have hlead : (D^[b - 1]) (MvPolynomial.X (R := K) x₀ ^ b) =
      (b.factorial : K) • MvPolynomial.X (R := K) x₀ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact pderiv_iterate_X_pow_succ (K := K) x₀ m
  have htail : ∀ s : Finset ℕ, s ⊆ Finset.range b →
      (D^[b - 1]) (∑ k ∈ s, a' k * MvPolynomial.X (R := K) x₀ ^ k) = 0 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact linearMap_iterate_zero D (b - 1)
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, linearMap_iterate_add, ih (Finset.subset_iff.mpr fun m hm ↦
        hs (Finset.mem_insert_of_mem hm)), add_zero]
      have hklt : k < b := Finset.mem_range.mp (hs (Finset.mem_insert_self k s))
      by_cases hkb : k = b - 1
      · subst hkb
        rw [hdep, zero_mul]
        exact linearMap_iterate_zero D (b - 1)
      · change ((MvPolynomial.pderiv (R := K) x₀)^[b - 1])
          (a' k * MvPolynomial.X (R := K) x₀ ^ k) = 0
        rw [derivation_iterate_mul_of_apply_eq_zero (MvPolynomial.pderiv (R := K) x₀)
          (pderiv_eq_zero_of_support_eq_zero x₀ (hindep k hklt)),
          pderiv_iterate_X_pow_eq_zero_of_lt (K := K) x₀ (by omega), mul_zero]
  rw [hlead, htail (Finset.range b) Finset.Subset.rfl, add_zero]
private lemma derivation_iterate_mem_ideal_of_mem_pow {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (D : Derivation K R R) (I : Ideal R) :
    ∀ (m : ℕ) {x : R}, x ∈ I ^ (m + 1) → (D^[m] x) ∈ I
  | 0, _, hx => by simpa only [zero_add, pow_one, Function.iterate_zero_apply] using hx
  | m + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    have hDx : D x ∈ I ^ (m + 1) := by
      simpa only [smul_eq_mul, Ideal.mul_top] using D.apply_mem_pow_smul_top_of_mem_pow_succ hx
    exact derivation_iterate_mem_ideal_of_mem_pow D I m hDx
/-- **Giraud's persistence of maximal contact on Chart `j ≠ h_idx`**: in characteristic zero, for
`1 ≤ b`, `j ≠ h_idx`, and `IsDepressedWeierstrassAlongCenter K hr h_idx b a`, let
`f_j = weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a)`. Then
`(∂_{X_{h_idx}})^{[b - 1]} f_j = (b! : K) • X_{h_idx}`, and every prime `q` with
`(b : ℕ∞) ≤ (Ideal.span {f_j}).orderAt q` satisfies `X_{h_idx} ∈ q.asIdeal` (Bierstone–Milman 1997,
Proposition 4.7, Kollár 2007, Theorem 3.70). -/
theorem mem_strictTransform_hyperplane_of_le_orderAt_chart_ne (K : Type u) [Field K] [CharZero K]
    {n r : ℕ} (hr : r ≤ n) (h_idx j : Fin r) (hj : j ≠ h_idx) {b : ℕ} (hb : 1 ≤ b)
    {a : ℕ → MvPolynomial (Fin n) K} (hdw : IsDepressedWeierstrassAlongCenter K hr h_idx b a) :
    let f_j := weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a)
    (MvPolynomial.pderiv (Fin.castLE hr h_idx))^[b - 1] f_j =
        (b.factorial : K) • MvPolynomial.X (Fin.castLE hr h_idx) ∧
      ∀ q : PrimeSpectrum (MvPolynomial (Fin n) K),
        (b : ℕ∞) ≤ (Ideal.span {f_j}).orderAt q →
          MvPolynomial.X (Fin.castLE hr h_idx) ∈ q.asIdeal := by
  intro f_j
  obtain ⟨hindep, hdep⟩ := weierstrassChartCoeff_indep_and_depressed K hr h_idx j hj b hdw
  have hpderiv := iterate_pderiv_depressed_weierstrassPoly K hr h_idx hb hindep hdep
  refine ⟨hpderiv, fun q hord ↦ ?_⟩
  let A := MvPolynomial (Fin n) K
  let R := Localization.AtPrime q.asIdeal
  let x₀ := Fin.castLE hr h_idx
  rw [Ideal.natCast_le_orderAt_iff, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem] at hord
  let D_A := MvPolynomial.pderiv (R := K) x₀
  let D_R : Derivation K R R :=
    ((Algebra.linearMap A R).compDer D_A).extendOfIsLocalization q.asIdeal.primeCompl
  have hcomm_it : ∀ (m : ℕ) (g : A),
      (D_R^[m]) (algebraMap A R g) = algebraMap A R ((D_A^[m]) g) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g]
      exact ((Algebra.linearMap A R).compDer D_A).extendOfIsLocalization_algebraMap
        q.asIdeal.primeCompl ((D_A^[m]) g)
  have hb_eq : (b - 1) + 1 = b := Nat.sub_add_cancel hb
  have hmem_max := derivation_iterate_mem_ideal_of_mem_pow D_R (maximalIdeal R) (b - 1)
    (hb_eq.symm ▸ hord)
  rw [hcomm_it (b - 1) f_j, hpderiv, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply K A R] at hmem_max
  have hfac_ne : (b.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  obtain ⟨u, hu_eq⟩ := (IsUnit.mk0 _ hfac_ne).map (algebraMap K R)
  have hx₀_max : algebraMap A R (MvPolynomial.X x₀) ∈ maximalIdeal R := by
    have hmul := (maximalIdeal R).mul_mem_left (↑u⁻¹ : R) hmem_max
    rwa [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul] at hmul
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R q.asIdeal (MvPolynomial.X x₀)).mp hx₀_max
/-- **Affine-blowup Chart-`j` maximal-contact persistence (`j ≠ h_idx`)**: on `B_j = K[X][C / X_j]`,
every prime `q` at which the `b`-controlled transform of `⟨f⟩` has `orderAt q ≥ b` contains the
strict-transform maximal-contact hyperplane ideal. -/
theorem orderAt_controlledTransform_chart_ne_mem_hyperplane (K : Type u) [Field K] [CharZero K]
    {n r : ℕ} (hr : r ≤ n) (h_idx j : Fin r) (hj : j ≠ h_idx) {b : ℕ} (hb : 1 ≤ b)
    {a : ℕ → MvPolynomial (Fin n) K} (hdw : IsDepressedWeierstrassAlongCenter K hr h_idx b a) :
    let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr j))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr j)))
    ∀ q : PrimeSpectrum B,
      (b : ℕ∞) ≤ (((Ideal.span {weierstrassPoly K hr h_idx b a}).map
        (algebraMap (MvPolynomial (Fin n) K) B)).colon
          ((((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ b : Ideal B) :
            Set B)).orderAt q →
      (((Ideal.span {MvPolynomial.X (R := K) (Fin.castLE hr h_idx)}).map
        (algebraMap (MvPolynomial (Fin n) K) B)).colon
          ((coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) : Set B)) ≤
        q.asIdeal := by
  intro B q hq
  let e := (coordBlowupAlgEquiv K hr j).toRingEquiv
  let f_j := weierstrassPoly K hr h_idx b (weierstrassChartCoeff K hr j b a)
  have hspan : Ideal.span {coordBlowupAlgEquiv K hr j f_j} =
      (Ideal.span {f_j}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [controlledTransform_weierstrassPoly_chart_ne K hr h_idx j hj b hdw.1, hspan,
    map_ringEquiv_orderAt_aux e] at hq
  have hx₀ := (mem_strictTransform_hyperplane_of_le_orderAt_chart_ne K hr h_idx j hj hb hdw).2
    (PrimeSpectrum.comap e.toRingHom q) hq
  rw [controlledTransform_hyperplane_chart_ne K hr h_idx j hj, Ideal.span_singleton_le_iff_mem]
  exact hx₀
end CoordBlowupMaximalContact
/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/
section WitnessesAndSharpness
private lemma two_le_orderAt_span_singleton {R : Type*} [CommRing R] (q : PrimeSpectrum R)
    {g : R} (hg : g ∈ q.asIdeal ^ 2) : (2 : ℕ∞) ≤ (Ideal.span {g}).orderAt q := by
  change ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {g}).orderAt q
  rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr hg)
/-- Coefficient sequence for the cuspidal cylinder `X_0^2 - X_1^3` in `ℚ[X_0, X_1, X_2]` (`b = 2`).
-/
noncomputable def cuspCoeff (k : ℕ) : MvPolynomial (Fin 3) ℚ :=
  if k = 0 then -(MvPolynomial.X 1 ^ 3) else 0
/-- Unfolding formula for `cuspCoeff`. -/
theorem cuspCoeff_def (k : ℕ) :
    cuspCoeff k = if k = 0 then -(MvPolynomial.X 1 ^ 3) else 0 := rfl
/-- **Witness 1 (cuspidal cylinder `X_0^2 - X_1^3`)**: depressed Weierstrass along `⟨X_0, X_1⟩`. -/
theorem isDepressedWeierstrass_cusp_rat :
    IsDepressedWeierstrassAlongCenter ℚ (by decide : 2 ≤ 3) 0 2 cuspCoeff := by
  refine ⟨⟨fun k hk d hd ↦ ?_, fun k hk ↦ ?_⟩, rfl⟩
  · interval_cases k
    · change d 0 = 0
      change d ∈ (-(MvPolynomial.X (R := ℚ) 1 ^ 3)).support at hd
      rw [MvPolynomial.support_neg, MvPolynomial.X_pow_eq_monomial] at hd
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
      simp
    · simp [cuspCoeff] at hd
  · interval_cases k
    · change -(MvPolynomial.X 1 ^ 3) ∈ coordCenterIdeal ℚ (by decide : 2 ≤ 3) ^ 2
      rw [show MvPolynomial.X (R := ℚ) (1 : Fin 3) ^ 3 = MvPolynomial.X 1 * MvPolynomial.X 1 ^ 2
        by ring]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_pow (mem_coordCenterIdeal_X ℚ (by decide) 1) 2))
    · simp [cuspCoeff]
/-- Cuspidal cylinder `X_0^2 - X_1^3` satisfies `IsWeierstrassAlongCenter` along `⟨X_0, X_1⟩`. -/
theorem isWeierstrassAlongCenter_cusp_rat :
    IsWeierstrassAlongCenter ℚ (by decide : 2 ≤ 3) 0 2 cuspCoeff :=
  isDepressedWeierstrass_cusp_rat.1
/-- Concrete evaluation of `centerDeg`, `chartSubst`, `chartZeroEulerDer`, and `chartZeroEulerOp`
on the cuspidal cylinder presentation in `ℚ[X_0, X_1, X_2]`. -/
theorem chartZeroEuler_cusp_rat :
    let hr : 2 ≤ 3 := by decide
    centerDeg hr (Finsupp.single (1 : Fin 3) 3) = 3 ∧
      chartSubst ℚ hr 0 (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      chartZeroEulerDer ℚ hr 0 (MvPolynomial.X 1) = MvPolynomial.X 1 ∧
      chartZeroEulerOp ℚ hr 0 2 (weierstrassChartZeroTransform ℚ hr 0 2 cuspCoeff) =
        (-2 : ℚ) • 1 := by
  let hr : 2 ≤ 3 := by decide
  have hder : chartZeroEulerDer ℚ hr 0 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    have hdeg1 : centerDeg hr (Finsupp.single (1 : Fin 3) 1) = 1 := centerDeg_single_castLE hr 1 1
    have h1 := chartZeroEulerDer_apply_term ℚ hr 0 (d := Finsupp.single (1 : Fin 3) 1) (by simp)
      (m := 1) hdeg1.ge (1 : ℚ)
    rw [hdeg1, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, one_smul, ← MvPolynomial.X] at h1
    exact h1
  have hop := chartZeroEulerOp_weierstrassChartZeroTransform ℚ hr 0 (by decide)
    isDepressedWeierstrass_cusp_rat
  rw [show (-1 : ℚ) ^ (2 - 1) * (Nat.factorial 2 : ℚ) = -2 by norm_num] at hop
  exact ⟨centerDeg_single_castLE hr 1 3, chartSubst_X_of_ne ℚ hr 0 1 (by decide), hder, hop⟩
/-- **Complete 1-step blowup resolution of `X_0^2 - X_1^3` across both charts**:
Chart `0` gives `1 - X_0 X_1^3` and Chart `1` gives `X_0^2 - X_1`, both with `orderAt < 2`
everywhere! -/
theorem cusp_blowup_chart_zero_and_one_rat :
    let hr : 2 ≤ 3 := by decide
    let f₀ := weierstrassChartZeroTransform ℚ hr 0 2 cuspCoeff
    let f₁ := weierstrassPoly ℚ hr 0 2 (weierstrassChartCoeff ℚ hr 1 2 cuspCoeff)
    weierstrassPoly ℚ hr 0 2 cuspCoeff = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3 ∧
      f₀ = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 ∧
      f₁ = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ∧
      (∀ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ), (Ideal.span {f₀}).orderAt q < 2) ∧
      ∀ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ), (Ideal.span {f₁}).orderAt q < 2 := by
  let hr : 2 ≤ 3 := by decide
  let f₀ := weierstrassChartZeroTransform ℚ hr 0 2 cuspCoeff
  let f₁ := weierstrassPoly ℚ hr 0 2 (weierstrassChartCoeff ℚ hr 1 2 cuspCoeff)
  have hf_eq : weierstrassPoly ℚ hr 0 2 cuspCoeff =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3 := by
    rw [weierstrassPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [cuspCoeff]
    ring
  have hf0_eq : f₀ = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 := by
    have hsub := chartSubst_weierstrassPoly_self ℚ hr 0 2 isDepressedWeierstrass_cusp_rat.1
    have hc0 : chartSubst ℚ hr 0 (MvPolynomial.X 0) = MvPolynomial.X 0 := chartSubst_X_self ℚ hr 0
    have hc1 : chartSubst ℚ hr 0 (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 :=
      chartSubst_X_of_ne ℚ hr 0 1 (by decide)
    rw [hf_eq, map_sub, map_pow, map_pow, hc0, hc1] at hsub
    refine mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 3))) ?_
    change MvPolynomial.X (Fin.castLE hr 0) ^ 2 * f₀ = _
    rw [← hsub]
    ring
  have hf1_eq : f₁ = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 := by
    have hsub := chartSubst_weierstrassPoly_of_ne ℚ hr 0 1 (by decide) 2
      isDepressedWeierstrass_cusp_rat.1
    have hc1 : chartSubst ℚ hr 1 (MvPolynomial.X 1) = MvPolynomial.X 1 := chartSubst_X_self ℚ hr 1
    have hc0 : chartSubst ℚ hr 1 (MvPolynomial.X 0) = MvPolynomial.X 1 * MvPolynomial.X 0 :=
      chartSubst_X_of_ne ℚ hr 1 0 (by decide)
    rw [hf_eq, map_sub, map_pow, map_pow, hc1, hc0] at hsub
    refine mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (1 : Fin 3))) ?_
    change MvPolynomial.X (Fin.castLE hr 1) ^ 2 * f₁ = _
    rw [← hsub]
    ring
  refine ⟨hf_eq, hf0_eq, hf1_eq,
    orderAt_weierstrassChartZeroTransform_lt ℚ hr 0 (by decide) isDepressedWeierstrass_cusp_rat,
    fun q ↦ ?_⟩
  change (Ideal.span {f₁}).orderAt q < 2
  rw [hf1_eq]
  by_contra hge
  let g : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  have h2 : ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {g}).orderAt q := not_lt.mp hge
  rw [Ideal.natCast_le_orderAt_iff, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem] at h2
  have hpderiv : MvPolynomial.pderiv (1 : Fin 3) g ∉ q.asIdeal := by
    have hd : MvPolynomial.pderiv (1 : Fin 3) g = -1 := by
      rw [show g = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 from rfl, map_sub,
        pderiv_eq_zero_of_support_eq_zero 1 (fun d hd ↦ by
          rw [MvPolynomial.X_pow_eq_monomial] at hd
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
          simp),
        MvPolynomial.pderiv_X_self, zero_sub]
    rw [hd]
    exact fun h ↦ q.asIdeal.one_notMem (by simpa using q.asIdeal.neg_mem h)
  exact (MvPolynomial.pderiv (1 : Fin 3)).algebraMap_notMem_maximalIdeal_sq hpderiv h2
/-- Bridge between marked rescaling and permissible Weierstrass blowup centers on `𝔸³_ℚ`: for
`f = weierstrassPoly ℚ (2 ≤ 3) 0 2 cuspCoeff`, `C = coordCenterIdeal ℚ (2 ≤ 3)` is permissible for
`M = ⟨(f), 2⟩` and `rescalePow M 2`, and `markedTransform C` commutes with `rescalePow · 2`. -/
theorem markedEquivalent_cusp_rescalePow_rat :
    let hr : 2 ≤ 3 := by decide
    let R := CommRingCat.of (MvPolynomial (Fin 3) ℚ)
    let φ := (Scheme.ΓSpecIso R).inv.hom
    let f := weierstrassPoly ℚ hr 0 2 cuspCoeff
    let M : MarkedIdeal (Spec R) := ⟨Scheme.IdealSheafData.ofIdealTop ((Ideal.span {f}).map φ), 2⟩
    let C : (Spec R).IdealSheafData :=
      Scheme.IdealSheafData.ofIdealTop ((coordCenterIdeal ℚ hr).map φ)
    M.IsPermissibleCenter C ∧
      MarkedEquivalent (M.markedTransform C) ((rescalePow M 2).markedTransform C) ∧
      (rescalePow M 2).markedTransform C = rescalePow (M.markedTransform C) 2 := by
  intro hr R φ f M C
  have hf_mem := weierstrassPoly_mem_coordCenterIdeal_pow ℚ hr 0 2 isDepressedWeierstrass_cusp_rat.1
  have hperm : M.IsPermissibleCenter C := by
    rw [MarkedIdeal.isPermissibleCenter_iff]
    have hpow_C : C ^ 2 = Scheme.IdealSheafData.ofIdealTop ((coordCenterIdeal ℚ hr ^ 2).map φ) := by
      dsimp only [C]
      rw [sq, ← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul, ← sq]
    rw [hpow_C]
    intro U
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.map_mono (Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr hf_mem))
  have heqv := markedEquivalent_rescalePow M (by decide : 0 < 2)
  exact ⟨hperm,
    heqv.markedTransform_of_isPermissibleCenter hperm (isPermissibleCenter_rescalePow hperm 2),
    markedTransform_rescalePow_of_isPermissibleCenter hperm 2⟩
/-- Coefficient sequence for the Whitney umbrella `X_0^2 - X_1^2 X_2` in `ℚ[X_0, X_1, X_2]`. -/
noncomputable def whitneyCoeff (k : ℕ) : MvPolynomial (Fin 3) ℚ :=
  if k = 0 then -(MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) else 0
/-- Unfolding formula for `whitneyCoeff`. -/
theorem whitneyCoeff_def (k : ℕ) :
    whitneyCoeff k = if k = 0 then -(MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) else 0 := rfl
/-- **Witness 2 (Whitney umbrella `X_0^2 - X_1^2 X_2`)**: depressed Weierstrass along
`⟨X_0, X_1, X_2⟩`. -/
theorem isDepressedWeierstrass_whitney_rat :
    IsDepressedWeierstrassAlongCenter ℚ (le_rfl : 3 ≤ 3) 0 2 whitneyCoeff := by
  refine ⟨⟨fun k hk d hd ↦ ?_, fun k hk ↦ ?_⟩, rfl⟩
  · interval_cases k
    · change d 0 = 0
      change d ∈ (-(MvPolynomial.X (R := ℚ) (1 : Fin 3) ^ 2 * MvPolynomial.X 2)).support at hd
      rw [MvPolynomial.support_neg, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X, MvPolynomial.monomial_mul_monomial] at hd
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
      simp
    · simp [whitneyCoeff] at hd
  · interval_cases k
    · exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (mem_coordCenterIdeal_X ℚ le_rfl 1) 2))
    · simp [whitneyCoeff]
/-- Whitney's umbrella `X_0^2 - X_1^2 X_2` satisfies `IsWeierstrassAlongCenter` on `𝔸³_ℚ`. -/
theorem isWeierstrassAlongCenter_whitney_rat :
    IsWeierstrassAlongCenter ℚ (le_rfl : 3 ≤ 3) 0 2 whitneyCoeff :=
  isDepressedWeierstrass_whitney_rat.1
/-- **Whitney umbrella blowup witness**: Chart `0` has `orderAt < 2` everywhere, while Chart `1`
retains `2 ≤ orderAt origin` inside `V(X_0)`. -/
theorem whitney_blowup_charts_rat :
    let origin : PrimeSpectrum (MvPolynomial (Fin 3) ℚ) :=
      ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) ℚ →+* ℚ),
        RingHom.ker_isPrime _⟩
    let f₀ := weierstrassChartZeroTransform ℚ (le_rfl : 3 ≤ 3) 0 2 whitneyCoeff
    let f₁ := weierstrassPoly ℚ (le_rfl : 3 ≤ 3) 0 2
      (weierstrassChartCoeff ℚ (le_rfl : 3 ≤ 3) 1 2 whitneyCoeff)
    weierstrassPoly ℚ (le_rfl : 3 ≤ 3) 0 2 whitneyCoeff =
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ∧
      (∀ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ), (Ideal.span {f₀}).orderAt q < 2) ∧
      (2 : ℕ∞) ≤ (Ideal.span {f₁}).orderAt origin ∧ MvPolynomial.X 0 ∈ origin.asIdeal := by
  let origin : PrimeSpectrum (MvPolynomial (Fin 3) ℚ) :=
    ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) ℚ →+* ℚ),
      RingHom.ker_isPrime _⟩
  let f₁ := weierstrassPoly ℚ (le_rfl : 3 ≤ 3) 0 2
    (weierstrassChartCoeff ℚ (le_rfl : 3 ≤ 3) 1 2 whitneyCoeff)
  have hf_eq : weierstrassPoly ℚ (le_rfl : 3 ≤ 3) 0 2 whitneyCoeff =
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    rw [weierstrassPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [whitneyCoeff]
    ring
  have hf1_eq : f₁ = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2 := by
    have hsub := chartSubst_weierstrassPoly_of_ne ℚ (le_rfl : 3 ≤ 3) 0 1 (by decide) 2
      isDepressedWeierstrass_whitney_rat.1
    have hc1 : chartSubst ℚ (le_rfl : 3 ≤ 3) 1 (MvPolynomial.X 1) = MvPolynomial.X 1 :=
      chartSubst_X_self ℚ le_rfl 1
    have hc0 : chartSubst ℚ (le_rfl : 3 ≤ 3) 1 (MvPolynomial.X 0) =
        MvPolynomial.X 1 * MvPolynomial.X 0 := chartSubst_X_of_ne ℚ le_rfl 1 0 (by decide)
    have hc2 : chartSubst ℚ (le_rfl : 3 ≤ 3) 1 (MvPolynomial.X 2) =
        MvPolynomial.X 1 * MvPolynomial.X 2 := chartSubst_X_of_ne ℚ le_rfl 1 2 (by decide)
    rw [hf_eq, map_sub, map_mul, map_pow, map_pow, hc1, hc0, hc2] at hsub
    refine mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (1 : Fin 3))) ?_
    change MvPolynomial.X (Fin.castLE (le_rfl : 3 ≤ 3) 1) ^ 2 * f₁ = _
    rw [← hsub]
    ring
  have hord_q : ∀ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ),
      q.asIdeal = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) ℚ →+* ℚ) →
        (2 : ℕ∞) ≤ (Ideal.span {f₁}).orderAt q := by
    intro q hq
    rw [hf1_eq]
    refine two_le_orderAt_span_singleton q ?_
    have hx_mem (i : Fin 3) : MvPolynomial.X i ∈ q.asIdeal := by
      rw [hq]
      change MvPolynomial.constantCoeff (MvPolynomial.X i) = 0
      simp
    rw [sq, sq]
    exact sub_mem (Ideal.mul_mem_mul (hx_mem 0) (hx_mem 0))
      (Ideal.mul_mem_mul (hx_mem 1) (hx_mem 2))
  have hord := hord_q origin rfl
  exact ⟨hf_eq, orderAt_weierstrassChartZeroTransform_lt ℚ le_rfl 0 (by decide)
      isDepressedWeierstrass_whitney_rat, hord,
    (mem_strictTransform_hyperplane_of_le_orderAt_chart_ne ℚ le_rfl 0 1 (by decide)
      (by decide) isDepressedWeierstrass_whitney_rat).2 origin hord⟩
/-- Coefficient sequence for the non-depressed Weierstrass polynomial `(X_0 - X_1)^2`. -/
noncomputable def shiftedSquareCoeff (k : ℕ) : MvPolynomial (Fin 3) ℚ :=
  if k = 0 then MvPolynomial.X 1 ^ 2 else if k = 1 then -(2 * MvPolynomial.X 1) else 0
/-- Unfolding formula for `shiftedSquareCoeff`. -/
theorem shiftedSquareCoeff_def (k : ℕ) :
    shiftedSquareCoeff k =
      if k = 0 then MvPolynomial.X 1 ^ 2 else if k = 1 then -(2 * MvPolynomial.X 1) else 0 := rfl
/-- **Sharpness counterexample 1 (necessity of depressed centering `a (b - 1) = 0`)**:
`(X_0 - X_1)^2` satisfies `IsWeierstrassAlongCenter`, yet its Chart-`0` transform `(1 - X_1)^2` has
`2 ≤ orderAt q` at `⟨X_0, X_1 - 1, X_2⟩`. -/
theorem nonDepressed_shiftedSquare_chartZero_orderAt_ge_two :
    let hr : 2 ≤ 3 := by decide
    let f₀ := weierstrassChartZeroTransform ℚ hr 0 2 shiftedSquareCoeff
    IsWeierstrassAlongCenter ℚ hr 0 2 shiftedSquareCoeff ∧
      weierstrassPoly ℚ hr 0 2 shiftedSquareCoeff = (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 ∧
      ∃ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ), (2 : ℕ∞) ≤ (Ideal.span {f₀}).orderAt q := by
  let hr : 2 ≤ 3 := by decide
  let f₀ := weierstrassChartZeroTransform ℚ hr 0 2 shiftedSquareCoeff
  have hw : IsWeierstrassAlongCenter ℚ hr 0 2 shiftedSquareCoeff := by
    refine ⟨fun k hk d hd ↦ ?_, fun k hk ↦ ?_⟩
    · interval_cases k
      · change d 0 = 0
        change d ∈ (MvPolynomial.X (R := ℚ) 1 ^ 2).support at hd
        rw [MvPolynomial.X_pow_eq_monomial] at hd
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
        simp
      · change d 0 = 0
        have hmon : -(2 * MvPolynomial.X (R := ℚ) (1 : Fin 3)) =
            MvPolynomial.monomial (Finsupp.single 1 1) (-2) := by
          rw [MvPolynomial.X, show (2 : MvPolynomial (Fin 3) ℚ) = MvPolynomial.C 2 from rfl,
            MvPolynomial.C_mul_monomial, mul_one, ← map_neg]
        change d ∈ (-(2 * MvPolynomial.X (R := ℚ) 1)).support at hd
        rw [hmon] at hd
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
        simp
    · interval_cases k
      · exact Ideal.pow_mem_pow (mem_coordCenterIdeal_X ℚ hr 1) 2
      · rw [pow_one]
        exact neg_mem (Ideal.mul_mem_left _ _ (mem_coordCenterIdeal_X ℚ hr 1))
  have hf_eq : weierstrassPoly ℚ hr 0 2 shiftedSquareCoeff =
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 := by
    rw [weierstrassPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [shiftedSquareCoeff]
    ring
  have hf0_eq : f₀ = (1 - MvPolynomial.X 1) ^ 2 := by
    have hsub := chartSubst_weierstrassPoly_self ℚ hr 0 2 hw
    have hc0 : chartSubst ℚ hr 0 (MvPolynomial.X 0) = MvPolynomial.X 0 := chartSubst_X_self ℚ hr 0
    have hc1 : chartSubst ℚ hr 0 (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 :=
      chartSubst_X_of_ne ℚ hr 0 1 (by decide)
    rw [hf_eq, map_pow, map_sub, hc0, hc1] at hsub
    refine mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 3))) ?_
    change MvPolynomial.X (Fin.castLE hr 0) ^ 2 * f₀ = _
    rw [← hsub]
    ring
  let ev1 : MvPolynomial (Fin 3) ℚ →+* ℚ :=
    (MvPolynomial.aeval fun i : Fin 3 ↦ if i = 1 then (1 : ℚ) else 0).toRingHom
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ),
      q.asIdeal = RingHom.ker ev1 := ⟨⟨RingHom.ker ev1, RingHom.ker_isPrime _⟩, rfl⟩
  refine ⟨hw, hf_eq, q, ?_⟩
  change (2 : ℕ∞) ≤ (Ideal.span {f₀}).orderAt q
  rw [hf0_eq]
  refine two_le_orderAt_span_singleton q (Ideal.pow_mem_pow ?_ 2)
  rw [hq]
  change ev1 (1 - MvPolynomial.X 1) = 0
  simp [ev1]
/-- Coefficient sequence for `X_0^2 + X_1^2` over `ZMod 2` (`b = 2`). -/
noncomputable def charTwoDepressedCoeff (k : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
  if k = 0 then MvPolynomial.X 1 ^ 2 else 0
/-- Unfolding formula for `charTwoDepressedCoeff`. -/
theorem charTwoDepressedCoeff_def (k : ℕ) :
    charTwoDepressedCoeff k = if k = 0 then MvPolynomial.X 1 ^ 2 else 0 := rfl
/-- **Sharpness counterexample 2 (necessity of `[CharZero K]` in Giraud's theorem)**: over `ZMod 2`,
`X_0^2 + X_1^2` is depressed Weierstrass (`b = 2`), yet on Chart `0` its `2`-controlled transform
`(1 + X_1)^2` has `2 ≤ orderAt q` at `⟨X_0, 1 + X_1⟩`. -/
theorem charTwo_depressedSquare_chartZero_orderAt_ge_two :
    let f₀ := weierstrassChartZeroTransform (ZMod 2) (le_rfl : 2 ≤ 2) 0 2 charTwoDepressedCoeff
    IsDepressedWeierstrassAlongCenter (ZMod 2) (le_rfl : 2 ≤ 2) 0 2 charTwoDepressedCoeff ∧
      ∃ q : PrimeSpectrum (MvPolynomial (Fin 2) (ZMod 2)), (2 : ℕ∞) ≤ (Ideal.span {f₀}).orderAt q :=
  by
  let f₀ := weierstrassChartZeroTransform (ZMod 2) (le_rfl : 2 ≤ 2) 0 2 charTwoDepressedCoeff
  have hdw : IsDepressedWeierstrassAlongCenter (ZMod 2) (le_rfl : 2 ≤ 2) 0 2
      charTwoDepressedCoeff := by
    refine ⟨⟨fun k hk d hd ↦ ?_, fun k hk ↦ ?_⟩, rfl⟩
    · interval_cases k
      · change d 0 = 0
        change d ∈ (MvPolynomial.X (R := ZMod 2) 1 ^ 2).support at hd
        rw [MvPolynomial.X_pow_eq_monomial] at hd
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
        simp
      · simp [charTwoDepressedCoeff] at hd
    · interval_cases k
      · exact Ideal.pow_mem_pow (mem_coordCenterIdeal_X (ZMod 2) le_rfl 1) 2
      · simp [charTwoDepressedCoeff]
  have hf_eq : weierstrassPoly (ZMod 2) (le_rfl : 2 ≤ 2) 0 2 charTwoDepressedCoeff =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
    rw [weierstrassPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [charTwoDepressedCoeff]
  have hf0_eq : f₀ = (1 + MvPolynomial.X 1) ^ 2 := by
    have hsub := chartSubst_weierstrassPoly_self (ZMod 2) (le_rfl : 2 ≤ 2) 0 2 hdw.1
    have hc0 : chartSubst (ZMod 2) (le_rfl : 2 ≤ 2) 0 (MvPolynomial.X 0) = MvPolynomial.X 0 :=
      chartSubst_X_self (ZMod 2) le_rfl 0
    have hc1 : chartSubst (ZMod 2) (le_rfl : 2 ≤ 2) 0 (MvPolynomial.X 1) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := chartSubst_X_of_ne (ZMod 2) le_rfl 0 1 (by decide)
    rw [hf_eq, map_add, map_pow, map_pow, hc0, hc1] at hsub
    have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      change algebraMap (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 2 = 0
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    have hsq : (1 + MvPolynomial.X (R := ZMod 2) (1 : Fin 2)) ^ 2 = 1 + MvPolynomial.X 1 ^ 2 := by
      calc
        (1 + MvPolynomial.X (R := ZMod 2) (1 : Fin 2)) ^ 2
          = 1 + 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by ring
        _ = 1 + MvPolynomial.X 1 ^ 2 := by rw [h2, zero_mul, add_zero]
    refine mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2))) ?_
    change MvPolynomial.X (Fin.castLE (le_rfl : 2 ≤ 2) 0) ^ 2 * f₀ = _
    rw [hsq, ← hsub]
    ring
  let evF2 : MvPolynomial (Fin 2) (ZMod 2) →+* ZMod 2 :=
    (MvPolynomial.aeval fun i : Fin 2 ↦ if i = 1 then (1 : ZMod 2) else 0).toRingHom
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (MvPolynomial (Fin 2) (ZMod 2)),
      q.asIdeal = RingHom.ker evF2 := ⟨⟨RingHom.ker evF2, RingHom.ker_isPrime _⟩, rfl⟩
  refine ⟨hdw, q, ?_⟩
  change (2 : ℕ∞) ≤ (Ideal.span {f₀}).orderAt q
  rw [hf0_eq]
  refine two_le_orderAt_span_singleton q (Ideal.pow_mem_pow ?_ 2)
  rw [hq]
  change evF2 (1 + MvPolynomial.X 1) = 0
  simp only [evF2, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one,
    MvPolynomial.aeval_X, ↓reduceIte]
  decide
end WitnessesAndSharpness
end AlgebraicGeometry.MaximalContactBlowup.BlowupTransform
