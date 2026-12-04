module

public import PaperLib.Dynamics.Flow.MinimalSet
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Linear Curves and Translation Flows on the Unit Additive Torus

This module develops smooth linear curves $\bar{\gamma}_\tau \colon \mathbb{R} \to (\mathbb{R} /
\mathbb{Z})^\iota$, $t \mapsto (t\tau_i \bmod \mathbb{Z})_{i \in \iota}$, and their induced
left-translation flows $\varphi_\tau(t, x) = \bar{\gamma}_\tau(t) + x$ on the unit additive torus
`UnitAddTorus ι`:

1. **Linear torus curve and continuous one-parameter subgroup** (`UnitAddTorus.linearCurve`,
   `UnitAddTorus.linearCurveHom`): algebraic homomorphism laws, continuity, and bundling as a
   continuous additive homomorphism $\mathbb{R} \to_{\mathrm{t}+} (\mathbb{R}/\mathbb{Z})^\iota$.
2. **Smoothness and manifold derivative** (`UnitAddTorus.contMDiff_linearCurve`,
   `UnitAddTorus.hasMFDerivAt_linearCurve`, `UnitAddTorus.mfderiv_linearCurve`): $C^\omega$ (and
   $C^n$) regularity with respect to the product manifold structure on `UnitAddTorus ι` and exact
   tangent-space derivative $v \mapsto v \cdot \tau$.
3. **$\mathbb{Q}$-linear independence and integer non-resonance**
   (`UnitAddTorus.linearIndependent_rat_iff_int_nonresonant`): equivalence between
   $\mathbb{Q}$-linear independence of $\tau \colon \iota \to \mathbb{R}$ and the absence of
   nontrivial integer resonances $\sum_i k_i \tau_i = 0$.
4. **Sharp injectivity characterizations** (`UnitAddTorus.injective_linearCurve_iff_forall_int_mul`,
   `UnitAddTorus.injective_linearCurve_of_linearIndependent`,
   `UnitAddTorus.injective_linearCurve_iff_exists_linearIndependent_pair`,
   `UnitAddTorus.not_injective_linearCurve_fin_one`): exact necessary and sufficient conditions for
   injectivity of `linearCurve τ`, including the existence of a $\mathbb{Q}$-linearly independent
   coordinate pair for finite `ι` and failure in dimension $1$.
5. **Kronecker density** (`UnitAddTorus.denseRange_linearCurve_add_iff`,
   `UnitAddTorus.denseRange_linearCurve_iff`,
   `UnitAddTorus.denseRange_linearCurve_of_linearIndependent`): equivalence between density of any
   translated linear curve $t \mapsto \bar{\gamma}_\tau(t) + x_0$ and $\mathbb{Q}$-linear
   independence of $\tau$.
6. **Induced left-translation flow, minimality, and freeness** (`UnitAddTorus.linearFlow`,
   `UnitAddTorus.dense_orbit_linearFlow_iff`, `UnitAddTorus.isMinimalSet_univ_linearFlow_iff`,
   `UnitAddTorus.linearFlow_eq_self_iff`, `UnitAddTorus.linearFlow_free_of_injective`,
   `UnitAddTorus.not_isStationaryPt_linearFlow_of_ne_zero`).
7. **Haar invariance, continuous-time Weyl equidistribution, and unique ergodicity**
   (`UnitAddTorus.measurePreserving_linearFlow`, `UnitAddTorus.tendsto_timeAverage_linearFlow`,
   `UnitAddTorus.tendsto_timeAverage_linearFlow_real`,
   `UnitAddTorus.eq_volume_of_forall_measurePreserving_linearFlow`,
   `UnitAddTorus.existsUnique_invariant_probMeasure_linearFlow_iff`).

## Main declarations

* `UnitAddTorus.linearCurve`, `UnitAddTorus.linearCurveHom`: linear curve $\mathbb{R} \to
  \mathrm{UnitAddTorus}\;\iota$ and its bundled continuous additive homomorphism.
* `UnitAddTorus.contMDiff_linearCurve`, `UnitAddTorus.hasMFDerivAt_linearCurve`,
  `UnitAddTorus.mfderiv_linearCurve`: $C^n$/$C^\omega$ smoothness and manifold derivative.
* `UnitAddTorus.linearIndependent_rat_iff_int_nonresonant`: equivalence of $\mathbb{Q}$-linear
  independence and integer non-resonance on finite index types.
* `UnitAddTorus.injective_linearCurve_iff_forall_int_mul`,
  `UnitAddTorus.injective_linearCurve_of_linearIndependent`,
  `UnitAddTorus.injective_linearCurve_iff_exists_linearIndependent_pair`,
  `UnitAddTorus.not_injective_linearCurve_fin_one`: sharp injectivity characterizations and
  dimension-$1$ sharpness counterexample.
* `UnitAddTorus.denseRange_linearCurve_add_iff`, `UnitAddTorus.denseRange_linearCurve_iff`,
  `UnitAddTorus.denseRange_linearCurve_of_linearIndependent`: Kronecker density on `UnitAddTorus ι`.
* `UnitAddTorus.linearFlow`, `UnitAddTorus.dense_orbit_linearFlow_iff`,
  `UnitAddTorus.isMinimalSet_univ_linearFlow_iff`, `UnitAddTorus.linearFlow_eq_self_iff`,
  `UnitAddTorus.linearFlow_free_of_injective`,
  `UnitAddTorus.not_isStationaryPt_linearFlow_of_ne_zero`: left-translation flow, minimality,
  freeness, and non-stationarity.
* `UnitAddTorus.measurePreserving_linearFlow`, `UnitAddTorus.tendsto_timeAverage_linearFlow`,
  `UnitAddTorus.tendsto_timeAverage_linearFlow_real`,
  `UnitAddTorus.eq_volume_of_forall_measurePreserving_linearFlow`,
  `UnitAddTorus.existsUnique_invariant_probMeasure_linearFlow_iff`: Haar invariance, Weyl
  equidistribution, and unique ergodicity.

## Source correspondence

Self-contained theory of smooth linear curves and translation flows on the unit additive torus
$(\mathbb{R}/\mathbb{Z})^\iota$, covering one-parameter subgroups, manifold derivatives,
injectivity, Kronecker density, flow minimality, continuous-time Weyl equidistribution, and unique
ergodicity.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace UnitAddTorus

/-! ### Linear torus curve and continuous one-parameter subgroup -/

section LinearCurve

variable {ι : Type*}

/-- The linear curve $t \mapsto (t \cdot \tau_i \bmod \mathbb{Z})_{i \in \iota}$ on
`UnitAddTorus ι` with velocity vector $\tau \colon \iota \to \mathbb{R}$. -/
def linearCurve (τ : ι → ℝ) (t : ℝ) : UnitAddTorus ι :=
  torusMk (t • τ)

/-- Definitional formula for `UnitAddTorus.linearCurve`. -/
lemma linearCurve_def (τ : ι → ℝ) (t : ℝ) : linearCurve τ t = torusMk (t • τ) :=
  rfl

/-- Coordinate evaluation of `UnitAddTorus.linearCurve τ t` at `i : ι`. -/
@[simp, grind =]
lemma linearCurve_apply (τ : ι → ℝ) (t : ℝ) (i : ι) :
    linearCurve τ t i = ((t * τ i : ℝ) : UnitAddCircle) :=
  rfl

/-- `UnitAddTorus.linearCurve τ` maps `0` to `0`. -/
@[simp]
lemma linearCurve_zero (τ : ι → ℝ) : linearCurve τ 0 = 0 := by
  simp [linearCurve_def]

/-- `UnitAddTorus.linearCurve τ` preserves addition. -/
lemma linearCurve_add (τ : ι → ℝ) (s t : ℝ) :
    linearCurve τ (s + t) = linearCurve τ s + linearCurve τ t := by
  rw [linearCurve_def, add_smul, torusMk_add]; rfl

/-- `UnitAddTorus.linearCurve τ` preserves negation. -/
lemma linearCurve_neg (τ : ι → ℝ) (t : ℝ) : linearCurve τ (-t) = -linearCurve τ t := by
  rw [linearCurve_def, neg_smul, torusMk_neg]; rfl

/-- `UnitAddTorus.linearCurve τ` preserves subtraction. -/
lemma linearCurve_sub (τ : ι → ℝ) (s t : ℝ) :
    linearCurve τ (s - t) = linearCurve τ s - linearCurve τ t := by
  rw [linearCurve_def, sub_smul, torusMk_sub]; rfl

/-- `UnitAddTorus.linearCurve τ` commutes with `ℕ`-scalar multiplication. -/
lemma linearCurve_nsmul (τ : ι → ℝ) (n : ℕ) (t : ℝ) :
    linearCurve τ (n • t) = n • linearCurve τ t := by
  rw [linearCurve_def, smul_assoc, torusMk_nsmul]; rfl

/-- `UnitAddTorus.linearCurve τ` commutes with `ℤ`-scalar multiplication. -/
lemma linearCurve_zsmul (τ : ι → ℝ) (n : ℤ) (t : ℝ) :
    linearCurve τ (n • t) = n • linearCurve τ t := by
  rw [linearCurve_def, smul_assoc, torusMk_zsmul]; rfl

/-- `UnitAddTorus.linearCurve τ` is continuous. -/
@[fun_prop]
theorem continuous_linearCurve (τ : ι → ℝ) : Continuous (linearCurve τ) :=
  continuous_torusMk.comp (continuous_id.smul continuous_const)

/-- The linear curve `UnitAddTorus.linearCurve τ` bundled as a continuous additive group
homomorphism $\mathbb{R} \to_{\mathrm{t}+} \mathrm{UnitAddTorus}\;\iota$. -/
def linearCurveHom (τ : ι → ℝ) : ℝ →ₜ+ UnitAddTorus ι where
  toFun := linearCurve τ
  map_zero' := linearCurve_zero τ
  map_add' := linearCurve_add τ
  continuous_toFun := continuous_linearCurve τ

/-- The underlying function of `UnitAddTorus.linearCurveHom τ` is `UnitAddTorus.linearCurve τ`. -/
lemma coe_linearCurveHom (τ : ι → ℝ) : ⇑(linearCurveHom τ) = linearCurve τ :=
  rfl

/-- Evaluation of `UnitAddTorus.linearCurveHom τ` agrees with `UnitAddTorus.linearCurve τ`. -/
@[simp, grind =]
lemma linearCurveHom_apply (τ : ι → ℝ) (t : ℝ) : linearCurveHom τ t = linearCurve τ t :=
  rfl

end LinearCurve

/-! ### Smoothness and manifold derivative -/

section Manifold

variable {ι : Type*} [Fintype ι]

/-- For a finite index type `ι` and any regularity $n \in \mathbb{N}\infty\omega$, the linear
torus curve `UnitAddTorus.linearCurve τ` is $C^n$ with respect to the product manifold structure on
`UnitAddTorus ι`. -/
theorem contMDiff_linearCurve (τ : ι → ℝ) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) n (linearCurve τ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine contMDiff_pi_iff.mpr fun i ↦ ?_
  have hmul : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (fun t : ℝ ↦ t * τ i) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (τ i)).contDiff.contMDiff
  exact (AddCircle.contMDiff_coe (1 : ℝ) n).comp hmul

/-- At every $t \in \mathbb{R}$, the manifold derivative of `UnitAddTorus.linearCurve τ` is the
continuous linear map $v \mapsto v \cdot \tau$. -/
theorem hasMFDerivAt_linearCurve (τ : ι → ℝ) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (linearCurve τ) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight τ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let L : ℝ →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight τ
  have hcomp :
      linearCurve τ = (fun x : ι → ℝ ↦ fun i : ι ↦ (x i : AddCircle (1 : ℝ))) ∘ L := by
    ext s i
    simp [L, linearCurve_apply]
  rw [hcomp]
  exact ((AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) (L t)).comp t L.hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.id_comp L)

/-- The manifold derivative `mfderiv` of `UnitAddTorus.linearCurve τ` at any $t \in \mathbb{R}$
equals the continuous linear map $v \mapsto v \cdot \tau$. -/
theorem mfderiv_linearCurve (τ : ι → ℝ) (t : ℝ) :
    mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (linearCurve τ) t =
      (ContinuousLinearMap.id ℝ ℝ).smulRight τ :=
  (hasMFDerivAt_linearCurve τ t).mfderiv

end Manifold

/-! ### Algebraic equivalence between `ℚ`-linear independence and integer non-resonance -/

section NonResonance

/-- For a finite index type `ι`, a velocity vector $\tau \colon \iota \to \mathbb{R}$ is
$\mathbb{Q}$-linearly independent if and only if no nonzero integer vector $k \colon \iota \to
\mathbb{Z}$ satisfies $\sum_{i \in \iota} k_i \tau_i = 0$. -/
theorem linearIndependent_rat_iff_int_nonresonant {ι : Type*} [Fintype ι] {τ : ι → ℝ} :
    LinearIndependent ℚ τ ↔ ∀ k : ι → ℤ, ∑ i, (k i : ℝ) * τ i = 0 → k = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli k hk
    have hq : ∑ i, (k i : ℚ) • τ i = 0 := by
      simpa only [Rat.smul_def, Rat.cast_intCast] using hk
    ext i
    exact Int.cast_injective (α := ℚ) (hli (fun j ↦ (k j : ℚ)) hq i)
  · intro hnr g hg i
    classical
    let D : ℕ := ∏ j : ι, (g j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (g j).den_pos
    let k : ι → ℤ := fun j ↦ (∏ s ∈ Finset.univ.erase j, (g s).den : ℕ) * (g j).num
    have hDmul : ∀ j : ι, (D : ℚ) * g j = (k j : ℚ) := fun j ↦ by
      dsimp [D, k]
      push_cast
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), mul_assoc, Rat.den_mul_eq_num]
    have hsum_zero : ∑ j : ι, (k j : ℝ) * τ j = 0 := by
      have hscaled : (D : ℝ) * ∑ j : ι, (g j : ℝ) * τ j = 0 := by
        have hg' : ∑ j : ι, (g j : ℝ) * τ j = 0 := by
          simpa only [Rat.smul_def] using hg
        rw [hg', mul_zero]
      rw [Finset.mul_sum] at hscaled
      refine hscaled.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_) |>.symm
      rw [← mul_assoc]
      congr 1
      exact_mod_cast hDmul j
    have hk0 : k = 0 := hnr k hsum_zero
    have hki : (D : ℚ) * g i = 0 := by
      rw [hDmul i, hk0]
      simp
    exact (mul_eq_zero.mp hki).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

end NonResonance

/-! ### Sharp injectivity characterizations -/

section Injectivity

/-- The linear torus curve `UnitAddTorus.linearCurve τ` is injective if and only if the only real
scalar $s$ for which every coordinate $s \cdot \tau_i$ is an integer is $s = 0$. -/
theorem injective_linearCurve_iff_forall_int_mul {ι : Type*} {τ : ι → ℝ} :
    Function.Injective (linearCurve τ) ↔
      ∀ s : ℝ, (∀ i : ι, ∃ m : ℤ, s * τ i = (m : ℝ)) → s = 0 := by
  have hker : Function.Injective (linearCurve τ) ↔ ∀ s : ℝ, linearCurve τ s = 0 → s = 0 := by
    constructor
    · intro hinj s hs
      exact hinj (hs.trans (linearCurve_zero τ).symm)
    · intro h s t hst
      have hsub : linearCurve τ (s - t) = 0 := by
        rw [linearCurve_sub, hst, sub_self]
      exact sub_eq_zero.mp (h (s - t) hsub)
  rw [hker]
  refine forall_congr' fun s ↦ imp_congr_left ?_
  rw [linearCurve_def, torusMk_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩ i
    exact ⟨z i, congr_fun hz i⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext hz⟩

/-- If `ι` is nontrivial (at least two distinct coordinates) and $\tau \colon \iota \to \mathbb{R}$
is $\mathbb{Q}$-linearly independent, then `UnitAddTorus.linearCurve τ` is injective. -/
theorem injective_linearCurve_of_linearIndependent {ι : Type*} [Nontrivial ι] {τ : ι → ℝ}
    (hτ : LinearIndependent ℚ τ) : Function.Injective (linearCurve τ) := by
  rw [injective_linearCurve_iff_forall_int_mul]
  intro s hs
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨mi, hmi⟩ := hs i
  obtain ⟨mj, hmj⟩ := hs j
  have hcomb : (mj : ℚ) • τ i + (-(mi : ℚ)) • τ j = 0 := by
    simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_intCast]
    by_cases hs0 : s = 0
    · rw [hs0, zero_mul] at hmi hmj
      rw [← hmi, ← hmj]
      ring
    · apply mul_left_cancel₀ hs0
      linear_combination (mj : ℝ) * hmi - (mi : ℝ) * hmj
  have hli_pair : LinearIndependent ℚ (![τ i, τ j] : Fin 2 → ℝ) := by
    have hinj : Function.Injective (![i, j] : Fin 2 → ι) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [hij.symm]
    have heq : (τ ∘ ![i, j] : Fin 2 → ℝ) = ![τ i, τ j] := by
      ext a
      fin_cases a <;> rfl
    exact heq ▸ hτ.comp ![i, j] hinj
  have hzero := Fintype.linearIndependent_iff.mp hli_pair ![(mj : ℚ), -(mi : ℚ)] (by
    simpa [Fin.sum_univ_two] using hcomb)
  have hmi0 : mi = 0 := by
    have h1 := hzero 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero, Int.cast_eq_zero] at h1
    exact h1
  have hτi_ne : τ i ≠ 0 := hτ.ne_zero i
  rw [hmi0, Int.cast_zero] at hmi
  exact (mul_eq_zero.mp hmi).resolve_right hτi_ne

/-- On a finite index type `ι`, the linear torus curve `UnitAddTorus.linearCurve τ` is injective if
and only if there exist two coordinates $i, j \in \iota$ such that $(\tau_i, \tau_j)$ is
$\mathbb{Q}$-linearly independent. -/
theorem injective_linearCurve_iff_exists_linearIndependent_pair {ι : Type*} [Finite ι] {τ : ι → ℝ} :
    Function.Injective (linearCurve τ) ↔
      ∃ i j : ι, LinearIndependent ℚ (![τ i, τ j] : Fin 2 → ℝ) := by
  constructor
  · intro hinj
    rw [injective_linearCurve_iff_forall_int_mul] at hinj
    have hex_ne : ∃ i : ι, τ i ≠ 0 := by
      by_contra! hzero
      have h10 : (1 : ℝ) = 0 := hinj 1 fun i ↦ ⟨0, by simp [hzero i]⟩
      exact one_ne_zero h10
    obtain ⟨i₀, hi₀⟩ := hex_ne
    by_contra! hdep
    have hrat : ∀ j : ι, ∃ q : ℚ, τ j = (q : ℝ) * τ i₀ := by
      intro j
      have hnot : ¬ LinearIndependent ℚ (![τ i₀, τ j] : Fin 2 → ℝ) := hdep i₀ j
      rw [Fintype.linearIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨g, hsum, k, hgk⟩ := hnot
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] at hsum
      have hg1 : g 1 ≠ 0 := by
        intro hg10
        rw [hg10, Rat.cast_zero, zero_mul, add_zero] at hsum
        have hg00 : g 0 = 0 := by
          have hg0R : (g 0 : ℝ) = 0 := (mul_eq_zero.mp hsum).resolve_right hi₀
          exact Rat.cast_eq_zero.mp hg0R
        fin_cases k
        · exact hgk hg00
        · exact hgk hg10
      refine ⟨-(g 0 / g 1), ?_⟩
      have hg1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1
      push_cast
      apply mul_left_cancel₀ hg1R
      have hdiv : (g 1 : ℝ) * -((g 0 : ℝ) / (g 1 : ℝ) * τ i₀) = -(g 0 : ℝ) * τ i₀ := by
        field_simp [hg1R]
      rw [neg_mul, hdiv]
      linarith
    classical
    cases nonempty_fintype ι
    choose q hq using hrat
    let D : ℕ := ∏ j : ι, (q j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).den_pos
    let s : ℝ := (D : ℝ) / τ i₀
    have hs_ne : s ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') hi₀
    have hs_int : ∀ j : ι, ∃ m : ℤ, s * τ j = (m : ℝ) := fun j ↦ by
      refine ⟨(∏ r ∈ Finset.univ.erase j, (q r).den : ℕ) * (q j).num, ?_⟩
      have hmul : s * τ j = (D : ℝ) * (q j : ℝ) := by
        rw [hq j]
        dsimp [s]
        field_simp [hi₀]
      rw [hmul]
      exact_mod_cast (by
        dsimp [D]
        push_cast
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), mul_assoc,
          Rat.den_mul_eq_num]
        : (D : ℚ) * q j = ((∏ r ∈ Finset.univ.erase j, (q r).den : ℕ) * (q j).num : ℤ))
    exact hs_ne (hinj s hs_int)
  · rintro ⟨i, j, hij⟩
    rw [injective_linearCurve_iff_forall_int_mul]
    intro s hs
    obtain ⟨mi, hmi⟩ := hs i
    obtain ⟨mj, hmj⟩ := hs j
    have hcomb : ∑ k : Fin 2, (![(mj : ℚ), -(mi : ℚ)] k) • (![τ i, τ j] k) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def,
        Rat.cast_neg, Rat.cast_intCast]
      by_cases hs0 : s = 0
      · rw [hs0, zero_mul] at hmi hmj
        rw [← hmi, ← hmj]
        ring
      · apply mul_left_cancel₀ hs0
        linear_combination (mj : ℝ) * hmi - (mi : ℝ) * hmj
    have hzero := Fintype.linearIndependent_iff.mp hij ![(mj : ℚ), -(mi : ℚ)] hcomb
    have hmi0 : mi = 0 := by
      have h1 := hzero 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero, Int.cast_eq_zero] at h1
      exact h1
    have hτi_ne : τ i ≠ 0 := by simpa using hij.ne_zero 0
    rw [hmi0, Int.cast_zero] at hmi
    exact (mul_eq_zero.mp hmi).resolve_right hτi_ne

/-- Dimension-$1$ sharpness counterexample: for every velocity vector $\tau \colon \mathrm{Fin}\;1
\to \mathbb{R}$, the linear curve `UnitAddTorus.linearCurve τ` is never injective. -/
theorem not_injective_linearCurve_fin_one (τ : Fin 1 → ℝ) :
    ¬ Function.Injective (linearCurve τ) := by
  rw [injective_linearCurve_iff_forall_int_mul]
  push Not
  by_cases h0 : τ 0 = 0
  · refine ⟨1, fun i ↦ ⟨0, by rw [Fin.eq_zero i, h0]; simp⟩, one_ne_zero⟩
  · refine ⟨(τ 0)⁻¹, fun i ↦ ⟨1, by rw [Fin.eq_zero i]; simp [inv_mul_cancel₀ h0]⟩, inv_ne_zero h0⟩

end Injectivity

/-! ### Kronecker density for linear torus curves -/

section KroneckerDensity

variable {ι : Type*} [Finite ι]

/-- **Kronecker's density theorem for translated linear curves**: the translated linear curve
$t \mapsto \bar{\gamma}_\tau(t) + x_0$ has dense range in `UnitAddTorus ι` if and only if $\tau$ is
$\mathbb{Q}$-linearly independent. -/
theorem denseRange_linearCurve_add_iff (τ : ι → ℝ) (x₀ : UnitAddTorus ι) :
    DenseRange (fun t : ℝ ↦ linearCurve τ t + x₀) ↔ LinearIndependent ℚ τ := by
  cases nonempty_fintype ι
  obtain ⟨θ, rfl⟩ := surjective_torusMk x₀
  have hfun :
      (fun t : ℝ ↦ linearCurve τ t + torusMk θ) =
        fun t : ℝ ↦ fun i : ι ↦ ((θ i + τ i * t : ℝ) : UnitAddCircle) := by
    ext t i
    simp only [Pi.add_apply, linearCurve_apply, torusMk_apply, ← AddCircle.coe_add]
    congr 1
    ring
  rw [hfun, TauCeti.AddCircle.denseRange_coe_add_mul_iff (p := (1 : ℝ)) one_ne_zero θ τ,
    linearIndependent_rat_iff_int_nonresonant]

/-- **Kronecker's density theorem**: the linear torus curve `UnitAddTorus.linearCurve τ` has dense
range in `UnitAddTorus ι` if and only if $\tau$ is $\mathbb{Q}$-linearly independent. -/
theorem denseRange_linearCurve_iff (τ : ι → ℝ) :
    DenseRange (linearCurve τ) ↔ LinearIndependent ℚ τ := by
  simpa only [add_zero] using denseRange_linearCurve_add_iff τ 0

/-- If $\tau \colon \iota \to \mathbb{R}$ is $\mathbb{Q}$-linearly independent, then the linear
torus curve `UnitAddTorus.linearCurve τ` has dense range in `UnitAddTorus ι`. -/
theorem denseRange_linearCurve_of_linearIndependent {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ) :
    DenseRange (linearCurve τ) :=
  (denseRange_linearCurve_iff τ).mpr hτ

end KroneckerDensity

/-! ### Induced continuous left-translation flow -/

section LinearFlow

variable {ι : Type*}

/-- The continuous left-translation $\mathbb{R}$-flow on `UnitAddTorus ι` with velocity vector
$\tau \colon \iota \to \mathbb{R}$, given by $\varphi_\tau(t, x) = \bar{\gamma}_\tau(t) + x$. -/
def linearFlow (τ : ι → ℝ) : Flow ℝ (UnitAddTorus ι) where
  toFun t x := linearCurve τ t + x
  cont' := (continuous_linearCurve τ).comp continuous_fst |>.add continuous_snd
  map_add' t₁ t₂ x := by rw [linearCurve_add, add_assoc]
  map_zero' x := by rw [linearCurve_zero, zero_add]

/-- Definitional formula for `UnitAddTorus.linearFlow`. -/
lemma linearFlow_def (τ : ι → ℝ) :
    linearFlow τ =
      { toFun := fun t x ↦ linearCurve τ t + x
        cont' := (continuous_linearCurve τ).comp continuous_fst |>.add continuous_snd
        map_add' := fun t₁ t₂ x ↦ by rw [linearCurve_add, add_assoc]
        map_zero' := fun x ↦ by rw [linearCurve_zero, zero_add] } :=
  rfl

/-- Evaluation of `UnitAddTorus.linearFlow τ` at time `t : ℝ` and point `x : UnitAddTorus ι`. -/
@[simp, grind =]
lemma linearFlow_apply (τ : ι → ℝ) (t : ℝ) (x : UnitAddTorus ι) :
    linearFlow τ t x = linearCurve τ t + x :=
  rfl

/-- At base point `0`, `UnitAddTorus.linearFlow τ` recovers `UnitAddTorus.linearCurve τ`. -/
lemma linearFlow_apply_zero (τ : ι → ℝ) (t : ℝ) : linearFlow τ t 0 = linearCurve τ t := by
  simp

/-- The orbit of `x` under `UnitAddTorus.linearFlow τ` is the range of the translated linear curve
$t \mapsto \bar{\gamma}_\tau(t) + x$. -/
lemma orbit_linearFlow_eq_range (τ : ι → ℝ) (x : UnitAddTorus ι) :
    Flow.orbit (linearFlow τ) x = Set.range (fun t : ℝ ↦ linearCurve τ t + x) :=
  rfl

/-- A point `x` is fixed by `UnitAddTorus.linearFlow τ t` if and only if
`UnitAddTorus.linearCurve τ t = 0`. -/
theorem linearFlow_eq_self_iff {τ : ι → ℝ} {t : ℝ} {x : UnitAddTorus ι} :
    linearFlow τ t x = x ↔ linearCurve τ t = 0 := by
  simp [linearFlow_apply]

/-- If `UnitAddTorus.linearCurve τ` is injective, then `UnitAddTorus.linearFlow τ` acts freely on
`UnitAddTorus ι`. -/
theorem linearFlow_free_of_injective {τ : ι → ℝ} (hinj : Function.Injective (linearCurve τ))
    (x : UnitAddTorus ι) {t : ℝ} (ht : linearFlow τ t x = x) : t = 0 :=
  hinj ((linearFlow_eq_self_iff.mp ht).trans (linearCurve_zero τ).symm)

/-- If $\tau \ne 0$, then `UnitAddTorus.linearFlow τ` has no stationary points on
`UnitAddTorus ι`. -/
theorem not_isStationaryPt_linearFlow_of_ne_zero {τ : ι → ℝ} (hτ : τ ≠ 0) (x : UnitAddTorus ι) :
    ¬ Flow.IsStationaryPt (linearFlow τ) x := by
  intro hstat
  have hex : ∃ i : ι, τ i ≠ 0 := by
    by_contra! hzero
    exact hτ (funext hzero)
  obtain ⟨i, hi⟩ := hex
  have ht := linearFlow_eq_self_iff.mp (hstat (1 / (2 * τ i)))
  rw [linearCurve_def, torusMk_eq_zero_iff] at ht
  obtain ⟨z, hz⟩ := ht
  have hcoord : (1 / (2 * τ i)) * τ i = (z i : ℝ) := congr_fun hz i
  have hhalf : (1 / 2 : ℝ) = (z i : ℝ) := by
    have heq : (1 / (2 * τ i)) * τ i = 1 / 2 := by field_simp [hi]
    rwa [heq] at hcoord
  have h2z : (2 * z i : ℤ) = 1 :=
    Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

section Finite

variable [Finite ι]

/-- For a finite index type `ι`, the orbit of `x` under `UnitAddTorus.linearFlow τ` is dense in
`UnitAddTorus ι` if and only if $\tau$ is $\mathbb{Q}$-linearly independent. -/
theorem dense_orbit_linearFlow_iff (τ : ι → ℝ) (x : UnitAddTorus ι) :
    Dense (Flow.orbit (linearFlow τ) x) ↔ LinearIndependent ℚ τ := by
  rw [orbit_linearFlow_eq_range]
  exact denseRange_linearCurve_add_iff τ x

/-- For a finite index type `ι`, the entire torus `Set.univ` is a minimal set of
`UnitAddTorus.linearFlow τ` if and only if $\tau$ is $\mathbb{Q}$-linearly independent. -/
theorem isMinimalSet_univ_linearFlow_iff (τ : ι → ℝ) :
    Flow.IsMinimalSet (linearFlow τ) Set.univ ↔ LinearIndependent ℚ τ := by
  rw [(linearFlow τ).isMinimalSet_iff_forall_closure_orbit_eq]
  simp only [isClosed_univ, Set.univ_nonempty, Set.mem_univ, forall_const, true_and,
    ← dense_iff_closure_eq, dense_orbit_linearFlow_iff]

end Finite

end LinearFlow

/-! ### Haar invariance, continuous-time Weyl equidistribution, and unique ergodicity -/

section ErgodicTheory

private lemma integrable_continuousMap_torus {ι : Type*} [Countable ι]
    {μ : Measure (UnitAddTorus ι)} [IsFiniteMeasure μ] (f : C(UnitAddTorus ι, ℂ)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma measurableEmbedding_linearFlow {ι : Type*} [Countable ι] (τ : ι → ℝ) (t : ℝ) :
    MeasurableEmbedding (linearFlow τ t) := by
  have heq : (linearFlow τ t : UnitAddTorus ι → UnitAddTorus ι) =
      Homeomorph.addLeft (linearCurve τ t) :=
    rfl
  rw [heq]
  exact (Homeomorph.addLeft (linearCurve τ t)).measurableEmbedding

section Fintype

variable {ι : Type*} [Fintype ι]

/-- For every time $t \in \mathbb{R}$, the translation map `UnitAddTorus.linearFlow τ t` preserves
the Haar probability measure `volume` on `UnitAddTorus ι`. -/
theorem measurePreserving_linearFlow (τ : ι → ℝ) (t : ℝ) :
    MeasurePreserving (linearFlow τ t) volume volume :=
  MeasureTheory.measurePreserving_add_left volume (linearCurve τ t)

/-- **Continuous-time Weyl equidistribution** (complex-valued): if $\tau \colon \iota \to
\mathbb{R}$ is $\mathbb{Q}$-linearly independent, then for every
$x \in \mathrm{UnitAddTorus}\;\iota$ and every continuous
$f \colon \mathrm{UnitAddTorus}\;\iota \to \mathbb{C}$, the time averages
$T^{-1} \int_0^T f(\varphi_\tau(t, x))\,dt$ converge as $T \to +\infty$ to
$\int f\,d\mathrm{vol}$. -/
theorem tendsto_timeAverage_linearFlow {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    (x : UnitAddTorus ι) (f : C(UnitAddTorus ι, ℂ)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (linearFlow τ t x))
      atTop (𝓝 (∫ y, f y)) := by
  obtain ⟨θ, rfl⟩ := surjective_torusMk x
  have hnr : ∀ k : ι → ℤ, ∑ i, (k i : ℝ) * τ i = 0 → k = 0 :=
    linearIndependent_rat_iff_int_nonresonant.mp hτ
  have hfun : ∀ t : ℝ,
      linearFlow τ t (torusMk θ) =
        fun i : ι ↦ ((θ i + τ i * t : ℝ) : UnitAddCircle) := fun t ↦ by
    ext i
    simp only [linearFlow_apply, Pi.add_apply, linearCurve_apply, torusMk_apply,
      ← AddCircle.coe_add]
    congr 1
    ring
  simpa only [hfun] using TauCeti.UnitAddTorus.tendsto_inv_smul_intervalIntegral hnr θ f

/-- **Continuous-time Weyl equidistribution** (real-valued): if $\tau \colon \iota \to \mathbb{R}$
is $\mathbb{Q}$-linearly independent, then for every $x \in \mathrm{UnitAddTorus}\;\iota$ and every
continuous $f \colon \mathrm{UnitAddTorus}\;\iota \to \mathbb{R}$, the real time averages
$T^{-1} \int_0^T f(\varphi_\tau(t, x))\,dt$ converge as $T \to +\infty$ to
$\int f\,d\mathrm{vol}$. -/
theorem tendsto_timeAverage_linearFlow_real {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    (x : UnitAddTorus ι) (f : C(UnitAddTorus ι, ℝ)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f (linearFlow τ t x))
      atTop (𝓝 (∫ y, f y)) := by
  let fc : C(UnitAddTorus ι, ℂ) :=
    ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hlim := (Complex.continuous_re.tendsto _).comp (tendsto_timeAverage_linearFlow hτ x fc)
  have hrhs : (∫ y : UnitAddTorus ι, fc y).re = ∫ y, f y := by
    change (∫ y : UnitAddTorus ι, (f y : ℂ)).re = ∫ y, f y
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hrhs] at hlim
  refine hlim.congr fun T ↦ ?_
  change (T⁻¹ • ∫ t in (0 : ℝ)..T, (f (linearFlow τ t x) : ℂ)).re =
    T⁻¹ * ∫ t in (0 : ℝ)..T, f (linearFlow τ t x)
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_mFourier_eq_of_measurePreserving_linearFlow {τ : ι → ℝ}
    (hτ : LinearIndependent ℚ τ) {μ : Measure (UnitAddTorus ι)} [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (linearFlow τ t) μ μ) (k : ι → ℤ) :
    ∫ x, mFourier k x ∂μ = ∫ x, mFourier k x := by
  rw [TauCeti.UnitAddTorus.integral_mFourier]
  by_cases hk : k = 0
  · subst hk
    simp [mFourier_zero]
  · simp only [hk, ↓reduceIte]
    have hnr : ∑ i, (k i : ℝ) * τ i ≠ 0 :=
      fun h0 ↦ hk (linearIndependent_rat_iff_int_nonresonant.mp hτ k h0)
    let c : ℝ := ∑ i, (k i : ℝ) * τ i
    let t : ℝ := (2 * c)⁻¹
    have hinv : ∫ x, mFourier k (linearFlow τ t x) ∂μ = ∫ x, mFourier k x ∂μ :=
      (hμ t).integral_comp (measurableEmbedding_linearFlow τ t) (fun x ↦ mFourier k x)
    have hfactor :
        ∫ x, mFourier k (linearFlow τ t x) ∂μ =
          mFourier k (linearCurve τ t) * ∫ x, mFourier k x ∂μ := by
      simp_rw [linearFlow_apply, mFourier_apply_add]
      exact integral_const_mul _ _
    have hval : mFourier k (linearCurve τ t) = -1 := by
      rw [linearCurve_def, mFourier_torusMk]
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * ∑ i : ι, (k i : ℂ) * ((t • τ) i : ℝ) =
            (Real.pi : ℂ) * Complex.I := by
        have hsum :
            (∑ i : ι, (k i : ℂ) * ((t • τ) i : ℝ)) = ((t * c : ℝ) : ℂ) := by
          simp only [Pi.smul_apply, smul_eq_mul, c]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsum]
        have htc : t * c = 2⁻¹ := by
          dsimp [t]
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ hnr, mul_one]
        rw [htc]
        push_cast
        ring
      rw [harg, Complex.exp_pi_mul_I]
    have heq : -(∫ x, mFourier k x ∂μ) = ∫ x, mFourier k x ∂μ := by
      calc -(∫ x, mFourier k x ∂μ)
          = (-1 : ℂ) * ∫ x, mFourier k x ∂μ := by ring
        _ = mFourier k (linearCurve τ t) * ∫ x, mFourier k x ∂μ := by rw [hval]
        _ = ∫ x, mFourier k x ∂μ := hfactor.symm.trans hinv
    have h2 : (2 : ℂ) * ∫ x, mFourier k x ∂μ = 0 := by
      linear_combination -heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Unique ergodicity of irrational linear torus flows**: if $\tau \colon \iota \to \mathbb{R}$ is
$\mathbb{Q}$-linearly independent, then `volume` (normalized Haar measure) is the unique
`linearFlow τ`-invariant Borel probability measure on `UnitAddTorus ι`. -/
theorem eq_volume_of_forall_measurePreserving_linearFlow {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    {μ : Measure (UnitAddTorus ι)} [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (linearFlow τ t) μ μ) : μ = volume := by
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (mFourier (d := ι))),
      ∫ x, P x ∂μ = ∫ x, P x := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨k, rfl⟩
      exact integral_mFourier_eq_of_measurePreserving_linearFlow hτ hμ k
    | zero => simp
    | add f g _ _ ihf ihg =>
      simp only [ContinuousMap.add_apply,
        integral_add (integrable_continuousMap_torus f) (integrable_continuousMap_torus g),
        ihf, ihg]
    | smul c f _ ihf =>
      simp only [ContinuousMap.smul_apply, integral_smul, ihf]
  have hC : ∀ f : C(UnitAddTorus ι, ℂ), ∫ x, f x ∂μ = ∫ x, f x := by
    intro f
    have hcl : f ∈ (Submodule.span ℂ (Set.range (mFourier (d := ι)))).topologicalClosure := by
      rw [span_mFourier_closure_eq_top]
      trivial
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨P, hP_mem, hfP⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hfP ⊢
    have hμ_diff : ‖∫ x, (f - P) x ∂μ‖ ≤ ‖f - P‖ := by
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f - P‖)
          (Eventually.of_forall fun x ↦ (f - P).norm_coe_le_norm x)
    have hv_diff : ‖∫ x, (f - P) x‖ ≤ ‖f - P‖ := by
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus ι)))
          (C := ‖f - P‖) (Eventually.of_forall fun x ↦ (f - P).norm_coe_le_norm x)
    have he1 : ∫ x, (f - P) x ∂μ = (∫ x, f x ∂μ) - ∫ x, P x ∂μ :=
      integral_sub (integrable_continuousMap_torus f) (integrable_continuousMap_torus P)
    have he2 : ∫ x, (f - P) x = (∫ x, f x) - ∫ x, P x :=
      integral_sub (integrable_continuousMap_torus f) (integrable_continuousMap_torus P)
    have hPeq : ∫ x, P x ∂μ = ∫ x, P x := hspan P hP_mem
    calc ‖(∫ x, f x ∂μ) - ∫ x, f x‖
        = ‖(∫ x, (f - P) x ∂μ) - ∫ x, (f - P) x‖ := by rw [he1, he2, hPeq]; ring_nf
      _ ≤ ‖∫ x, (f - P) x ∂μ‖ + ‖∫ x, (f - P) x‖ := norm_sub_le _ _
      _ ≤ ‖f - P‖ + ‖f - P‖ := add_le_add hμ_diff hv_diff
      _ ≤ ε := by linarith
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let fc : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfc := hC fc
  change ∫ x, (f x : ℂ) ∂μ = ∫ x, (f x : ℂ) at hfc
  rw [integral_complex_ofReal, integral_complex_ofReal] at hfc
  exact Complex.ofReal_inj.mp hfc

end Fintype

/-- Characterization of unique ergodicity for `UnitAddTorus.linearFlow τ`: there exists a unique
`linearFlow τ`-invariant Borel probability measure on `UnitAddTorus ι` if and only if $\tau$ is
$\mathbb{Q}$-linearly independent. -/
theorem existsUnique_invariant_probMeasure_linearFlow_iff {ι : Type*} [Finite ι] (τ : ι → ℝ) :
    (∃! μ : Measure (UnitAddTorus ι),
      IsProbabilityMeasure μ ∧ ∀ t : ℝ, MeasurePreserving (linearFlow τ t) μ μ) ↔
      LinearIndependent ℚ τ := by
  cases nonempty_fintype ι
  constructor
  · intro huniq
    by_contra hnot
    rw [linearIndependent_rat_iff_int_nonresonant] at hnot
    push Not at hnot
    obtain ⟨k, hk_sum, hk_ne⟩ := hnot
    let g : UnitAddTorus ι → ℝ := fun x ↦ (mFourier k x).re
    have hg_cont : Continuous g := Complex.continuous_re.comp (mFourier k).continuous
    have hg_bound : ∀ x : UnitAddTorus ι, |g x| ≤ 1 := fun x ↦
      (Complex.abs_re_le_norm (mFourier k x)).trans_eq (norm_mFourier_apply k x)
    have h1g_nonneg : ∀ x : UnitAddTorus ι, 0 ≤ 1 + g x := fun x ↦ by
      linarith [(abs_le.mp (hg_bound x)).1]
    have h1g_int : Integrable (fun x ↦ 1 + g x) volume :=
      (continuous_const.add hg_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg_int_zero : ∫ x, g x = 0 := by
      have hm : ∫ x, mFourier k x = 0 := by
        rw [TauCeti.UnitAddTorus.integral_mFourier]
        simp [hk_ne]
      have hre : (∫ x, mFourier k x).re = ∫ x, g x := by
        have hint : Integrable (mFourier k) (volume : Measure (UnitAddTorus ι)) :=
          integrable_continuousMap_torus (mFourier k)
        simpa [g] using (integral_re hint).symm
      rw [← hre, hm, Complex.zero_re]
    have h1g_int_one : ∫ x, (1 + g x) = 1 := by
      rw [integral_add (integrable_const _) (hg_cont.integrable_of_hasCompactSupport
        (.of_compactSpace _)), integral_const, probReal_univ, one_smul, hg_int_zero, add_zero]
    let ρ : UnitAddTorus ι → ENNReal := fun x ↦ ENNReal.ofReal (1 + g x)
    have hρ_meas : Measurable ρ :=
      ENNReal.measurable_ofReal.comp (measurable_const.add hg_cont.measurable)
    let μ : Measure (UnitAddTorus ι) := volume.withDensity ρ
    have hμ_prob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hl : ∫⁻ x, ENNReal.ofReal (1 + g x) = ENNReal.ofReal (∫ x, (1 + g x)) :=
        (ofReal_integral_eq_lintegral_ofReal h1g_int (Eventually.of_forall h1g_nonneg)).symm
      rw [show (∫⁻ x, ρ x) = ∫⁻ x, ENNReal.ofReal (1 + g x) from rfl, hl, h1g_int_one,
        ENNReal.ofReal_one]
    have hmk_one : ∀ t : ℝ, mFourier k (linearCurve τ t) = 1 := fun t ↦ by
      rw [linearCurve_def, mFourier_torusMk]
      have hsum0 : (∑ i : ι, (k i : ℂ) * ((t • τ) i : ℝ)) = 0 := by
        have h : (∑ i : ι, (k i : ℂ) * ((t • τ) i : ℝ)) =
            ((t * ∑ i : ι, (k i : ℝ) * τ i : ℝ) : ℂ) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h, hk_sum, mul_zero, Complex.ofReal_zero]
      rw [hsum0, mul_zero, Complex.exp_zero]
    have hρ_inv : ∀ (t : ℝ) (x : UnitAddTorus ι), ρ (linearFlow τ t x) = ρ x := fun t x ↦ by
      simp only [ρ, g, linearFlow_apply, mFourier_apply_add, hmk_one t, one_mul]
    have hμ_inv : ∀ t : ℝ, MeasurePreserving (linearFlow τ t) μ μ := fun t ↦ by
      have hmeas : Measurable (linearFlow τ t) := ((linearFlow τ).continuous_toFun t).measurable
      refine ⟨hmeas, ?_⟩
      ext s hs
      rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
      have hmp := measurePreserving_linearFlow τ t
      have hemb : MeasurableEmbedding (linearFlow τ t) := measurableEmbedding_linearFlow τ t
      calc ∫⁻ x in linearFlow τ t ⁻¹' s, ρ x
          = ∫⁻ x in linearFlow τ t ⁻¹' s, ρ (linearFlow τ t x) := by
              congr 1; ext x; exact (hρ_inv t x).symm
        _ = ∫⁻ y in s, ρ y := hmp.setLIntegral_comp_preimage_emb hemb ρ s
    have hμ_eq_vol : μ = volume :=
      huniq.unique ⟨hμ_prob, hμ_inv⟩ ⟨inferInstance, measurePreserving_linearFlow τ⟩
    have h_int_neg_vol : ∫ x, mFourier (-k) x = 0 := by
      rw [TauCeti.UnitAddTorus.integral_mFourier]
      simp [hk_ne]
    have h_int_neg_μ : ∫ x, mFourier (-k) x ∂μ = (1 / 2 : ℂ) := by
      have hρ_lt_top : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)), ρ x < ⊤ :=
        Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      rw [show μ = volume.withDensity ρ from rfl,
        integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
      have hpt : ∀ x : UnitAddTorus ι,
          (ρ x).toReal • mFourier (-k) x =
            mFourier (-k) x + ((1 / 2 : ℂ) * (1 + mFourier (-(k + k)) x)) := fun x ↦ by
        have htoReal : (ρ x).toReal = 1 + g x := ENNReal.toReal_ofReal (h1g_nonneg x)
        rw [htoReal, Complex.real_smul]
        have hre_eq : (g x : ℂ) = (mFourier k x + mFourier (-k) x) / 2 := by
          dsimp [g]
          rw [mFourier_neg, Complex.add_conj]
          push_cast
          ring
        have hmul1 : mFourier k x * mFourier (-k) x = 1 := by
          rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]
        have hmul2 : mFourier (-k) x * mFourier (-k) x = mFourier (-(k + k)) x := by
          rw [← mFourier_add, neg_add]
        push_cast
        rw [hre_eq]
        linear_combination (1 / 2 : ℂ) * hmul1 + (1 / 2 : ℂ) * hmul2
      simp_rw [hpt]
      have hint1 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-k) x) volume :=
        integrable_continuousMap_torus (mFourier (-k))
      have hint2 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-(k + k)) x) volume :=
        integrable_continuousMap_torus (mFourier (-(k + k)))
      have hint3 : Integrable (fun x : UnitAddTorus ι ↦
          (1 / 2 : ℂ) * (1 + mFourier (-(k + k)) x)) volume :=
        ((integrable_const (1 : ℂ)).add hint2).const_mul (1 / 2 : ℂ)
      rw [integral_add hint1 hint3, h_int_neg_vol, zero_add,
        integral_const_mul (1 / 2 : ℂ) (fun x : UnitAddTorus ι ↦ (1 : ℂ) + mFourier (-(k + k)) x),
        integral_add (integrable_const (1 : ℂ)) hint2, integral_const, probReal_univ, one_smul]
      have h2k_ne : -(k + k) ≠ 0 := by
        intro h0
        apply hk_ne
        ext i
        have hi := congr_fun h0 i
        change -(k i + k i) = 0 at hi
        change k i = 0
        omega
      have h_int_2k : ∫ x, mFourier (-(k + k)) x = 0 := by
        rw [TauCeti.UnitAddTorus.integral_mFourier]
        simp only [h2k_ne, ↓reduceIte]
      rw [h_int_2k, add_zero, mul_one]
    have hcontra : (1 / 2 : ℂ) = 0 := by
      rw [← h_int_neg_μ, hμ_eq_vol, h_int_neg_vol]
    norm_num at hcontra
  · intro hτ
    refine ⟨volume, ⟨inferInstance, measurePreserving_linearFlow τ⟩, ?_⟩
    rintro μ ⟨hprob, hinv⟩
    exact eq_volume_of_forall_measurePreserving_linearFlow hτ hinv

end ErgodicTheory

end UnitAddTorus
