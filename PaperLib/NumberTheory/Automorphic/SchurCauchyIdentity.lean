/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.NumberTheory.Automorphic.DominantWhittakerPolynomial
public import PaperLib.NumberTheory.Automorphic.DominantCauchySeries
public import PaperLib.NumberTheory.Automorphic.AnalyticRankinEuler
public import PaperLib.NumberTheory.Automorphic.IwasawaTorusMeasure

@[expose] public section

/-!
# The Schur–Cauchy Identity and Unramified Rankin–Selberg $L$-Factors

This module completes the end-to-end unramified local Rankin–Selberg theory of Jacquet,
Piatetski-Shapiro, and Shalika (1983), connecting the group-level spherical Whittaker function
`Automorphic.DominantWhittaker.sphericalWhittakerGL` on $\mathrm{GL}_n(K)$ and the exact
Iwasawa torus Haar measure weights of `Automorphic.IwasawaTorus` to both the formal
power-series and complex-analytic Schur–Cauchy evaluations of the local tensor-product
$L$-factor
$$L(s, \pi_\alpha \times \pi_\beta)
  = \prod_{i, j} (1 - \alpha_i \beta_j q_K^{-s})^{-1}
  = \det\bigl(I - (\alpha \otimes \beta) q_K^{-s}\bigr)^{-1}.$$

## Main Definitions

* `Automorphic.SchurCauchy.localFieldCard` and `Automorphic.SchurCauchy.localFieldQHalf`:
  the residue-field cardinality $q_K = \#\kappa_K \ge 2$ of a non-Archimedean local field $K$
  and its positive square root unit $q_K^{1/2} \in \mathbb{C}^\times$.
* `Automorphic.SchurCauchy.natCastDominantEmbed`: natural-cast inclusion of effective dominant
  coweights `{f : Fin m → ℕ // Antitone f}` into the full integer coweight lattice `Fin m → ℤ`.
* `Automorphic.SchurCauchy.whittakerCauchySeries` and
  `Automorphic.SchurCauchy.mirabolicWhittakerSeries`: formal $R[[X]]$ generating series built
  from torus Whittaker values and Iwasawa modular weights in the equal-rank
  $\mathrm{GL}_n \times \mathrm{GL}_n$ and mirabolic $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$
  regimes.
* `Automorphic.SchurCauchy.jpssEqualRankIntegrand` and
  `Automorphic.SchurCauchy.jpssMirabolicIntegrand`: full-lattice analytic JPSS torus integrands
  on $\mathbb{Z}^{n+1}$ and $\mathbb{Z}^n$ built directly from `sphericalWhittakerGL`,
  `bottomRowSchwartz`, `mirabolicEmbed`, `borelModulusReal`, and `coweightDetNorm`.

## Main Theorems

* `Automorphic.SchurCauchy.borelHalfModulus_localFieldQHalf_eq`: exact identity between the
  algebraic Borel half-modulus at `localFieldQHalf K` and the real Haar half-modulus
  `IwasawaTorus.borelHalfModulusReal`.
* `Automorphic.SchurCauchy.whittakerCauchySeries_eq_rankinSelbergEuler`,
  `Automorphic.SchurCauchy.mirabolicWhittakerSeries_eq_rankinSelbergEuler`,
  `Automorphic.SchurCauchy.dualCauchy_partition_eq_euler`, and
  `Automorphic.SchurCauchy.one_sub_central_mul_whittakerCauchySeries_gl2`: formal ring-level
  unfolding and central-character stripping identities.
* `Automorphic.SchurCauchy.hasSum_jpssEqualRankIntegrand` and
  `Automorphic.SchurCauchy.hasSum_jpssMirabolicIntegrand`: unconditional `HasSum` / `tsum`
  convergence over the **entire untruncated integer coweight lattice** $\mathbb{Z}^m$ to
  `AnalyticRankin.localRankinLFactor`, with tempered ($\mathrm{Re}(s) > 0$), unitary
  Jacquet–Shalika ($\mathrm{Re}(s) \ge 1$), and contragredient self-dual positivity
  specializations.
* Sharpness counterexamples (`σ ≠ 1/2`, boundary pole at $s = 0$, multi-row necessity on
  $\mathrm{GL}_2 \times \mathrm{GL}_2$) and explicit $\mathbb{Q}_2$ evaluations (`16/9` and
  `64/75`).

## References

* [H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin-Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464]
* [W. Casselman and J. Shalika, *The unramified principal series of p-adic groups II:
  The Whittaker function*, Compos. Math. 41 (1980), 207–231]
-/

namespace Automorphic.SchurCauchy

open scoped BigOperators ValuativeRel MatrixGroups

/-! ### 1. Local-Field Half-Modulus Bridge and Effective Coweight Embedding -/

section LocalFieldBridge

/-- Residue-field cardinality $q_K = \#\kappa_K$ of a non-Archimedean local field $K$
(`\label{def:sc-local-field-qhalf}`). -/
noncomputable def localFieldCard (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ℕ :=
  Nat.card 𝓀[K]

/-- Every non-Archimedean local field has residue-field cardinality $q_K \ge 2$
(`\label{lem:sc-half-modulus-bridge}`). -/
theorem two_le_localFieldCard (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    2 ≤ localFieldCard K := by
  have hlt : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  unfold localFieldCard
  omega

/-- Strict real positivity $0 < (q_K : \mathbb{R})$ (`\label{lem:sc-half-modulus-bridge}`). -/
theorem localFieldCard_pos_real (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (0 : ℝ) < (localFieldCard K : ℝ) := by
  have h2 := two_le_localFieldCard K
  exact_mod_cast (by omega : 0 < localFieldCard K)

/-- Positive square root $q_K^{1/2} = \sqrt{q_K} \in \mathbb{C}^\times$ of the residue-field
cardinality (`\label{def:sc-local-field-qhalf}`). -/
noncomputable def localFieldQHalf (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ℂˣ :=
  Units.mk0 (((Real.sqrt (localFieldCard K : ℝ) : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (localFieldCard_pos_real K)).ne')

/-- Squaring `localFieldQHalf K` recovers $(q_K : \mathbb{C})$
(`\label{lem:sc-half-modulus-bridge}`). -/
@[scoped simp]
theorem coe_localFieldQHalf_sq (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ((localFieldQHalf K : ℂ) ^ 2) = (localFieldCard K : ℂ) := by
  rw [localFieldQHalf, Units.val_mk0, ← Complex.ofReal_pow,
    Real.sq_sqrt (localFieldCard_pos_real K).le, Complex.ofReal_natCast]

/-- **Algebraic–Analytic Borel Half-Modulus Bridge**: on any non-Archimedean local field $K$
and integer coweight $\mu \in \mathbb{Z}^n$, `PadicIwasawa.borelHalfModulus (localFieldQHalf K) μ`
coincides with `IwasawaTorus.borelHalfModulusReal (localFieldCard K) μ` in $\mathbb{C}$
(`\label{lem:sc-half-modulus-bridge}`). -/
theorem borelHalfModulus_localFieldQHalf_eq (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} (μ : Fin n → ℤ) :
    (PadicIwasawa.borelHalfModulus (localFieldQHalf K) μ : ℂ) =
      (IwasawaTorus.borelHalfModulusReal (localFieldCard K : ℝ) μ : ℂ) := by
  have hq : (0 : ℝ) < (localFieldCard K : ℝ) := localFieldCard_pos_real K
  have hpair : ∑ i : Fin n, PadicIwasawa.weylTwoRhoWeight n i * μ i =
      IwasawaTorus.twoRhoPairing n μ := by
    rw [IwasawaTorus.twoRhoPairing_def]
    rfl
  rw [PadicIwasawa.borelHalfModulus_def, Units.val_zpow_eq_zpow_val, localFieldQHalf,
    Units.val_mk0, hpair, ← Complex.ofReal_zpow, IwasawaTorus.borelHalfModulusReal_def]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring

/-- Natural-cast embedding of effective dominant coweights `{f : Fin m → ℕ // Antitone f}` into
the full integer coweight lattice `Fin m → ℤ` (`\label{def:sc-local-field-qhalf}`). -/
def natCastDominantEmbed (m : ℕ) (f : {f : Fin m → ℕ // Antitone f}) : Fin m → ℤ :=
  fun i => (f.1 i : ℤ)

/-- Coordinate evaluation of `natCastDominantEmbed`. -/
@[simp]
theorem natCastDominantEmbed_apply (m : ℕ) (f : {f : Fin m → ℕ // Antitone f}) (i : Fin m) :
    natCastDominantEmbed m f i = (f.1 i : ℤ) :=
  rfl

/-- `natCastDominantEmbed` is injective (`\label{lem:sc-half-modulus-bridge}`). -/
theorem injective_natCastDominantEmbed (m : ℕ) :
    Function.Injective (natCastDominantEmbed m) := by
  intro f₁ f₂ h
  apply Subtype.ext
  funext i
  exact Int.ofNat.inj (congrFun h i)

/-- The image of `natCastDominantEmbed m` is precisely the effective dominant cone
`Antitone μ ∧ ∀ i, 0 ≤ μ i` (`\label{lem:sc-half-modulus-bridge}`). -/
theorem mem_range_natCastDominantEmbed_iff {m : ℕ} {μ : Fin m → ℤ} :
    μ ∈ Set.range (natCastDominantEmbed m) ↔ Antitone μ ∧ ∀ i : Fin m, 0 ≤ μ i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun _ _ hij => Int.ofNat_le.mpr (f.2 hij), fun i => Int.natCast_nonneg (f.1 i)⟩
  · rintro ⟨hanti, hnonneg⟩
    let l : Fin m → ℕ := fun i => (μ i).toNat
    have hl_eq : natCastDominantEmbed m ⟨l, fun i j hij => by
        have h := hanti hij
        have hi := hnonneg i
        have hj := hnonneg j
        dsimp only [l]
        omega⟩ = μ := by
      funext i
      exact Int.toNat_of_nonneg (hnonneg i)
    exact ⟨_, hl_eq⟩

/-- Complex power law $(q : \mathbb{C})^{-s \cdot d} = ((q : \mathbb{C})^{-s})^d$ for $q > 0$ and
$d \in \mathbb{N}$ (`\label{lem:sc-half-modulus-bridge}`). -/
theorem natCast_cpow_neg_mul_sum {q : ℕ} (hq : 0 < q) (s : ℂ) (d : ℕ) :
    (q : ℂ) ^ (-s * (d : ℤ)) = ((q : ℂ) ^ (-s)) ^ d := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem ofRowLensFin_snoc_zero {n : ℕ} (l : Fin n → ℕ) (hl : Antitone l)
    (hsnoc : Antitone (Fin.snoc l 0)) :
    YoungDiagram.ofRowLensFin (Fin.snoc l 0) hsnoc = YoungDiagram.ofRowLensFin l hl := by
  refine YoungDiagram.rowLen_injective (funext fun j => ?_)
  by_cases hj : j < n
  · have hj1 : j < n + 1 := Nat.lt_succ_of_lt hj
    have h1 := YoungDiagram.rowLen_ofRowLensFin (Fin.snoc l 0) hsnoc ⟨j, hj1⟩
    have h2 := YoungDiagram.rowLen_ofRowLensFin l hl ⟨j, hj⟩
    have hcs : (⟨j, hj1⟩ : Fin (n + 1)) = (⟨j, hj⟩ : Fin n).castSucc := rfl
    change (YoungDiagram.ofRowLensFin (Fin.snoc l 0) hsnoc).rowLen (⟨j, hj1⟩ : Fin (n + 1)).1 =
      (YoungDiagram.ofRowLensFin l hl).rowLen (⟨j, hj⟩ : Fin n).1
    rw [h1, h2, hcs, Fin.snoc_castSucc]
  · by_cases hjn : j = n
    · subst hjn
      have h1 := YoungDiagram.rowLen_ofRowLensFin (Fin.snoc l 0) hsnoc (Fin.last j)
      change (YoungDiagram.ofRowLensFin (Fin.snoc l 0) hsnoc).rowLen (Fin.last j).1 = _
      rw [h1, Fin.snoc_last, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le l hl le_rfl]
    · have hj_ge1 : n + 1 ≤ j := by omega
      have hj_ge0 : n ≤ j := by omega
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (Fin.snoc l 0) hsnoc hj_ge1,
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le l hl hj_ge0]

end LocalFieldBridge

/-! ### 2. Formal Power-Series Rankin–Selberg Unfolding over Commutative Rings -/

section FormalUnfolding

/-- Formal equal-rank $\mathrm{GL}_n \times \mathrm{GL}_n$ Whittaker generating series in $R[[X]]$
weighted by the inverse Borel modulus $\delta_{B_n}(c)^{-1}$
(`\label{def:sc-formal-whittaker-series}`). -/
noncomputable def whittakerCauchySeries {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α β : Fin n → Rˣ) : PowerSeries R :=
  PowerSeries.mk fun d =>
    ∑ c ∈ DominantCauchy.dominantCoweightsOfDeg n d,
      ((((PadicIwasawa.borelHalfModulus qSqrt (fun i => (c i : ℤ))) ^ 2)⁻¹ : Rˣ) : R) *
        DominantWhittaker.coweightWhittakerVal qSqrt α (fun i => (c i : ℤ)) *
        DominantWhittaker.coweightWhittakerVal qSqrt β (fun i => (c i : ℤ))

/-- Constant term of `whittakerCauchySeries` equals $1$. -/
@[scoped simp]
theorem constantCoeff_whittakerCauchySeries {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α β : Fin n → Rˣ) :
    PowerSeries.constantCoeff (whittakerCauchySeries qSqrt α β) = 1 := by
  rw [whittakerCauchySeries, PowerSeries.constantCoeff_mk,
    DominantCauchy.dominantCoweightsOfDeg_zero_right, Finset.sum_singleton]
  have h0 : (fun i : Fin n => ((0 : Fin n → ℕ) i : ℤ)) = 0 := rfl
  rw [h0, PadicIwasawa.borelHalfModulus_zero, one_pow, inv_one, Units.val_one, one_mul,
    DominantWhittaker.coweightWhittakerVal_zero, DominantWhittaker.coweightWhittakerVal_zero,
    mul_one]

/-- Formal mirabolic $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ Whittaker generating series in
$R[[X]]$ weighted by $\delta_{B_n}(c)^{-1}\,(q^{1/2})^{|c|}$
(`\label{def:sc-formal-whittaker-series}`). -/
noncomputable def mirabolicWhittakerSeries {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (β : Fin n → Rˣ) : PowerSeries R :=
  PowerSeries.mk fun d =>
    ∑ c ∈ DominantCauchy.dominantCoweightsOfDeg n d,
      ((((PadicIwasawa.borelHalfModulus qSqrt (fun i => (c i : ℤ))) ^ 2)⁻¹ : Rˣ) : R) *
        ((qSqrt ^ (∑ i : Fin n, (c i : ℤ)) : Rˣ) : R) *
        DominantWhittaker.coweightWhittakerVal qSqrt α (Fin.snoc (fun i => (c i : ℤ)) 0) *
        DominantWhittaker.coweightWhittakerVal qSqrt β (fun i => (c i : ℤ))

/-- Constant term of `mirabolicWhittakerSeries` equals $1$. -/
@[scoped simp]
theorem constantCoeff_mirabolicWhittakerSeries {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (β : Fin n → Rˣ) :
    PowerSeries.constantCoeff (mirabolicWhittakerSeries qSqrt α β) = 1 := by
  rw [mirabolicWhittakerSeries, PowerSeries.constantCoeff_mk,
    DominantCauchy.dominantCoweightsOfDeg_zero_right, Finset.sum_singleton]
  have h0 : (fun i : Fin n => ((0 : Fin n → ℕ) i : ℤ)) = 0 := rfl
  have hsnoc0 : Fin.snoc (α := fun _ => ℤ) (0 : Fin n → ℤ) (0 : ℤ) = 0 := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hsum0 : Finset.univ.sum (0 : Fin n → ℤ) = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [h0, hsnoc0, PadicIwasawa.borelHalfModulus_zero, one_pow, inv_one, Units.val_one, one_mul,
    hsum0, zpow_zero, Units.val_one, one_mul,
    DominantWhittaker.coweightWhittakerVal_zero, DominantWhittaker.coweightWhittakerVal_zero,
    mul_one]

/-- **Formal Equal-Rank JPSS Cauchy Identity**: over any commutative ring $R$,
`whittakerCauchySeries qSqrt α β` equals `DominantCauchy.rankinSelbergEuler`
(`\label{thm:sc-formal-cauchy-unfolding}`). -/
theorem whittakerCauchySeries_eq_rankinSelbergEuler {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α β : Fin n → Rˣ) :
    whittakerCauchySeries qSqrt α β =
      DominantCauchy.rankinSelbergEuler (fun i => (α i : R)) (fun j => (β j : R)) := by
  rw [← DominantCauchy.dominantCauchy_eq_rankinSelbergEuler]
  ext d
  rw [whittakerCauchySeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hanti : Antitone c := (DominantCauchy.mem_dominantCoweightsOfDeg_iff.mp hc).1
  set b : Rˣ := PadicIwasawa.borelHalfModulus qSqrt (fun i => (c i : ℤ))
  have hcan : (((b ^ 2)⁻¹ : Rˣ) : R) * (b : R) * (b : R) = 1 := by
    have hu : (b ^ 2)⁻¹ * (b * b) = 1 := by
      rw [← sq, inv_mul_cancel]
    have hv := congrArg (Units.val : Rˣ → R) hu
    simpa only [Units.val_mul, Units.val_one, mul_assoc] using hv
  rw [DominantWhittaker.coweightWhittakerVal_natCast qSqrt α c hanti,
    DominantWhittaker.coweightWhittakerVal_natCast qSqrt β c hanti,
    ← DominantCauchy.coweightSchurEval_of_antitone hanti,
    ← DominantCauchy.coweightSchurEval_of_antitone hanti]
  calc
    (((b ^ 2)⁻¹ : Rˣ) : R) *
        ((b : R) * DominantCauchy.coweightSchurEval c (fun i => (α i : R))) *
        ((b : R) * DominantCauchy.coweightSchurEval c (fun j => (β j : R)))
        = ((((b ^ 2)⁻¹ : Rˣ) : R) * (b : R) * (b : R)) *
            (DominantCauchy.coweightSchurEval c (fun i => (α i : R)) *
              DominantCauchy.coweightSchurEval c (fun j => (β j : R))) := by ring
    _ = DominantCauchy.coweightSchurEval c (fun i => (α i : R)) *
          DominantCauchy.coweightSchurEval c (fun j => (β j : R)) := by rw [hcan, one_mul]

/-- Multiplying `whittakerCauchySeries` by `rankinSelbergInvEuler` yields $1$ in $R[[X]]$
(`\label{thm:sc-formal-cauchy-unfolding}`). -/
theorem whittakerCauchySeries_mul_invEuler {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α β : Fin n → Rˣ) :
    whittakerCauchySeries qSqrt α β *
        DominantCauchy.rankinSelbergInvEuler (fun i => (α i : R)) (fun j => (β j : R)) = 1 := by
  rw [whittakerCauchySeries_eq_rankinSelbergEuler, DominantCauchy.rankinSelbergEuler_mul_invEuler]

/-- **Formal Mirabolic $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ JPSS Cauchy Identity**: over any
commutative ring $R$, `mirabolicWhittakerSeries qSqrt α β` equals the rectangular Euler series
`DominantCauchy.rankinSelbergEuler` (`\label{thm:sc-formal-cauchy-unfolding}`). -/
theorem mirabolicWhittakerSeries_eq_rankinSelbergEuler {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (β : Fin n → Rˣ) :
    mirabolicWhittakerSeries qSqrt α β =
      DominantCauchy.rankinSelbergEuler (fun i => (α i : R)) (fun j => (β j : R)) := by
  rw [← DominantCauchy.mirabolicDominantCauchy_eq_rankinSelbergEuler]
  ext d
  rw [mirabolicWhittakerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hanti : Antitone c := (DominantCauchy.mem_dominantCoweightsOfDeg_iff.mp hc).1
  have hsnoc_z : Antitone (Fin.snoc (fun i : Fin n => (c i : ℤ)) 0) :=
    WhittakerSupport.antitone_snoc_zero_iff.mpr
      ⟨fun _ _ hij => Int.ofNat_le.mpr (hanti hij), fun i => Int.natCast_nonneg (c i)⟩
  have hcast : Fin.snoc (fun i : Fin n => (c i : ℤ)) 0 =
      fun j => ((Fin.snoc (α := fun _ => ℕ) c 0 j : ℕ) : ℤ) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hsnoc : Antitone (Fin.snoc c 0) := fun i j hij => by
    have hz := hsnoc_z hij
    rw [hcast] at hz
    exact Int.ofNat_le.mp hz
  set b : Rˣ := PadicIwasawa.borelHalfModulus qSqrt (fun i => (c i : ℤ))
  set w : Rˣ := qSqrt ^ (∑ i : Fin n, (c i : ℤ))
  have hmod_snoc : PadicIwasawa.borelHalfModulus qSqrt
      (fun j => ((Fin.snoc (α := fun _ => ℕ) c 0 j : ℕ) : ℤ)) = b * w⁻¹ := by
    rw [← hcast, PadicIwasawa.borelHalfModulus_snoc_zero, zpow_neg]
  have hcan : (((b ^ 2)⁻¹ : Rˣ) : R) * (w : R) * ((b * w⁻¹ : Rˣ) : R) * (b : R) = 1 := by
    have hu' : (b ^ 2)⁻¹ * w * (b * w⁻¹) * b = 1 := by
      calc
        (b ^ 2)⁻¹ * w * (b * w⁻¹) * b = (b * b)⁻¹ * (b * b) * (w * w⁻¹) := by
          rw [sq]
          ac_rfl
        _ = 1 := by simp
    have hv := congrArg (Units.val : Rˣ → R) hu'
    simpa only [Units.val_mul, Units.val_one, mul_assoc] using hv
  rw [hcast, DominantWhittaker.coweightWhittakerVal_natCast qSqrt α (Fin.snoc c 0) hsnoc,
    DominantWhittaker.coweightWhittakerVal_natCast qSqrt β c hanti, hmod_snoc,
    ← DominantCauchy.coweightSchurEval_of_antitone hsnoc,
    ← DominantCauchy.coweightSchurEval_of_antitone hanti]
  calc
    (((b ^ 2)⁻¹ : Rˣ) : R) * (w : R) *
        (((b * w⁻¹ : Rˣ) : R) *
          DominantCauchy.coweightSchurEval (Fin.snoc c 0) (fun i => (α i : R))) *
        ((b : R) * DominantCauchy.coweightSchurEval c (fun j => (β j : R)))
        = ((((b ^ 2)⁻¹ : Rˣ) : R) * (w : R) * ((b * w⁻¹ : Rˣ) : R) * (b : R)) *
            (DominantCauchy.coweightSchurEval (Fin.snoc c 0) (fun i => (α i : R)) *
              DominantCauchy.coweightSchurEval c (fun j => (β j : R))) := by ring
    _ = DominantCauchy.coweightSchurEval (Fin.snoc c 0) (fun i => (α i : R)) *
          DominantCauchy.coweightSchurEval c (fun j => (β j : R)) := by rw [hcan, one_mul]

/-- Multiplying `mirabolicWhittakerSeries` by `rankinSelbergInvEuler` yields $1$ in $R[[X]]$
(`\label{thm:sc-formal-cauchy-unfolding}`). -/
theorem mirabolicWhittakerSeries_mul_invEuler {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (β : Fin n → Rˣ) :
    mirabolicWhittakerSeries qSqrt α β *
        DominantCauchy.rankinSelbergInvEuler (fun i => (α i : R)) (fun j => (β j : R)) = 1 := by
  rw [mirabolicWhittakerSeries_eq_rankinSelbergEuler,
    DominantCauchy.rankinSelbergEuler_mul_invEuler]

/-- **Formal Dual Cauchy Identity & Degree Cutoff**: summing $s_\mu(\alpha) s_{\mu'}(\beta)$ over
partitions $\mu \vdash d$ gives `DominantCauchy.dualCauchyEuler α β`, vanishing for $d > nm$
(`\label{thm:sc-formal-cauchy-unfolding}`). -/
theorem dualCauchy_partition_eq_euler {R : Type*} [CommRing R] {n m : ℕ}
    (α : Fin n → R) (β : Fin m → R) :
    PowerSeries.mk (fun d => ∑ μ : d.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ.conjugate)) =
      DominantCauchy.dualCauchyEuler α β ∧
      ∀ d : ℕ, n * m < d → (DominantCauchy.dualCauchyEuler α β).coeff d = 0 :=
  ⟨DominantCauchy.mk_sum_schurPoly_mul_conjugate_eq_dualCauchyEuler α β,
    fun _ hd => DominantCauchy.coeff_dualCauchyEuler_eq_zero_of_mul_lt hd α β⟩

/-- **Classical $\mathrm{GL}_2 \times \mathrm{GL}_2$ Central-Factor Ramanujan Identity** on
`whittakerCauchySeries` (`\label{thm:sc-formal-cauchy-unfolding}`). -/
theorem one_sub_central_mul_whittakerCauchySeries_gl2 {R : Type*} [CommRing R]
    (qSqrt : Rˣ) (α β : Fin 2 → Rˣ) :
    (1 - PowerSeries.C ((α 0 : R) * (α 1 : R) * (β 0 : R) * (β 1 : R)) * PowerSeries.X ^ 2) *
        whittakerCauchySeries qSqrt α β =
      PowerSeries.mk (fun d =>
        DominantCauchy.coweightSchurEval ![d, 0] (fun i => (α i : R)) *
          DominantCauchy.coweightSchurEval ![d, 0] (fun j => (β j : R))) := by
  rw [whittakerCauchySeries_eq_rankinSelbergEuler,
    ← DominantCauchy.dominantCauchy_eq_rankinSelbergEuler]
  exact DominantCauchy.one_sub_central_mul_gl2_dominantCauchy
    (fun i => (α i : R)) (fun j => (β j : R))

end FormalUnfolding

/-! ### 3. Analytic Unramified JPSS Local Zeta Integrals over $\mathbb{Z}^m$ -/

section AnalyticJPSSUnfolding

/-- **Full-Lattice Equal-Rank JPSS Torus Integrand** on $\mathrm{GL}_{n+1}(K) \times
\mathrm{GL}_{n+1}(K)$ at an arbitrary integer coweight $\mu \in \mathbb{Z}^{n+1}$
(`\label{def:sc-jpss-lattice-integrands}`). -/
noncomputable def jpssEqualRankIntegrand {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (ϖ : Kˣ) (ψ₁ ψ₂ : Multiplicative K →* ℂˣ)
    (α β : Fin (n + 1) → ℂˣ) (s : ℂ) (μ : Fin (n + 1) → ℤ) : ℂ :=
  DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
      (PadicIwasawa.coweightDiag ϖ μ) *
    DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
      (PadicIwasawa.coweightDiag ϖ μ) *
    PadicIwasawa.bottomRowSchwartz ℂ (PadicIwasawa.coweightDiag ϖ μ) *
    (IwasawaTorus.borelModulusReal (localFieldCard K : ℝ) μ : ℂ)⁻¹ *
    (IwasawaTorus.coweightDetNorm (localFieldCard K : ℝ) μ : ℂ) ^ s

/-- **Full-Lattice Codimension-One Mirabolic JPSS Torus Integrand** on
$\mathrm{GL}_{n+1}(K) \times \mathrm{GL}_n(K)$ at an arbitrary integer coweight
$\mu \in \mathbb{Z}^n$ (`\label{def:sc-jpss-lattice-integrands}`). -/
noncomputable def jpssMirabolicIntegrand {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (ϖ : Kˣ) (ψ₁ ψ₂ : Multiplicative K →* ℂˣ)
    (α : Fin (n + 1) → ℂˣ) (β : Fin n → ℂˣ) (s : ℂ) (μ : Fin n → ℤ) : ℂ :=
  DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
      (WhittakerSupport.mirabolicEmbed K n (PadicIwasawa.coweightDiag ϖ μ)) *
    DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
      (PadicIwasawa.coweightDiag ϖ μ) *
    (IwasawaTorus.borelModulusReal (localFieldCard K : ℝ) μ : ℂ)⁻¹ *
    (IwasawaTorus.coweightDetNorm (localFieldCard K : ℝ) μ : ℂ) ^ (s - 1 / 2)

/-- Vanishing of `jpssEqualRankIntegrand` outside the effective dominant cone
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem jpssEqualRankIntegrand_of_not_effective {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ : Multiplicative K →* ℂˣ} (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (ψ₂ : Multiplicative K →* ℂˣ) (α β : Fin (n + 1) → ℂˣ) (s : ℂ)
    {μ : Fin (n + 1) → ℤ} (hμ : ¬ (Antitone μ ∧ ∀ i : Fin (n + 1), 0 ≤ μ i)) :
    jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s μ = 0 := by
  have hvan := DominantWhittaker.sphericalWhittakerGL_mul_bottomRowSchwartz_of_not_effective
    hϖ hψ₁ (localFieldQHalf K) α hμ
  unfold jpssEqualRankIntegrand
  calc
    DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
        (PadicIwasawa.coweightDiag ϖ μ) *
        DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
          (PadicIwasawa.coweightDiag ϖ μ) *
        PadicIwasawa.bottomRowSchwartz ℂ (PadicIwasawa.coweightDiag ϖ μ) *
        (IwasawaTorus.borelModulusReal (localFieldCard K : ℝ) μ : ℂ)⁻¹ *
        (IwasawaTorus.coweightDetNorm (localFieldCard K : ℝ) μ : ℂ) ^ s
        = (DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
            (PadicIwasawa.coweightDiag ϖ μ) *
            PadicIwasawa.bottomRowSchwartz ℂ (PadicIwasawa.coweightDiag ϖ μ)) *
            DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
              (PadicIwasawa.coweightDiag ϖ μ) *
            (IwasawaTorus.borelModulusReal (localFieldCard K : ℝ) μ : ℂ)⁻¹ *
            (IwasawaTorus.coweightDetNorm (localFieldCard K : ℝ) μ : ℂ) ^ s := by ring
    _ = 0 := by
          rw [hvan]
          ring

/-- Exact Schur evaluation and Iwasawa modular cancellation for `jpssEqualRankIntegrand` on
effective dominant coweights `f : {f : Fin (n + 1) → ℕ // Antitone f}`
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem jpssEqualRankIntegrand_natCast {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    (α β : Fin (n + 1) → ℂˣ) (s : ℂ)
    (f : {f : Fin (n + 1) → ℕ // Antitone f}) :
    jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s (natCastDominantEmbed (n + 1) f) =
      AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) *
        AnalyticRankin.coweightSchurComplex f.1 (fun j => (β j : ℂ)) *
        ((localFieldCard K : ℂ) ^ (-s)) ^ (∑ i : Fin (n + 1), f.1 i) := by
  let μ : Fin (n + 1) → ℤ := fun i => (f.1 i : ℤ)
  change jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s μ = _
  have hq : (0 : ℝ) < (localFieldCard K : ℝ) := localFieldCard_pos_real K
  have hq_nat : 0 < localFieldCard K := by
    have h2 := two_le_localFieldCard K
    omega
  have h1 := DominantWhittaker.sphericalWhittakerGL_mul_bottomRowSchwartz_eq_schur
    hϖ hψ₁ (localFieldQHalf K) α f.1 f.2
  have h2 := DominantWhittaker.sphericalWhittakerGL_coweightDiag_natCast
    hϖ hψ₂ (localFieldQHalf K) β f.1 f.2
  change DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
      (PadicIwasawa.coweightDiag ϖ μ) *
      PadicIwasawa.bottomRowSchwartz ℂ (PadicIwasawa.coweightDiag ϖ μ) =
    (PadicIwasawa.borelHalfModulus (localFieldQHalf K) μ : ℂ) * _ at h1
  change DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
      (PadicIwasawa.coweightDiag ϖ μ) =
    (PadicIwasawa.borelHalfModulus (localFieldQHalf K) μ : ℂ) * _ at h2
  rw [borelHalfModulus_localFieldQHalf_eq K μ,
    ← AnalyticRankin.coweightSchurComplex_of_antitone f.2] at h1 h2
  have hrearr :
      jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s μ =
        ((DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
            (PadicIwasawa.coweightDiag ϖ μ) *
            PadicIwasawa.bottomRowSchwartz ℂ (PadicIwasawa.coweightDiag ϖ μ)) *
          DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
            (PadicIwasawa.coweightDiag ϖ μ)) *
          (IwasawaTorus.borelModulusReal (localFieldCard K : ℝ) μ : ℂ)⁻¹ *
          (IwasawaTorus.coweightDetNorm (localFieldCard K : ℝ) μ : ℂ) ^ s := by
    unfold jpssEqualRankIntegrand
    ring
  have hsum_cast : (∑ i : Fin (n + 1), μ i) = ((∑ i : Fin (n + 1), f.1 i : ℕ) : ℤ) := by
    simp [μ]
  rw [hrearr, h1, h2, IwasawaTorus.equalRank_torus_cancellation hq μ _ _ s,
    Complex.ofReal_natCast, hsum_cast, natCast_cpow_neg_mul_sum hq_nat s]

/-- **Unramified Equal-Rank JPSS Local Zeta Integral Evaluation (`HasSum` on $\mathbb{Z}^{n+1}$)**:
for $\|\alpha_i \beta_j q_K^{-s}\| < 1$, the full-lattice equal-rank JPSS integrand sums
unconditionally over $\mu \in \mathbb{Z}^{n+1}$ to `AnalyticRankin.localRankinLFactor`
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem hasSum_jpssEqualRankIntegrand {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α β : Fin (n + 1) → ℂˣ} {s : ℂ}
    (hconv : ∀ i j : Fin (n + 1),
      ‖(α i : ℂ) * (β j : ℂ) * (localFieldCard K : ℂ) ^ (-s)‖ < 1) :
    HasSum (jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s)
      (AnalyticRankin.localRankinLFactor (localFieldCard K)
        (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) s) := by
  refine ((injective_natCastDominantEmbed (n + 1)).hasSum_iff ?_).mp ?_
  · intro μ hμ
    rw [mem_range_natCastDominantEmbed_iff] at hμ
    exact jpssEqualRankIntegrand_of_not_effective hϖ hψ₁ ψ₂ α β s hμ
  · have hfun : (jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s ∘ natCastDominantEmbed (n + 1)) =
        fun f : {f : Fin (n + 1) → ℕ // Antitone f} =>
          AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) *
            AnalyticRankin.coweightSchurComplex f.1 (fun j => (β j : ℂ)) *
            ((localFieldCard K : ℂ) ^ (-s)) ^ (∑ i : Fin (n + 1), f.1 i) :=
      funext (jpssEqualRankIntegrand_natCast hϖ hψ₁ hψ₂ α β s)
    rw [hfun, AnalyticRankin.localRankinLFactor_def]
    exact AnalyticRankin.hasSum_coweight_schur_cauchy hconv

/-- `tsum` determinant form of `hasSum_jpssEqualRankIntegrand` over $\mathbb{Z}^{n+1}$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem tsum_jpssEqualRankIntegrand {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α β : Fin (n + 1) → ℂˣ} {s : ℂ}
    (hconv : ∀ i j : Fin (n + 1),
      ‖(α i : ℂ) * (β j : ℂ) * (localFieldCard K : ℂ) ^ (-s)‖ < 1) :
    (∑' μ : Fin (n + 1) → ℤ, jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s μ) =
      ((1 - ((localFieldCard K : ℂ) ^ (-s)) •
        AnalyticRankin.satakeTensorDiag (fun i => (α i : ℂ)) (fun j => (β j : ℂ))).det)⁻¹ := by
  rw [(hasSum_jpssEqualRankIntegrand hϖ hψ₁ hψ₂ hconv).tsum_eq,
    AnalyticRankin.localRankinLFactor_def,
    ← AnalyticRankin.inv_det_one_sub_smul_satakeTensorDiag]

/-- Vanishing of `jpssMirabolicIntegrand` outside the effective dominant cone
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem jpssMirabolicIntegrand_of_not_effective {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ : Multiplicative K →* ℂˣ} (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (ψ₂ : Multiplicative K →* ℂˣ) (α : Fin (n + 1) → ℂˣ) (β : Fin n → ℂˣ) (s : ℂ)
    {μ : Fin n → ℤ} (hμ : ¬ (Antitone μ ∧ ∀ i : Fin n, 0 ≤ μ i)) :
    jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s μ = 0 := by
  have hvan := DominantWhittaker.sphericalWhittakerGL_mirabolicEmbed_of_not_effective
    hϖ hψ₁ (localFieldQHalf K) α hμ
  unfold jpssMirabolicIntegrand
  rw [hvan]
  ring

/-- Exact Schur evaluation and codimension-one modular cancellation for `jpssMirabolicIntegrand`
on effective dominant coweights `f : {f : Fin n → ℕ // Antitone f}`
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem jpssMirabolicIntegrand_natCast {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    (α : Fin (n + 1) → ℂˣ) (β : Fin n → ℂˣ) (s : ℂ)
    (f : {f : Fin n → ℕ // Antitone f}) :
    jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s (natCastDominantEmbed n f) =
      AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) *
        AnalyticRankin.coweightSchurComplex f.1 (fun j => (β j : ℂ)) *
        ((localFieldCard K : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i) := by
  let μ : Fin n → ℤ := fun i => (f.1 i : ℤ)
  change jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s μ = _
  have hq : (0 : ℝ) < (localFieldCard K : ℝ) := localFieldCard_pos_real K
  have hq_nat : 0 < localFieldCard K := by
    have h2 := two_le_localFieldCard K
    omega
  have h1 : DominantWhittaker.sphericalWhittakerGL ϖ ψ₁ (localFieldQHalf K) α
      (WhittakerSupport.mirabolicEmbed K n (PadicIwasawa.coweightDiag ϖ μ)) =
      (IwasawaTorus.borelHalfModulusReal (localFieldCard K : ℝ)
        (IwasawaTorus.mirabolicCoweight μ) : ℂ) *
        AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) := by
    have hcast : Fin.snoc μ 0 =
        fun j => ((Fin.snoc (α := fun _ => ℕ) f.1 0 j : ℕ) : ℤ) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [μ]
      | cast i => simp [μ]
    have hsnoc_z : Antitone (Fin.snoc μ 0) :=
      WhittakerSupport.antitone_snoc_zero_iff.mpr
        ⟨fun _ _ hij => Int.ofNat_le.mpr (f.2 hij), fun i => Int.natCast_nonneg (f.1 i)⟩
    have hsnoc : Antitone (Fin.snoc f.1 0) := fun i j hij => by
      have hz := hsnoc_z hij
      rw [hcast] at hz
      exact Int.ofNat_le.mp hz
    rw [DominantWhittaker.sphericalWhittakerGL_mirabolicEmbed_coweightDiag hϖ hψ₁
      (localFieldQHalf K) α μ, hcast,
      DominantWhittaker.coweightWhittakerVal_natCast (localFieldQHalf K) α (Fin.snoc f.1 0) hsnoc,
      ← hcast, borelHalfModulus_localFieldQHalf_eq K (Fin.snoc μ 0),
      ← IwasawaTorus.mirabolicCoweight_def, ofRowLensFin_snoc_zero f.1 f.2 hsnoc,
      ← AnalyticRankin.coweightSchurComplex_of_antitone f.2]
  have h2 := DominantWhittaker.sphericalWhittakerGL_coweightDiag_natCast
    hϖ hψ₂ (localFieldQHalf K) β f.1 f.2
  change DominantWhittaker.sphericalWhittakerGL ϖ ψ₂ (localFieldQHalf K) β
      (PadicIwasawa.coweightDiag ϖ μ) =
    (PadicIwasawa.borelHalfModulus (localFieldQHalf K) μ : ℂ) * _ at h2
  rw [borelHalfModulus_localFieldQHalf_eq K μ,
    ← AnalyticRankin.coweightSchurComplex_of_antitone f.2] at h2
  have hsum_cast : (∑ i : Fin n, μ i) = ((∑ i : Fin n, f.1 i : ℕ) : ℤ) := by
    simp [μ]
  unfold jpssMirabolicIntegrand
  rw [h1, h2, IwasawaTorus.mirabolic_torus_cancellation hq μ _ _ s,
    Complex.ofReal_natCast, hsum_cast, natCast_cpow_neg_mul_sum hq_nat s]

/-- **Unramified Codimension-One Mirabolic JPSS Local Zeta Integral (`HasSum` on $\mathbb{Z}^n$)**:
for $\|\alpha_i \beta_j q_K^{-s}\| < 1$, the full-lattice mirabolic JPSS integrand sums
unconditionally over $\mu \in \mathbb{Z}^n$ to `AnalyticRankin.localRankinLFactor`
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem hasSum_jpssMirabolicIntegrand {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α : Fin (n + 1) → ℂˣ} {β : Fin n → ℂˣ} {s : ℂ}
    (hconv : ∀ (i : Fin (n + 1)) (j : Fin n),
      ‖(α i : ℂ) * (β j : ℂ) * (localFieldCard K : ℂ) ^ (-s)‖ < 1) :
    HasSum (jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s)
      (AnalyticRankin.localRankinLFactor (localFieldCard K)
        (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) s) := by
  refine ((injective_natCastDominantEmbed n).hasSum_iff ?_).mp ?_
  · intro μ hμ
    rw [mem_range_natCastDominantEmbed_iff] at hμ
    exact jpssMirabolicIntegrand_of_not_effective hϖ hψ₁ ψ₂ α β s hμ
  · have hfun : (jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s ∘ natCastDominantEmbed n) =
        fun f : {f : Fin n → ℕ // Antitone f} =>
          AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) *
            AnalyticRankin.coweightSchurComplex f.1 (fun j => (β j : ℂ)) *
            ((localFieldCard K : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i) :=
      funext (jpssMirabolicIntegrand_natCast hϖ hψ₁ hψ₂ α β s)
    rw [hfun, AnalyticRankin.localRankinLFactor_comm, AnalyticRankin.localRankinLFactor_def]
    have hswap : (fun f : {f : Fin n → ℕ // Antitone f} =>
        AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) *
          AnalyticRankin.coweightSchurComplex f.1 (fun j => (β j : ℂ)) *
          ((localFieldCard K : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i)) =
        fun f : {f : Fin n → ℕ // Antitone f} =>
          AnalyticRankin.coweightSchurComplex f.1 (fun j => (β j : ℂ)) *
            AnalyticRankin.coweightSchurComplex f.1 (fun i => (α i : ℂ)) *
            ((localFieldCard K : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i) := by
      funext f
      ring
    rw [hswap]
    refine AnalyticRankin.hasSum_coweight_schur_cauchy fun j i => ?_
    have hc := hconv i j
    rwa [mul_comm (β j : ℂ) (α i : ℂ)]

/-- `tsum` determinant form of `hasSum_jpssMirabolicIntegrand` over $\mathbb{Z}^n$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem tsum_jpssMirabolicIntegrand {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α : Fin (n + 1) → ℂˣ} {β : Fin n → ℂˣ} {s : ℂ}
    (hconv : ∀ (i : Fin (n + 1)) (j : Fin n),
      ‖(α i : ℂ) * (β j : ℂ) * (localFieldCard K : ℂ) ^ (-s)‖ < 1) :
    (∑' μ : Fin n → ℤ, jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s μ) =
      ((1 - ((localFieldCard K : ℂ) ^ (-s)) •
        AnalyticRankin.satakeTensorDiag (fun i => (α i : ℂ)) (fun j => (β j : ℂ))).det)⁻¹ := by
  rw [(hasSum_jpssMirabolicIntegrand hϖ hψ₁ hψ₂ hconv).tsum_eq,
    AnalyticRankin.localRankinLFactor_def,
    ← AnalyticRankin.inv_det_one_sub_smul_satakeTensorDiag]

/-- **Tempered Ramanujan Regime (Equal-Rank)**: when $\|\alpha_i\| = \|\beta_j\| = 1$,
`jpssEqualRankIntegrand` converges unconditionally on $\mathrm{Re}(s) > 0$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem hasSum_jpssEqualRank_tempered {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α β : Fin (n + 1) → ℂˣ}
    (hα : ∀ i : Fin (n + 1), ‖(α i : ℂ)‖ = 1)
    (hβ : ∀ j : Fin (n + 1), ‖(β j : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s)
      (AnalyticRankin.localRankinLFactor (localFieldCard K)
        (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) s) :=
  hasSum_jpssEqualRankIntegrand hϖ hψ₁ hψ₂
    (AnalyticRankin.norm_satake_prod_tempered_lt_one (two_le_localFieldCard K) hα hβ hs)

/-- **Tempered Ramanujan Regime (Mirabolic)**: when $\|\alpha_i\| = \|\beta_j\| = 1$,
`jpssMirabolicIntegrand` converges unconditionally on $\mathrm{Re}(s) > 0$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem hasSum_jpssMirabolic_tempered {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α : Fin (n + 1) → ℂˣ} {β : Fin n → ℂˣ}
    (hα : ∀ i : Fin (n + 1), ‖(α i : ℂ)‖ = 1)
    (hβ : ∀ j : Fin n, ‖(β j : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s)
      (AnalyticRankin.localRankinLFactor (localFieldCard K)
        (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) s) :=
  hasSum_jpssMirabolicIntegrand hϖ hψ₁ hψ₂
    (AnalyticRankin.norm_satake_prod_tempered_lt_one (two_le_localFieldCard K) hα hβ hs)

/-- **Unitary Jacquet–Shalika Regime (Equal-Rank)**: when $\|\alpha_i\|, \|\beta_j\| < \sqrt{q_K}$,
`jpssEqualRankIntegrand` converges unconditionally on $\mathrm{Re}(s) \ge 1$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem hasSum_jpssEqualRank_jacquetShalika {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α β : Fin (n + 1) → ℂˣ}
    (hα : ∀ i : Fin (n + 1), ‖(α i : ℂ)‖ < Real.sqrt (localFieldCard K))
    (hβ : ∀ j : Fin (n + 1), ‖(β j : ℂ)‖ < Real.sqrt (localFieldCard K))
    {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum (jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α β s)
      (AnalyticRankin.localRankinLFactor (localFieldCard K)
        (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) s) :=
  hasSum_jpssEqualRankIntegrand hϖ hψ₁ hψ₂
    (AnalyticRankin.norm_satake_prod_jacquetShalika_lt_one (two_le_localFieldCard K) hα hβ hs)

/-- **Unitary Jacquet–Shalika Regime (Mirabolic)**: when $\|\alpha_i\|, \|\beta_j\| < \sqrt{q_K}$,
`jpssMirabolicIntegrand` converges unconditionally on $\mathrm{Re}(s) \ge 1$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem hasSum_jpssMirabolic_jacquetShalika {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α : Fin (n + 1) → ℂˣ} {β : Fin n → ℂˣ}
    (hα : ∀ i : Fin (n + 1), ‖(α i : ℂ)‖ < Real.sqrt (localFieldCard K))
    (hβ : ∀ j : Fin n, ‖(β j : ℂ)‖ < Real.sqrt (localFieldCard K))
    {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum (jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β s)
      (AnalyticRankin.localRankinLFactor (localFieldCard K)
        (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) s) :=
  hasSum_jpssMirabolicIntegrand hϖ hψ₁ hψ₂
    (AnalyticRankin.norm_satake_prod_jacquetShalika_lt_one (two_le_localFieldCard K) hα hβ hs)

/-- **Contragredient Self-Dual Real Positivity on $\mathbb{Z}^{n+1}$**: for conjugate Satake
parameters $\beta_i = \overline{\alpha_i}$ under Jacquet–Shalika bounds and real $\sigma \ge 1$,
the full-lattice JPSS equal-rank sum is real with real part $\ge 1$
(`\label{thm:sc-jpss-analytic-unfolding}`). -/
theorem one_le_re_tsum_jpssEqualRank_selfDual {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1)
    {α : Fin (n + 1) → ℂˣ}
    (hα : ∀ i : Fin (n + 1), ‖(α i : ℂ)‖ < Real.sqrt (localFieldCard K))
    {σ : ℝ} (hσ : 1 ≤ σ) :
    let αBar : Fin (n + 1) → ℂˣ := fun i => Units.map (starRingEnd ℂ).toMonoidHom (α i)
    (∑' μ : Fin (n + 1) → ℤ, jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α αBar (σ : ℂ) μ).im = 0 ∧
      1 ≤ (∑' μ : Fin (n + 1) → ℤ, jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α αBar (σ : ℂ) μ).re := by
  dsimp only
  let αBar : Fin (n + 1) → ℂˣ := fun i => Units.map (starRingEnd ℂ).toMonoidHom (α i)
  have hαBar_coe : (fun i : Fin (n + 1) => (αBar i : ℂ)) = star (fun i => (α i : ℂ)) := rfl
  have hαBar_norm : ∀ j : Fin (n + 1), ‖(αBar j : ℂ)‖ < Real.sqrt (localFieldCard K) := fun j => by
    change ‖(starRingEnd ℂ) (α j : ℂ)‖ < _
    rw [RingHomIsometric.norm_map]
    exact hα j
  have htsum := (hasSum_jpssEqualRank_jacquetShalika hϖ hψ₁ hψ₂ hα hαBar_norm
    (s := (σ : ℂ)) (by simpa using hσ)).tsum_eq
  rw [htsum, hαBar_coe]
  exact ⟨AnalyticRankin.im_localRankinLFactor_star_eq_zero_of_jacquetShalika
      (two_le_localFieldCard K) hα hσ,
    AnalyticRankin.one_le_re_localRankinLFactor_star_of_jacquetShalika
      (two_le_localFieldCard K) hα hσ⟩

end AnalyticJPSSUnfolding

/-! ### 4. Sharpness Counterexamples and Concrete $2$-Adic Zeta Evaluations -/

section SharpnessAndPadicEvaluations

/-- **Sharpness (1) — Uniqueness of the Mirabolic $s - 1/2$ Shift**: on any non-Archimedean local
field $K$ and rank $n \ge 1$, replacing $|\det(\varpi^\mu)|_K^{s - 1/2}$ by
$|\det(\varpi^\mu)|_K^{s - \sigma}$ with $\sigma \ne 1/2$ fails to match $q_K^{-s|\mu|}$ at
$\mu = e_0$ (`\label{prop:sc-sharpness-and-padic}`). -/
theorem mirabolic_exponent_shift_sharpness (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) [NeZero n]
    (s : ℂ) {σ : ℝ} (hσ : σ ≠ 1 / 2) :
    (IwasawaTorus.borelHalfModulusReal (localFieldCard K : ℝ)
        (IwasawaTorus.mirabolicCoweight (Pi.single 0 1 : Fin n → ℤ)) : ℂ) *
      (IwasawaTorus.borelHalfModulusReal (localFieldCard K : ℝ)
        (Pi.single 0 1 : Fin n → ℤ) : ℂ) *
      (IwasawaTorus.borelModulusReal (localFieldCard K : ℝ)
        (Pi.single 0 1 : Fin n → ℤ) : ℂ)⁻¹ *
      (IwasawaTorus.coweightDetNorm (localFieldCard K : ℝ)
        (Pi.single 0 1 : Fin n → ℤ) : ℂ) ^ (s - (σ : ℂ)) ≠
      (localFieldCard K : ℂ) ^ (-s) := by
  have h1 : (1 : ℝ) < (localFieldCard K : ℝ) := by
    have h2 := two_le_localFieldCard K
    exact_mod_cast (by omega : 1 < localFieldCard K)
  have hw := IwasawaTorus.mirabolic_torus_weight_ne_of_ne_half (n := n) h1 s hσ
  rwa [IwasawaTorus.sum_pi_single_zero_one n, Int.cast_one, mul_one,
    Complex.ofReal_natCast] at hw

/-- **Sharpness (2) — Boundary Pole Divergence at $s = 0$**: for trivial Satake parameters
$\alpha = \beta = 1$ at $s = 0$, the full-lattice equal-rank JPSS integrand is not summable on
$\mathbb{Z}^{n+1}$ (`\label{prop:sc-sharpness-and-padic}`). -/
theorem jpss_boundary_pole_not_summable {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ₁ ψ₂ : Multiplicative K →* ℂˣ}
    (hψ₁ : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1)
    (hψ₂ : ∀ x ∈ 𝒪[K], ψ₂ (Multiplicative.ofAdd x) = 1) :
    ¬ Summable (jpssEqualRankIntegrand ϖ ψ₁ ψ₂
      (fun _ : Fin (n + 1) => (1 : ℂˣ)) (fun _ : Fin (n + 1) => (1 : ℂˣ)) 0) := by
  intro hsum
  have hdom := hsum.comp_injective (injective_natCastDominantEmbed (n + 1))
  have hfun : (jpssEqualRankIntegrand ϖ ψ₁ ψ₂
        (fun _ : Fin (n + 1) => (1 : ℂˣ)) (fun _ : Fin (n + 1) => (1 : ℂˣ)) 0 ∘
      natCastDominantEmbed (n + 1)) =
      fun f : {f : Fin (n + 1) → ℕ // Antitone f} =>
        AnalyticRankin.coweightSchurComplex f.1 (fun _ : Fin (n + 1) => (1 : ℂ)) *
          AnalyticRankin.coweightSchurComplex f.1 (fun _ : Fin (n + 1) => (1 : ℂ)) *
          ((localFieldCard K : ℂ) ^ (-(0 : ℂ))) ^ (∑ i : Fin (n + 1), f.1 i) :=
    funext (jpssEqualRankIntegrand_natCast hϖ hψ₁ hψ₂ _ _ 0)
  rw [hfun] at hdom
  exact AnalyticRankin.not_summable_coweight_trivial_satake_at_zero (localFieldCard K) hdom

/-- **Sharpness (3) — Necessity of Two-Row Dominant Coweights on $\mathrm{GL}_2 \times
\mathrm{GL}_2$**: over any nontrivial commutative ring $R$, restricting to one-row coweights
$(d, 0)$ strictly disagrees with `whittakerCauchySeries` (`\label{prop:sc-sharpness-and-padic}`). -/
theorem gl2_oneRow_ne_whittakerCauchySeries {R : Type*} [CommRing R] [Nontrivial R]
    (qSqrt : Rˣ) (α β : Fin 2 → Rˣ) :
    PowerSeries.mk (fun d =>
        DominantCauchy.coweightSchurEval ![d, 0] (fun i => (α i : R)) *
          DominantCauchy.coweightSchurEval ![d, 0] (fun j => (β j : R))) ≠
      whittakerCauchySeries qSqrt α β := by
  rw [whittakerCauchySeries_eq_rankinSelbergEuler,
    ← DominantCauchy.ringInverse_rankinSelbergInvEuler]
  exact DominantCauchy.oneRow_cauchy_ne_euler_of_units α β

/-- **Concrete $2$-Adic Equal-Rank JPSS Evaluation** on
$\mathrm{GL}_2(\mathbb{Q}_2) \times \mathrm{GL}_2(\mathbb{Q}_2)$ at $\alpha = \beta = (i, -i)$
and $s = 1$: the full-lattice sum over $\mathbb{Z}^2$ converges to $16 / 9$
(`\label{prop:sc-sharpness-and-padic}`). -/
theorem padic_jpss_gl2_gl2_eval :
    let ϖ := PadicIwasawa.padicUniformizer 2
    let ψ₁ := WhittakerSupport.padicConductorZeroChar 2
    let ψ₂ := invMonoidHom.comp ψ₁
    let α : Fin 2 → ℂˣ :=
      ![Units.mk0 Complex.I Complex.I_ne_zero,
        Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
    jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α α 1 0 = 1 ∧
      HasSum (jpssEqualRankIntegrand ϖ ψ₁ ψ₂ α α 1) (16 / 9 : ℂ) := by
  dsimp only
  have hcard : localFieldCard ℚ_[2] = 2 := by simp [localFieldCard]
  have hϖ := PadicIwasawa.isUniformizer_padicUniformizer 2
  have hψ₁ : ∀ x ∈ 𝒪[ℚ_[2]],
      (WhittakerSupport.padicConductorZeroChar 2) (Multiplicative.ofAdd x) = 1 :=
    fun _ hx =>
      (WhittakerSupport.hasConductorZero_padicConductorZeroChar 2).map_ofAdd_mem_integer hx
  have hψ₂ : ∀ x ∈ 𝒪[ℚ_[2]],
      (invMonoidHom.comp (WhittakerSupport.padicConductorZeroChar 2))
        (Multiplicative.ofAdd x) = 1 :=
    fun _ hx =>
      (WhittakerSupport.hasConductorZero_inv_padicConductorZeroChar 2).map_ofAdd_mem_integer hx
  let α₂ : Fin 2 → ℂˣ :=
    ![Units.mk0 Complex.I Complex.I_ne_zero,
      Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
  have hα_coe : (fun i : Fin 2 => (α₂ i : ℂ)) = ![Complex.I, -Complex.I] := by
    funext i
    fin_cases i
    · rfl
    · rfl
  have hnorm : ∀ i : Fin 2, ‖(α₂ i : ℂ)‖ = 1 := fun i => by
    fin_cases i
    · simp [α₂]
    · simp [α₂]
  refine ⟨?_, ?_⟩
  · have h0 := jpssEqualRankIntegrand_natCast hϖ hψ₁ hψ₂ α₂ α₂ 1 ⟨0, antitone_const⟩
    have hembed0 : natCastDominantEmbed 2 ⟨0, antitone_const⟩ = 0 := rfl
    rw [hembed0] at h0
    simpa [AnalyticRankin.coweightSchurComplex_zero] using h0
  · have hsum := hasSum_jpssEqualRank_tempered hϖ hψ₁ hψ₂ hnorm hnorm (s := 1) (by norm_num)
    rwa [hcard, hα_coe, AnalyticRankin.localRankinLFactor_gl2_gl2_two_one] at hsum

/-- **Concrete $2$-Adic Codimension-One Mirabolic JPSS Evaluation** on
$\mathrm{GL}_3(\mathbb{Q}_2) \times \mathrm{GL}_2(\mathbb{Q}_2)$ at $\alpha = (1, i, -i)$,
$\beta = (1, -1)$, and $s = 1$: the full-lattice sum over $\mathbb{Z}^2$ converges to $64 / 75$
(`\label{prop:sc-sharpness-and-padic}`). -/
theorem padic_jpss_gl3_gl2_eval :
    let ϖ := PadicIwasawa.padicUniformizer 2
    let ψ₁ := WhittakerSupport.padicConductorZeroChar 2
    let ψ₂ := invMonoidHom.comp ψ₁
    let α : Fin 3 → ℂˣ :=
      ![1, Units.mk0 Complex.I Complex.I_ne_zero,
        Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
    let β : Fin 2 → ℂˣ := ![1, -1]
    jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β 1 0 = 1 ∧
      HasSum (jpssMirabolicIntegrand ϖ ψ₁ ψ₂ α β 1) (64 / 75 : ℂ) := by
  dsimp only
  have hcard : localFieldCard ℚ_[2] = 2 := by simp [localFieldCard]
  have hϖ := PadicIwasawa.isUniformizer_padicUniformizer 2
  have hψ₁ : ∀ x ∈ 𝒪[ℚ_[2]],
      (WhittakerSupport.padicConductorZeroChar 2) (Multiplicative.ofAdd x) = 1 :=
    fun _ hx =>
      (WhittakerSupport.hasConductorZero_padicConductorZeroChar 2).map_ofAdd_mem_integer hx
  have hψ₂ : ∀ x ∈ 𝒪[ℚ_[2]],
      (invMonoidHom.comp (WhittakerSupport.padicConductorZeroChar 2))
        (Multiplicative.ofAdd x) = 1 :=
    fun _ hx =>
      (WhittakerSupport.hasConductorZero_inv_padicConductorZeroChar 2).map_ofAdd_mem_integer hx
  let α₃ : Fin 3 → ℂˣ :=
    ![1, Units.mk0 Complex.I Complex.I_ne_zero,
      Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
  let β₂ : Fin 2 → ℂˣ := ![1, -1]
  have hα_coe : (fun i : Fin 3 => (α₃ i : ℂ)) = ![1, Complex.I, -Complex.I] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hβ_coe : (fun j : Fin 2 => (β₂ j : ℂ)) = ![1, -1] := by
    funext j
    fin_cases j
    · rfl
    · rfl
  have hα_norm : ∀ i : Fin 3, ‖(α₃ i : ℂ)‖ = 1 := fun i => by
    fin_cases i
    · simp [α₃]
    · simp [α₃]
    · simp [α₃]
  have hβ_norm : ∀ j : Fin 2, ‖(β₂ j : ℂ)‖ = 1 := fun j => by
    fin_cases j
    · simp [β₂]
    · simp [β₂]
  refine ⟨?_, ?_⟩
  · have h0 := jpssMirabolicIntegrand_natCast hϖ hψ₁ hψ₂ α₃ β₂ 1 ⟨0, antitone_const⟩
    have hembed0 : natCastDominantEmbed 2 ⟨0, antitone_const⟩ = 0 := rfl
    rw [hembed0] at h0
    simpa [AnalyticRankin.coweightSchurComplex_zero] using h0
  · have hsum := hasSum_jpssMirabolic_tempered hϖ hψ₁ hψ₂ hα_norm hβ_norm (s := 1) (by norm_num)
    rwa [hcard, hα_coe, hβ_coe, AnalyticRankin.localRankinLFactor_gl3_gl2_two_one] at hsum

end SharpnessAndPadicEvaluations

end Automorphic.SchurCauchy


