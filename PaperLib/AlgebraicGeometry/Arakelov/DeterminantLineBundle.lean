/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.GradedLine
public import PaperLib.AlgebraicGeometry.Arakelov.PerfectDeterminant
public import PaperLib.AlgebraicGeometry.Arakelov.DeligneCurvePairing

/-!
# Synthesis: Knudsen–Mumford Determinant of Cohomology and Riemann–Roch

Following F. Knudsen and D. Mumford (*Math. Scand.* **39** (1976), pp. 19–55), this synthesis
module unifies `GradedLine`, `PerfectDeterminant`, and `DeligneCurvePairing` across four pillars
under standard Lean axioms:

1. **Graded Picard determinants of finite projective complexes (`gradedComplexDet`)**:
   Defines `gradedComplexDet R n r P hr : GradedPic R`, proves its signed product factorization
   `gradedComplexDet_eq_prod`, low-length bridges ($n = 0, 1, 2$), degree-shift inversion
   (`Fin.succ` and `Fin.cons`), free-complex evaluation, termwise short-exact and direct-sum
   multiplicativity, arbitrary algebra and ring-homomorphism base change, $3$-term acyclic
   triviality in `GradedPic R`, and $4$-term Euler–Poincaré cohomology invariance
   `gradedKnudsenMumfordPic_cohomology_eq`.
2. **Scheme-level graded Picard group `SchemeGradedPic X` and derived-perfect pullback**:
   Constructs `SchemeGradedPic X` (`LineBundleClass X × ℤ`) with its `CommGroup` structure, split
   exact sequence $1 \to \mathrm{Pic}(X) \to \mathrm{Pic}^{\mathbb{Z}}(X) \to \mathbb{Z} \to 0$,
   contravariant `pullbackHom`, graded determinants `schemeGradedBundleDet` and
   `schemeGradedComplexDet`, signed product factorization, short-exact multiplicativity, arbitrary
   pullback commutation, and `flat_pullback_schemeGradedShortExact` combining flat exactness with
   $\mathrm{Perf}(X) \to \mathrm{Perf}(Y)$ mapping-cone stability.
3. **Curve graded determinant of cohomology, Atiyah–Weil Riemann–Roch, and Deligne twists**:
   Defines `curveGradedCohomologyDet K E : GradedPic K`, proves isomorphism invariance, point-base
   normalization `curveGradedCohomologyDet_eq_mk_one`, short-exact multiplicativity
   `curveGradedCohomologyDet_shortExact`, Atiyah–Weil determinant Riemann–Roch in `GradedPic K`,
   first-difference linearity under `E.twist ℒ`, second-difference twist vanishing, and exact
   identifications with `deligneAdditivePairing` and `delignePairingOfDet` on `LineBundleClass C`
   plus rank-$r$ relative intersection scaling over a $1$-dimensional base.
4. **Joint non-vacuity witnesses (`ℙ¹_ℚ`, `ℤ[√-5]`, `Spec ℤ`) and sharpness counterexamples**:
   Establishes `jointDeterminantSynthesis_witness` alongside sharpness theorems for non-properness
   on $\mathbb{A}^1_K$ ($H^0(\mathbb{A}^1_K, \mathcal{O}) \simeq_K K[X]$ infinite-dimensional),
   Koszul-sign and projectivity necessity over $\mathbb{Z}$, and `[Nontrivial R]` necessity in
   $3$-term exact graded triviality.

## Main declarations

* `AlgebraicGeometry.Arakelov.gradedComplexDet`, `gradedComplexDet_eq_prod`,
  `gradedComplexDet_succ`, `gradedComplexDet_cons`, `gradedComplexDet_shortExact`,
  `mapAlgebra_gradedComplexDet`, `mapRingHom_gradedComplexDet`,
  `gradedComplexDet_three_of_exact`, `gradedKnudsenMumfordPic_cohomology_eq`.
* `AlgebraicGeometry.Arakelov.SchemeGradedPic`, `SchemeGradedPic.pullbackHom`,
  `schemeGradedBundleDet`, `schemeGradedComplexDet`, `schemeGradedComplexDet_eq_prod`,
  `schemeGradedBundleDet_shortExact`, `schemeGradedComplexDet_shortExact`,
  `pullbackHom_schemeGradedBundleDet`, `pullbackHom_schemeGradedComplexDet`,
  `flat_pullback_schemeGradedShortExact`.
* `AlgebraicGeometry.Arakelov.curveGradedCohomologyDet`, `curveGradedCohomologyDet_congr`,
  `curveGradedCohomologyDet_eq_mk_one`, `curveGradedCohomologyDet_shortExact`,
  `rankDeg_curveGradedCohomologyDet_eq_riemannRoch`, `rankDeg_curveGradedCohomologyDet_twist`,
  `curveTwistFirstDiff_eq`, `curveTwistSecondDiff_tensorProduct_eq_zero`, `curveTwistEulerMap`,
  `curveTwistGradedDetMap`, `deligneAdditivePairing_curveTwistEulerMap_eq_zero`,
  `delignePairingOfDet_curveTwistGradedDetMap_eq_one`.
* `AlgebraicGeometry.Arakelov.jointDeterminantSynthesis_witness`,
  `affineLine_polynomial_not_finiteDimensional`, `affineLineGlobalSectionsEquivPolynomial`,
  `affineLine_not_proper_cohomology_sharpness`, `koszulSign_and_projectivity_sharpness`,
  `gradedComplexDet_subsingleton_nontrivial_sharpness`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Module TensorProduct
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

/-! ### 1. Graded Picard Determinant of Finite Projective Complexes (`gradedComplexDet`) -/

private theorem lineClass_finset_prod {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → GradedPic R) : (∏ i ∈ s, f i).lineClass = ∏ i ∈ s, (f i).lineClass := by
  rw [← GradedPic.lineClassHom_apply, map_prod]
  rfl

private theorem rankDeg_finset_prod {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → GradedPic R) : (∏ i ∈ s, f i).rankDeg = ∑ i ∈ s, (f i).rankDeg := by
  rw [← GradedPic.rankDegHom_apply, ofMul_prod, map_sum]
  rfl

/-- The **Knudsen–Mumford graded determinant of a finite projective complex**
$\det^{\mathbb{Z}}(P^\bullet) := \bigl(\det(P^\bullet),\, \chi(r)\bigr) \in
\mathrm{Pic}^{\mathbb{Z}}(R)$ for a length-$n$ family $P$ of finite projective $R$-modules of
constant stalk ranks $r_i$. -/
noncomputable def gradedComplexDet (R : Type u) [CommRing R] (n : ℕ) (r : Fin n → ℕ)
    (P : Fin n → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) : GradedPic R :=
  ⟨complexPicDet R n r P hr, eulerCharFin n r⟩
/-- Definitional equation for `gradedComplexDet` as the pair `(complexPicDet, eulerCharFin)`. -/
theorem gradedComplexDet_def (R : Type u) [CommRing R] (n : ℕ) (r : Fin n → ℕ)
    (P : Fin n → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R n r P hr = ⟨complexPicDet R n r P hr, eulerCharFin n r⟩ := rfl
/-- Underlying Picard class of `gradedComplexDet R n r P hr`. -/
@[simp] theorem lineClass_gradedComplexDet {R : Type u} [CommRing R] {n : ℕ} {r : Fin n → ℕ}
    {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    (gradedComplexDet R n r P hr).lineClass = complexPicDet R n r P hr := rfl
/-- Integer Euler-characteristic rank degree of `gradedComplexDet R n r P hr`. -/
@[simp] theorem rankDeg_gradedComplexDet {R : Type u} [CommRing R] {n : ℕ} {r : Fin n → ℕ}
    {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    (gradedComplexDet R n r P hr).rankDeg = eulerCharFin n r := rfl
/-- **Signed Product Factorization of `gradedComplexDet` in `GradedPic R`.** -/
theorem gradedComplexDet_eq_prod (R : Type u) [CommRing R] (n : ℕ) (r : Fin n → ℕ)
    (P : Fin n → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R n r P hr =
      ∏ i : Fin n, (gradedPicDet R (r i) (P i) (hr i)) ^ ((-1 : ℤ) ^ (i : ℕ)) := by
  refine GradedPic.ext ?_ ?_
  · rw [lineClass_gradedComplexDet, complexPicDet_def, lineClass_finset_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [GradedPic.lineClass_zpow, lineClass_gradedPicDet]
  · rw [rankDeg_gradedComplexDet, eulerCharFin_def, rankDeg_finset_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [GradedPic.rankDeg_zpow, rankDeg_gradedPicDet]

section GradedComplexDetCalculus
variable {R : Type u} [CommRing R]
/-- Termwise $R$-linearly isomorphic projective complexes have equal `gradedComplexDet`. -/
theorem gradedComplexDet_congr {n : ℕ} {r : Fin n → ℕ} {P : Fin n → Type v} {P' : Fin n → Type w}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module R (P' i)]
    [∀ i, Module.Finite R (P' i)] [∀ i, Module.Projective R (P' i)]
    (e : ∀ i : Fin n, P i ≃ₗ[R] P' i)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P' i) p = r i) :
    gradedComplexDet R n r P hr = gradedComplexDet R n r P' hr' :=
  GradedPic.ext (complexPicDet_congr e hr hr') rfl
/-- Rewriting the constant stalk-rank tuple along an equality preserves `gradedComplexDet`. -/
theorem gradedComplexDet_congr_rank {n : ℕ} {r r' : Fin n → ℕ} {P : Fin n → Type v}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)] (hrr' : r = r')
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r' i) :
    gradedComplexDet R n r P hr = gradedComplexDet R n r' P hr' := by
  subst hrr'
  rfl
/-- Base case $n = 0$: the empty projective complex has trivial `gradedComplexDet` (`= 1`). -/
@[simp] theorem gradedComplexDet_zero (r : Fin 0 → ℕ) (P : Fin 0 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 0) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R 0 r P hr = 1 :=
  GradedPic.ext (complexPicDet_zero r P hr) (eulerCharFin_zero r)
/-- Base case $n = 1$: a single-term complex recovers `gradedPicDet R (r 0) (P 0) (hr 0)`. -/
@[simp] theorem gradedComplexDet_one (r : Fin 1 → ℕ) (P : Fin 1 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 1) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R 1 r P hr = gradedPicDet R (r 0) (P 0) (hr 0) :=
  GradedPic.ext (complexPicDet_one r P hr) (eulerCharFin_one r)
/-- **Exact bridge at $n = 2$ to `gradedKnudsenMumfordPic` (`GradedLine`).** -/
@[simp] theorem gradedComplexDet_two (r : Fin 2 → ℕ) (P : Fin 2 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 2) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R 2 r P hr =
      gradedKnudsenMumfordPic R (r 0) (r 1) (P 0) (P 1) (hr 0) (hr 1) :=
  GradedPic.ext (complexPicDet_two r P hr) (eulerCharFin_two r)
/-- **Degree-shift (`Fin.succ`) inversion for `gradedComplexDet`.** -/
theorem gradedComplexDet_succ (n : ℕ) (r : Fin (n + 1) → ℕ) (P : Fin (n + 1) → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin (n + 1)) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R (n + 1) r P hr =
      gradedPicDet R (r 0) (P 0) (hr 0) *
        (gradedComplexDet R n (fun i ↦ r i.succ) (fun i ↦ P i.succ) (fun i ↦ hr i.succ))⁻¹ := by
  refine GradedPic.ext (complexPicDet_succ n r P hr) ?_
  rw [rankDeg_gradedComplexDet, eulerCharFin_succ, GradedPic.rankDeg_mul, GradedPic.rankDeg_inv,
    rankDeg_gradedPicDet, rankDeg_gradedComplexDet, sub_eq_add_neg]
/-- **Degree-shift (`Fin.cons`) inversion for `gradedComplexDet`.** -/
theorem gradedComplexDet_cons (n : ℕ) (r₀ : ℕ) (r : Fin n → ℕ) (P₀ : Type v) (P : Fin n → Type v)
    [instG₀ : AddCommGroup P₀] [instM₀ : Module R P₀] [instF₀ : Module.Finite R P₀]
    [instP₀ : Module.Projective R P₀] [instG : ∀ i, AddCommGroup (P i)]
    [instM : ∀ i, Module R (P i)] [instF : ∀ i, Module.Finite R (P i)]
    [instP : ∀ i, Module.Projective R (P i)]
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    let P' : Fin (n + 1) → Type v := Fin.cons P₀ P
    let r' : Fin (n + 1) → ℕ := Fin.cons r₀ r
    let : ∀ i, AddCommGroup (P' i) := @Fin.cons n (fun i ↦ AddCommGroup (P' i)) instG₀ instG
    let : ∀ i, Module R (P' i) := @Fin.cons n (fun i ↦ Module R (P' i)) instM₀ instM
    let : ∀ i, Module.Finite R (P' i) := @Fin.cons n (fun i ↦ Module.Finite R (P' i)) instF₀ instF
    let : ∀ i, Module.Projective R (P' i) :=
      @Fin.cons n (fun i ↦ Module.Projective R (P' i)) instP₀ instP
    gradedComplexDet R (n + 1) r' P'
      (@Fin.cons n (fun i ↦ ∀ p : PrimeSpectrum R, Module.rankAtStalk (P' i) p = r' i) hr₀ hr) =
      gradedPicDet R r₀ P₀ hr₀ * (gradedComplexDet R n r P hr)⁻¹ := by
  intro P' r' _ _ _ _
  exact gradedComplexDet_succ n r' P' _
/-- **Pure cohomological shift `[1]` inversion** in `GradedPic R` when $r_0 = 0$. -/
theorem gradedComplexDet_of_rank_zero_head (n : ℕ) (r : Fin (n + 1) → ℕ) (P : Fin (n + 1) → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin (n + 1)) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (h0 : r 0 = 0) :
    gradedComplexDet R (n + 1) r P hr =
      (gradedComplexDet R n (fun i ↦ r i.succ) (fun i ↦ P i.succ) (fun i ↦ hr i.succ))⁻¹ := by
  rw [gradedComplexDet_succ]
  have hr0 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (P 0) p = 0 := fun p ↦ (hr 0 p).trans h0
  rw [gradedPicDet_congr_rank h0 (hr 0) hr0, gradedPicDet_zero, one_mul]
/-- **Free-complex evaluation of `gradedComplexDet`.** If every $P^i$ is finite free of constant
stalk rank $r_i$, then `gradedComplexDet R n r P hr = ⟨1, eulerCharFin n r⟩`. -/
theorem gradedComplexDet_of_free {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Free R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R n r P hr = ⟨1, eulerCharFin n r⟩ :=
  GradedPic.ext (complexPicDet_of_free r P hr) rfl
/-- A finite free complex with `eulerCharFin n r ≠ 0` has `gradedComplexDet ≠ 1`. -/
theorem gradedComplexDet_of_free_ne_one {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Free R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hχ : eulerCharFin n r ≠ 0) : gradedComplexDet R n r P hr ≠ 1 := by
  apply GradedPic.ne_one_of_rankDeg_ne_zero
  rw [rankDeg_gradedComplexDet]
  exact hχ
/-- Any finite projective complex whose terms all have stalk rank $0$ has `gradedComplexDet = 1`. -/
@[simp] theorem gradedComplexDet_of_rank_zero {n : ℕ} (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = 0) :
    gradedComplexDet R n (fun _ ↦ 0) P hr = 1 :=
  GradedPic.ext (complexPicDet_of_rank_zero P hr) (eulerCharFin_const_zero n)
/-- **Termwise Short-Exact Multiplicativity of `gradedComplexDet` in `GradedPic R`.** -/
theorem gradedComplexDet_shortExact {n : ℕ} {r' r'' : Fin n → ℕ} {P' P P'' : Fin n → Type v}
    [∀ i, AddCommGroup (P' i)] [∀ i, Module R (P' i)] [∀ i, Module.Finite R (P' i)]
    [∀ i, Module.Projective R (P' i)] [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    [∀ i, AddCommGroup (P'' i)] [∀ i, Module R (P'' i)] [∀ i, Module.Finite R (P'' i)]
    [∀ i, Module.Projective R (P'' i)]
    {f : ∀ i : Fin n, P' i →ₗ[R] P i} {g : ∀ i : Fin n, P i →ₗ[R] P'' i}
    (hf : ∀ i, Function.Injective (f i)) (hfg : ∀ i, Function.Exact (f i) (g i))
    (hg : ∀ i, Function.Surjective (g i))
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P' i) p = r' i)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r' i + r'' i)
    (hr'' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P'' i) p = r'' i) :
    gradedComplexDet R n (fun i ↦ r' i + r'' i) P hr =
      gradedComplexDet R n r' P' hr' * gradedComplexDet R n r'' P'' hr'' :=
  GradedPic.ext (complexPicDet_shortExact hf hfg hg hr' hr hr'') (eulerCharFin_add n r' r'')
/-- **Termwise Direct-Sum (`×`) Multiplicativity of `gradedComplexDet` in `GradedPic R`.** -/
theorem gradedComplexDet_prod {n : ℕ} {r' r'' : Fin n → ℕ} {P' P'' : Fin n → Type v}
    [∀ i, AddCommGroup (P' i)] [∀ i, Module R (P' i)] [∀ i, Module.Finite R (P' i)]
    [∀ i, Module.Projective R (P' i)] [∀ i, AddCommGroup (P'' i)] [∀ i, Module R (P'' i)]
    [∀ i, Module.Finite R (P'' i)] [∀ i, Module.Projective R (P'' i)]
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P' i) p = r' i)
    (hr'' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P'' i) p = r'' i)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R),
      Module.rankAtStalk (P' i × P'' i) p = r' i + r'' i := fun i p ↦ by
        rw [Module.rankAtStalk_prod, Pi.add_apply, hr' i p, hr'' i p]) :
    gradedComplexDet R n (fun i ↦ r' i + r'' i) (fun i ↦ P' i × P'' i) hr =
      gradedComplexDet R n r' P' hr' * gradedComplexDet R n r'' P'' hr'' :=
  GradedPic.ext (complexPicDet_prod hr' hr'' hr) (eulerCharFin_add n r' r'')
/-- **Algebra Base-Change Commutation of `gradedComplexDet`** along any commutative $R$-algebra $S$.
-/
theorem mapAlgebra_gradedComplexDet (S : Type w) [CommRing S] [Algebra R S]
    {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hrS : ∀ (i : Fin n) (q : PrimeSpectrum S),
      Module.rankAtStalk (R := S) (S ⊗[R] P i) q = r i :=
        fun i q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P i) q).trans (hr i _)) :
    GradedPic.mapAlgebra R S (gradedComplexDet R n r P hr) =
      gradedComplexDet S n r (fun i ↦ S ⊗[R] P i) hrS :=
  GradedPic.ext (mapAlgebra_complexPicDet S r P hr hrS) rfl
/-- **Ring-Homomorphism Base-Change Commutation of `gradedComplexDet`** along $\varphi \colon R \to
S$. -/
theorem mapRingHom_gradedComplexDet {S : Type w} [CommRing S] (φ : R →+* S)
    {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    let : Algebra R S := φ.toAlgebra
    GradedPic.mapRingHom φ (gradedComplexDet R n r P hr) =
      gradedComplexDet S n r (fun i ↦ S ⊗[R] P i)
        (fun i q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P i) q).trans (hr i _)) :=
  let : Algebra R S := φ.toAlgebra
  GradedPic.ext (mapRingHom_complexPicDet φ r P hr) rfl
/-- **Acyclic $3$-Term Triviality in `GradedPic R` (Knudsen–Mumford 1976, Theorem 1).** Over any
nontrivial commutative ring $R$, an exact $3$-term complex $0 \to P^0 \to P^1 \to P^2 \to 0$ of
constant-rank finite projective $R$-modules has `gradedComplexDet = 1` in both Picard class and
Euler rank degree. -/
theorem gradedComplexDet_three_of_exact [Nontrivial R] {r : Fin 3 → ℕ} {P : Fin 3 → Type v}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)] {f : P 0 →ₗ[R] P 1} {g : P 1 →ₗ[R] P 2}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hr : ∀ (i : Fin 3) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    gradedComplexDet R 3 r P hr = 1 := by
  refine GradedPic.ext (complexPicDet_three_of_exact hf hfg hg hr) ?_
  have hrank : r 1 = r 0 + r 2 := three_term_exact_rank_eq hf hfg hg (hr 0) (hr 1) (hr 2)
  rw [rankDeg_gradedComplexDet, GradedPic.rankDeg_one, eulerCharFin_three, hrank]
  push_cast
  ring
/-- **$4$-Term Euler–Poincaré Cohomology Invariance in `GradedPic R` (Knudsen–Mumford 1976, Theorem
2).** Over any nontrivial commutative ring $R$, factoring $P_0 \to P_1$ via exact sequences
$0 \to H_0 \to P_0 \to B_1 \to 0$ and $0 \to B_1 \to P_1 \to H_1 \to 0$ of constant-rank finite
projective $R$-modules preserves `gradedKnudsenMumfordPic` in both `Pic R` and integer rank degree.
-/
theorem gradedKnudsenMumfordPic_cohomology_eq [Nontrivial R] {H₀ P₀ B₁ P₁ H₁ : Type*}
    [AddCommGroup H₀] [Module R H₀] [Module.Finite R H₀] [Module.Projective R H₀]
    [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
    [AddCommGroup B₁] [Module R B₁] [Module.Finite R B₁] [Module.Projective R B₁]
    [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
    [AddCommGroup H₁] [Module R H₁] [Module.Finite R H₁] [Module.Projective R H₁]
    {ι₀ : H₀ →ₗ[R] P₀} {p₀ : P₀ →ₗ[R] B₁} {ι₁ : B₁ →ₗ[R] P₁} {q₁ : P₁ →ₗ[R] H₁}
    {r₀ r₁ h₀ b h₁ : ℕ}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hh₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₀ p = h₀)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁) :
    gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      gradedKnudsenMumfordPic R h₀ h₁ H₀ H₁ hh₀ hh₁ :=
  GradedPic.ext (knudsenMumfordPic_cohomology_eq hι₀ hex₀ hp₀ hι₁ hex₁ hq₁ hr₀ hr₁ hh₀ hb hh₁)
    (four_term_eulerChar_eq hι₀ hex₀ hp₀ hι₁ hex₁ hq₁ hr₀ hr₁ hh₀ hb hh₁)
/-- **Acyclic $4$-Term Triviality in `GradedPic R`** for an epi-mono factored exact $4$-term
projective complex over a nontrivial ring $R$. -/
theorem gradedComplexDet_four_of_epi_mono [Nontrivial R] {r : Fin 4 → ℕ} {K : Fin 4 → Type v}
    [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)] [∀ i, Module.Finite R (K i)]
    [∀ i, Module.Projective R (K i)] {B₁ : Type*} [AddCommGroup B₁] [Module R B₁]
    [Module.Finite R B₁] [Module.Projective R B₁] {b : ℕ}
    {ι₀ : K 0 →ₗ[R] K 1} {p₀ : K 1 →ₗ[R] B₁} {ι₁ : B₁ →ₗ[R] K 2} {q₁ : K 2 →ₗ[R] K 3}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hr : ∀ (i : Fin 4) (p : PrimeSpectrum R), Module.rankAtStalk (K i) p = r i)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b) :
    gradedComplexDet R 4 r K hr = 1 := by
  refine GradedPic.ext (complexPicDet_four_of_epi_mono hι₀ hex₀ hp₀ hι₁ hex₁ hq₁ hr hb) ?_
  have h12 : (r 1 : ℤ) - (r 2 : ℤ) = (r 0 : ℤ) - (r 3 : ℤ) :=
    four_term_eulerChar_eq hι₀ hex₀ hp₀ hι₁ hex₁ hq₁ (hr 1) (hr 2) (hr 0) hb (hr 3)
  rw [rankDeg_gradedComplexDet, GradedPic.rankDeg_one, eulerCharFin_four]
  linarith
end GradedComplexDetCalculus

/-! ### 2. Scheme-Level Graded Determinant Group `SchemeGradedPic X` and Flat Derived Pullback -/

/-- The **scheme-level Knudsen–Mumford graded Picard group** $\mathrm{Pic}^{\mathbb{Z}}(X)$ of a
scheme $X$, consisting of pairs `(lineClass, rankDeg)` in `LineBundleClass X × ℤ`. -/
@[ext]
structure SchemeGradedPic (X : Scheme.{u}) : Type (u + 1) where
  /-- Underlying invertible-sheaf isomorphism class in `LineBundleClass X`. -/
  lineClass : LineBundleClass X
  /-- Integer rank / Euler-characteristic degree in `ℤ`. -/
  rankDeg : ℤ

namespace SchemeGradedPic
section GroupStructure
variable {X : Scheme.{u}}
noncomputable instance : One (SchemeGradedPic X) := ⟨⟨1, 0⟩⟩
noncomputable instance : Mul (SchemeGradedPic X) :=
  ⟨fun x y ↦ ⟨x.lineClass * y.lineClass, x.rankDeg + y.rankDeg⟩⟩
noncomputable instance : Inv (SchemeGradedPic X) := ⟨fun x ↦ ⟨x.lineClass⁻¹, -x.rankDeg⟩⟩
noncomputable instance : Div (SchemeGradedPic X) :=
  ⟨fun x y ↦ ⟨x.lineClass / y.lineClass, x.rankDeg - y.rankDeg⟩⟩
noncomputable instance : Pow (SchemeGradedPic X) ℕ :=
  ⟨fun x n ↦ ⟨x.lineClass ^ n, (n : ℤ) * x.rankDeg⟩⟩
noncomputable instance : Pow (SchemeGradedPic X) ℤ :=
  ⟨fun x n ↦ ⟨x.lineClass ^ n, n * x.rankDeg⟩⟩
noncomputable instance : Inhabited (SchemeGradedPic X) := ⟨1⟩
/-- Underlying line-bundle class of `1 : SchemeGradedPic X`. -/
@[simp] theorem lineClass_one : (1 : SchemeGradedPic X).lineClass = 1 := rfl
/-- Integer rank degree of `1 : SchemeGradedPic X`. -/
@[simp] theorem rankDeg_one : (1 : SchemeGradedPic X).rankDeg = 0 := rfl
/-- Normalization of `⟨1, 0⟩` to `1 : SchemeGradedPic X`. -/
@[simp] theorem mk_one_zero : (⟨1, 0⟩ : SchemeGradedPic X) = 1 := rfl
/-- Underlying line-bundle class of a product in `SchemeGradedPic X`. -/
@[simp] theorem lineClass_mul (x y : SchemeGradedPic X) :
    (x * y).lineClass = x.lineClass * y.lineClass := rfl
/-- Integer rank degree of a product in `SchemeGradedPic X`. -/
@[simp] theorem rankDeg_mul (x y : SchemeGradedPic X) :
    (x * y).rankDeg = x.rankDeg + y.rankDeg := rfl
/-- Explicit pair multiplication in `SchemeGradedPic X`. -/
@[simp] theorem mk_mul_mk (L₁ L₂ : LineBundleClass X) (a₁ a₂ : ℤ) :
    (⟨L₁, a₁⟩ : SchemeGradedPic X) * ⟨L₂, a₂⟩ = ⟨L₁ * L₂, a₁ + a₂⟩ := rfl
/-- Underlying line-bundle class of an inverse in `SchemeGradedPic X`. -/
@[simp] theorem lineClass_inv (x : SchemeGradedPic X) : x⁻¹.lineClass = x.lineClass⁻¹ := rfl
/-- Integer rank degree of an inverse in `SchemeGradedPic X`. -/
@[simp] theorem rankDeg_inv (x : SchemeGradedPic X) : x⁻¹.rankDeg = -x.rankDeg := rfl
/-- Explicit pair inversion in `SchemeGradedPic X`. -/
@[simp] theorem mk_inv (L : LineBundleClass X) (a : ℤ) :
    (⟨L, a⟩ : SchemeGradedPic X)⁻¹ = ⟨L⁻¹, -a⟩ := rfl
/-- Underlying line-bundle class of a quotient in `SchemeGradedPic X`. -/
@[simp] theorem lineClass_div (x y : SchemeGradedPic X) :
    (x / y).lineClass = x.lineClass / y.lineClass := rfl
/-- Integer rank degree of a quotient in `SchemeGradedPic X`. -/
@[simp] theorem rankDeg_div (x y : SchemeGradedPic X) :
    (x / y).rankDeg = x.rankDeg - y.rankDeg := rfl
/-- Underlying line-bundle class of a natural power in `SchemeGradedPic X`. -/
@[simp] theorem lineClass_pow (x : SchemeGradedPic X) (n : ℕ) :
    (x ^ n).lineClass = x.lineClass ^ n := rfl
/-- Integer rank degree of a natural power in `SchemeGradedPic X`. -/
@[simp] theorem rankDeg_pow (x : SchemeGradedPic X) (n : ℕ) :
    (x ^ n).rankDeg = (n : ℤ) * x.rankDeg := rfl
/-- Underlying line-bundle class of an integer power in `SchemeGradedPic X`. -/
@[simp] theorem lineClass_zpow (x : SchemeGradedPic X) (n : ℤ) :
    (x ^ n).lineClass = x.lineClass ^ n := rfl
/-- Integer rank degree of an integer power in `SchemeGradedPic X`. -/
@[simp] theorem rankDeg_zpow (x : SchemeGradedPic X) (n : ℤ) :
    (x ^ n).rankDeg = n * x.rankDeg := rfl
noncomputable instance : CommGroup (SchemeGradedPic X) where
  mul := (· * ·)
  mul_assoc x y z := SchemeGradedPic.ext (mul_assoc _ _ _) (add_assoc _ _ _)
  one := 1
  one_mul x := SchemeGradedPic.ext (one_mul _) (zero_add _)
  mul_one x := SchemeGradedPic.ext (mul_one _) (add_zero _)
  npow n x := x ^ n
  npow_zero x := SchemeGradedPic.ext (pow_zero _) (zero_mul _)
  npow_succ n x := SchemeGradedPic.ext (pow_succ _ _) (by
    change ((n + 1 : ℕ) : ℤ) * x.rankDeg = (n : ℤ) * x.rankDeg + x.rankDeg
    push_cast
    ring)
  inv := (·⁻¹)
  div := (· / ·)
  div_eq_mul_inv x y := SchemeGradedPic.ext (div_eq_mul_inv _ _) (sub_eq_add_neg _ _)
  zpow n x := x ^ n
  zpow_zero' x := SchemeGradedPic.ext (zpow_zero _) (zero_mul _)
  zpow_succ' n x := SchemeGradedPic.ext (DivInvMonoid.zpow_succ' n x.lineClass) (by
    change ((n + 1 : ℕ) : ℤ) * x.rankDeg = (n : ℤ) * x.rankDeg + x.rankDeg
    push_cast
    ring)
  zpow_neg' n x := SchemeGradedPic.ext (zpow_negSucc _ _) (by
    change (Int.negSucc n : ℤ) * x.rankDeg = -(((n + 1 : ℕ) : ℤ) * x.rankDeg)
    rw [Int.negSucc_eq]
    push_cast
    ring)
  inv_mul_cancel x := SchemeGradedPic.ext (inv_mul_cancel _) (neg_add_cancel _)
  mul_comm x y := SchemeGradedPic.ext (mul_comm _ _) (add_comm _ _)
/-- An element of `SchemeGradedPic X` equals `1` iff its `lineClass` is `1` and `rankDeg` is `0`. -/
theorem eq_one_iff (x : SchemeGradedPic X) : x = 1 ↔ x.lineClass = 1 ∧ x.rankDeg = 0 :=
  ⟨fun h ↦ ⟨congrArg lineClass h, congrArg rankDeg h⟩,
    fun ⟨hL, hd⟩ ↦ SchemeGradedPic.ext hL hd⟩
/-- A scheme graded Picard class with nontrivial `lineClass` is nontrivial. -/
theorem ne_one_of_lineClass_ne_one {x : SchemeGradedPic X} (h : x.lineClass ≠ 1) : x ≠ 1 :=
  fun hx ↦ h (congrArg lineClass hx)
/-- A scheme graded Picard class with nonzero `rankDeg` is nontrivial. -/
theorem ne_one_of_rankDeg_ne_zero {x : SchemeGradedPic X} (h : x.rankDeg ≠ 0) : x ≠ 1 :=
  fun hx ↦ h (congrArg rankDeg hx)
/-- For every scheme $X$, `SchemeGradedPic X` is nontrivial since `⟨1, 1⟩ ≠ 1`. -/
noncomputable instance : Nontrivial (SchemeGradedPic X) :=
  ⟨⟨⟨1, 1⟩, 1, ne_one_of_rankDeg_ne_zero one_ne_zero⟩⟩
end GroupStructure

section SplitExactAndPullback
/-- Canonical degree-$0$ group embedding $\mathrm{LineBundleClass}(X) \hookrightarrow
\mathrm{Pic}^{\mathbb{Z}}(X)$. -/
noncomputable def ofLineBundleClass (X : Scheme.{u}) : LineBundleClass X →* SchemeGradedPic X where
  toFun L := ⟨L, 0⟩
  map_one' := rfl
  map_mul' _ _ := SchemeGradedPic.ext rfl (zero_add 0).symm
/-- Evaluation of `SchemeGradedPic.ofLineBundleClass`. -/
@[simp] theorem ofLineBundleClass_apply {X : Scheme.{u}} (L : LineBundleClass X) :
    ofLineBundleClass X L = ⟨L, 0⟩ := rfl
/-- Group homomorphism projecting `SchemeGradedPic X` onto `LineBundleClass X`. -/
noncomputable def lineClassHom (X : Scheme.{u}) : SchemeGradedPic X →* LineBundleClass X where
  toFun := lineClass
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Evaluation of `SchemeGradedPic.lineClassHom`. -/
@[simp] theorem lineClassHom_apply {X : Scheme.{u}} (x : SchemeGradedPic X) :
    lineClassHom X x = x.lineClass := rfl
/-- `lineClassHom X` splits `ofLineBundleClass X`. -/
@[simp] theorem lineClassHom_comp_ofLineBundleClass (X : Scheme.{u}) :
    (lineClassHom X).comp (ofLineBundleClass X) = MonoidHom.id (LineBundleClass X) := rfl
/-- Additive group homomorphism projecting `Additive (SchemeGradedPic X)` onto `ℤ`. -/
def rankDegAddHom (X : Scheme.{u}) : Additive (SchemeGradedPic X) →+ ℤ where
  toFun x := (Additive.toMul x).rankDeg
  map_zero' := rfl
  map_add' _ _ := rfl
/-- Evaluation of `SchemeGradedPic.rankDegAddHom`. -/
@[simp] theorem rankDegAddHom_apply {X : Scheme.{u}} (x : Additive (SchemeGradedPic X)) :
    rankDegAddHom X x = (Additive.toMul x).rankDeg := rfl
/-- **Exactness of $1 \to \mathrm{Pic}(X) \to \mathrm{Pic}^{\mathbb{Z}}(X) \to \mathbb{Z} \to 0$.**
-/
theorem exact_ofLineBundleClass_rankDegAddHom (X : Scheme.{u}) :
    Function.Exact (MonoidHom.toAdditive (ofLineBundleClass X)) (rankDegAddHom X) := by
  intro x
  refine ⟨fun hx ↦ ⟨Additive.ofMul (Additive.toMul x).lineClass, ?_⟩, ?_⟩
  · apply Additive.toMul.injective
    exact SchemeGradedPic.ext rfl hx.symm
  · rintro ⟨L, rfl⟩
    rfl
/-- **Contravariant pullback group homomorphism** $f^* \colon \mathrm{Pic}^{\mathbb{Z}}(X) \to
\mathrm{Pic}^{\mathbb{Z}}(Y)$ along a morphism of schemes $f \colon Y \to X$. -/
noncomputable def pullbackHom {X Y : Scheme.{u}} (f : Y ⟶ X) :
    SchemeGradedPic X →* SchemeGradedPic Y where
  toFun x := ⟨LineBundleClass.pullback f x.lineClass, x.rankDeg⟩
  map_one' := SchemeGradedPic.ext (LineBundleClass.pullback_one f) rfl
  map_mul' x y := SchemeGradedPic.ext (LineBundleClass.pullback_mul f x.lineClass y.lineClass) rfl
/-- Evaluation of `SchemeGradedPic.pullbackHom f`. -/
@[simp] theorem pullbackHom_apply {X Y : Scheme.{u}} (f : Y ⟶ X) (x : SchemeGradedPic X) :
    pullbackHom f x = ⟨LineBundleClass.pullback f x.lineClass, x.rankDeg⟩ := rfl
/-- Underlying `lineClass` of `SchemeGradedPic.pullbackHom f x`. -/
@[simp] theorem lineClass_pullbackHom {X Y : Scheme.{u}} (f : Y ⟶ X) (x : SchemeGradedPic X) :
    (pullbackHom f x).lineClass = LineBundleClass.pullback f x.lineClass := rfl
/-- `SchemeGradedPic.pullbackHom` preserves the integer rank degree `rankDeg`. -/
@[simp] theorem rankDeg_pullbackHom {X Y : Scheme.{u}} (f : Y ⟶ X) (x : SchemeGradedPic X) :
    (pullbackHom f x).rankDeg = x.rankDeg := rfl
/-- Identity functoriality of `SchemeGradedPic.pullbackHom` on elements. -/
theorem pullbackHom_id_apply {X : Scheme.{u}} (x : SchemeGradedPic X) :
    pullbackHom (𝟙 X) x = x := SchemeGradedPic.ext (LineBundleClass.pullback_id x.lineClass) rfl
/-- Identity functoriality of `SchemeGradedPic.pullbackHom` as a group homomorphism. -/
@[simp] theorem pullbackHom_id (X : Scheme.{u}) :
    pullbackHom (𝟙 X) = MonoidHom.id (SchemeGradedPic X) := MonoidHom.ext pullbackHom_id_apply
/-- Contravariant composition functoriality of `SchemeGradedPic.pullbackHom` on elements. -/
theorem pullbackHom_pullbackHom {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X)
    (x : SchemeGradedPic X) : pullbackHom f (pullbackHom g x) = pullbackHom (f ≫ g) x :=
  SchemeGradedPic.ext (LineBundleClass.pullback_comp f g x.lineClass) rfl
/-- Contravariant composition functoriality of `SchemeGradedPic.pullbackHom` as homomorphisms. -/
@[simp] theorem pullbackHom_comp {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X) :
    (pullbackHom f).comp (pullbackHom g) = pullbackHom (f ≫ g) :=
  MonoidHom.ext (pullbackHom_pullbackHom f g)
end SplitExactAndPullback
end SchemeGradedPic

private theorem schemeLineClass_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → SchemeGradedPic X) : (∏ i ∈ s, f i).lineClass = ∏ i ∈ s, (f i).lineClass := by
  rw [← SchemeGradedPic.lineClassHom_apply, map_prod]
  rfl

private theorem schemeRankDeg_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → SchemeGradedPic X) : (∏ i ∈ s, f i).rankDeg = ∑ i ∈ s, (f i).rankDeg := by
  have h := map_sum (SchemeGradedPic.rankDegAddHom X) (fun i ↦ Additive.ofMul (f i)) s
  rw [← ofMul_prod, SchemeGradedPic.rankDegAddHom_apply, toMul_ofMul] at h
  exact h

section SchemeGradedDeterminants
variable {X Y : Scheme.{u}}
/-- The **scheme-level graded determinant** $\det^{\mathbb{Z}}_{X, r}(E) :=
\bigl([\det_r(E)],\, r\bigr) \in \mathrm{Pic}^{\mathbb{Z}}(X)$ of $E \in \mathrm{FixedRank}(X, r)$.
-/
noncomputable def schemeGradedBundleDet (X : Scheme.{u}) (r : ℕ) (E : FixedRank X r) :
    SchemeGradedPic X := ⟨schemeBundleDetClass X r E, (r : ℤ)⟩
/-- Definitional equation for `schemeGradedBundleDet`. -/
theorem schemeGradedBundleDet_def (X : Scheme.{u}) (r : ℕ) (E : FixedRank X r) :
    schemeGradedBundleDet X r E = ⟨schemeBundleDetClass X r E, (r : ℤ)⟩ := rfl
/-- Underlying `lineClass` of `schemeGradedBundleDet X r E`. -/
@[simp] theorem lineClass_schemeGradedBundleDet (r : ℕ) (E : FixedRank X r) :
    (schemeGradedBundleDet X r E).lineClass = schemeBundleDetClass X r E := rfl
/-- Integer rank degree `r` of `schemeGradedBundleDet X r E`. -/
@[simp] theorem rankDeg_schemeGradedBundleDet (r : ℕ) (E : FixedRank X r) :
    (schemeGradedBundleDet X r E).rankDeg = (r : ℤ) := rfl
/-- Isomorphic fixed-rank vector bundles on $X$ have equal `schemeGradedBundleDet`. -/
theorem schemeGradedBundleDet_congr {r : ℕ} {E F : FixedRank X r} (e : E ≅ F) :
    schemeGradedBundleDet X r E = schemeGradedBundleDet X r F :=
  SchemeGradedPic.ext (schemeBundleDetClass_congr e) rfl
/-- Any rank-$0$ vector bundle on $X$ has trivial `schemeGradedBundleDet` (`= 1`). -/
@[simp] theorem schemeGradedBundleDet_zero (E : FixedRank X 0) : schemeGradedBundleDet X 0 E = 1 :=
  SchemeGradedPic.ext (schemeBundleDetClass_zero E) rfl
/-- Evaluation of `schemeGradedBundleDet` on the free rank-$r$ bundle $\mathcal{O}_X^{\oplus r}$. -/
@[simp] theorem schemeGradedBundleDet_free (X : Scheme.{u}) (r : ℕ) :
    schemeGradedBundleDet X r (FixedRank.free X r) = ⟨1, (r : ℤ)⟩ :=
  SchemeGradedPic.ext (schemeBundleDetClass_free X r) rfl
/-- Whenever $r \ge 1$, `schemeGradedBundleDet X r (FixedRank.free X r) ≠ 1`. -/
theorem schemeGradedBundleDet_free_ne_one (X : Scheme.{u}) {r : ℕ} (hr : 1 ≤ r) :
    schemeGradedBundleDet X r (FixedRank.free X r) ≠ 1 := by
  apply SchemeGradedPic.ne_one_of_rankDeg_ne_zero
  rw [rankDeg_schemeGradedBundleDet]
  omega
/-- **Scheme Short-Exact Multiplicativity of `schemeGradedBundleDet`.** -/
theorem schemeGradedBundleDet_shortExact {r₁ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
    {φ : E₁.obj.obj ⟶ E₂.obj.obj} {ψ : E₂.obj.obj ⟶ E₃.obj.obj} {w : φ ≫ ψ = 0}
    (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    schemeGradedBundleDet X (r₁ + r₃) E₂ =
      schemeGradedBundleDet X r₁ E₁ * schemeGradedBundleDet X r₃ E₃ :=
  SchemeGradedPic.ext (schemeBundleDetClass_shortExact hS) (Nat.cast_add r₁ r₃)
/-- **Arbitrary Scheme Pullback Commutation of `schemeGradedBundleDet` along $f \colon Y \to X$.**
-/
theorem pullbackHom_schemeGradedBundleDet (f : Y ⟶ X) {r : ℕ} (E : FixedRank X r) :
    SchemeGradedPic.pullbackHom f (schemeGradedBundleDet X r E) =
      schemeGradedBundleDet Y r ((FixedRank.pullback f).obj E) :=
  SchemeGradedPic.ext (schemeBundleDetClass_pullback f E) rfl

/-- The **scheme-level graded complex determinant**
$\det^{\mathbb{Z}}_X(E^\bullet) := \bigl(\det_X(E^\bullet),\, \chi(r)\bigr) \in
\mathrm{Pic}^{\mathbb{Z}}(X)$ of a finite family of fixed-rank vector bundles on $X$. -/
noncomputable def schemeGradedComplexDet (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) : SchemeGradedPic X :=
  ⟨schemeComplexDetClass X n r E, eulerCharFin n r⟩
/-- Definitional equation for `schemeGradedComplexDet`. -/
theorem schemeGradedComplexDet_def (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    schemeGradedComplexDet X n r E = ⟨schemeComplexDetClass X n r E, eulerCharFin n r⟩ := rfl
/-- Underlying `lineClass` of `schemeGradedComplexDet X n r E`. -/
@[simp] theorem lineClass_schemeGradedComplexDet (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    (schemeGradedComplexDet X n r E).lineClass = schemeComplexDetClass X n r E := rfl
/-- Integer Euler-characteristic rank degree of `schemeGradedComplexDet X n r E`. -/
@[simp] theorem rankDeg_schemeGradedComplexDet (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    (schemeGradedComplexDet X n r E).rankDeg = eulerCharFin n r := rfl
/-- **Signed Product Factorization of `schemeGradedComplexDet` in `SchemeGradedPic X`.** -/
theorem schemeGradedComplexDet_eq_prod (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    schemeGradedComplexDet X n r E =
      ∏ i : Fin n, (schemeGradedBundleDet X (r i) (E i)) ^ ((-1 : ℤ) ^ (i : ℕ)) := by
  refine SchemeGradedPic.ext ?_ ?_
  · rw [lineClass_schemeGradedComplexDet, schemeComplexDetClass_def, schemeLineClass_finset_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [SchemeGradedPic.lineClass_zpow, lineClass_schemeGradedBundleDet]
  · rw [rankDeg_schemeGradedComplexDet, eulerCharFin_def, schemeRankDeg_finset_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchemeGradedPic.rankDeg_zpow, rankDeg_schemeGradedBundleDet]
/-- Termwise isomorphic families of fixed-rank bundles on $X$ have equal `schemeGradedComplexDet`.
-/
theorem schemeGradedComplexDet_congr {n : ℕ} {r : Fin n → ℕ}
    {E F : ∀ i : Fin n, FixedRank X (r i)} (e : ∀ i : Fin n, E i ≅ F i) :
    schemeGradedComplexDet X n r E = schemeGradedComplexDet X n r F := by
  rw [schemeGradedComplexDet_eq_prod, schemeGradedComplexDet_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [schemeGradedBundleDet_congr (e i)]
/-- Base case $n = 0$ for `schemeGradedComplexDet`. -/
@[simp] theorem schemeGradedComplexDet_zero (r : Fin 0 → ℕ) (E : ∀ i : Fin 0, FixedRank X (r i)) :
    schemeGradedComplexDet X 0 r E = 1 :=
  SchemeGradedPic.ext (schemeComplexDetClass_zero r E) (eulerCharFin_zero r)
/-- Base case $n = 1$ for `schemeGradedComplexDet`. -/
@[simp] theorem schemeGradedComplexDet_one (r : Fin 1 → ℕ) (E : ∀ i : Fin 1, FixedRank X (r i)) :
    schemeGradedComplexDet X 1 r E = schemeGradedBundleDet X (r 0) (E 0) :=
  SchemeGradedPic.ext (schemeComplexDetClass_one r E) (eulerCharFin_one r)
/-- Degree-shift (`Fin.succ`) inversion for `schemeGradedComplexDet`. -/
theorem schemeGradedComplexDet_succ (n : ℕ) (r : Fin (n + 1) → ℕ)
    (E : ∀ i : Fin (n + 1), FixedRank X (r i)) :
    schemeGradedComplexDet X (n + 1) r E =
      schemeGradedBundleDet X (r 0) (E 0) *
        (schemeGradedComplexDet X n (fun i ↦ r i.succ) (fun i ↦ E i.succ))⁻¹ := by
  refine SchemeGradedPic.ext (schemeComplexDetClass_succ n r E) ?_
  rw [rankDeg_schemeGradedComplexDet, eulerCharFin_succ, SchemeGradedPic.rankDeg_mul,
    SchemeGradedPic.rankDeg_inv, rankDeg_schemeGradedBundleDet, rankDeg_schemeGradedComplexDet,
    sub_eq_add_neg]
/-- Evaluation of `schemeGradedComplexDet` on a family of free bundles $\mathcal{O}_X^{\oplus r_i}$.
-/
@[simp] theorem schemeGradedComplexDet_free (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ) :
    schemeGradedComplexDet X n r (fun i ↦ FixedRank.free X (r i)) = ⟨1, eulerCharFin n r⟩ :=
  SchemeGradedPic.ext (schemeComplexDetClass_free X n r) rfl
/-- **Termwise Short-Exact Multiplicativity of `schemeGradedComplexDet` in `SchemeGradedPic X`.** -/
theorem schemeGradedComplexDet_shortExact {n : ℕ} {r₁ r₃ : Fin n → ℕ}
    {E₁ : ∀ i : Fin n, FixedRank X (r₁ i)} {E₂ : ∀ i : Fin n, FixedRank X (r₁ i + r₃ i)}
    {E₃ : ∀ i : Fin n, FixedRank X (r₃ i)}
    {φ : ∀ i : Fin n, (E₁ i).obj.obj ⟶ (E₂ i).obj.obj}
    {ψ : ∀ i : Fin n, (E₂ i).obj.obj ⟶ (E₃ i).obj.obj} {w : ∀ i : Fin n, φ i ≫ ψ i = 0}
    (hS : ∀ i : Fin n, (ShortComplex.mk (φ i) (ψ i) (w i)).ShortExact) :
    schemeGradedComplexDet X n (fun i ↦ r₁ i + r₃ i) E₂ =
      schemeGradedComplexDet X n r₁ E₁ * schemeGradedComplexDet X n r₃ E₃ :=
  SchemeGradedPic.ext (schemeComplexDetClass_shortExact hS) (eulerCharFin_add n r₁ r₃)
/-- **Arbitrary Scheme Pullback Commutation of `schemeGradedComplexDet` along $f \colon Y \to X$.**
-/
theorem pullbackHom_schemeGradedComplexDet (f : Y ⟶ X) {n : ℕ} (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    SchemeGradedPic.pullbackHom f (schemeGradedComplexDet X n r E) =
      schemeGradedComplexDet Y n r (fun i ↦ (FixedRank.pullback f).obj (E i)) :=
  SchemeGradedPic.ext (schemeComplexDetClass_pullback f r E) rfl
/-- **Acyclic $3$-Term Bundle Complex Triviality in `SchemeGradedPic X`.** -/
theorem schemeGradedComplexDet_three_of_shortExact {r₁ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
    {φ : E₁.obj.obj ⟶ E₂.obj.obj} {ψ : E₂.obj.obj ⟶ E₃.obj.obj} {w : φ ≫ ψ = 0}
    (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    schemeGradedComplexDet X 3 ![r₁, r₁ + r₃, r₃]
      (fun i ↦ match i with | 0 => E₁ | 1 => E₂ | 2 => E₃) = 1 := by
  refine SchemeGradedPic.ext ?_ ?_
  · rw [lineClass_schemeGradedComplexDet, SchemeGradedPic.lineClass_one,
      schemeComplexDetClass_def, Fin.prod_univ_three]
    have h2 : ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) = 1 := by decide
    rw [Fin.val_zero, pow_zero, zpow_one, Fin.val_one, pow_one, zpow_neg_one, h2, zpow_one]
    change schemeBundleDetClass X r₁ E₁ * (schemeBundleDetClass X (r₁ + r₃) E₂)⁻¹ *
        schemeBundleDetClass X r₃ E₃ = 1
    rw [schemeBundleDetClass_shortExact hS, mul_inv_rev,
      mul_comm (schemeBundleDetClass X r₃ E₃)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul,
      inv_mul_cancel]
  · rw [rankDeg_schemeGradedComplexDet, SchemeGradedPic.rankDeg_one, eulerCharFin_three]
    change (r₁ : ℤ) - ((r₁ + r₃ : ℕ) : ℤ) + (r₃ : ℤ) = 0
    push_cast
    ring
/-- **Flat Base-Change Exactness & Derived-Perfect Mapping-Cone Synthesis.** -/
theorem flat_pullback_schemeGradedShortExact
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : Y ⟶ X) [Flat f] {r₁ r₃ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
    {φ : E₁.obj.obj ⟶ E₂.obj.obj} {ψ : E₂.obj.obj ⟶ E₃.obj.obj} {hcomp : φ ≫ ψ = 0}
    (hS : (ShortComplex.mk φ ψ hcomp).ShortExact) :
    let cone := CochainComplex.mappingCone ((CochainComplex.singleFunctor X.Modules 0).map φ)
    ((ShortComplex.mk φ ψ hcomp).map (Scheme.Modules.pullback f)).ShortExact ∧
      SchemeGradedPic.pullbackHom f (schemeGradedBundleDet X (r₁ + r₃) E₂) =
        schemeGradedBundleDet Y r₁ ((FixedRank.pullback f).obj E₁) *
          schemeGradedBundleDet Y r₃ ((FixedRank.pullback f).obj E₃) ∧
      derivedPerfect X (DerivedCategory.Q.obj cone) ∧
      derivedPerfect Y
        ((Scheme.Modules.pullback f).mapDerivedCategory.obj (DerivedCategory.Q.obj cone)) := by
  intro cone
  have hcone := mappingCone_fixedRank_derivedPerfect_pullback.{u, v, w} f E₁ E₂ φ
  refine ⟨pullback_shortExact_of_flat f hS, ?_, hcone.1, hcone.2⟩
  rw [schemeGradedBundleDet_shortExact hS, map_mul, pullbackHom_schemeGradedBundleDet,
    pullbackHom_schemeGradedBundleDet]
end SchemeGradedDeterminants

/-! ### 3. Knudsen–Mumford Determinant of Cohomology on Curves, Riemann–Roch & Deligne Twists -/

section CurveGradedCohomologyDeterminant
/-- Whenever $H^0(C, E)$ and $H^1(C, E)$ are finite-dimensional over a field $K$, the cohomological
determinant space `curveCohomologyDet K E` is an invertible $K$-module. -/
theorem invertible_curveCohomologyDet_of_finiteDimensional (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r)
    [FiniteDimensional K (Cohomology E.obj.obj 0)] [FiniteDimensional K (Cohomology E.obj.obj 1)] :
    Module.Invertible K (curveCohomologyDet K E) := by
  refine Module.invertible_knudsenMumfordDet (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [Module.rankAtStalk_eq_finrank_of_free]
    rfl
  · rw [Module.rankAtStalk_eq_finrank_of_free]
    rfl
/-- The **Knudsen–Mumford graded determinant of cohomology**
$\det^{\mathbb{Z}}_K R\Gamma(C, E) := \bigl([\det_K H^\bullet(C, E)],\, \chi(C, E)\bigr) \in
\mathrm{Pic}^{\mathbb{Z}}(K)$ of a fixed-rank vector bundle $E$ over $C / \mathrm{Spec}(K)$. -/
noncomputable def curveGradedCohomologyDet (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r)
    [Module.Invertible K (curveCohomologyDet K E)] : GradedPic K :=
  ⟨CommRing.Pic.mk K (curveCohomologyDet K E), curveCohomologyEuler K E⟩
/-- Definitional equation for `curveGradedCohomologyDet`. -/
theorem curveGradedCohomologyDet_def (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r)
    [Module.Invertible K (curveCohomologyDet K E)] :
    curveGradedCohomologyDet K E =
      ⟨CommRing.Pic.mk K (curveCohomologyDet K E), curveCohomologyEuler K E⟩ := rfl
/-- Underlying Picard class in `CommRing.Pic K` of `curveGradedCohomologyDet K E`. -/
@[simp] theorem lineClass_curveGradedCohomologyDet (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r)
    [Module.Invertible K (curveCohomologyDet K E)] :
    (curveGradedCohomologyDet K E).lineClass = CommRing.Pic.mk K (curveCohomologyDet K E) := rfl
/-- Integer Euler-characteristic degree `χ(C, E)` of `curveGradedCohomologyDet K E`. -/
@[simp] theorem rankDeg_curveGradedCohomologyDet (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r)
    [Module.Invertible K (curveCohomologyDet K E)] :
    (curveGradedCohomologyDet K E).rankDeg = curveCohomologyEuler K E := rfl
/-- **Isomorphism Invariance of `curveGradedCohomologyDet`.** -/
theorem curveGradedCohomologyDet_congr (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r₁ r₂ : ℕ} {E : FixedRank C r₁} {F : FixedRank C r₂}
    (e : E.obj.obj ≅ F.obj.obj) [Module.Invertible K (curveCohomologyDet K E)]
    [Module.Invertible K (curveCohomologyDet K F)] :
    curveGradedCohomologyDet K E = curveGradedCohomologyDet K F :=
  GradedPic.ext (CommRing.Pic.mk_eq_mk_iff.mpr ⟨curveCohomologyDetCongrEquiv K e⟩)
    (curveCohomologyEuler_congr K e)

section RegularProperCurveSynthesis
variable (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
/-- Over `Spec K`, the Picard-class component of `curveGradedCohomologyDet K E` equals `1`. -/
theorem lineClass_curveGradedCohomologyDet_eq_one {r : ℕ} (E : FixedRank C r) :
    (curveGradedCohomologyDet K E).lineClass = 1 := pic_mk_curveCohomologyDet K E
/-- **Point-Base Normalization of `curveGradedCohomologyDet`** on a regular proper curve $C / K$:
`curveGradedCohomologyDet K E = ⟨1, curveCohomologyEuler K E⟩`. -/
theorem curveGradedCohomologyDet_eq_mk_one {r : ℕ} (E : FixedRank C r) :
    curveGradedCohomologyDet K E = ⟨1, curveCohomologyEuler K E⟩ :=
  GradedPic.ext (pic_mk_curveCohomologyDet K E) rfl
/-- **Curve Short-Exact Multiplicativity in `GradedPic K`.** -/
theorem curveGradedCohomologyDet_shortExact {r₁ r₂ r₃ : ℕ}
    {E₁ : FixedRank C r₁} {E₂ : FixedRank C r₂} {E₃ : FixedRank C r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) :
    curveGradedCohomologyDet K E₂ =
      curveGradedCohomologyDet K E₁ * curveGradedCohomologyDet K E₃ := by
  rw [curveGradedCohomologyDet_eq_mk_one, curveGradedCohomologyDet_eq_mk_one,
    curveGradedCohomologyDet_eq_mk_one, GradedPic.mk_mul_mk, one_mul,
    curveCohomologyEuler_shortExact K hS]
/-- **Atiyah–Weil Determinant Riemann–Roch for `curveGradedCohomologyDet` (`rankDeg` form).** -/
theorem rankDeg_curveGradedCohomologyDet_eq_riemannRoch
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r) :
    (curveGradedCohomologyDet K E).rankDeg =
      ((FiniteLocallyFreeSheaf.determinant C r).obj E).eulerDegree K +
        (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [rankDeg_curveGradedCohomologyDet]
  exact curveCohomologyEuler_eq_eulerDegree_determinant_add K E
/-- **Full `GradedPic K` Atiyah–Weil Determinant Riemann–Roch Formula** on $C / K$. -/
theorem curveGradedCohomologyDet_eq_riemannRoch
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r) :
    curveGradedCohomologyDet K E =
      ⟨1, ((FiniteLocallyFreeSheaf.determinant C r).obj E).eulerDegree K +
        (r : ℤ) * (1 - (C.genus K : ℤ))⟩ := by
  rw [curveGradedCohomologyDet_eq_mk_one, curveCohomologyEuler_eq_eulerDegree_determinant_add K E]
/-- **Bridge from `schemeGradedBundleDet C r E` to `curveGradedCohomologyDet K E`.** -/
theorem rankDeg_curveGradedCohomologyDet_eq_of_schemeGradedBundleDet
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r) :
    (curveGradedCohomologyDet K E).rankDeg =
      LineBundleClass.eulerDegree K (schemeGradedBundleDet C r E).lineClass +
        (schemeGradedBundleDet C r E).rankDeg * (1 - (C.genus K : ℤ)) := by
  rw [rankDeg_curveGradedCohomologyDet_eq_riemannRoch, lineClass_schemeGradedBundleDet,
    schemeBundleDetClass_def, LineBundleClass.eulerDegree_mk, rankDeg_schemeGradedBundleDet]
/-- Free-bundle evaluation of `curveGradedCohomologyDet` in `GradedPic K`. -/
theorem curveGradedCohomologyDet_free [IsIntegrallyClosedIn K C.functionField] (r : ℕ) :
    curveGradedCohomologyDet K (FixedRank.free C r) = ⟨1, (r : ℤ) * (1 - (C.genus K : ℤ))⟩ := by
  rw [curveGradedCohomologyDet_eq_mk_one, curveCohomologyEuler_free]
/-- **Twisted Atiyah–Weil Determinant Riemann–Roch Formula in `GradedPic K`.** -/
theorem rankDeg_curveGradedCohomologyDet_twist
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r)
    (ℒ : InvertibleSheaf C) :
    (curveGradedCohomologyDet K (E.twist ℒ)).rankDeg =
      ((FiniteLocallyFreeSheaf.determinant C r).obj E).eulerDegree K +
        (r : ℤ) * ℒ.eulerDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [rankDeg_curveGradedCohomologyDet]
  exact curveCohomologyEuler_twist_eq_eulerDegree_determinant_add K E ℒ
/-- **Multiplicative First-Difference Twist Quotient in `GradedPic K`** (over *any* base field $K$).
-/
theorem curveGradedCohomologyDet_twist_div {r : ℕ} (E : FixedRank C r) (ℒ : InvertibleSheaf C) :
    curveGradedCohomologyDet K (E.twist ℒ) / curveGradedCohomologyDet K E =
      ⟨1, (r : ℤ) * ℒ.eulerDegree K⟩ := by
  refine GradedPic.ext ?_ ?_
  · rw [GradedPic.lineClass_div, lineClass_curveGradedCohomologyDet_eq_one,
      lineClass_curveGradedCohomologyDet_eq_one, div_one]
  · rw [GradedPic.rankDeg_div, rankDeg_curveGradedCohomologyDet, rankDeg_curveGradedCohomologyDet,
      curveCohomologyEuler_twist_sub]
/-- **First-Difference Twist Linearity on Curves** (over any base field $K$). -/
theorem curveTwistFirstDiff_eq {r : ℕ} (E : FixedRank C r) (ℒ : InvertibleSheaf C) :
    curveCohomologyEuler K (E.twist ℒ) - curveCohomologyEuler K E =
      (r : ℤ) * ℒ.eulerDegree K := curveCohomologyEuler_twist_sub K E ℒ
/-- **Second-Difference Twist Vanishing (Iterated Twist Form)** on relative-dimension-$1$ curves. -/
theorem curveTwistSecondDiff_iterated_eq_zero {r : ℕ} (E : FixedRank C r)
    (ℒ₁ ℒ₂ : InvertibleSheaf C) :
    curveCohomologyEuler K ((E.twist ℒ₁).twist ℒ₂) - curveCohomologyEuler K (E.twist ℒ₁) -
        curveCohomologyEuler K (E.twist ℒ₂) + curveCohomologyEuler K E = 0 := by
  have h1 := curveCohomologyEuler_twist_sub K (E.twist ℒ₁) ℒ₂
  have h2 := curveCohomologyEuler_twist_sub K E ℒ₂
  linarith
/-- **Second-Difference Twist Vanishing (Tensor-Product Form)** on relative-dimension-$1$ curves. -/
theorem curveTwistSecondDiff_tensorProduct_eq_zero {r : ℕ} (E : FixedRank C r)
    (ℒ₁ ℒ₂ : InvertibleSheaf C) :
    curveCohomologyEuler K (E.twist (InvertibleSheaf.tensorProduct ℒ₁ ℒ₂)) -
        curveCohomologyEuler K (E.twist ℒ₁) - curveCohomologyEuler K (E.twist ℒ₂) +
        curveCohomologyEuler K E = 0 := by
  have hiso : ((E.twist ℒ₁).twist ℒ₂).obj.obj ≅
      (E.twist (InvertibleSheaf.tensorProduct ℒ₁ ℒ₂)).obj.obj :=
    (Scheme.Modules.isFiniteLocallyFree C).ι.mapIso
      ((FixedRank.toFiniteLocallyFree C r).mapIso (FixedRank.twistTensorProductIso E ℒ₁ ℒ₂))
  rw [← curveCohomologyEuler_congr K hiso]
  exact curveTwistSecondDiff_iterated_eq_zero K E ℒ₁ ℒ₂
/-- **Multiplicative Second-Difference Twist Vanishing in `GradedPic K`.** -/
theorem curveGradedCohomologyDet_twist_secondDiff_eq_one {r : ℕ} (E : FixedRank C r)
    (ℒ₁ ℒ₂ : InvertibleSheaf C) :
    curveGradedCohomologyDet K (E.twist (InvertibleSheaf.tensorProduct ℒ₁ ℒ₂)) *
        (curveGradedCohomologyDet K (E.twist ℒ₁))⁻¹ *
        (curveGradedCohomologyDet K (E.twist ℒ₂))⁻¹ * curveGradedCohomologyDet K E = 1 := by
  rw [GradedPic.eq_one_iff]
  refine ⟨?_, ?_⟩
  · simp only [GradedPic.lineClass_mul, GradedPic.lineClass_inv,
      lineClass_curveGradedCohomologyDet_eq_one, inv_one, mul_one]
  · simp only [GradedPic.rankDeg_mul, GradedPic.rankDeg_inv, rankDeg_curveGradedCohomologyDet]
    have h := curveTwistSecondDiff_tensorProduct_eq_zero K E ℒ₁ ℒ₂
    linarith
end RegularProperCurveSynthesis

section DeligneTwistPolarizationBridge
/-- Isomorphism-invariant twisted Euler characteristic $L \mapsto \chi(C, E \otimes L)$ descended to
`LineBundleClass C`. -/
noncomputable def curveTwistEulerMap (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r) (L : LineBundleClass C) : ℤ :=
  LineBundleClass.lift (fun ℒ : InvertibleSheaf C ↦ curveCohomologyEuler K (E.twist ℒ))
    (fun _ _ ⟨e⟩ ↦ curveCohomologyEuler_congr K ((Scheme.Modules.isFiniteLocallyFree C).ι.mapIso
      ((FixedRank.toFiniteLocallyFree C r).mapIso (FixedRank.twistCongr (Iso.refl E)
        (ObjectProperty.isoMk (SheafOfModules.isInvertible C) e))))) L
/-- Definitional equation for `curveTwistEulerMap`. -/
theorem curveTwistEulerMap_def (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r) (L : LineBundleClass C) :
    curveTwistEulerMap K E L =
      LineBundleClass.lift (fun ℒ : InvertibleSheaf C ↦ curveCohomologyEuler K (E.twist ℒ))
        (fun _ _ ⟨e⟩ ↦ curveCohomologyEuler_congr K ((Scheme.Modules.isFiniteLocallyFree C).ι.mapIso
          ((FixedRank.toFiniteLocallyFree C r).mapIso (FixedRank.twistCongr (Iso.refl E)
            (ObjectProperty.isoMk (SheafOfModules.isInvertible C) e))))) L := rfl
/-- Evaluating `curveTwistEulerMap K E` on `[ℒ]` recovers `curveCohomologyEuler K (E.twist ℒ)`. -/
@[simp] theorem curveTwistEulerMap_mk (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r) (ℒ : InvertibleSheaf C) :
    curveTwistEulerMap K E (LineBundleClass.mk ℒ) = curveCohomologyEuler K (E.twist ℒ) := by
  rw [curveTwistEulerMap_def, LineBundleClass.lift_mk]
/-- Evaluating `curveTwistEulerMap K E` at `1` recovers `curveCohomologyEuler K E`. -/
@[simp] theorem curveTwistEulerMap_one (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r) :
    curveTwistEulerMap K E 1 = curveCohomologyEuler K E := by
  rw [← LineBundleClass.mk_trivial, curveTwistEulerMap_mk]
  exact curveCohomologyEuler_congr K ((Scheme.Modules.isFiniteLocallyFree C).ι.mapIso
    ((FixedRank.toFiniteLocallyFree C r).mapIso (FixedRank.twistTrivialIso E)))
/-- Multiplicative `GradedPic K`-valued twist determinant map on `LineBundleClass C`. -/
noncomputable def curveTwistGradedDetMap (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r) (L : LineBundleClass C) : GradedPic K :=
  ⟨1, curveTwistEulerMap K E L⟩
/-- Definitional equation for `curveTwistGradedDetMap`. -/
theorem curveTwistGradedDetMap_def (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {r : ℕ} (E : FixedRank C r) (L : LineBundleClass C) :
    curveTwistGradedDetMap K E L = ⟨1, curveTwistEulerMap K E L⟩ := rfl

section RegularProperDeligneBridge
variable (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
/-- Affine-linear decomposition of `curveTwistEulerMap K E` on `LineBundleClass C`. -/
theorem curveTwistEulerMap_eq_add_mul_eulerDegree {r : ℕ} (E : FixedRank C r)
    (L : LineBundleClass C) :
    curveTwistEulerMap K E L =
      curveCohomologyEuler K E + (r : ℤ) * LineBundleClass.eulerDegree K L := by
  obtain ⟨ℒ, rfl⟩ := LineBundleClass.mk_surjective L
  rw [curveTwistEulerMap_mk, LineBundleClass.eulerDegree_mk]
  have hsub := curveCohomologyEuler_twist_sub K E ℒ
  linarith
/-- **Additive Deligne Twist Pairing Vanishing on Curves (`dim S = 0`).** -/
@[simp] theorem deligneAdditivePairing_curveTwistEulerMap_eq_zero {r : ℕ} (E : FixedRank C r)
    (L₁ L₂ : LineBundleClass C) : deligneAdditivePairing (curveTwistEulerMap K E) L₁ L₂ = 0 := by
  have hmul : LineBundleClass.eulerDegree K (L₁ * L₂) =
      LineBundleClass.eulerDegree K L₁ + LineBundleClass.eulerDegree K L₂ := by
    have h := map_add (LineBundleClass.eulerDegreeAddHom K)
      (Additive.ofMul L₁) (Additive.ofMul L₂)
    rwa [← ofMul_mul, LineBundleClass.eulerDegreeAddHom_apply,
      LineBundleClass.eulerDegreeAddHom_apply, LineBundleClass.eulerDegreeAddHom_apply,
      toMul_ofMul, toMul_ofMul, toMul_ofMul] at h
  rw [deligneAdditivePairing_def, curveTwistEulerMap_eq_add_mul_eulerDegree,
    curveTwistEulerMap_eq_add_mul_eulerDegree, curveTwistEulerMap_eq_add_mul_eulerDegree,
    curveTwistEulerMap_one, hmul]
  ring
/-- Evaluating `curveTwistGradedDetMap K E` on `[ℒ]` recovers `curveGradedCohomologyDet K (E.twist
ℒ)`. -/
@[simp] theorem curveTwistGradedDetMap_mk {r : ℕ} (E : FixedRank C r) (ℒ : InvertibleSheaf C) :
    curveTwistGradedDetMap K E (LineBundleClass.mk ℒ) =
      curveGradedCohomologyDet K (E.twist ℒ) := by
  rw [curveTwistGradedDetMap_def, curveTwistEulerMap_mk, curveGradedCohomologyDet_eq_mk_one]
/-- Evaluating `curveTwistGradedDetMap K E` at `1` recovers `curveGradedCohomologyDet K E`. -/
@[simp] theorem curveTwistGradedDetMap_one {r : ℕ} (E : FixedRank C r) :
    curveTwistGradedDetMap K E 1 = curveGradedCohomologyDet K E := by
  rw [curveTwistGradedDetMap_def, curveTwistEulerMap_one, curveGradedCohomologyDet_eq_mk_one]
/-- **Multiplicative Deligne Pairing Vanishing of `curveTwistGradedDetMap` in `GradedPic K`.** -/
@[simp] theorem delignePairingOfDet_curveTwistGradedDetMap_eq_one {r : ℕ} (E : FixedRank C r)
    (L₁ L₂ : LineBundleClass C) : delignePairingOfDet (curveTwistGradedDetMap K E) L₁ L₂ = 1 := by
  rw [delignePairingOfDet_def, GradedPic.eq_one_iff]
  refine ⟨?_, ?_⟩
  · simp only [curveTwistGradedDetMap_def, GradedPic.lineClass_mul, GradedPic.lineClass_inv,
      inv_one, mul_one]
  · simp only [curveTwistGradedDetMap_def, GradedPic.rankDeg_mul, GradedPic.rankDeg_inv]
    have h0 := deligneAdditivePairing_curveTwistEulerMap_eq_zero K E L₁ L₂
    rw [deligneAdditivePairing_def] at h0
    linarith
/-- Every `curveTwistGradedDetMap K E` satisfies `IsQuadraticDetMap` (`DeligneCurvePairing`). -/
theorem isQuadraticDetMap_curveTwistGradedDetMap {r : ℕ} (E : FixedRank C r) :
    IsQuadraticDetMap (curveTwistGradedDetMap K E) := by
  refine (isQuadraticDetMap_iff_mul_left _).mpr fun L₁ L₂ M ↦ ?_
  simp only [delignePairingOfDet_curveTwistGradedDetMap_eq_one, mul_one]
end RegularProperDeligneBridge

/-- **Relative Rank-$r$ Bundle Twist Determinant-Degree Model** over a $1$-dimensional base $S$. -/
def curveTwistRelativeDetEuler (r g e₀ : ℤ) (x : Multiplicative (ℤ × ℤ)) : ℤ :=
  e₀ + r * relativeCurveDetEuler g x
/-- Definitional equation for `curveTwistRelativeDetEuler`. -/
theorem curveTwistRelativeDetEuler_def (r g e₀ : ℤ) (x : Multiplicative (ℤ × ℤ)) :
    curveTwistRelativeDetEuler r g e₀ x = e₀ + r * relativeCurveDetEuler g x := rfl
/-- **Rank-$r$ Deligne Polarization Scaling over a $1$-Dimensional Base.** -/
@[simp] theorem deligneAdditivePairing_curveTwistRelativeDetEuler (r g e₀ d₁ b₁ d₂ b₂ : ℤ) :
    deligneAdditivePairing (curveTwistRelativeDetEuler r g e₀)
        (Multiplicative.ofAdd (d₁, b₁)) (Multiplicative.ofAdd (d₂, b₂)) =
      r * (d₁ * b₂ + b₁ * d₂) := by
  rw [deligneAdditivePairing_def, curveTwistRelativeDetEuler_def, curveTwistRelativeDetEuler_def,
    curveTwistRelativeDetEuler_def, curveTwistRelativeDetEuler_def, ← ofAdd_add, Prod.mk_add_mk,
    relativeCurveDetEuler_ofAdd, relativeCurveDetEuler_ofAdd, relativeCurveDetEuler_ofAdd,
    show (1 : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (0, 0) from rfl,
    relativeCurveDetEuler_ofAdd]
  ring
end DeligneTwistPolarizationBridge
end CurveGradedCohomologyDeterminant

/-! ### 4. Joint Non-Vacuity Witnesses (`ℙ¹_ℚ`, `ℤ[√-5]`, `Spec ℤ`) & Sharpness Counterexamples -/

section JointWitnessesAndSharpness
/-- Concrete evaluation of `curveGradedCohomologyDet` on free bundles
$\mathcal{O}_{\mathbb{P}^1_K}^{\oplus r}$. -/
theorem curveGradedCohomologyDet_projectiveLine_free (K : Type u) [Field K] (r : ℕ) :
    curveGradedCohomologyDet K (FixedRank.free (projectiveLine K) r) = ⟨1, (r : ℤ)⟩ := by
  rw [curveGradedCohomologyDet_eq_mk_one, curveCohomologyEuler_projectiveLine_free]
/-- Concrete evaluation of `curveGradedCohomologyDet` on $\mathcal{O}_{\mathbb{P}^1_K}(n)^{\oplus
r}$. -/
theorem curveGradedCohomologyDet_projectiveLine_free_twist (K : Type u) [Field K] (r : ℕ) (n : ℤ) :
    curveGradedCohomologyDet K
        ((FixedRank.free (projectiveLine K) r).twist (projectiveLineTwistingBundle K n)) =
      ⟨1, (r : ℤ) * (n + 1)⟩ := by
  rw [curveGradedCohomologyDet_eq_mk_one, (curveCohomologyEuler_projectiveLine_free_twist K r n).1]

/-- **Dedekind $2$-Term Graded Complex Witness over $\mathbb{Z}[\sqrt{-5}]$.** The $2$-term
projective complex $\mathfrak{p} \to \mathbb{Z}[\sqrt{-5}]$ has `rankDeg = 0`,
`gradedComplexDet ≠ 1`, and exact order $2$ (`gradedComplexDet ^ 2 = 1`). -/
theorem gradedComplexDet_zsqrtdNegFive_two_witness :
    let r' : Fin 2 → ℕ := Fin.cons 1 (fun _ ↦ 1)
    ∃ (P : Fin 2 → Type) (instG : ∀ i, AddCommGroup (P i))
      (instM : ∀ i, Module (Zsqrtd (-5)) (P i)) (instF : ∀ i, Module.Finite (Zsqrtd (-5)) (P i))
      (instP : ∀ i, Module.Projective (Zsqrtd (-5)) (P i))
      (hr : ∀ (i : Fin 2) (p : PrimeSpectrum (Zsqrtd (-5))), Module.rankAtStalk (P i) p = r' i),
      (@gradedComplexDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr).rankDeg = 0 ∧
        @gradedComplexDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr ≠ 1 ∧
        (@gradedComplexDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr) ^ 2 = 1 := by
  intro r'
  obtain ⟨P, instG, instM, instF, instP, hr, hχ, hne, hsq⟩ :=
    complexPicDet_zsqrtdNegFive_two_ne_one
  refine ⟨P, instG, instM, instF, instP, hr, hχ, GradedPic.ne_one_of_lineClass_ne_one hne, ?_⟩
  refine GradedPic.ext ?_ ?_
  · rw [GradedPic.lineClass_pow, lineClass_gradedComplexDet]
    exact hsq
  · rw [GradedPic.rankDeg_pow, rankDeg_gradedComplexDet, hχ, mul_zero]
    rfl

/-- **Headline Joint Non-Vacuity Witness (`ℙ¹_ℚ`, `ℤ[√-5]`, and `Spec ℤ`).** -/
theorem jointDeterminantSynthesis_witness :
    let r' : Fin 2 → ℕ := Fin.cons 1 (fun _ ↦ 1)
    curveGradedCohomologyDet ℚ
        ((FixedRank.free (projectiveLine ℚ) 2).twist (projectiveLineTwistingBundle ℚ 3)) =
      ⟨1, 8⟩ ∧
    deligneAdditivePairing (curveTwistEulerMap ℚ (FixedRank.free (projectiveLine ℚ) 2))
        (LineBundleClass.mk (projectiveLineTwistingBundle ℚ 1))
        (LineBundleClass.mk (projectiveLineTwistingBundle ℚ 2)) = 0 ∧
    (∃ (P : Fin 2 → Type) (instG : ∀ i, AddCommGroup (P i))
        (instM : ∀ i, Module (Zsqrtd (-5)) (P i)) (instF : ∀ i, Module.Finite (Zsqrtd (-5)) (P i))
        (instP : ∀ i, Module.Projective (Zsqrtd (-5)) (P i))
        (hr : ∀ (i : Fin 2) (p : PrimeSpectrum (Zsqrtd (-5))), Module.rankAtStalk (P i) p = r' i),
        (@gradedComplexDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr).rankDeg = 0 ∧
          @gradedComplexDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr ≠ 1 ∧
          (@gradedComplexDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr) ^ 2 = 1) ∧
    schemeGradedBundleDet (Spec (.of ℤ)) 2 (FixedRank.free (Spec (.of ℤ)) 2) ≠ 1 ∧
    SchemeGradedPic.pullbackHom (𝟙 (Spec (.of ℤ)))
        (schemeGradedComplexDet (Spec (.of ℤ)) 2 ![1, 1]
          (fun i ↦ FixedRank.free (Spec (.of ℤ)) (![1, 1] i))) = 1 := by
  intro r'
  refine ⟨?_, deligneAdditivePairing_curveTwistEulerMap_eq_zero ℚ _ _ _,
    gradedComplexDet_zsqrtdNegFive_two_witness,
    schemeGradedBundleDet_free_ne_one (Spec (.of ℤ)) (by decide : 1 ≤ 2), ?_⟩
  · rw [curveGradedCohomologyDet_projectiveLine_free_twist]
    norm_num
  · rw [SchemeGradedPic.pullbackHom_id_apply, schemeGradedComplexDet_free, eulerCharFin_two]
    simp

/-- **Infinite-Dimensionality of `Polynomial K` (`¬ FiniteDimensional K (Polynomial K)`).** -/
theorem affineLine_polynomial_not_finiteDimensional (K : Type u) [Field K] :
    ¬ FiniteDimensional K (Polynomial K) := by
  intro hfd
  have hfin : Finite ℕ :=
    (FiniteDimensional.fintypeBasisIndex (Polynomial.basisMonomials K)).finite
  exact not_finite ℕ

/-- Explicit $K$-linear isomorphism $H^0(\mathbb{A}^1_K, \mathcal{O}_{\mathbb{A}^1_K}) \simeq_K
K[X]$ identifying global functions on `affineLine K` with univariate polynomials over $K$. -/
noncomputable def affineLineGlobalSectionsEquivPolynomial (K : Type u) [Field K] :
    Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0 ≃ₗ[K] Polynomial K := by
  let A := MvPolynomial (ULift.{u} (Fin 1)) K
  let eSpec : affineLine K ≅ Spec (.of A) := AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)
  let _ : Algebra K Γ(affineLine K, ⊤) :=
    (((affineLine K).baseRingToStructurePresheaf K).app (Opposite.op ⊤)).hom.toAlgebra
  let ringIso : Γ(affineLine K, ⊤) ≃+* A :=
    (Scheme.Γ.mapIso eSpec.symm.op ≪≫ Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have hcomm : ∀ r : K, ringIso (algebraMap K Γ(affineLine K, ⊤) r) = algebraMap K A r := by
    intro r
    have hbase : ((affineLine K).baseRingToStructurePresheaf K).app (Opposite.op ⊤) r =
        (affineLine K ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r) := by
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      exact baseRingToGlobalSections_apply K (affineLine K) r
    have hover : eSpec.inv ≫ affineLine K ↘ Spec (.of K) =
        Spec.map (CommRingCat.ofHom MvPolynomial.C) := AffineSpace.SpecIso_inv_over (.of K)
    have hmap : (Scheme.ΓSpecIso (.of K)).inv ≫ (affineLine K ↘ Spec (.of K)).appTop ≫
        eSpec.inv.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom = CommRingCat.ofHom MvPolynomial.C := by
      rw [← Scheme.Hom.comp_appTop_assoc, hover, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (Scheme.ΓSpecIso (.of A)).hom (eSpec.inv.appTop
      (((affineLine K).baseRingToStructurePresheaf K).app (Opposite.op ⊤) r)) = MvPolynomial.C r
    rw [hbase]
    exact ConcreteCategory.congr_hom hmap r
  let toPoly : A →ₐ[K] Polynomial K := MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  let fromPoly : Polynomial K →ₐ[K] A := Polynomial.aeval (MvPolynomial.X (ULift.up (0 : Fin 1)))
  let polyAlgEquiv : A ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom toPoly fromPoly
      (Polynomial.algHom_ext (by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        change (MvPolynomial.aeval (fun _ : ULift.{u} (Fin 1) ↦ Polynomial.X))
            ((Polynomial.aeval (MvPolynomial.X (ULift.up (0 : Fin 1)))) Polynomial.X) =
          Polynomial.X
        rw [Polynomial.aeval_X, MvPolynomial.aeval_X]))
      (MvPolynomial.algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        change (Polynomial.aeval (MvPolynomial.X (ULift.up (0 : Fin 1))))
            ((MvPolynomial.aeval (fun _ : ULift.{u} (Fin 1) ↦ Polynomial.X)) (MvPolynomial.X i)) =
          MvPolynomial.X i
        rw [MvPolynomial.aeval_X, Polynomial.aeval_X]
        rcases i with ⟨j⟩
        fin_cases j
        rfl)
  exact (((trivialCohomologyBaseLinearEquiv K (affineLine K) 0).trans
    ((cohomologyZeroBaseLinearEquiv K (affineLine K) _).trans
      (structureSheafSectionsBaseLinearEquiv K (affineLine K)))).trans
    (AlgEquiv.ofRingEquiv (f := ringIso) hcomm).toLinearEquiv).trans polyAlgEquiv.toLinearEquiv

/-- **Sharpness Counterexample 1: Non-Properness Failure on the Affine Line (`affineLine K`).** -/
theorem affineLine_not_proper_cohomology_sharpness (K : Type u) [Field K] :
    Nonempty (Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0 ≃ₗ[K] Polynomial K) ∧
      ¬ FiniteDimensional K (Polynomial K) ∧
      ¬ IsProper (affineLine K ↘ Spec (.of K)) ∧
      ¬ FiniteDimensional K (Cohomology (InvertibleSheaf.trivial (affineLine K)).obj 0) ∧
      curveCohomologyEuler K (FixedRank.free (affineLine K) 1) ≠
        curveCohomologyEuler K (FixedRank.free (projectiveLine K) 1) := by
  have haff := curveCohomologyEuler_affineLine_free_one_eq_zero K
  exact ⟨⟨affineLineGlobalSectionsEquivPolynomial K⟩,
    affineLine_polynomial_not_finiteDimensional K, haff.1, haff.2.1, haff.2.2.2⟩

/-- **Sharpness Counterexample 2: Koszul-Sign & Projectivity Necessity over $\mathbb{Z}$.** -/
theorem koszulSign_and_projectivity_sharpness
    (hr1 : ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ℤ p = 1 :=
      congrFun Module.rankAtStalk_self) :
    (directSumDetEquiv ℤ 1 1 ℤ ℤ hr1 hr1).trans ((LinearEquiv.prodComm ℤ ℤ ℤ).exteriorPower 2) ≠
        (TensorProduct.comm ℤ (⋀[ℤ]^1 ℤ) (⋀[ℤ]^1 ℤ)).trans
          (directSumDetEquiv ℤ 1 1 ℤ ℤ hr1 hr1) ∧
      Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      ¬ Module.Projective ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      gradedKnudsenMumfordPic ℤ 1 1 ℤ ℤ hr1 hr1 = 1 := by
  have hres := int_mul_two_resolution_not_projective_cokernel hr1
  refine ⟨not_comm_unsigned_directSumDetEquiv_int hr1, hres.2.2.2.1, hres.2.2.2.2.1, ?_⟩
  exact GradedPic.ext hres.2.2.2.2.2 (sub_self 1)

/-- **Sharpness Counterexample 3: Necessity of `[Nontrivial R]` in
`gradedComplexDet_three_of_exact`.** -/
theorem gradedComplexDet_subsingleton_nontrivial_sharpness :
    ∃ (hr : ∀ (i : Fin 3) (p : PrimeSpectrum PUnit),
        Module.rankAtStalk (R := PUnit) ((fun _ : Fin 3 ↦ PUnit) i) p = ![1, 1, 1] i),
      Function.Injective (0 : PUnit →ₗ[PUnit] PUnit) ∧
        Function.Exact (0 : PUnit →ₗ[PUnit] PUnit) (0 : PUnit →ₗ[PUnit] PUnit) ∧
        Function.Surjective (0 : PUnit →ₗ[PUnit] PUnit) ∧
        gradedComplexDet PUnit 3 ![1, 1, 1] (fun _ ↦ PUnit) hr ≠ 1 := by
  refine ⟨fun _ p ↦ False.elim (isEmptyElim p), fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ Subsingleton.elim _ _⟩,
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, ?_⟩
  apply GradedPic.ne_one_of_rankDeg_ne_zero
  rw [rankDeg_gradedComplexDet, eulerCharFin_three]
  decide
end JointWitnessesAndSharpness

end AlgebraicGeometry.Arakelov
