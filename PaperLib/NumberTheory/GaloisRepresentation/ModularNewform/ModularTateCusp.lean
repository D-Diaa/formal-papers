module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularJLine
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant

import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.Unramified.Basic

/-!
# Formal Tate Curve Splitting and Smoothness at the Cusps of `X₁(L)`

This module develops the formal-neighborhood algebra at the cusp `j = ∞` of the modular curve
`Y₁(L)` over a discrete valuation ring `R` in which `L` is invertible (`5 ≤ L`):

1. **Ultrametric norm on Laurent series**: the `X`-adic absolute value `laurentAbs K` equips
   `WithAbs (laurentAbs K)` with a complete ultrametric normed field structure for any field `K`.
2. **Splitting of finite étale algebras with full sections**: over an integral domain `S`, a finite
   étale `S`-algebra `B` equipped with pairwise distinct sections `σ : ι → (B →ₐ[S] S)` exhausting
   all geometric points over an algebraically closed extension of `S` splits canonically as
   `B ≃ₐ[S] (ι → S)`.
3. **Cyclic power-series invariants**: for an integral domain `R` with `IsUnit (L : R)` and a
   primitive `L`-th root of unity `ζ ∈ R`, the subring of `R⟦X⟧` fixed by `X ↦ ζ^h X` (`h ∈ H`)
   for any subgroup `H ≤ Multiplicative (ZMod L)` of order `m ∣ L` is isomorphic to `R⟦X⟧` via
   `g ↦ g(X^m)`.
4. **Formal-completion comparison for integral closures**: if `B = integralClosure R[X] F` is
   finite over `R[X]` and `φ : R⟦X⟧ ⊗_{R[X]} B →ₐ[R⟦X⟧] C` is injective into an `R⟦X⟧`-algebra
   with `X` regular on `C` and `X ^ N • C ⊆ range φ`, then `φ` is bijective.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), Chapter 10.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151**, Chapter V.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Polynomial PowerSeries TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open scoped LaurentSeries

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp

universe u

/-! ### 1. Complete Ultrametric Norm on Laurent Series `K⸨X⸩` -/

section LaurentNorm

/-- The `X`-adic absolute value `f ↦ 2^{-ord(f)}` on `LaurentSeries K`. -/
noncomputable def laurentAbs (K : Type u) [Field K] : AbsoluteValue (LaurentSeries K) ℝ where
  toFun f := by
    classical
    exact if f = 0 then 0 else (2 : ℝ) ^ (-f.order)
  map_mul' f g := by
    classical
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    have hfg : f * g ≠ 0 := mul_ne_zero hf hg
    simp only [hf, hg, hfg, ↓reduceIte]
    rw [HahnSeries.order_mul_of_ne_zero (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hf)
      (HahnSeries.leadingCoeff_ne_zero.mpr hg)), neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  nonneg' f := by
    classical
    split_ifs
    · exact le_rfl
    · positivity
  eq_zero' f := by
    classical
    split_ifs with hf
    · simp [hf]
    · simp only [hf, iff_false]
      exact ne_of_gt (by positivity)
  add_le' f g := by
    classical
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp only [hfg, hf, hg, ↓reduceIte]
      positivity
    simp only [hf, hg, hfg, ↓reduceIte]
    have hord : min f.order g.order ≤ (f + g).order :=
      HahnSeries.min_order_le_order_add hfg
    have hmax : (2 : ℝ) ^ (-(f + g).order) ≤ max ((2 : ℝ) ^ (-f.order)) ((2 : ℝ) ^ (-g.order)) := by
      rcases le_total f.order g.order with hle | hle
      · rw [min_eq_left hle] at hord
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord)) (le_max_left _ _)
      · rw [min_eq_right hle] at hord
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord)) (le_max_right _ _)
    have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-f.order) := by positivity
    have hnn2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-g.order) := by positivity
    exact hmax.trans (max_le (le_add_of_nonneg_right hnn2) (le_add_of_nonneg_left hnn1))

theorem laurentAbs_apply_of_ne_zero {K : Type u} [Field K] {f : LaurentSeries K} (hf : f ≠ 0) :
    laurentAbs K f = (2 : ℝ) ^ (-f.order) := by
  classical
  simp [laurentAbs, hf]

theorem laurentAbs_add_le_max {K : Type u} [Field K] (f g : LaurentSeries K) :
    laurentAbs K (f + g) ≤ max (laurentAbs K f) (laurentAbs K g) := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hfg : f + g = 0
  · simp [hfg]
  rw [laurentAbs_apply_of_ne_zero hfg, laurentAbs_apply_of_ne_zero hf,
    laurentAbs_apply_of_ne_zero hg]
  have hord : min f.order g.order ≤ (f + g).order := HahnSeries.min_order_le_order_add hfg
  rcases le_total f.order g.order with hle | hle
  · rw [min_eq_left hle] at hord
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord)) (le_max_left _ _)
  · rw [min_eq_right hle] at hord
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hord)) (le_max_right _ _)

/-- `WithAbs (laurentAbs K)` is an ultrametric normed field. -/
instance isUltrametricDist_withAbs_laurentAbs (K : Type u) [Field K] :
    IsUltrametricDist (WithAbs (laurentAbs K)) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun f g ↦ by
    change laurentAbs K (WithAbs.equiv (laurentAbs K) f + WithAbs.equiv (laurentAbs K) g) ≤
      max (laurentAbs K (WithAbs.equiv (laurentAbs K) f))
        (laurentAbs K (WithAbs.equiv (laurentAbs K) g))
    exact laurentAbs_add_le_max _ _

private theorem laurentAbs_lt_zpow_iff {K : Type u} [Field K] (f : LaurentSeries K) (m : ℤ) :
    laurentAbs K f < (2 : ℝ) ^ (-m) ↔ ∀ j ≤ m, f.coeff j = 0 := by
  classical
  by_cases hf : f = 0
  · simp only [hf, map_zero, HahnSeries.coeff_zero, implies_true, iff_true]
    positivity
  rw [laurentAbs_apply_of_ne_zero hf, zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2),
    neg_lt_neg_iff]
  constructor
  · intro hlt j hj
    exact HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_lt hlt)
  · intro hz
    by_contra hle
    push Not at hle
    have hlc : f.leadingCoeff = f.coeff f.order := HahnSeries.leadingCoeff_eq
    exact HahnSeries.leadingCoeff_ne_zero.mpr hf (hlc.trans (hz f.order hle))

/-- `WithAbs (laurentAbs K)` is complete for the `X`-adic ultrametric norm. -/
instance completeSpace_withAbs_laurentAbs (K : Type u) [Field K] :
    CompleteSpace (WithAbs (laurentAbs K)) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let u' : ℕ → LaurentSeries K := fun n ↦ WithAbs.equiv (laurentAbs K) (u n)
  have hbound : ∀ m : ℤ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
      ∀ j ≤ m, (u' p).coeff j = (u' q).coeff j := by
    intro m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((2 : ℝ) ^ (-m)) (by positivity)
    refine ⟨N, fun p hp q hq j hj ↦ ?_⟩
    have hdist : laurentAbs K (u' p - u' q) < (2 : ℝ) ^ (-m) := by
      have h1 : ‖u p - u q‖ < (2 : ℝ) ^ (-m) := by simpa [dist_eq_norm] using hN p hp q hq
      have h2 : laurentAbs K (u' p - u' q) = ‖u p - u q‖ := by
        have hsub : WithAbs.equiv (laurentAbs K) (u p - u q) = u' p - u' q := map_sub _ _ _
        rw [← hsub]
        rfl
      exact h2.trans_lt h1
    have hzero := (laurentAbs_lt_zpow_iff _ m).mp hdist j hj
    exact sub_eq_zero.mp (by simpa using hzero)
  choose N hN using hbound
  let B : ℤ := min (u' (N 0)).order 0
  have hcoeff_zero : ∀ j < B, (u' (N j)).coeff j = 0 := by
    intro j hj
    have hj0 : j ≤ 0 := (hj.trans_le (min_le_right _ _)).le
    have hEq := hN 0 (max (N j) (N 0)) (le_max_right _ _) (N 0) le_rfl j hj0
    have hEq2 := hN j (N j) le_rfl (max (N j) (N 0)) (le_max_left _ _) j le_rfl
    rw [hEq2, hEq]
    by_cases h0 : u' (N 0) = 0
    · simp [h0]
    exact HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (min_le_left _ _))
  let f : LaurentSeries K :=
    { coeff := fun j ↦ (u' (N j)).coeff j
      isPWO_support' := by
        have hbdd : BddBelow (Function.support (fun j ↦ (u' (N j)).coeff j)) := by
          refine ⟨B, fun j hj ↦ ?_⟩
          by_contra hlt
          exact hj (hcoeff_zero j (not_le.mp hlt))
        exact Set.IsWF.isPWO hbdd.wellFoundedOn_lt }
  refine ⟨(WithAbs.equiv (laurentAbs K)).symm f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (2 : ℝ) ^ (-m) < ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, ?_⟩
    simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hn
  refine ⟨N m, fun n hn ↦ ?_⟩
  have hlt : laurentAbs K (u' n - f) < (2 : ℝ) ^ (-m) := by
    rw [laurentAbs_lt_zpow_iff]
    intro j hj
    simp only [HahnSeries.coeff_sub, sub_eq_zero]
    change (u' n).coeff j = (u' (N j)).coeff j
    let M := max n (max (N m) (N j))
    have h1 := hN m n hn M ((le_max_left _ _).trans (le_max_right _ _)) j hj
    have h2 := hN j (N j) le_rfl M ((le_max_right _ _).trans (le_max_right _ _)) j le_rfl
    exact h1.trans h2.symm
  have hdist : dist (u n) ((WithAbs.equiv (laurentAbs K)).symm f) = laurentAbs K (u' n - f) := by
    rw [dist_eq_norm]
    change laurentAbs K (WithAbs.equiv (laurentAbs K) (u n - (WithAbs.equiv (laurentAbs K)).symm f))
      = laurentAbs K (u' n - f)
    rw [map_sub, RingEquiv.apply_symm_apply]
  rw [hdist]
  exact hlt.trans hm

/-- Canonical ring homomorphism `R⟦X⟧ →+* WithAbs (laurentAbs K)` induced by `φ : R →+* K`. -/
noncomputable def powerSeriesToLaurentAbs {R K : Type u} [CommRing R] [Field K] (φ : R →+* K) :
    R⟦X⟧ →+* WithAbs (laurentAbs K) :=
  (WithAbs.equiv (laurentAbs K)).symm.toRingHom.comp
    ((HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map φ))

/-- Underlying `LaurentSeries K` of `powerSeriesToLaurentAbs φ f`. -/
theorem equiv_powerSeriesToLaurentAbs {R K : Type u} [CommRing R] [Field K] (φ : R →+* K)
    (f : R⟦X⟧) :
    WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ f) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ f) :=
  RingEquiv.apply_symm_apply _ _

@[simp]
theorem ofAbs_powerSeriesToLaurentAbs {R K : Type u} [CommRing R] [Field K] (φ : R →+* K)
    (f : R⟦X⟧) :
    (powerSeriesToLaurentAbs φ f).ofAbs =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ f) :=
  equiv_powerSeriesToLaurentAbs φ f

theorem powerSeriesToLaurentAbs_injective {R K : Type u} [CommRing R] [Field K] {φ : R →+* K}
    (hφ : Function.Injective φ) : Function.Injective (powerSeriesToLaurentAbs φ) := by
  intro f g hfg
  have h1 : HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ f) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ g) :=
    (WithAbs.equiv (laurentAbs K)).symm.injective hfg
  ext n
  have h2 := congrArg (fun s : LaurentSeries K ↦ s.coeff (n : ℤ)) h1
  simp only [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map] at h2
  exact hφ h2

theorem norm_powerSeriesToLaurentAbs_X_pow {R K : Type u} [CommRing R] [Field K] (φ : R →+* K)
    (k : ℕ) : ‖powerSeriesToLaurentAbs φ (PowerSeries.X ^ k)‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [map_pow, norm_pow]
  have hX : ‖powerSeriesToLaurentAbs φ PowerSeries.X‖ = (2 : ℝ) ^ (-(1 : ℤ)) := by
    have hval : WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ PowerSeries.X) =
        HahnSeries.single (1 : ℤ) (1 : K) := by
      change (WithAbs.equiv (laurentAbs K))
        ((WithAbs.equiv (laurentAbs K)).symm
          (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ PowerSeries.X))) = _
      rw [RingEquiv.apply_symm_apply, PowerSeries.map_X, HahnSeries.ofPowerSeries_X]
    change laurentAbs K (WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ PowerSeries.X)) = _
    rw [hval, laurentAbs_apply_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero),
      HahnSeries.order_single one_ne_zero]
  rw [hX, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

end LaurentNorm

/-! ### 2. Splitting of Finite Étale Algebras with Complete Families of Sections -/

section FiniteEtaleSplit

private theorem isNilpotent_ker_quotientMap_sq {B : Type u} [CommRing B] (I : Ideal B) :
    IsNilpotent (RingHom.ker (Ideal.quotientMap I (RingHom.id B)
      (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by norm_num) :
        I ^ 2 ≤ Ideal.comap (RingHom.id B) I))) := by
  let π : B ⧸ I ^ 2 →+* B ⧸ I := Ideal.quotientMap I (RingHom.id B)
    (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by norm_num))
  refine ⟨2, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro z hz
  have hz' : z ∈ RingHom.ker π • RingHom.ker π := by
    rw [smul_eq_mul, ← sq]
    exact hz
  refine Submodule.smul_induction_on hz' ?_ ?_
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a' ∈ I := by
      have : π (Ideal.Quotient.mk (I ^ 2) a') = 0 := ha
      simpa [π, Ideal.Quotient.eq_zero_iff_mem] using this
    have hb' : b' ∈ I := by
      have : π (Ideal.Quotient.mk (I ^ 2) b') = 0 := hb
      simpa [π, Ideal.Quotient.eq_zero_iff_mem] using this
    rw [Submodule.mem_bot, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq]
    exact Ideal.mul_mem_mul ha' hb'
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

/-- A section `σ : B →ₐ[S] S` of a finite étale `S`-algebra splits off an idempotent direct factor
`S` inside `B`. -/
theorem split_finiteEtale_of_section {S B : Type u} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra.Etale S B] [Module.Finite S B] (σ : B →ₐ[S] S) :
    ∃ e : B, e * e = e ∧ σ e = 1 ∧ ∀ b : B, σ b = 0 → e * b = 0 := by
  let I : Ideal B := RingHom.ker σ.toRingHom
  have hσ_alg : ∀ s : S, σ (algebraMap S B s) = s := fun s ↦ by
    simp [Algebra.algebraMap_self]
  -- `I` is a finitely generated `B`-module: it is an `S`-direct summand of finite `B`.
  have hI_fg : I.FG := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := S) (M := B)
    let f : B →ₗ[S] I :=
      { toFun := fun b ↦ ⟨b - algebraMap S B (σ b), by
          change σ (b - algebraMap S B (σ b)) = 0
          rw [map_sub, hσ_alg, sub_self]⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change (x + y) - algebraMap S B (σ (x + y)) =
            (x - algebraMap S B (σ x)) + (y - algebraMap S B (σ y))
          rw [map_add, map_add]; ring)
        map_smul' := fun s x ↦ Subtype.ext (by
          change s • x - algebraMap S B (σ (s • x)) = s • (x - algebraMap S B (σ x))
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hσ_alg, map_mul]; ring) }
    have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦
      ⟨x, Subtype.ext (by
        have hx0 : σ x = 0 := hx
        change x - algebraMap S B (σ x) = x
        rw [hx0, map_zero, sub_zero])⟩
    classical
    refine ⟨T.image (fun t ↦ (f t : B)), le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨t, -, rfl⟩
      exact (f t).2
    · intro x hx
      obtain ⟨b, hb⟩ := hsurj ⟨x, hx⟩
      have hb_span : b ∈ Submodule.span S (T : Set B) := by rw [hT]; trivial
      have hfx : (f b : B) = x := congrArg Subtype.val hb
      rw [← hfx]
      refine Submodule.span_induction (p := fun b _ ↦
        (f b : B) ∈ Ideal.span ((T.image (fun t ↦ (f t : B)) : Finset B) : Set B)) ?_ ?_ ?_ ?_
        hb_span
      · intro t ht
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro u v _ _ hu hv
        rw [map_add]; exact Ideal.add_mem _ hu hv
      · intro s u _ hu
        rw [map_smul]
        have hsm : ((s • f u : I) : B) = algebraMap S B s * (f u : B) := Algebra.smul_def s _
        rw [hsm]
        exact Ideal.mul_mem_left _ _ hu
  -- By formal unramifiedness, `I = I ^ 2` (two lifts of `σ` into `B ⧸ I ^ 2` must agree).
  have hI_sq : I ≤ I • I := by
    let q : B →ₐ[S] B ⧸ I ^ 2 := Ideal.Quotient.mkₐ S (I ^ 2)
    let g₂ : B →ₐ[S] B ⧸ I ^ 2 := q.comp ((Algebra.ofId S B).comp σ)
    let π : B ⧸ I ^ 2 →+* B ⧸ I := Ideal.quotientMap I (RingHom.id B)
      (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by norm_num))
    have hg : q = g₂ := Algebra.FormallyUnramified.ext' π (isNilpotent_ker_quotientMap_sq I) q g₂
      fun b ↦ by
        have hdiff : b - algebraMap S B (σ b) ∈ I := by
          change σ (b - algebraMap S B (σ b)) = 0
          rw [map_sub, hσ_alg, sub_self]
        change Ideal.Quotient.mk I b = Ideal.Quotient.mk I (algebraMap S B (σ b))
        exact Ideal.Quotient.eq.mpr hdiff
    intro x hx
    have hx' := AlgHom.congr_fun hg x
    have hx0 : σ x = 0 := hx
    have hq : Ideal.Quotient.mk (I ^ 2) x = 0 := by
      have hg2 : g₂ x = 0 := by
        change Ideal.Quotient.mk (I ^ 2) (algebraMap S B (σ x)) = 0
        rw [hx0, map_zero, map_zero]
      exact hx'.trans hg2
    rw [Ideal.Quotient.eq_zero_iff_mem, sq] at hq
    exact hq
  obtain ⟨r, hr_mem, hr_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I I hI_fg (by simpa using hI_sq)
  refine ⟨r, ?_, ?_, fun b hb ↦ hr_ann b hb⟩
  · have h2 : r * (r - 1) = 0 := hr_ann (r - 1) hr_mem
    linear_combination h2
  · have h1 : σ (r - 1) = 0 := hr_mem
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact h1

/-- **Complete splitting of a finite étale algebra**: if `B` is finite étale over an integral domain
`S`, `σ : ι → (B →ₐ[S] S)` is a finite family of pairwise distinct sections, and every `S`-algebra
homomorphism from `B` into an algebraically closed field `Ω` extending `S` factors through some
`σ i`, then `b ↦ (σ i b)_i` is an `S`-algebra isomorphism `B ≃ₐ[S] (ι → S)`. -/
theorem bijective_pi_of_finiteEtale_sections {S B Ω : Type u} [CommRing S] [IsDomain S]
    [CommRing B] [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    [Field Ω] [IsAlgClosed Ω] [Algebra S Ω] (hSΩ : Function.Injective (algebraMap S Ω))
    {ι : Type*} [Finite ι] (σ : ι → (B →ₐ[S] S))
    (hσ_inj : Function.Injective σ)
    (hΩ : ∀ τ : B →ₐ[S] Ω, ∃ i : ι, τ = (Algebra.ofId S Ω).comp (σ i)) :
    Function.Bijective (AlgHom.pi σ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hσ_alg : ∀ (i : ι) (s : S), σ i (algebraMap S B s) = s := fun i s ↦ by
    simp [Algebra.algebraMap_self]
  choose e he_idem he_one he_ker using fun i ↦ split_finiteEtale_of_section (σ i)
  have hσ_orth : ∀ i j, i ≠ j → σ j (e i) = 0 := by
    intro i j hij
    have hidem : σ j (e i) * σ j (e i) = σ j (e i) := by rw [← map_mul, he_idem i]
    have h01 : σ j (e i) = 0 ∨ σ j (e i) = 1 := by
      have hfac : σ j (e i) * (σ j (e i) - 1) = 0 := by linear_combination hidem
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with h0 | h1
    · exact h0
    · exfalso
      apply hij
      apply hσ_inj
      ext b
      have hb : σ i (b - algebraMap S B (σ i b)) = 0 := by
        rw [map_sub, hσ_alg, sub_self]
      have hmul := congrArg (σ j) (he_ker i _ hb)
      rw [map_mul, h1, one_mul, map_sub, hσ_alg, map_zero, sub_eq_zero] at hmul
      exact hmul.symm
  have he_orth : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij ↦
    he_ker i (e j) (hσ_orth j i hij.symm)
  let erem : B := 1 - ∑ i : ι, e i
  have herem_idem : erem * erem = erem := by
    have hsum_idem : (∑ i : ι, e i) * (∑ j : ι, e j) = ∑ i : ι, e i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact he_idem i
      · intro j _ hji; exact he_orth i j hji.symm
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    dsimp only [erem]
    linear_combination hsum_idem
  have herem_σ : ∀ i : ι, σ i erem = 0 := by
    intro i
    simp only [erem, map_sub, map_one, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hσ_orth j i hji)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), he_one i, sub_self]
  have herem_zero : erem = 0 := by
    by_contra hne
    have : Module.Flat S B := inferInstance
    let iΩ : S →ₗ[S] Ω := Algebra.linearMap S Ω
    have hten_inj : Function.Injective (LinearMap.rTensor B iΩ) :=
      Module.Flat.rTensor_preserves_injective_linearMap iΩ hSΩ
    have h1t_ne : (1 : Ω) ⊗ₜ[S] erem ≠ 0 := by
      intro h0
      have h0' : LinearMap.rTensor B iΩ ((1 : S) ⊗ₜ[S] erem) = LinearMap.rTensor B iΩ 0 := by
        simpa [iΩ] using h0
      have h1 : (1 : S) ⊗ₜ[S] erem = 0 := hten_inj h0'
      have h2 := congrArg (TensorProduct.lid S B) h1
      simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h2
      exact hne h2
    let J : Ideal (Ω ⊗[S] B) := Ideal.span {(1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem}
    have hJ_ne : J ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨c, hc⟩ := htop
      have hidem : ((1 : Ω) ⊗ₜ[S] erem) * ((1 : Ω) ⊗ₜ[S] erem) = (1 : Ω) ⊗ₜ[S] erem := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, herem_idem]
      have hmul := congrArg (fun x ↦ ((1 : Ω) ⊗ₜ[S] erem) * x) hc
      simp only [mul_one] at hmul
      have hzero : ((1 : Ω) ⊗ₜ[S] erem) * (((1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem) * c) = 0 := by
        rw [← mul_assoc, mul_sub, mul_one, hidem, sub_self, zero_mul]
      exact h1t_ne (hmul.trans hzero)
    obtain ⟨𝔪, h𝔪_max, hJle⟩ := Ideal.exists_le_maximal J hJ_ne
    let _ : Field ((Ω ⊗[S] B) ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have : Module.Finite Ω (Ω ⊗[S] B) := inferInstance
    have : Module.Finite Ω ((Ω ⊗[S] B) ⧸ 𝔪) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ Ω 𝔪).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral Ω ((Ω ⊗[S] B) ⧸ 𝔪) := Algebra.IsIntegral.of_finite _ _
    have hbij : Function.Bijective (algebraMap Ω ((Ω ⊗[S] B) ⧸ 𝔪)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let eΩ : ((Ω ⊗[S] B) ⧸ 𝔪) ≃ₐ[Ω] Ω := (AlgEquiv.ofBijective (Algebra.ofId Ω _) hbij).symm
    let τ : B →ₐ[S] Ω :=
      (eΩ.toAlgHom.restrictScalars S).comp
        (((Ideal.Quotient.mkₐ Ω 𝔪).restrictScalars S).comp
          (Algebra.TensorProduct.includeRight (R := S) (A := Ω) (B := B)))
    obtain ⟨i, hi⟩ := hΩ τ
    have hτ1 : τ erem = 1 := by
      have hmem : (1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem ∈ 𝔪 :=
        hJle (Ideal.subset_span (Set.mem_singleton _))
      have hq : Ideal.Quotient.mk 𝔪 ((1 : Ω) ⊗ₜ[S] erem) = 1 := by
        have h0 : Ideal.Quotient.mk 𝔪 ((1 : Ω ⊗[S] B) - (1 : Ω) ⊗ₜ[S] erem) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [map_sub, map_one, sub_eq_zero] at h0
        exact h0.symm
      change eΩ (Ideal.Quotient.mk 𝔪 ((1 : Ω) ⊗ₜ[S] erem)) = 1
      rw [hq, map_one]
    have hτ0 : τ erem = 0 := by
      rw [hi, AlgHom.comp_apply, herem_σ i, map_zero]
    exact one_ne_zero (hτ1.symm.trans hτ0)
  refine ⟨fun b₁ b₂ h ↦ ?_, fun f ↦ ?_⟩
  · have hdiff : ∀ i : ι, σ i (b₁ - b₂) = 0 := fun i ↦ by
      rw [map_sub, sub_eq_zero]
      exact congrFun h i
    have hsum_one : ∑ i : ι, e i = 1 := sub_eq_zero.mp herem_zero |>.symm
    have h0 : b₁ - b₂ = 0 := by
      calc b₁ - b₂ = 1 * (b₁ - b₂) := (one_mul _).symm
        _ = (∑ i : ι, e i) * (b₁ - b₂) := by rw [hsum_one]
        _ = ∑ i : ι, e i * (b₁ - b₂) := Finset.sum_mul _ _ _
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ he_ker i _ (hdiff i)
    exact sub_eq_zero.mp h0
  · refine ⟨∑ i : ι, algebraMap S B (f i) * e i, funext fun j ↦ ?_⟩
    simp only [AlgHom.pi_apply, map_sum, map_mul, hσ_alg]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hσ_orth i j hij, mul_zero])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), he_one j, mul_one]

end FiniteEtaleSplit

/-! ### 3. Cyclic Power-Series Invariants and Formal-Completion Integral Closure -/

section PowerSeriesInvariants

/-- Over an integral domain `R` with `IsUnit (m : R)`, if `ζ` is a primitive `m`-th root of unity,
then `1 - ζ ^ k` is a unit whenever `¬ (m ∣ k)`. -/
theorem isUnit_one_sub_pow_of_isPrimitiveRoot {R : Type u} [CommRing R] [IsDomain R] {m : ℕ}
    (hm : 0 < m) (hmu : IsUnit (m : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ m) {k : ℕ}
    (hk : ¬ (m ∣ k)) : IsUnit (1 - ζ ^ k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let r := k % (n + 1)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 ↦ hk (Nat.dvd_of_mod_eq_zero h0))
  have hr_lt : r < n + 1 := Nat.mod_lt k hm
  have hpow : ζ ^ k = ζ ^ r := by
    conv_lhs => rw [← Nat.div_add_mod k (n + 1)]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hpow]
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
  have hr'_mem : r' ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hprod : ∏ j ∈ Finset.range n, (1 - ζ ^ (j + 1)) = ((n + 1 : ℕ) : R) := by
    simpa [Nat.cast_add, Nat.cast_one] using hζ.prod_one_sub_pow_eq_order
  have hdvd : (1 - ζ ^ r) ∣ ((n + 1 : ℕ) : R) := by
    rw [hr', ← hprod]
    exact Finset.dvd_prod_of_mem _ hr'_mem
  exact isUnit_of_dvd_unit hdvd hmu

/-- Subring of `R⟦X⟧` fixed by the rescaling action `X ↦ ζ ^ h.toAdd.val * X` of a subgroup
`H ≤ Multiplicative (ZMod L)`. -/
def powerSeriesFixedSubring {R : Type u} [CommRing R] {L : ℕ} (ζ : R)
    (H : Subgroup (Multiplicative (ZMod L))) : Subring R⟦X⟧ where
  carrier := {f : R⟦X⟧ | ∀ h ∈ H, PowerSeries.rescale (ζ ^ h.toAdd.val) f = f}
  mul_mem' := fun {a b} ha hb h hh ↦ by rw [map_mul, ha h hh, hb h hh]
  one_mem' := fun _ _ ↦ map_one _
  add_mem' := fun {a b} ha hb h hh ↦ by rw [map_add, ha h hh, hb h hh]
  zero_mem' := fun _ _ ↦ map_zero _
  neg_mem' := fun {a} ha h hh ↦ by rw [map_neg, ha h hh]

theorem mem_powerSeriesFixedSubring {R : Type u} [CommRing R] {L : ℕ} {ζ : R}
    {H : Subgroup (Multiplicative (ZMod L))} {f : R⟦X⟧} :
    f ∈ powerSeriesFixedSubring ζ H ↔ ∀ h ∈ H, PowerSeries.rescale (ζ ^ h.toAdd.val) f = f :=
  Iff.rfl

/-- For a subgroup `H ≤ Multiplicative (ZMod L)` of order `m ∣ L` (`IsUnit (L : R)`, `ζ` a
primitive `L`-th root of unity in a domain `R`), `powerSeriesFixedSubring ζ H` is isomorphic to
`R⟦X⟧` via `g ↦ g(X^m)`. -/
theorem powerSeries_fixed_by_subgroup_equiv {R : Type u} [CommRing R] [IsDomain R] {L : ℕ}
    [NeZero L] (hLR : IsUnit (L : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ L)
    (H : Subgroup (Multiplicative (ZMod L))) :
    ∃ (m : ℕ) (_ : 0 < m) (_ : m ∣ L)
      (e : R⟦X⟧ ≃+* powerSeriesFixedSubring ζ H),
      ∀ g : R⟦X⟧, (e g : R⟦X⟧) = g.subst (PowerSeries.X ^ m) := by
  classical
  let m := Nat.card H
  have hm_pos : 0 < m := Nat.card_pos
  have hm_dvd : m ∣ L := by
    have h1 := Subgroup.card_subgroup_dvd_card H
    simpa [m, ZMod.card L] using h1
  have hmu : IsUnit (m : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hm_dvd) hLR
  let d := L / m
  have hdm : d * m = L := Nat.div_mul_cancel hm_dvd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · exfalso; rw [h0, zero_mul] at hdm; exact NeZero.ne L hdm.symm
    · exact hpos
  have hd_dvd_L : d ∣ L := ⟨m, hdm.symm⟩
  have hmem_iff : ∀ x : Multiplicative (ZMod L), x ∈ H ↔ d ∣ x.toAdd.val := by
    let K : Subgroup (Multiplicative (ZMod L)) :=
      { carrier := {x | d ∣ x.toAdd.val}
        mul_mem' := fun {a b} ha hb ↦ by
          change d ∣ (a.toAdd + b.toAdd).val
          rw [ZMod.val_add, Nat.mod_def]
          exact Nat.dvd_sub (dvd_add ha hb) (dvd_mul_of_dvd_left hd_dvd_L _)
        one_mem' := by change d ∣ (0 : ZMod L).val; simp
        inv_mem' := fun {a} ha ↦ by
          change d ∣ (-a.toAdd).val
          by_cases ha0 : a.toAdd = 0
          · simp [ha0]
          · have : NeZero a.toAdd := ⟨ha0⟩
            have hval : (-a.toAdd).val = L - a.toAdd.val := ZMod.val_neg_of_ne_zero a.toAdd
            rw [hval]
            exact Nat.dvd_sub hd_dvd_L ha }
    have hH_le_K : H ≤ K := by
      intro x hx
      have hord : x ^ m = 1 := by
        have h1 : (⟨x, hx⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
        have h2 : Fintype.card H = m := (Nat.card_eq_fintype_card (α := H)).symm
        rw [h2] at h1
        exact congrArg Subtype.val h1
      have hadd : (m : ℕ) • x.toAdd = 0 := by
        simpa [toAdd_pow] using congrArg Multiplicative.toAdd hord
      have hdvdL : L ∣ m * x.toAdd.val := by
        have h0 : ((m * x.toAdd.val : ℕ) : ZMod L) = 0 := by
          simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hadd
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hdvd' : m * d ∣ m * x.toAdd.val := by
        have hEq : m * d = L := by rw [mul_comm]; exact hdm
        exact hEq.symm ▸ hdvdL
      exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd'
    have hK_card : Nat.card K = m := by
      have hEquiv : K ≃ Fin m :=
        { toFun := fun ⟨x, _hx⟩ ↦ ⟨x.toAdd.val / d, by
            have hlt : x.toAdd.val < m * d := (mul_comm d m ▸ hdm).symm ▸ ZMod.val_lt x.toAdd
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          invFun := fun i ↦ ⟨Multiplicative.ofAdd ((d * i.1 : ℕ) : ZMod L), by
            change d ∣ ((d * i.1 : ℕ) : ZMod L).val
            have hlt : d * i.1 < L := hdm ▸ Nat.mul_lt_mul_of_pos_left i.2 hd_pos
            rw [ZMod.val_natCast_of_lt hlt]
            exact dvd_mul_right d i.1⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            apply Subtype.ext
            apply Multiplicative.toAdd.injective
            change ((d * (x.toAdd.val / d) : ℕ) : ZMod L) = x.toAdd
            rw [Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]
          right_inv := fun i ↦ by
            apply Fin.ext
            have hlt : d * i.1 < L := hdm ▸ Nat.mul_lt_mul_of_pos_left i.2 hd_pos
            change ((d * i.1 : ℕ) : ZMod L).val / d = i.1
            rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hd_pos] }
      simpa using Nat.card_congr hEquiv
    have hHK : H = K := by
      apply SetLike.ext'
      exact Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hH_le_K (by
        change Nat.card K ≤ Nat.card H
        exact hK_card.le)
    intro x
    rw [hHK]
    rfl
  have hζm : IsPrimitiveRoot (ζ ^ d) m := by
    have h1 := hζ.pow_of_dvd hd_pos.ne' hd_dvd_L
    have hdiv : L / d = m := by
      rw [← hdm, Nat.mul_div_cancel_left m hd_pos]
    rwa [hdiv] at h1
  let h0 : Multiplicative (ZMod L) := Multiplicative.ofAdd (d : ZMod L)
  have hh0_mem : h0 ∈ H := by
    rw [hmem_iff]
    change d ∣ ((d : ℕ) : ZMod L).val
    by_cases hdm1 : d < L
    · rw [ZMod.val_natCast_of_lt hdm1]
    · have hdL : d = L := le_antisymm (Nat.div_le_self L m) (not_lt.mp hdm1)
      rw [hdL, ZMod.natCast_self, ZMod.val_zero]
      exact dvd_zero _
  have hh0_pow : ζ ^ h0.toAdd.val = ζ ^ d := by
    change ζ ^ ((d : ℕ) : ZMod L).val = ζ ^ d
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod d L]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hsubst_has : PowerSeries.HasSubst (PowerSeries.X ^ m : R⟦X⟧) :=
    PowerSeries.HasSubst.X_pow hm_pos.ne'
  have hfixed_iff : ∀ f : R⟦X⟧,
      f ∈ powerSeriesFixedSubring ζ H ↔ ∀ n : ℕ, ¬ (m ∣ n) → PowerSeries.coeff n f = 0 := by
    intro f
    constructor
    · intro hf n hn
      have h1 := congrArg (PowerSeries.coeff n) (hf h0 hh0_mem)
      rw [PowerSeries.coeff_rescale, hh0_pow, ← pow_mul] at h1
      have h2 : (1 - (ζ ^ d) ^ n) * PowerSeries.coeff n f = 0 := by
        rw [sub_mul, one_mul, ← pow_mul, h1, sub_self]
      have hu : IsUnit (1 - (ζ ^ d) ^ n) :=
        isUnit_one_sub_pow_of_isPrimitiveRoot hm_pos hmu hζm hn
      exact hu.mul_right_eq_zero.mp h2
    · intro hf h hh
      obtain ⟨k, hk⟩ := (hmem_iff h).mp hh
      ext n
      rw [PowerSeries.coeff_rescale]
      by_cases hn : m ∣ n
      · obtain ⟨q, rfl⟩ := hn
        have hpow1 : (ζ ^ h.toAdd.val) ^ (m * q) = 1 := by
          rw [hk, ← pow_mul, show d * k * (m * q) = L * (k * q) by
            rw [← hdm]; ring, pow_mul, hζ.pow_eq_one, one_pow]
        rw [hpow1, one_mul]
      · rw [hf n hn, mul_zero]
  let fwd : R⟦X⟧ →+* powerSeriesFixedSubring ζ H :=
    (PowerSeries.substAlgHom hsubst_has).toRingHom.codRestrict (powerSeriesFixedSubring ζ H)
      fun g ↦ (hfixed_iff _).mpr fun n hn ↦ by
        have hsub : (PowerSeries.substAlgHom hsubst_has) g =
            PowerSeries.subst (PowerSeries.X ^ m) g :=
          congrFun (PowerSeries.coe_substAlgHom hsubst_has) g
        change PowerSeries.coeff n ((PowerSeries.substAlgHom hsubst_has) g) = 0
        rw [hsub, PowerSeries.coeff_subst_X_pow hm_pos.ne',
          ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  let bwd : powerSeriesFixedSubring ζ H → R⟦X⟧ :=
    fun f ↦ PowerSeries.mk fun k ↦ PowerSeries.coeff (m * k) (f : R⟦X⟧)
  have hleft : Function.LeftInverse bwd fwd := fun g ↦ by
    ext k
    have hsub : (fwd g : R⟦X⟧) = PowerSeries.subst (PowerSeries.X ^ m) g :=
      congrFun (PowerSeries.coe_substAlgHom hsubst_has) g
    dsimp only [bwd]
    rw [PowerSeries.coeff_mk, hsub, PowerSeries.coeff_subst_X_pow hm_pos.ne',
      ite_eq_left_iff.mpr fun h ↦ (h (dvd_mul_right m k)).elim, Nat.mul_div_right _ hm_pos]
    simp [Algebra.algebraMap_self]
  have hright : Function.RightInverse bwd fwd := fun f ↦ by
    apply Subtype.ext
    ext n
    have hsub : (fwd (bwd f) : R⟦X⟧) = PowerSeries.subst (PowerSeries.X ^ m) (bwd f) :=
      congrFun (PowerSeries.coe_substAlgHom hsubst_has) (bwd f)
    rw [hsub, PowerSeries.coeff_subst_X_pow hm_pos.ne']
    split_ifs with hdvd
    · dsimp only [bwd]
      rw [PowerSeries.coeff_mk, Nat.mul_div_cancel' hdvd]
      simp [Algebra.algebraMap_self]
    · exact ((hfixed_iff (f : R⟦X⟧)).mp f.2 n hdvd).symm
  refine ⟨m, hm_pos, hm_dvd, RingEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩,
    fun g ↦ congrFun (PowerSeries.coe_substAlgHom hsubst_has) g⟩

/-- Truncation of a formal power series modulo `X ^ M` as an `R[X]`-linear map
`R⟦X⟧ →ₗ[R[X]] R[X] ⧸ Ideal.span {X ^ M}`. -/
private noncomputable def powerSeriesTruncMod {R : Type u} [CommRing R] (M : ℕ) :
    R⟦X⟧ →ₗ[R[X]] R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ M} where
  toFun s := Ideal.Quotient.mk _ (PowerSeries.trunc M s)
  map_add' s₁ s₂ := by rw [map_add, map_add]
  map_smul' p s := by
    change Ideal.Quotient.mk _ (PowerSeries.trunc M (p • s)) =
      p • Ideal.Quotient.mk _ (PowerSeries.trunc M s)
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk _ (PowerSeries.trunc M (p • s)) =
      Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (PowerSeries.trunc M s)
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    let diff : R[X] := PowerSeries.trunc M (p • s) - p * PowerSeries.trunc M s
    have hcoeff : ∀ n < M, diff.coeff n = 0 := by
      intro n hn
      dsimp only [diff]
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ (h hn).elim,
        Polynomial.coeff_mul]
      change PowerSeries.coeff n ((p : R⟦X⟧) * s) - _ = 0
      rw [PowerSeries.coeff_mul]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun x hx ↦ ?_)
      have hx2 : x.2 < M :=
        Nat.lt_of_le_of_lt
          ((Nat.le_add_left x.2 x.1).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)) hn
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ (h hx2).elim]
    let q : R[X] :=
      ⟨Finsupp.onFinset (Finset.range (diff.natDegree + 1)) (fun k ↦ diff.coeff (k + M))
        fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have hle := Polynomial.le_natDegree_of_ne_zero hk; omega))⟩
    refine ⟨q, ?_⟩
    ext n
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hn
    · change diff.coeff n = diff.coeff (n - M + M)
      rw [Nat.sub_add_cancel hn]
    · exact hcoeff n (not_le.mp hn)

/-- Projection `R⟦X⟧ ⊗[R[X]] B →ₗ[R[X]] B ⧸ (X ^ M) • ⊤` sending `s ⊗ b` to `(trunc M s) • b`. -/
private noncomputable def tensorTruncModProj {R B : Type u} [CommRing R] [AddCommGroup B]
    [Module R[X] B] (M : ℕ) :
    R⟦X⟧ ⊗[R[X]] B →ₗ[R[X]]
      B ⧸ (Ideal.span {(Polynomial.X : R[X]) ^ M} • (⊤ : Submodule R[X] B)) :=
  let I : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ M}
  let N : Submodule R[X] B := I • (⊤ : Submodule R[X] B)
  let raw : R[X] →ₗ[R[X]] B →ₗ[R[X]] B ⧸ N :=
    { toFun := fun p ↦ N.mkQ.comp (LinearMap.lsmul R[X] B p)
      map_add' := fun p₁ p₂ ↦ by ext b; simp
      map_smul' := fun r p ↦ by ext b; simp [mul_smul] }
  let act : R[X] ⧸ I →ₗ[R[X]] B →ₗ[R[X]] B ⧸ N :=
    Submodule.liftQ I raw (fun p hp ↦ by
      rw [LinearMap.mem_ker]
      ext b
      change Submodule.Quotient.mk (p • b) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hp (Submodule.mem_top : b ∈ (⊤ : Submodule R[X] B)))
  TensorProduct.lift (act.comp (powerSeriesTruncMod M))

private theorem tensorTruncModProj_one_tmul {R B : Type u} [CommRing R] [AddCommGroup B]
    [Module R[X] B] (M : ℕ) (b : B) :
    tensorTruncModProj M ((1 : R⟦X⟧) ⊗ₜ[R[X]] b) = Submodule.Quotient.mk b := by
  let I : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ M}
  have h1_mod : powerSeriesTruncMod M (1 : R⟦X⟧) = Ideal.Quotient.mk I 1 := by
    simp only [powerSeriesTruncMod, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hM : M = 0
    · have hItop : I = ⊤ := by rw [Ideal.eq_top_iff_one]; simp [I, hM]
      exact Ideal.Quotient.eq.mpr (by change _ - _ ∈ I; rw [hItop]; trivial)
    · congr 1
      ext k
      rw [PowerSeries.coeff_trunc, Polynomial.coeff_one]
      by_cases hk : k = 0
      · subst hk
        simp [Nat.pos_of_ne_zero hM]
      · split_ifs with hlt
        · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        · rfl
  dsimp only [tensorTruncModProj]
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, h1_mod]
  erw [Submodule.liftQ_apply]
  simp

/-- **Formal-completion comparison for integral closures**: if `R` is a Noetherian ring, `F` is a
field containing `R[X]`, `B = integralClosure R[X] F` is finite over `R[X]`, and `C` is an
`R⟦X⟧`-algebra with `X` regular on `C` receiving an injective `φ : R⟦X⟧ ⊗_{R[X]} B →ₐ[R⟦X⟧] C`
whose cokernel is killed by `X ^ N`, then `φ` is bijective. -/
theorem bijective_integralClosure_tensor_powerSeries {R F C : Type u} [CommRing R]
    [IsNoetherianRing R] [Field F] [Algebra R[X] F]
    (hRX_inj : Function.Injective (algebraMap R[X] F))
    [CommRing C] [Algebra R⟦X⟧ C] (hX_reg : IsSMulRegular C (PowerSeries.X : R⟦X⟧))
    (B : Subalgebra R[X] F) (hB_eq : B = integralClosure R[X] F) [Module.Finite R[X] B]
    (φ : R⟦X⟧ ⊗[R[X]] B →ₐ[R⟦X⟧] C) (hφ_inj : Function.Injective φ)
    (hX_kill : ∃ N : ℕ, ∀ c : C, (PowerSeries.X : R⟦X⟧) ^ N • c ∈ Set.range φ) :
    Function.Bijective φ := by
  refine ⟨hφ_inj, fun c ↦ ?_⟩
  obtain ⟨N, hN⟩ := hX_kill
  obtain ⟨t, ht⟩ := hN c
  have hmod : ∀ u : R⟦X⟧ ⊗[R[X]] B, ∃ (b : B) (z : R⟦X⟧ ⊗[R[X]] B),
      u = 1 ⊗ₜ[R[X]] b + (PowerSeries.X : R⟦X⟧) ^ N • z := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      obtain ⟨b₁, z₁, rfl⟩ := h₁
      obtain ⟨b₂, z₂, rfl⟩ := h₂
      refine ⟨b₁ + b₂, z₁ + z₂, ?_⟩
      rw [tmul_add, smul_add]
      abel
    | tmul s b =>
      let p : R[X] := PowerSeries.trunc N s
      let q : R⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) s
      have hs : s = algebraMap R[X] R⟦X⟧ p + PowerSeries.X ^ N * q := by
        ext n
        rw [map_add, PowerSeries.coeff_X_pow_mul']
        have hp_coeff : PowerSeries.coeff n (algebraMap R[X] R⟦X⟧ p) = p.coeff n :=
          Polynomial.coeff_coe p n
        rw [hp_coeff, PowerSeries.coeff_trunc]
        by_cases hn : n < N
        · have hnot : ¬ N ≤ n := not_le.mpr hn
          rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim,
            ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, add_zero]
        · have hle : N ≤ n := not_lt.mp hn
          rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hle).elim, zero_add, PowerSeries.coeff_mk,
            Nat.sub_add_cancel hle]
      refine ⟨p • b, q ⊗ₜ[R[X]] b, ?_⟩
      rw [hs, add_tmul]
      congr 1
      have hp1 : algebraMap R[X] R⟦X⟧ p = p • (1 : R⟦X⟧) := by rw [Algebra.smul_def, mul_one]
      rw [hp1, TensorProduct.smul_tmul]
  obtain ⟨b, z, htz⟩ := hmod t
  let d : C := c - φ z
  have hd_eq : (PowerSeries.X : R⟦X⟧) ^ N • d = φ (1 ⊗ₜ[R[X]] b) := by
    dsimp only [d]
    rw [smul_sub, ← ht, htz, map_add, map_smul]
    abel
  have h10 : (1 : R) ≠ 0 := fun h ↦ one_ne_zero (α := F) (by
    have h0 : algebraMap R[X] F (Polynomial.C (1 : R)) = algebraMap R[X] F (Polynomial.C 0) :=
      congrArg (fun r ↦ algebraMap R[X] F (Polynomial.C r)) h
    simp at h0)
  have : Nontrivial R := ⟨1, 0, h10⟩
  have hX_ne : algebraMap R[X] F Polynomial.X ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (hRX_inj (h0.trans (map_zero _).symm))
  have hX_pow_eq : ∀ k : ℕ,
      (PowerSeries.X : R⟦X⟧) ^ k = algebraMap R[X] R⟦X⟧ ((Polynomial.X : R[X]) ^ k) := by
    intro k
    have hX_alg : (PowerSeries.X : R⟦X⟧) = algebraMap R[X] R⟦X⟧ Polynomial.X :=
      Polynomial.coe_X.symm
    rw [map_pow, hX_alg]
  let x : F := (b : F) / (algebraMap R[X] F Polynomial.X) ^ N
  have hpow_mem : ∀ m : ℕ, (algebraMap R[X] F Polynomial.X) ^ N * x ^ m ∈ B := by
    intro m
    obtain ⟨um, hum⟩ := hN (d ^ m)
    have h1 : φ ((PowerSeries.X : R⟦X⟧) ^ (N * m) • um) =
        φ (1 ⊗ₜ[R[X]] ((Polynomial.X : R[X]) ^ N • b ^ m)) := by
      rw [map_smul, hum]
      have hLHS : (PowerSeries.X : R⟦X⟧) ^ (N * m) • ((PowerSeries.X : R⟦X⟧) ^ N • d ^ m) =
          (PowerSeries.X : R⟦X⟧) ^ N • (((PowerSeries.X : R⟦X⟧) ^ N • d) ^ m) := by
        rw [_root_.smul_pow, ← pow_mul, smul_smul, smul_smul, mul_comm]
      rw [hLHS, hd_eq, ← map_pow, ← map_smul]
      congr 1
      have hpow_tmul : ∀ k : ℕ, ((1 : R⟦X⟧) ⊗ₜ[R[X]] b) ^ k = (1 : R⟦X⟧) ⊗ₜ[R[X]] (b ^ k) := by
        intro k
        induction k with
        | zero => simp [Algebra.TensorProduct.one_def]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hpow_tmul m, hX_pow_eq N, algebraMap_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul]
    have h2 : (PowerSeries.X : R⟦X⟧) ^ (N * m) • um =
        1 ⊗ₜ[R[X]] ((Polynomial.X : R[X]) ^ N • b ^ m) := hφ_inj h1
    let I : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ (N * m)}
    let M : Submodule R[X] B := I • (⊤ : Submodule R[X] B)
    let proj : R⟦X⟧ ⊗[R[X]] B →ₗ[R[X]] B ⧸ M := tensorTruncModProj (N * m)
    have hproj_lhs : proj ((PowerSeries.X : R⟦X⟧) ^ (N * m) • um) = 0 := by
      have hsm : (PowerSeries.X : R⟦X⟧) ^ (N * m) • um =
          ((Polynomial.X : R[X]) ^ (N * m)) • um := by
        rw [hX_pow_eq (N * m), algebraMap_smul]
      rw [hsm, map_smul]
      obtain ⟨b', hb'⟩ := Submodule.Quotient.mk_surjective M (proj um)
      rw [← hb', ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) trivial
    have hproj_rhs : proj (1 ⊗ₜ[R[X]] ((Polynomial.X : R[X]) ^ N • b ^ m)) =
        Submodule.Quotient.mk ((Polynomial.X : R[X]) ^ N • b ^ m) :=
      tensorTruncModProj_one_tmul (N * m) _
    have hmem_M : (Polynomial.X : R[X]) ^ N • b ^ m ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hproj_rhs, ← h2, hproj_lhs]
    have hex_bm : ∃ bm : B, (Polynomial.X : R[X]) ^ (N * m) • bm =
        (Polynomial.X : R[X]) ^ N • b ^ m := by
      refine Submodule.smul_induction_on hmem_M ?_ ?_
      · intro r hr y _
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨q • y, by rw [mul_smul]⟩
      · rintro u v ⟨bu, hbu⟩ ⟨bv, hbv⟩
        exact ⟨bu + bv, by rw [smul_add, hbu, hbv]⟩
    obtain ⟨bm, hbm⟩ := hex_bm
    have hbm_F : (algebraMap R[X] F Polynomial.X) ^ (N * m) * (bm : F) =
        (algebraMap R[X] F Polynomial.X) ^ N * (b : F) ^ m := by
      have := congrArg (fun u : B ↦ (u : F)) hbm
      simpa [Algebra.smul_def, map_pow] using this
    have hx_eq : (algebraMap R[X] F Polynomial.X) ^ N * x ^ m = (bm : F) := by
      have hXNm : (algebraMap R[X] F Polynomial.X) ^ (N * m) ≠ 0 := pow_ne_zero _ hX_ne
      apply mul_left_cancel₀ hXNm
      rw [hbm_F]
      dsimp only [x]
      rw [div_pow, ← pow_mul]
      field_simp [hX_ne]
    rw [hx_eq]
    exact bm.2
  have hx_int : IsIntegral R[X] x := by
    let Bmod : Submodule R[X] F := B.toSubmodule
    let sc : F →ₗ[R[X]] F := LinearMap.mulLeft R[X] ((algebraMap R[X] F Polynomial.X) ^ N)⁻¹
    let Mbig : Submodule R[X] F := Bmod.map sc
    have : Module.Finite R[X] Bmod := ‹Module.Finite R[X] B›
    have : Module.Finite R[X] Mbig := Module.Finite.map Bmod sc
    have hle : (Algebra.adjoin R[X] ({x} : Set F)).toSubmodule ≤ Mbig := by
      intro y hy
      rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p, rfl⟩ := hy
      have hmul : (algebraMap R[X] F Polynomial.X) ^ N * Polynomial.aeval x p ∈ B := by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add, mul_add]; exact B.add_mem h₁ h₂
        | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, mul_left_comm]
          exact B.mul_mem (B.algebraMap_mem a) (hpow_mem m)
      refine ⟨(algebraMap R[X] F Polynomial.X) ^ N * Polynomial.aeval x p, hmul, ?_⟩
      change ((algebraMap R[X] F Polynomial.X) ^ N)⁻¹ *
        ((algebraMap R[X] F Polynomial.X) ^ N * Polynomial.aeval x p) = Polynomial.aeval x p
      rw [inv_mul_cancel_left₀ (pow_ne_zero N hX_ne)]
    have : IsNoetherian R[X] Mbig := isNoetherian_of_isNoetherianRing_of_finite R[X] Mbig
    have hfg : ((Algebra.adjoin R[X] ({x} : Set F)).toSubmodule).FG := by
      let sub : Submodule R[X] Mbig :=
        (Algebra.adjoin R[X] ({x} : Set F)).toSubmodule.comap Mbig.subtype
      have hsub_fg : sub.FG := IsNoetherian.noetherian sub
      have hmap : sub.map Mbig.subtype = (Algebra.adjoin R[X] ({x} : Set F)).toSubmodule :=
        Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      rw [← hmap]
      exact hsub_fg.map _
    have : Module.Finite R[X] (Algebra.adjoin R[X] ({x} : Set F)) :=
      Module.Finite.iff_fg.mpr hfg
    exact isIntegral_of_submodule_noetherian (Algebra.adjoin R[X] ({x} : Set F))
      (isNoetherian_of_isNoetherianRing_of_finite R[X] _) x (Algebra.self_mem_adjoin_singleton _ _)
  have hx_mem : x ∈ B := by rw [hB_eq]; exact hx_int
  have hbx : (Polynomial.X : R[X]) ^ N • (⟨x, hx_mem⟩ : B) = b := by
    apply Subtype.ext
    have h1 : (((Polynomial.X : R[X]) ^ N • (⟨x, hx_mem⟩ : B) : B) : F) =
        (algebraMap R[X] F Polynomial.X) ^ N * x := by
      simp [Algebra.smul_def, map_pow]
    rw [h1]
    exact mul_div_cancel₀ _ (pow_ne_zero N hX_ne)
  have hφx : φ (1 ⊗ₜ[R[X]] (⟨x, hx_mem⟩ : B)) = d := by
    apply hX_reg.pow N
    change (PowerSeries.X : R⟦X⟧) ^ N • φ (1 ⊗ₜ[R[X]] (⟨x, hx_mem⟩ : B)) =
      (PowerSeries.X : R⟦X⟧) ^ N • d
    rw [hd_eq, ← map_smul]
    congr 1
    rw [hX_pow_eq N, algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul, hbx]
  refine ⟨1 ⊗ₜ[R[X]] (⟨x, hx_mem⟩ : B) + z, ?_⟩
  rw [map_add, hφx]
  dsimp only [d]
  abel

end PowerSeriesInvariants

end PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
