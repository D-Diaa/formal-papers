/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.RegularLocalRing.Hypersurface
public import TauCeti.RingTheory.Smooth.KrullDimension

/-!
# Zero-Quotient Affine Bertini Criterion for Quadrics

This file establishes an algebraic, characteristic-free Bertini regularity criterion for linear
systems on standard smooth affine algebras over a field `K`, specialized to the linear system of
quadrics in `K[X₀, …, Xₙ]` vanishing at the basepoint `[1 : 0 : … : 0]`.

## Main results

- `exists_nonzero_poly_span_top_of_domain`: if a `(d + 1) × |ι|` matrix `W` over a finitely
  generated `K`-domain `A` of Krull dimension `≤ d` admits a right inverse `R` (`W * R = 1`),
  then there exists a nonzero polynomial `G ∈ K[Tᵣ | r ∈ ι]` whose nonvanishing at `t : ι → K`
  forces the linear combinations `∑ r, t r • W i r` to generate the unit ideal of `A`.
- `exists_nonzero_poly_span_top_of_isStandardSmooth`: extension to any standard smooth
  `K`-algebra of relative dimension `d` by multiplying over its finitely many minimal primes.
- `span_kaehlerDifferential_of_surjective`, `span_kaehlerDifferential_of_isLocalization_away`:
  sufficient conditions for `d(φ (X j))` to span `Ω[A⁄K]`, including localizations away from an
  element of a quotient of `K[y₁, …, yₙ]`.
- `exists_nonzero_poly_regular_quotient_of_span_rightInv`: for a standard smooth `K`-algebra `A`
  of relative dimension `d` with a `K`-algebra map `φ : K[y₁, …, yₙ] →ₐ[K] A` whose differentials
  span `Ω[A⁄K]` and a family `q : ι → K[y₁, …, yₙ]` whose universal `(N + 1) × |ι|` 1-jet matrix
  admits a right inverse over `A`, a Zariski-open condition on `t : ι → K` forces every prime
  localization of `A ⧸ (φ (∑ r, C (t r) * q r))` to be a regular local ring and the defining
  element to lie outside the square of the maximal ideal at every prime containing it.
- `exists_nonzero_linear_poly_notMem_prime`: linear nonvanishing condition for avoiding any prime
  ideal `Q` of a `K`-algebra `A`.
- `QuadricIdx`, `quadricMonomial`, `quadricRightInv_chartZero_away`, `quadricRightInv_chartPos`,
  `exists_nonzero_poly_quadric_regular_at_prime`: explicit characteristic-free right inverses and
  point regularity conditions for quadrics vanishing at `[1 : 0 : … : 0]`.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section ZeroQuotientBertini

/-- Core algebraic Bertini lemma over a finitely generated `K`-domain `A` of Krull dimension at
most `d`: if `W : Matrix (Fin (d + 1)) ι A` admits a right inverse `R` (`W * R = 1`), then there
is a nonzero polynomial `G ∈ K[Tᵣ | r ∈ ι]` such that for every `t : ι → K` with `eval t G ≠ 0`,
the `d + 1` elements `∑ r, t r • W i r` generate the unit ideal `⊤` of `A`. -/
lemma exists_nonzero_poly_span_top_of_domain {K A : Type u} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] {d : ℕ} (hdim : ringKrullDim A ≤ d)
    {ι : Type} [Fintype ι]
    (W : Matrix (Fin (d + 1)) ι A) (R : Matrix ι (Fin (d + 1)) A) (hWR : W * R = 1) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t G ≠ 0 →
        Ideal.span (Set.range (fun i : Fin (d + 1) ↦ ∑ r : ι, t r • W i r)) = ⊤ := by
  classical
  let Y : Fin (d + 1) → MvPolynomial ι A := fun i ↦ ∑ r : ι, C (W i r) * X r
  let J : Ideal (MvPolynomial ι A) := Ideal.span (Set.range Y)
  let ψ : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun r : ι ↦ X r - ∑ i : Fin (d + 1), C (R r i) * Y i)
  have hsub_J : ∀ p : MvPolynomial ι A, p - ψ p ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [ψ, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      rw [map_add, show p + q - (ψ p + ψ q) = (p - ψ p) + (q - ψ q) by ring]
      exact J.add_mem hp hq
    | mul_X p r hp =>
      have hXr : X r - ψ (X r) ∈ J := by
        have hval : X r - ψ (X r) = ∑ i : Fin (d + 1), C (R r i) * Y i := by
          simp only [ψ, aeval_X, sub_sub_cancel]
        rw [hval]
        exact J.sum_mem fun i _ ↦ J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
      rw [map_mul,
        show p * X r - ψ p * ψ (X r) = (p - ψ p) * X r + ψ p * (X r - ψ (X r)) by ring]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ hXr)
  have hker_le : RingHom.ker ψ.toRingHom ≤ J := by
    intro p hp
    have h0 : ψ p = 0 := hp
    simpa [h0] using hsub_J p
  -- Pass to `L = FractionRing A` and compare transcendence degrees over `K`.
  let L := FractionRing A
  let ιAL : A →+* L := algebraMap A L
  let WL : Matrix (Fin (d + 1)) ι L := W.map ιAL
  let RL : Matrix ι (Fin (d + 1)) L := R.map ιAL
  have hWRL : WL * RL = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrArg ιAL (congrFun (congrFun hWR i) j)
    rw [Matrix.mul_apply, Matrix.one_apply, map_sum] at h
    simpa [WL, RL, map_mul, apply_ite ιAL] using h
  let YL : Fin (d + 1) → MvPolynomial ι L := fun i ↦ ∑ r : ι, C (WL i r) * X r
  let ψL : MvPolynomial ι L →ₐ[L] MvPolynomial ι L :=
    MvPolynomial.aeval (fun r : ι ↦ X r - ∑ i : Fin (d + 1), C (RL r i) * YL i)
  let mapAL : MvPolynomial ι A →+* MvPolynomial ι L := MvPolynomial.map ιAL
  have hcomm : ∀ p : MvPolynomial ι A, mapAL (ψ p) = ψL (mapAL p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [mapAL, ψ, ψL, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p r hp =>
      have hX : mapAL (ψ (X r)) = ψL (mapAL (X r)) := by
        simp [mapAL, ψ, ψL, Y, YL, WL, RL]
      simp [map_mul, hp, hX]
  -- Bound the `L`-dimension of the row space of `P = 1 - RL * WL` (= column space of `Pᵀ`).
  let P : Matrix ι ι L := 1 - RL * WL
  have hPW : WL * P = 0 := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hWRL, Matrix.one_mul, sub_self]
  have hPT_WT : P.transpose * WL.transpose = 0 := by
    rw [← Matrix.transpose_mul, hPW, Matrix.transpose_zero]
  have hRT_WT : RL.transpose * WL.transpose = 1 := by
    rw [← Matrix.transpose_mul, hWRL, Matrix.transpose_one]
  have hWT_inj : Function.Injective (Matrix.mulVecLin WL.transpose) := by
    intro v w hvw
    have h1 := congrArg (Matrix.mulVecLin RL.transpose) hvw
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRT_WT, Matrix.one_mulVec] at h1
    exact h1
  have hrange_WT : Module.finrank L (LinearMap.range (Matrix.mulVecLin WL.transpose)) = d + 1 := by
    rw [LinearMap.finrank_range_of_inj hWT_inj, Module.finrank_fin_fun]
  have hrange_le_ker :
      LinearMap.range (Matrix.mulVecLin WL.transpose) ≤
        LinearMap.ker (Matrix.mulVecLin P.transpose) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hPT_WT, Matrix.zero_mulVec]
  have hdim_ker : d + 1 ≤ Module.finrank L (LinearMap.ker (Matrix.mulVecLin P.transpose)) := by
    rw [← hrange_WT]
    exact Submodule.finrank_mono hrange_le_ker
  let k : ℕ := Module.finrank L (LinearMap.range (Matrix.mulVecLin P.transpose))
  have hk_add : k + (d + 1) ≤ Fintype.card ι := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P.transpose)
    rw [Module.finrank_fintype_fun_eq_card L] at hrn
    omega
  have hψL_X : ∀ r : ι, ψL (X r) = ∑ s : ι, C (P r s) * X s := by
    intro r
    have h1 : ψL (X r) = X r - ∑ s : ι, C ((RL * WL) r s) * X s := by
      simp only [ψL, aeval_X, YL, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc]
    rw [h1]
    have hX : (X r : MvPolynomial ι L) = ∑ s : ι, C ((1 : Matrix ι ι L) r s) * X s := by
      simp [Matrix.one_apply]
    conv_lhs => rw [hX]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [P, sub_mul]
  let linMap : (ι → L) →ₗ[L] MvPolynomial ι L :=
    { toFun := fun v ↦ ∑ s : ι, C (v s) * X s
      map_add' := fun v w ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  let b : Module.Basis (Fin k) L (LinearMap.range (Matrix.mulVecLin P.transpose)) :=
    Module.finBasis L _
  let u : Fin k → MvPolynomial ι L := fun j ↦ linMap (b j).1
  let SL : Subalgebra L (MvPolynomial ι L) := Algebra.adjoin L (Set.range u)
  have hψL_mem : ∀ r : ι, ψL (X r) ∈ SL := by
    intro r
    let w : LinearMap.range (Matrix.mulVecLin P.transpose) :=
      ⟨P.transpose.mulVec (Pi.single r 1), ⟨Pi.single r 1, rfl⟩⟩
    have hw_eq : w.1 = fun s ↦ P r s := by
      ext s
      simp [w, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]
    have hlin : ψL (X r) = linMap w.1 := by
      rw [hψL_X r, hw_eq]
      rfl
    have hrepr : w.1 = ∑ j : Fin k, b.repr w j • (b j).1 := by
      have h := congrArg Subtype.val (b.sum_repr w)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h
      exact h.symm
    rw [hlin, hrepr, map_sum]
    refine SL.sum_mem fun j _ ↦ ?_
    rw [map_smul]
    exact SL.smul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) _
  -- Bound `trdeg_L SL ≤ k`, `trdeg_K L ≤ d`, and conclude `trdeg_K SL < |ι|`.
  let φ_u : MvPolynomial (Fin k) L →ₐ[L] SL :=
    MvPolynomial.aeval (fun j ↦ (⟨u j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : SL))
  have hφ_u_surj : Function.Surjective φ_u := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨X j, by simp [φ_u]⟩
    | algebraMap c =>
      exact ⟨C c, by ext; simp [φ_u, MvPolynomial.algebraMap_eq]⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨p, hp⟩ := ihx
      obtain ⟨q, hq⟩ := ihy
      refine ⟨p + q, ?_⟩
      ext
      simp [map_add, congrArg Subtype.val hp, congrArg Subtype.val hq]
    | mul x y hx hy ihx ihy =>
      obtain ⟨p, hp⟩ := ihx
      obtain ⟨q, hq⟩ := ihy
      refine ⟨p * q, ?_⟩
      ext
      simp [map_mul, congrArg Subtype.val hp, congrArg Subtype.val hq]
  have htrdeg_L : Algebra.trdeg L SL ≤ (k : Cardinal.{u}) := by
    calc Algebra.trdeg L SL
        ≤ Algebra.trdeg L (MvPolynomial (Fin k) L) :=
            _root_.trdeg_le_of_surjective φ_u hφ_u_surj
      _ = (k : Cardinal.{u}) := by
          rw [MvPolynomial.trdeg_of_isDomain]
          simp
  have htrdeg_KL : Algebra.trdeg K L ≤ (d : Cardinal.{u}) := by
    have : Algebra.IsAlgebraic A L := ⟨fun x ↦ by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x
      refine ⟨Polynomial.C (s : A) * Polynomial.X - Polynomial.C a, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p : Polynomial A ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C, ite_true, one_ne_zero, ite_false, mul_one, sub_zero,
          Polynomial.coeff_zero] at h1
        exact nonZeroDivisors.ne_zero s.2 h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_comm, ← hs, sub_self]⟩
    have htrdeg_add := _root_.trdeg_add_eq (A := L) K A
    have hAL_zero : Algebra.trdeg A L = 0 := _root_.trdeg_eq_zero
    rw [hAL_zero, add_zero] at htrdeg_add
    have hfin_KL : Algebra.trdeg K L < Cardinal.aleph0 := by
      rw [← htrdeg_add]
      exact _root_.trdeg_lt_aleph0_of_finiteType
    have hdim_eq := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K A L
    have htoNat_le : (Algebra.trdeg K L).toNat ≤ d := by
      rw [hdim_eq] at hdim
      exact_mod_cast hdim
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin_KL]
    exact_mod_cast htoNat_le
  have htrdeg_K_SL : Algebra.trdeg K SL < (Fintype.card ι : Cardinal.{u}) := by
    have : Nontrivial SL := ⟨⟨0, SL.zero_mem⟩, ⟨1, SL.one_mem⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val h)⟩
    have : FaithfulSMul L SL :=
      (faithfulSMul_iff_algebraMap_injective L SL).mpr (RingHom.injective _)
    have hadd := _root_.trdeg_add_eq (A := SL) K L
    rw [← hadd]
    have hsum : Algebra.trdeg K L + Algebra.trdeg L SL ≤ (d : Cardinal.{u}) + k :=
      add_le_add htrdeg_KL htrdeg_L
    have hlt : ((d : Cardinal.{u}) + k) < (Fintype.card ι : Cardinal.{u}) := by
      norm_cast
      omega
    exact lt_of_le_of_lt hsum hlt
  -- Map `K[Tᵣ | r ∈ ι] → SL` via `X r ↦ ψL (X r)`; transcendence degree forces a nonzero kernel.
  let θ : MvPolynomial ι K →ₐ[K] SL :=
    MvPolynomial.aeval (fun r : ι ↦ (⟨ψL (X r), hψL_mem r⟩ : SL))
  have hnot_inj : ¬ Function.Injective θ := by
    intro hinj
    have hle := _root_.trdeg_le_of_injective θ hinj
    rw [MvPolynomial.trdeg_of_isDomain] at hle
    simp only [Cardinal.mk_fintype, Cardinal.lift_natCast] at hle
    exact not_lt_of_ge hle htrdeg_K_SL
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨p₁, p₂, hθeq, hne⟩ := hnot_inj
  let G : MvPolynomial ι K := p₁ - p₂
  have hG_ne : G ≠ 0 := sub_ne_zero.mpr hne
  have hθG : θ G = 0 := by
    simp [G, map_sub, hθeq]
  have hψL_G : ψL (MvPolynomial.map (algebraMap K L) G) = 0 := by
    have hval : ∀ p : MvPolynomial ι K,
        (θ p : MvPolynomial ι L) = ψL (MvPolynomial.map (algebraMap K L) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        dsimp only [θ, ψL]
        rw [MvPolynomial.map_C, aeval_C, aeval_C]
        change algebraMap K (MvPolynomial ι L) c =
          algebraMap L (MvPolynomial ι L) (algebraMap K L c)
        rw [IsScalarTower.algebraMap_apply K L (MvPolynomial ι L)]
      | add p q hp hq =>
        simp [map_add, hp, hq]
      | mul_X p r hp =>
        simp [θ, map_mul, hp]
    rw [← hval G, hθG]
    rfl
  have hψ_G : ψ (MvPolynomial.map (algebraMap K A) G) = 0 := by
    have hmap_inj : Function.Injective mapAL :=
      MvPolynomial.map_injective ιAL (IsFractionRing.injective A L)
    apply hmap_inj
    rw [map_zero, hcomm, show mapAL (MvPolynomial.map (algebraMap K A) G) =
        MvPolynomial.map (algebraMap K L) G by
      dsimp only [mapAL]
      rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq K A L]]
    exact hψL_G
  have hG_mem_J : MvPolynomial.map (algebraMap K A) G ∈ J := hker_le hψ_G
  refine ⟨G, hG_ne, fun t ht ↦ ?_⟩
  let ev : MvPolynomial ι A →+* A :=
    MvPolynomial.eval₂Hom (RingHom.id A) (fun r : ι ↦ algebraMap K A (t r))
  have hev_G :
      ev (MvPolynomial.map (algebraMap K A) G) = algebraMap K A (MvPolynomial.eval t G) := by
    have hcomp : ∀ p : MvPolynomial ι K,
        ev (MvPolynomial.map (algebraMap K A) p) = algebraMap K A (MvPolynomial.eval t p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp [ev]
      | add p q hp hq =>
        simp [map_add, hp, hq]
      | mul_X p r hp =>
        simp [ev, map_mul, hp]
    exact hcomp G
  have hev_Y : ∀ i : Fin (d + 1), ev (Y i) = ∑ r : ι, t r • W i r := by
    intro i
    simp only [Y, ev, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_def, mul_comm]
  have hmem_map : ev (MvPolynomial.map (algebraMap K A) G) ∈ J.map ev :=
    Ideal.mem_map_of_mem ev hG_mem_J
  rw [hev_G] at hmem_map
  have hJ_map :
      J.map ev = Ideal.span (Set.range (fun i : Fin (d + 1) ↦ ∑ r : ι, t r • W i r)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
    ext a
    simp [hev_Y]
  rw [hJ_map] at hmem_map
  exact Ideal.eq_top_of_isUnit_mem _ hmem_map ((IsUnit.mk0 _ ht).map (algebraMap K A))

/-- Extension of `exists_nonzero_poly_span_top_of_domain` to any standard smooth `K`-algebra `A`
of relative dimension `d`, obtained by taking the product of the polynomials associated with the
finitely many minimal primes of `A`. -/
lemma exists_nonzero_poly_span_top_of_isStandardSmooth {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] {d : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    {ι : Type} [Fintype ι]
    (W : Matrix (Fin (d + 1)) ι A) (R : Matrix ι (Fin (d + 1)) A) (hWR : W * R = 1) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t G ≠ 0 →
        Ideal.span (Set.range (fun i : Fin (d + 1) ↦ ∑ r : ι, t r • W i r)) = ⊤ := by
  classical
  have : Algebra.IsStandardSmooth K A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hex : ∀ p : hfin.toFinset, ∃ Gp : MvPolynomial ι K, Gp ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t Gp ≠ 0 →
        Ideal.span (Set.range (fun i : Fin (d + 1) ↦
          ∑ r : ι, t r • Ideal.Quotient.mk p.1 (W i r))) = ⊤ := by
    intro p
    have hp : p.1 ∈ minimalPrimes A := hfin.mem_toFinset.mp p.2
    have : p.1.IsPrime := hp.1.1
    have hdim_p : ringKrullDim (A ⧸ p.1) ≤ d :=
      (TauCeti.ringKrullDim_quotient_of_isStandardSmoothOfRelativeDimension K d hp).le
    have hWR_p : W.map (Ideal.Quotient.mk p.1) * R.map (Ideal.Quotient.mk p.1) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h := congrArg (Ideal.Quotient.mk p.1) (congrFun (congrFun hWR i) j)
      rw [Matrix.mul_apply, Matrix.one_apply, map_sum] at h
      simpa [map_mul, apply_ite (Ideal.Quotient.mk p.1)] using h
    exact exists_nonzero_poly_span_top_of_domain hdim_p
      (W.map (Ideal.Quotient.mk p.1)) (R.map (Ideal.Quotient.mk p.1)) hWR_p
  choose Gp hGp_ne hGp_top using hex
  refine ⟨∏ p : hfin.toFinset, Gp p, Finset.prod_ne_zero_iff.mpr fun p _ ↦ hGp_ne p, ?_⟩
  intro t ht
  by_contra hne_top
  obtain ⟨m, hm_max, hI_le_m⟩ := Ideal.exists_le_maximal _ hne_top
  obtain ⟨p, hp_min, hp_le_m⟩ := Ideal.exists_minimalPrimes_le (J := m) bot_le
  let ps : hfin.toFinset := ⟨p, hfin.mem_toFinset.mpr hp_min⟩
  have ht_p : MvPolynomial.eval t (Gp ps) ≠ 0 := by
    intro h0
    apply ht
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ps) h0
  have htop_p : Ideal.span (Set.range (fun i : Fin (d + 1) ↦
      ∑ r : ι, t r • Ideal.Quotient.mk p (W i r))) = ⊤ := hGp_top ps t ht_p
  have hmap_eq : (Ideal.span (Set.range (fun i : Fin (d + 1) ↦ ∑ r : ι, t r • W i r))).map
      (Ideal.Quotient.mk p) = ⊤ := by
    rw [Ideal.map_span, ← Set.range_comp]
    have hfun : (Ideal.Quotient.mk p) ∘ (fun i : Fin (d + 1) ↦ ∑ r : ι, t r • W i r) =
        fun i : Fin (d + 1) ↦ ∑ r : ι, t r • Ideal.Quotient.mk p (W i r) := by
      funext i
      simp only [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      rfl
    rw [hfun]
    exact htop_p
  have hle_map : (Ideal.span (Set.range (fun i : Fin (d + 1) ↦ ∑ r : ι, t r • W i r))).map
      (Ideal.Quotient.mk p) ≤ m.map (Ideal.Quotient.mk p) :=
    Ideal.map_mono hI_le_m
  rw [hmap_eq] at hle_map
  have hm_map_ne : m.map (Ideal.Quotient.mk p) ≠ ⊤ := by
    intro htop_m
    have h1 : (1 : A ⧸ p) ∈ m.map (Ideal.Quotient.mk p) := htop_m.symm ▸ Submodule.mem_top
    have hcomap : (1 : A) ∈ (m.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) := h1
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp_le_m] at hcomap
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m hcomap isUnit_one)
  exact hm_map_ne (top_le_iff.mp hle_map)

/-- Chain rule for Kähler differentials on the image of a polynomial algebra homomorphism
`φ : K[y₁, …, yₙ] →ₐ[K] A`. -/
lemma kaehlerDifferential_D_map_mvPolynomial {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {N : ℕ} (φ : MvPolynomial (Fin N) K →ₐ[K] A) (p : MvPolynomial (Fin N) K) :
    KaehlerDifferential.D K A (φ p) =
      ∑ j : Fin N, φ (pderiv j p) • KaehlerDifferential.D K A (φ (X j)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    simp [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, Finset.smul_sum]
    have hsum : ∑ j : Fin N, φ (pderiv j (p * X k)) • KaehlerDifferential.D K A (φ (X j)) =
        (∑ j : Fin N, (φ (X k) * φ (pderiv j p)) • KaehlerDifferential.D K A (φ (X j))) +
          φ p • KaehlerDifferential.D K A (φ (X k)) := by
      have hterm : ∀ j : Fin N,
          φ (pderiv j (p * X k)) • KaehlerDifferential.D K A (φ (X j)) =
            (φ (X k) * φ (pderiv j p)) • KaehlerDifferential.D K A (φ (X j)) +
              (if j = k then φ p • KaehlerDifferential.D K A (φ (X j)) else 0) := by
        intro j
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk
          simp [map_add, map_mul, add_smul, add_comm]
        · simp [hjk, Ne.symm hjk, map_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]

/-- Surjectivity of `φ : K[y₁, …, yₙ] →ₐ[K] A` implies that `{d(φ (X j))}` spans `Ω[A⁄K]`. -/
lemma span_kaehlerDifferential_of_surjective {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {N : ℕ} (φ : MvPolynomial (Fin N) K →ₐ[K] A) (hφ : Function.Surjective φ) :
    Submodule.span A (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j)))) = ⊤ := by
  rw [← KaehlerDifferential.span_range_derivation K A]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨φ (X j), rfl⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := hφ a
    rw [kaehlerDifferential_D_map_mvPolynomial φ p]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- If `φ₀ : K[y₁, …, yₙ] ↠ B` is surjective and `A` is a localization of `B` away from `h : B`,
then the differentials of the images of `X j` under `K[y₁, …, yₙ] →ₐ[K] A` still span `Ω[A⁄K]`. -/
lemma span_kaehlerDifferential_of_isLocalization_away {K B A : Type u} [Field K] [CommRing B]
    [CommRing A] [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    {N : ℕ} (φ₀ : MvPolynomial (Fin N) K →ₐ[K] B) (hφ₀ : Function.Surjective φ₀)
    (h : B) [IsLocalization.Away h A] :
    Submodule.span A (Set.range (fun j : Fin N ↦
      KaehlerDifferential.D K A ((IsScalarTower.toAlgHom K B A).comp φ₀ (X j)))) = ⊤ := by
  let φ : MvPolynomial (Fin N) K →ₐ[K] A := (IsScalarTower.toAlgHom K B A).comp φ₀
  let S : Submodule A Ω[A⁄K] :=
    Submodule.span A (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j))))
  have hmem_B : ∀ b : B, KaehlerDifferential.D K A (algebraMap B A b) ∈ S := by
    intro b
    obtain ⟨p, rfl⟩ := hφ₀ b
    change KaehlerDifferential.D K A (φ p) ∈ S
    rw [kaehlerDifferential_D_map_mvPolynomial φ p]
    exact S.sum_mem fun j _ ↦ S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← KaehlerDifferential.span_range_derivation K A]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨φ (X j), rfl⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨⟨b, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers h) a
    obtain ⟨n, hn⟩ := s.2
    have ha' : a * algebraMap B A (h ^ n) = algebraMap B A b := by
      simpa only [hn] using ha
    have hD : KaehlerDifferential.D K A (a * algebraMap B A (h ^ n)) =
        KaehlerDifferential.D K A (algebraMap B A b) := congrArg (KaehlerDifferential.D K A) ha'
    rw [Derivation.leibniz] at hD
    have hu : IsUnit (algebraMap B A (h ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := A) h).pow n
    have hmul_mem : algebraMap B A (h ^ n) • KaehlerDifferential.D K A a ∈ S := by
      have heq : algebraMap B A (h ^ n) • KaehlerDifferential.D K A a =
          KaehlerDifferential.D K A (algebraMap B A b) -
            a • KaehlerDifferential.D K A (algebraMap B A (h ^ n)) := by
        rw [← hD]
        abel
      rw [heq]
      exact S.sub_mem (hmem_B b) (S.smul_mem a (hmem_B (h ^ n)))
    have hinv := S.smul_mem (↑hu.unit⁻¹ : A) hmul_mem
    rwa [smul_smul, hu.val_inv_mul, one_smul] at hinv

/-- For a nontrivial standard smooth `K`-algebra `A` of relative dimension `d` equipped with
`φ : K[y₁, …, yₙ] →ₐ[K] A` whose differentials span `Ω[A⁄K]`, there exist `d` derivations
`D : Fin d → Der_K(A)` whose `d × N` Jacobian matrix `(D i (φ (X j)))` admits a right inverse `M`
over `A`. -/
lemma exists_derivations_rightInv_of_isStandardSmooth {K A : Type u} [Field K] [CommRing A]
    [Nontrivial A] [Algebra K A] {d N : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    (φ : MvPolynomial (Fin N) K →ₐ[K] A)
    (hspan : Submodule.span A
      (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j)))) = ⊤) :
    ∃ (D : Fin d → Derivation K A A) (M : Matrix (Fin N) (Fin d) A),
      Matrix.of (fun i : Fin d ↦ fun j : Fin N ↦ D i (φ (X j))) * M = 1 := by
  obtain ⟨ι', σ', _, _, P, hPdim⟩ :=
    (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension d K A).out
  let κ := ((Set.range P.map)ᶜ : Set ι')
  have : Finite κ := Subtype.finite
  have hrank : Module.rank A Ω[A⁄K] = d := by
    rw [P.rank_kaehlerDifferential, hPdim]
  have hcard : Nat.card κ = d := by
    have h1 := P.basisKaehler.mk_eq_rank
    rw [hrank, Cardinal.lift_natCast] at h1
    have h2 := congrArg Cardinal.toNat h1
    rw [Cardinal.toNat_lift, Cardinal.toNat_natCast] at h2
    exact h2
  let e : κ ≃ Fin d := Finite.equivFinOfCardEq hcard
  let b : Module.Basis (Fin d) A Ω[A⁄K] := P.basisKaehler.reindex e
  let D : Fin d → Derivation K A A := fun i ↦ (b.coord i).compDer (KaehlerDifferential.D K A)
  have hcoeff : ∀ k : Fin d, ∃ c : Fin N → A,
      ∑ j : Fin N, c j • KaehlerDifferential.D K A (φ (X j)) = b k := by
    intro k
    have hmem : b k ∈ Submodule.span A
        (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j)))) := by
      rw [hspan]
      trivial
    exact (Submodule.mem_span_range_iff_exists_fun A).mp hmem
  choose c hc using hcoeff
  refine ⟨D, Matrix.of (fun j k ↦ c k j), ?_⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlin : ∑ j : Fin N, D i (φ (X j)) * c k j =
      b.coord i (∑ j : Fin N, c k j • KaehlerDifferential.D K A (φ (X j))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  change ∑ j : Fin N, D i (φ (X j)) * c k j = if i = k then 1 else 0
  rw [hlin, hc k, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hik : i = k <;> simp [hik, Ne.symm]

/-- Algebraic Bertini regularity theorem on a standard smooth affine `K`-algebra: if
`φ : K[y₁, …, yₙ] →ₐ[K] A` has differentials spanning `Ω[A⁄K]` and a finite family
`q : ι → K[y₁, …, yₙ]` has universal `(N + 1) × |ι|` 1-jet matrix admitting a right inverse over
`A`, then a Zariski-open condition on `t : ι → K` forces every prime localization of
`A ⧸ (φ (∑ r, C (t r) * q r))` to be a regular local ring and forces the defining element outside
the square of every prime's maximal ideal. -/
theorem exists_nonzero_poly_regular_quotient_of_span_rightInv {K A : Type u} [Field K]
    [CommRing A] [Algebra K A] {d N : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    (φ : MvPolynomial (Fin N) K →ₐ[K] A)
    (hspan : Submodule.span A
      (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j)))) = ⊤)
    {ι : Type} [Fintype ι] (q : ι → MvPolynomial (Fin N) K)
    (RU : Matrix ι (Fin (N + 1)) A)
    (hRU : Matrix.of (fun a : Fin (N + 1) ↦ fun r : ι ↦
      Fin.cases (motive := fun _ ↦ A) (φ (q r)) (fun j ↦ φ (pderiv j (q r))) a) * RU = 1) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t G ≠ 0 →
        let f : A := φ (∑ r : ι, C (t r) * q r)
        (∀ (P : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime],
          IsRegularLocalRing (Localization.AtPrime P)) ∧
        (∀ (Q : Ideal A) [Q.IsPrime], f ∈ Q →
          algebraMap A (Localization.AtPrime Q) f ∉
            (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ 2) := by
  by_cases hnt : Nontrivial A
  · have : Algebra.IsStandardSmooth K A :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
    have : IsRegularRing A := IsRegularRing.of_smooth (R := K)
    obtain ⟨D, M, hJM⟩ := exists_derivations_rightInv_of_isStandardSmooth (d := d) φ hspan
    let U : Matrix (Fin (N + 1)) ι A :=
      Matrix.of (fun a r ↦
        Fin.cases (motive := fun _ ↦ A) (φ (q r)) (fun j ↦ φ (pderiv j (q r))) a)
    let Bmat : Matrix (Fin (d + 1)) (Fin (N + 1)) A :=
      Matrix.of (fun a b ↦
        Fin.cases (motive := fun _ ↦ A)
          (Fin.cases (motive := fun _ ↦ A) (1 : A) (fun _ ↦ 0) b)
          (fun i ↦ Fin.cases (motive := fun _ ↦ A) (0 : A) (fun j ↦ D i (φ (X j))) b) a)
    let Mext : Matrix (Fin (N + 1)) (Fin (d + 1)) A :=
      Matrix.of (fun b c ↦
        Fin.cases (motive := fun _ ↦ A)
          (Fin.cases (motive := fun _ ↦ A) (1 : A) (fun _ ↦ 0) c)
          (fun j ↦ Fin.cases (motive := fun _ ↦ A) (0 : A) (fun k ↦ M j k) c) b)
    have hBM : Bmat * Mext = 1 := by
      ext a c
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun k ↦ ?_) c
      · simp [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero k).symm]
      · simp [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
      · have h := congrFun (congrFun hJM i) k
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at h
        simpa [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h
    let W : Matrix (Fin (d + 1)) ι A :=
      Matrix.of (fun a r ↦
        Fin.cases (motive := fun _ ↦ A) (φ (q r)) (fun i ↦ D i (φ (q r))) a)
    have hW_eq : W = Bmat * U := by
      ext a r
      refine Fin.cases ?_ (fun i ↦ ?_) a
      · simp [W, Bmat, U, Matrix.mul_apply, Fin.sum_univ_succ]
      · have hchain : D i (φ (q r)) = ∑ j : Fin N, D i (φ (X j)) * φ (pderiv j (q r)) := by
          induction (q r) using MvPolynomial.induction_on with
          | C c =>
            simp [Derivation.map_algebraMap]
          | add p₁ p₂ hp₁ hp₂ =>
            simp [map_add, hp₁, hp₂, mul_add, Finset.sum_add_distrib]
          | mul_X p k hp =>
            rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
            have hsum : ∑ j : Fin N, D i (φ (X j)) * φ (pderiv j (p * X k)) =
                (∑ j : Fin N, φ (X k) * (D i (φ (X j)) * φ (pderiv j p))) +
                  φ p * D i (φ (X k)) := by
              have hterm : ∀ j : Fin N,
                  D i (φ (X j)) * φ (pderiv j (p * X k)) =
                    φ (X k) * (D i (φ (X j)) * φ (pderiv j p)) +
                      (if j = k then φ p * D i (φ (X j)) else 0) := by
                intro j
                rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
                by_cases hjk : j = k
                · subst hjk
                  simp only [↓reduceIte, smul_eq_mul, mul_one, map_add, map_mul]
                  ring
                · simp only [hjk, Ne.symm hjk, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
                    add_zero, map_mul]
                  ring
              simp_rw [hterm, Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum, add_comm]
        simp [W, Bmat, U, Matrix.mul_apply, Fin.sum_univ_succ, hchain]
    have hWR : W * (RU * Mext) = 1 := by
      rw [hW_eq, Matrix.mul_assoc, ← Matrix.mul_assoc U RU Mext, hRU, Matrix.one_mul, hBM]
    obtain ⟨G, hG_ne, hG_top⟩ :=
      exists_nonzero_poly_span_top_of_isStandardSmooth (K := K) W (RU * Mext) hWR
    refine ⟨G, hG_ne, fun t ht ↦ ?_⟩
    intro f
    have hf_eq : f = ∑ r : ι, t r • φ (q r) := by
      dsimp only [f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
    have hDf_eq : ∀ i : Fin d, D i f = ∑ r : ι, t r • D i (φ (q r)) := by
      intro i
      rw [hf_eq, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ (D i).toLinearMap.map_smul (t r) (φ (q r))
    have htop := hG_top t ht
    have hder_notMem : ∀ (Q : Ideal A) [Q.IsPrime], f ∈ Q → ∃ i : Fin d, D i f ∉ Q := by
      intro Q hQp hfQ
      by_contra hall
      push Not at hall
      have hle : Ideal.span (Set.range (fun a : Fin (d + 1) ↦ ∑ r : ι, t r • W a r)) ≤ Q := by
        rw [Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        refine Fin.cases ?_ (fun i ↦ ?_) a
        · simpa [W, hf_eq] using hfQ
        · simpa [W, hDf_eq i] using hall i
      rw [htop] at hle
      exact hQp.ne_top (top_le_iff.mp hle)
    refine ⟨?_, ?_⟩
    · intro P hPp
      let Q : Ideal A := P.comap (Ideal.Quotient.mk (Ideal.span {f}))
      have hfQ : f ∈ Q := by
        change Ideal.Quotient.mk (Ideal.span {f}) f ∈ P
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
        exact P.zero_mem
      obtain ⟨i, hDi⟩ := hder_notMem Q hfQ
      exact Ideal.isRegularLocalRing_localization_of_derivation_notMem P (D := D i) hDi
    · intro Q hQp hfQ
      obtain ⟨i, hDi⟩ := hder_notMem Q hfQ
      exact (D i).algebraMap_notMem_maximalIdeal_sq hDi
  · refine ⟨1, one_ne_zero, fun t _ ↦ ?_⟩
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨fun P hPp ↦ ?_, fun Q hQp _ ↦ ?_⟩
    · exact False.elim (hPp.ne_top (Subsingleton.elim _ _))
    · exact False.elim (hQp.ne_top (Subsingleton.elim _ _))

/-- Avoiding any prime ideal `Q` of a `K`-algebra `A` by a linear combination of `v : ι → A`
when at least one `v r₀` lies outside `Q`. -/
lemma exists_nonzero_linear_poly_notMem_prime {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {ι : Type} [Fintype ι]
    (Q : Ideal A) (v : ι → A) (hv : ∃ r₀ : ι, v r₀ ∉ Q) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ t : ι → K, MvPolynomial.eval t G ≠ 0 → (∑ r : ι, t r • v r) ∉ Q := by
  classical
  obtain ⟨r₀, hr₀⟩ := hv
  let b := Module.Basis.ofVectorSpace K (A ⧸ Q)
  have hmk_ne : Ideal.Quotient.mk Q (v r₀) ≠ 0 := by
    intro h0
    exact hr₀ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hrepr_ne : b.repr (Ideal.Quotient.mk Q (v r₀)) ≠ 0 := by
    intro h0
    exact hmk_ne (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (Ideal.Quotient.mk Q (v r₀)) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  let α : (A ⧸ Q) →ₗ[K] K := b.coord idx
  let G : MvPolynomial ι K := ∑ r : ι, C (α (Ideal.Quotient.mk Q (v r))) * X r
  have hG_ne : G ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single r₀ (1 : K))) h0
    rw [map_zero] at hev
    simp only [G, map_sum, map_mul, eval_C, eval_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hidx hev
  refine ⟨G, hG_ne, fun t ht hmem ↦ ht ?_⟩
  have hmk0 : Ideal.Quotient.mk Q (∑ r : ι, t r • v r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hev : MvPolynomial.eval t G = α (Ideal.Quotient.mk Q (∑ r : ι, t r • v r)) := by
    rw [map_sum]
    simp only [map_sum, map_mul, eval_C, eval_X]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsmul : Ideal.Quotient.mk Q (t r • v r) = t r • Ideal.Quotient.mk Q (v r) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      rfl
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  rw [hev, hmk0, map_zero]

end ZeroQuotientBertini

section QuadricLinearSystem

/-- Index set of quadratic monomials in `N + 1` homogeneous variables vanishing at
`[1 : 0 : … : 0]`, i.e. all pairs `(a, b) ≠ (0, 0)`. -/
abbrev QuadricIdx (N : ℕ) : Type :=
  { p : Fin (N + 1) × Fin (N + 1) // p ≠ (0, 0) }

/-- The quadratic monomial `X_a * X_b` indexed by `p : QuadricIdx N`. -/
def quadricMonomial (K : Type u) [CommSemiring K] (N : ℕ) (p : QuadricIdx N) :
    MvPolynomial (Fin (N + 1)) K :=
  X p.1.1 * X p.1.2

lemma quadricMonomial_def (K : Type u) [CommSemiring K] (N : ℕ) (p : QuadricIdx N) :
    quadricMonomial K N p = X p.1.1 * X p.1.2 := by
  simp [quadricMonomial]

lemma isHomogeneous_quadricMonomial {K : Type u} [CommSemiring K] (N : ℕ) (p : QuadricIdx N) :
    (quadricMonomial K N p).IsHomogeneous 2 :=
  (isHomogeneous_X K p.1.1).mul (isHomogeneous_X K p.1.2)

lemma eval_zeroPoint_quadricMonomial {K : Type u} [CommRing K] (N : ℕ) (p : QuadricIdx N) :
    MvPolynomial.eval (Pi.single 0 (1 : K)) (quadricMonomial K N p) = 0 := by
  simp only [quadricMonomial, map_mul, eval_X, Pi.single_apply]
  by_cases h1 : p.1.1 = 0
  · have h2 : p.1.2 ≠ 0 := fun h2 ↦ p.2 (Prod.ext h1 h2)
    simp [h2]
  · simp [h1]

/-- Universal characteristic-free right inverse of the `(N + 1) × |QuadricIdx N|` 1-jet matrix
of dehomogenized quadrics on the chart `D₊(X₀) ∩ D(y_k)`. -/
lemma quadricRightInv_chartZero_away {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {N : ℕ} (φ : MvPolynomial (Fin N) K →ₐ[K] A) (k : Fin N) (hu : IsUnit (φ (X k))) :
    ∃ RU : Matrix (QuadricIdx N) (Fin (N + 1)) A,
      Matrix.of (fun a : Fin (N + 1) ↦ fun r : QuadricIdx N ↦
        Fin.cases (motive := fun _ ↦ A) (φ (TauCeti.dehomogenize 0 (quadricMonomial K N r)))
          (fun j ↦ φ (pderiv j (TauCeti.dehomogenize 0 (quadricMonomial K N r)))) a) * RU = 1 := by
  let u : A := ↑hu.unit⁻¹
  have hu_mul : φ (X k) * u = 1 := hu.mul_val_inv
  let e0 : Fin N → QuadricIdx N := fun j ↦
    ⟨(0, j.succ), fun h ↦ Fin.succ_ne_zero j (congrArg Prod.snd h)⟩
  let ek : QuadricIdx N :=
    ⟨(k.succ, k.succ), fun h ↦ Fin.succ_ne_zero k (congrArg Prod.fst h)⟩
  have hdehom_e0 : ∀ j : Fin N,
      TauCeti.dehomogenize (R := K) 0 (quadricMonomial K N (e0 j)) = X j := by
    intro j
    simp [quadricMonomial, e0, map_mul, TauCeti.dehomogenize_X]
  have hdehom_ek :
      TauCeti.dehomogenize (R := K) 0 (quadricMonomial K N ek) = X k * X k := by
    simp [quadricMonomial, ek, map_mul, TauCeti.dehomogenize_X]
  let c0 : QuadricIdx N → A := fun r ↦
    (if r = e0 k then 2 * u else 0) + (if r = ek then -(u ^ 2) else 0)
  let RU : Matrix (QuadricIdx N) (Fin (N + 1)) A :=
    Matrix.of (fun r b ↦ Fin.cases (motive := fun _ ↦ A) (c0 r)
      (fun j ↦ (if r = e0 j then (1 : A) else 0) - φ (X j) * c0 r) b)
  let U : Matrix (Fin (N + 1)) (QuadricIdx N) A :=
    Matrix.of (fun a r ↦
      Fin.cases (motive := fun _ ↦ A) (φ (TauCeti.dehomogenize 0 (quadricMonomial K N r)))
        (fun j ↦ φ (pderiv j (TauCeti.dehomogenize 0 (quadricMonomial K N r)))) a)
  have hcol0_0 : ∑ r : QuadricIdx N, U 0 r * c0 r = 1 := by
    have hsplit : ∑ r : QuadricIdx N, U 0 r * c0 r =
        U 0 (e0 k) * (2 * u) + U 0 ek * (-(u ^ 2)) := by
      simp only [c0, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    have hU0 : U 0 (e0 k) = φ (X k) := by simp [U, hdehom_e0]
    have hUk : U 0 ek = φ (X k) * φ (X k) := by simp [U, hdehom_ek, map_mul]
    rw [hU0, hUk]
    calc φ (X k) * (2 * u) + φ (X k) * φ (X k) * -(u ^ 2)
        = 2 * (φ (X k) * u) - (φ (X k) * u) ^ 2 := by ring
      _ = 2 * 1 - 1 ^ 2 := by rw [hu_mul]
      _ = 1 := by norm_num
  have hcol0_succ : ∀ i : Fin N, ∑ r : QuadricIdx N, U i.succ r * c0 r = 0 := by
    intro i
    have hsplit : ∑ r : QuadricIdx N, U i.succ r * c0 r =
        U i.succ (e0 k) * (2 * u) + U i.succ ek * (-(u ^ 2)) := by
      simp only [c0, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    have hUi0 : U i.succ (e0 k) = if i = k then 1 else 0 := by
      simp only [U, Matrix.of_apply, Fin.cases_succ, hdehom_e0, pderiv_X, Pi.single_apply]
      by_cases hik : i = k
      · subst hik
        simp
      · simp [hik, Ne.symm hik]
    have hUik : U i.succ ek = if i = k then 2 * φ (X k) else 0 := by
      simp only [U, Matrix.of_apply, Fin.cases_succ, hdehom_ek, Derivation.leibniz, pderiv_X,
        Pi.single_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik
        simp [map_add, two_mul]
      · simp [hik, Ne.symm hik]
    rw [hUi0, hUik]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      calc 1 * (2 * u) + 2 * φ (X i) * -(u ^ 2)
          = 2 * u * (1 - φ (X i) * u) := by ring
        _ = 2 * u * (1 - 1) := by rw [hu_mul]
        _ = 0 := by ring
    · simp [hik]
  refine ⟨RU, ?_⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simpa [RU, U] using hcol0_0
  · simp only [RU, Matrix.of_apply, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      (Fin.succ_ne_zero j).symm]
    have hU0j : U 0 (e0 j) = φ (X j) := by simp [U, hdehom_e0]
    have hsum : ∑ r : QuadricIdx N, U 0 r * (φ (X j) * c0 r) =
        φ (X j) * ∑ r : QuadricIdx N, U 0 r * c0 r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    change U 0 (e0 j) - ∑ r : QuadricIdx N, U 0 r * (φ (X j) * c0 r) = 0
    rw [hU0j, hsum, hcol0_0, mul_one, sub_self]
  · simpa [RU, U, Fin.succ_ne_zero] using hcol0_succ i
  · simp only [RU, Matrix.of_apply, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.succ_inj]
    have hUij : U i.succ (e0 j) = if i = j then 1 else 0 := by
      simp only [U, Matrix.of_apply, Fin.cases_succ, hdehom_e0, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    have hsum : ∑ r : QuadricIdx N, U i.succ r * (φ (X j) * c0 r) =
        φ (X j) * ∑ r : QuadricIdx N, U i.succ r * c0 r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    change U i.succ (e0 j) - ∑ r : QuadricIdx N, U i.succ r * (φ (X j) * c0 r) =
      if i = j then 1 else 0
    rw [hUij, hsum, hcol0_succ i, mul_zero, sub_zero]

/-- Universal characteristic-free right inverse of the `(N + 1) × |QuadricIdx N|` 1-jet matrix
of dehomogenized quadrics on any chart `D₊(X_l)` with `l ≠ 0`. -/
lemma quadricRightInv_chartPos {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {N : ℕ} (φ : MvPolynomial (Fin N) K →ₐ[K] A) {l : Fin (N + 1)} (hl : l ≠ 0) :
    ∃ RU : Matrix (QuadricIdx N) (Fin (N + 1)) A,
      Matrix.of (fun a : Fin (N + 1) ↦ fun r : QuadricIdx N ↦
        Fin.cases (motive := fun _ ↦ A) (φ (TauCeti.dehomogenize l (quadricMonomial K N r)))
          (fun j ↦ φ (pderiv j (TauCeti.dehomogenize l (quadricMonomial K N r)))) a) * RU = 1 := by
  let ell : QuadricIdx N := ⟨(l, l), fun h ↦ hl (congrArg Prod.fst h)⟩
  let el : Fin N → QuadricIdx N := fun j ↦
    ⟨(l.succAbove j, l), fun h ↦ hl (congrArg Prod.snd h)⟩
  have hdehom_ell :
      TauCeti.dehomogenize (R := K) l (quadricMonomial K N ell) = 1 := by
    simp [quadricMonomial, ell, map_mul, TauCeti.dehomogenize_X]
  have hdehom_el : ∀ j : Fin N,
      TauCeti.dehomogenize (R := K) l (quadricMonomial K N (el j)) = X j := by
    intro j
    simp [quadricMonomial, el, map_mul, TauCeti.dehomogenize_X]
  let RU : Matrix (QuadricIdx N) (Fin (N + 1)) A :=
    Matrix.of (fun r b ↦ Fin.cases (motive := fun _ ↦ A) (if r = ell then (1 : A) else 0)
      (fun j ↦ (if r = el j then (1 : A) else 0) - (if r = ell then φ (X j) else 0)) b)
  refine ⟨RU, ?_⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [RU, hdehom_ell, mul_ite]
  · simp [RU, hdehom_ell, hdehom_el, mul_sub, Finset.sum_sub_distrib, mul_ite,
      (Fin.succ_ne_zero j).symm]
  · simp only [RU, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdehom_ell, Derivation.map_one_eq_zero,
      map_zero, Fin.succ_ne_zero]
  · simp only [RU, Matrix.of_apply, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hdehom_ell, hdehom_el, pderiv_X, Derivation.map_one_eq_zero, map_zero,
      zero_mul, sub_zero, Fin.succ_inj, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]

/-- Regularity at a prime `Q` on chart `D₊(X₀)` of a standard smooth algebra of relative dimension
`d ≥ 1`: there exists a nonzero polynomial `G` over `K` such that for any `t` with `eval t G ≠ 0`,
some `K`-derivation maps `φ (∑ r, C (t r) * dehomogenize 0 (quadricMonomial r))` outside `Q`. -/
lemma exists_nonzero_poly_quadric_regular_at_prime {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] {d N : ℕ} (hd : 0 < d) [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    (φ : MvPolynomial (Fin N) K →ₐ[K] A)
    (hspan : Submodule.span A
      (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j)))) = ⊤)
    (Q : Ideal A) [Q.IsPrime] :
    ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
      ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
        let f : A := φ (∑ r : QuadricIdx N,
          C (t r) * TauCeti.dehomogenize 0 (quadricMonomial K N r))
        ∃ D : Derivation K A A, D f ∉ Q := by
  have : Nontrivial A := ⟨0, 1, fun h ↦ (inferInstance : Q.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem Q (h ▸ Q.zero_mem) isUnit_one)⟩
  obtain ⟨D, M, hJM⟩ := exists_derivations_rightInv_of_isStandardSmooth (d := d) φ hspan
  let i₀ : Fin d := ⟨0, hd⟩
  have hex_j : ∃ j₀ : Fin N, D i₀ (φ (X j₀)) ∉ Q := by
    by_contra hall
    push Not at hall
    have h1 : (1 : A) ∈ Q := by
      have h := congrFun (congrFun hJM i₀) i₀
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq] at h
      rw [← h]
      exact Q.sum_mem fun j _ ↦ Q.mul_mem_right _ (hall j)
    exact (inferInstance : Q.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let e0 : QuadricIdx N := ⟨(0, j₀.succ), fun h ↦ Fin.succ_ne_zero j₀ (congrArg Prod.snd h)⟩
  have hdehom : TauCeti.dehomogenize (R := K) 0 (quadricMonomial K N e0) = X j₀ := by
    simp [quadricMonomial, e0, map_mul, TauCeti.dehomogenize_X]
  let v : QuadricIdx N → A := fun r ↦
    D i₀ (φ (TauCeti.dehomogenize 0 (quadricMonomial K N r)))
  obtain ⟨G, hG_ne, hG⟩ :=
    exists_nonzero_linear_poly_notMem_prime (K := K) Q v ⟨e0, by simpa [v, hdehom]⟩
  refine ⟨G, hG_ne, fun t ht ↦ ⟨D i₀, ?_⟩⟩
  have hval : D i₀ (φ (∑ r : QuadricIdx N,
      C (t r) * TauCeti.dehomogenize 0 (quadricMonomial K N r))) =
        ∑ r : QuadricIdx N, t r • v r := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def (R := K)]
    exact (D i₀).toLinearMap.map_smul (t r) _
  rw [hval]
  exact hG t ht

end QuadricLinearSystem

end TauCeti.AlgebraicGeometry.AbelianVariety

end
