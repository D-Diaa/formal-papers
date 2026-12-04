/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.GradedTrace
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Trace Vanishing for Fixed-Point-Free Projective Automorphisms

For a homogeneous ideal $I \subset K[x_0, \dots, x_{n-1}]$ over an algebraically closed field $K$
of characteristic zero, and a finite-order graded $K$-algebra automorphism $\Phi$ preserving $I$
that fixes no closed point of $\mathrm{Proj}(K[x_0,\dots,x_{n-1}]/I)$, we prove that the
trace of $\Phi$ on $(K[x_0,\dots,x_{n-1}]/I)_d$ vanishes for all sufficiently large $d$.
-/

@[expose] public section

open scoped Polynomial
open PaperLib.AlgebraicGeometry.TangentPositivity

universe u

namespace AlgebraicGeometry

noncomputable section

/-- The degree-$d$ homogeneous piece of $K[x_0, \dots, x_{n-1}] / I$. -/
def quotientDegSubmodule {K : Type u} [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap (MvPolynomial.homogeneousSubmodule (Fin n) K d)

/-- The induced $K$-linear endomorphism on $(K[x_0, \dots, x_{n-1}] / I)_d$ from a
degree-$1$-preserving algebra automorphism $\Phi$ preserving $I$. -/
def quotientDegEndo {K : Type u} [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K))
    (Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hΦ_deg : ∀ i : Fin n, (Φ (MvPolynomial.X i)).IsHomogeneous 1)
    (hΦ_I : ∀ p ∈ I, Φ p ∈ I) (d : ℕ) :
    quotientDegSubmodule n I d →ₗ[K] quotientDegSubmodule n I d where
  toFun x :=
    ⟨Ideal.quotientMapₐ I Φ.toAlgHom (fun p hp ↦ hΦ_I p hp) x.1, by
      rcases x.2 with ⟨p, hp, hpx⟩
      refine ⟨Φ p, ?_, by rw [← hpx]; rfl⟩
      have hcomp : Φ.toAlgHom = MvPolynomial.aeval (fun i ↦ Φ (MvPolynomial.X i)) :=
        MvPolynomial.algHom_ext fun i ↦ by simp
      change (Φ.toAlgHom p) ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d
      change p ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d at hp
      rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
      rw [hcomp]
      exact (one_mul d) ▸ MvPolynomial.IsHomogeneous.aeval (n := 1) hp _ hΦ_deg⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c _ := Subtype.ext (map_smul _ c _)

private instance quotientDegSubmodule_finite {K : Type u} [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Module.Finite K (quotientDegSubmodule n I d) := by
  have hfin : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (R := K) (σ := Fin n) d)
  exact Module.Finite.map (MvPolynomial.homogeneousSubmodule (Fin n) K d)
    (Ideal.Quotient.mkₐ K I).toLinearMap

private lemma homogeneousComponent_mul_degOne {K : Type u} [Field K] {n : ℕ}
    (b z : MvPolynomial (Fin n) K) (hz : z.IsHomogeneous 1) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.homogeneousComponent k (b * z) =
      MvPolynomial.homogeneousComponent (k - 1) b * z := by
  induction b using MvPolynomial.induction_on' with
  | monomial e c =>
    have hb_hom : (MvPolynomial.monomial e c : MvPolynomial (Fin n) K).IsHomogeneous e.degree :=
      MvPolynomial.isHomogeneous_monomial c rfl
    have hmul_hom : (MvPolynomial.monomial e c * z).IsHomogeneous (e.degree + 1) :=
      hb_hom.mul hz
    by_cases hke : e.degree = k - 1
    · have hk_eq : e.degree + 1 = k := by omega
      rw [hk_eq] at hmul_hom
      rw [MvPolynomial.homogeneousComponent_eq_self hmul_hom,
        MvPolynomial.homogeneousComponent_eq_self (hke ▸ hb_hom)]
    · have hne1 : k ≠ e.degree + 1 := by omega
      have hne2 : k - 1 ≠ e.degree := fun h ↦ hke h.symm
      rw [MvPolynomial.homogeneousComponent_of_mem hmul_hom,
        MvPolynomial.homogeneousComponent_of_mem hb_hom]
      simp [hne1, hne2]
  | add p q hp hq => simp [add_mul, map_add, hp, hq]

private structure QuotModCarrier {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) where
  val : MvPolynomial (Fin n) K ⧸ I

@[ext]
private lemma QuotModCarrier.ext {K : Type u} [Field K] {n s : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {z : Fin s → MvPolynomial (Fin n) K}
    {x y : QuotModCarrier I z} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [QuotModCarrier.mk.injEq]; exact h

private instance {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) :
    AddCommGroup (QuotModCarrier I z) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := QuotModCarrier.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := QuotModCarrier.ext (zero_add _)
  add_zero _ := QuotModCarrier.ext (add_zero _)
  nsmul m x := ⟨m • x.val⟩
  nsmul_zero _ := QuotModCarrier.ext (zero_nsmul _)
  nsmul_succ m x := QuotModCarrier.ext (succ_nsmul x.val m)
  neg x := ⟨-x.val⟩
  zsmul m x := ⟨m • x.val⟩
  zsmul_zero' _ := QuotModCarrier.ext (zero_zsmul _)
  zsmul_succ' m x := QuotModCarrier.ext (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := QuotModCarrier.ext (SubNegMonoid.zsmul_neg' m x.val)
  neg_add_cancel _ := QuotModCarrier.ext (neg_add_cancel _)
  add_comm _ _ := QuotModCarrier.ext (add_comm _ _)

private instance {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) :
    Module K (QuotModCarrier I z) where
  smul c x := ⟨c • x.val⟩
  one_smul x := QuotModCarrier.ext (one_smul K x.val)
  mul_smul c₁ c₂ x := QuotModCarrier.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := QuotModCarrier.ext (smul_zero c)
  smul_add c x y := QuotModCarrier.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := QuotModCarrier.ext (add_smul c₁ c₂ x.val)
  zero_smul x := QuotModCarrier.ext (zero_smul K x.val)

private instance {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) :
    Module (MvPolynomial (Fin s) K) (QuotModCarrier I z) where
  smul q x := ⟨(MvPolynomial.aeval (fun j ↦ Ideal.Quotient.mk I (z j)) q) * x.val⟩
  one_smul x := QuotModCarrier.ext (by
    change MvPolynomial.aeval _ (1 : MvPolynomial (Fin s) K) * x.val = x.val
    rw [map_one, one_mul])
  mul_smul q₁ q₂ x := QuotModCarrier.ext (by
    change MvPolynomial.aeval _ (q₁ * q₂) * x.val =
      MvPolynomial.aeval _ q₁ * (MvPolynomial.aeval _ q₂ * x.val)
    rw [map_mul, mul_assoc])
  smul_zero q := QuotModCarrier.ext (mul_zero _)
  smul_add q x y := QuotModCarrier.ext (mul_add _ x.val y.val)
  add_smul q₁ q₂ x := QuotModCarrier.ext (by
    change MvPolynomial.aeval _ (q₁ + q₂) * x.val =
      MvPolynomial.aeval _ q₁ * x.val + MvPolynomial.aeval _ q₂ * x.val
    rw [map_add, add_mul])
  zero_smul x := QuotModCarrier.ext (by
    change MvPolynomial.aeval _ (0 : MvPolynomial (Fin s) K) * x.val = 0
    rw [map_zero, zero_mul])

private instance {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) :
    IsScalarTower K (MvPolynomial (Fin s) K) (QuotModCarrier I z) where
  smul_assoc c q x := QuotModCarrier.ext (by
    change (MvPolynomial.aeval _ (c • q)) * x.val = c • ((MvPolynomial.aeval _ q) * x.val)
    rw [map_smul, smul_mul_assoc])

private def quotCarrierValHom {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) :
    QuotModCarrier I z →+ (MvPolynomial (Fin n) K ⧸ I) where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma quotCarrier_val_sum {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K)
    {ι : Type*} (t : Finset ι) (f : ι → QuotModCarrier I z) :
    (∑ i ∈ t, f i).val = ∑ i ∈ t, (f i).val :=
  map_sum (quotCarrierValHom I z) f t

private def quotCarrierMap {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z : Fin s → MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K →ₗ[K] QuotModCarrier I z where
  toFun p := ⟨Ideal.Quotient.mk I p⟩
  map_add' p q := QuotModCarrier.ext (map_add (Ideal.Quotient.mk I) p q)
  map_smul' c p := QuotModCarrier.ext (map_smul (Ideal.Quotient.mkₐ K I) c p)

private def quotCarrierProj {K : Type u} [Field K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ p ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I)
    (z : Fin s → MvPolynomial (Fin n) K) (d : ℕ) :
    QuotModCarrier I z →ₗ[K] QuotModCarrier I z where
  toFun x := Quotient.lift (fun p ↦ quotCarrierMap I z (MvPolynomial.homogeneousComponent d p))
    (by
      intro p q h
      have hsub : p - q ∈ I := (Submodule.Quotient.eq _).mp (Quotient.sound h)
      apply QuotModCarrier.ext
      change Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent d p) =
        Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent d q)
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hI (p - q) hsub d) x.val
  map_add' x y := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply QuotModCarrier.ext
    exact congrArg (Ideal.Quotient.mk I) (map_add (MvPolynomial.homogeneousComponent d) p q)
  map_smul' c x := by
    obtain ⟨x⟩ := x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply QuotModCarrier.ext
    exact congrArg (Ideal.Quotient.mk I) (map_smul (MvPolynomial.homogeneousComponent d) c p)

private lemma trace_vanishes_fixed_root {K : Type u} [Field K] [DecidableEq K]
    [CharZero K] [IsAlgClosed K]
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ p ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I)
    (Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hΦ_deg : ∀ i : Fin n, (Φ (MvPolynomial.X i)).IsHomogeneous 1)
    (e : ℕ) (he : 1 ≤ e) (hΦ_ord : ∀ p, (Φ^[e]) p = p) (hΦ_I : ∀ p ∈ I, Φ p ∈ I)
    (hNoFix : ∀ a : Fin n → K, a ∈ MvPolynomial.zeroLocus K I → a ≠ 0 →
      ∀ μ : K, μ ^ e = 1 → (fun i ↦ MvPolynomial.eval a (Φ (MvPolynomial.X i))) ≠ μ • a)
    (ζ : K) (hζ : ζ ∈ Polynomial.nthRootsFinset e (1 : K)) :
    let Idx := ↥((Polynomial.nthRootsFinset e (1 : K)).erase ζ) × Fin n
    let s := Fintype.card Idx
    let idxE : Fin s ≃ Idx := (Fintype.equivFin Idx).symm
    let poly : K[X] := ∏ j : Fin s, (1 - Polynomial.C (idxE j).1.1 * Polynomial.X)
    IsPolySeries ((poly : PowerSeries K) * PowerSeries.mk fun d ↦
      LinearMap.trace K (quotientDegSubmodule n I d) (quotientDegEndo n I Φ hΦ_deg hΦ_I d)) := by
  classical
  intro Idx s idxE poly
  let Φlin : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K := Φ.toLinearMap
  have hΦ_pow : ∀ k (q : MvPolynomial (Fin n) K), (Φlin ^ k) q = (Φ^[k]) q := by
    intro k q
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Function.iterate_succ']
      exact congrArg Φ ih
  have hΦ_alg_pow : Φlin ^ e = 1 := by
    apply LinearMap.ext
    intro q
    rw [hΦ_pow e q, hΦ_ord q]
    rfl
  let z : Fin s → MvPolynomial (Fin n) K := fun j ↦
    eigenProj K e Φlin (idxE j).1.1 (MvPolynomial.X (idxE j).2)
  let μfn : Fin s → K := fun j ↦ (idxE j).1.1
  have hμ_mem : ∀ j : Fin s, μfn j ∈ Polynomial.nthRootsFinset e (1 : K) :=
    fun j ↦ Finset.mem_of_mem_erase (idxE j).1.2
  have hz_hom : ∀ j : Fin s, (z j).IsHomogeneous 1 := by
    intro j
    have hpow_hom : ∀ k : ℕ, ((Φlin ^ k) (MvPolynomial.X (idxE j).2)).IsHomogeneous 1 := by
      intro k
      induction k with
      | zero => simpa using MvPolynomial.isHomogeneous_X K (idxE j).2
      | succ k ih =>
        rw [pow_succ']
        have hcomp : Φ.toAlgHom = MvPolynomial.aeval (fun i ↦ Φ (MvPolynomial.X i)) :=
          MvPolynomial.algHom_ext fun i ↦ by simp
        change (Φ.toAlgHom ((Φlin ^ k) (MvPolynomial.X (idxE j).2))).IsHomogeneous 1
        rw [hcomp]
        simpa using MvPolynomial.IsHomogeneous.aeval (n := 1) ih _ hΦ_deg
    have hz_eq : z j = (e : K)⁻¹ • ∑ k : Fin e,
        ((μfn j)⁻¹ ^ (k : ℕ)) • (Φlin ^ (k : ℕ)) (MvPolynomial.X (idxE j).2) := by
      simpa [z, μfn] using eigenProj_apply e Φlin (μfn j) (MvPolynomial.X (idxE j).2)
    rw [hz_eq]
    change _ ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 1
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_)
    exact hpow_hom k
  have hΦ_z : ∀ j : Fin s, Φ (z j) = μfn j • z j := by
    intro j
    have hμpow : (μfn j) ^ e = 1 := (Polynomial.mem_nthRootsFinset he (1 : K)).mp (hμ_mem j)
    have hmul := mul_eigenProj he hΦ_alg_pow hμpow
    exact LinearMap.congr_fun hmul (MvPolynomial.X (idxE j).2)
  have hrad : ∀ i : Fin n, MvPolynomial.X i ∈ (I ⊔ Ideal.span (Set.range z)).radical := by
    intro i
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro a ha
    have haI : a ∈ MvPolynomial.zeroLocus K I := fun f hf ↦ ha f (Ideal.mem_sup_left hf)
    have hsum_proj : ∀ l : Fin n, MvPolynomial.X l =
        ∑ μ ∈ Polynomial.nthRootsFinset e (1 : K),
          eigenProj K e Φlin μ (MvPolynomial.X l) := by
      intro l
      have h := LinearMap.congr_fun
        (sum_eigenProj (K := K) (Nat.cast_ne_zero.mpr (by omega : e ≠ 0))
          (IsAlgClosed.splits _) Φlin)
        (MvPolynomial.X l)
      simp only [one_apply_eq_self, LinearMap.coe_sum, Finset.sum_apply] at h
      exact h.symm
    have hΦ_proj : ∀ l μ, μ ∈ Polynomial.nthRootsFinset e (1 : K) →
        Φ (eigenProj K e Φlin μ (MvPolynomial.X l)) =
          μ • eigenProj K e Φlin μ (MvPolynomial.X l) := by
      intro l μ hμR
      have hμp : μ ^ e = 1 := (Polynomial.mem_nthRootsFinset he (1 : K)).mp hμR
      exact LinearMap.congr_fun (mul_eigenProj he hΦ_alg_pow hμp) (MvPolynomial.X l)
    have haZ_l : ∀ l μ, μ ∈ Polynomial.nthRootsFinset e (1 : K) → μ ≠ ζ →
        MvPolynomial.eval a (eigenProj K e Φlin μ (MvPolynomial.X l)) = 0 := by
      intro l μ hμR hne
      let j : Fin s := idxE.symm (⟨μ, Finset.mem_erase.mpr ⟨hne, hμR⟩⟩, l)
      have hzj : z j = eigenProj K e Φlin μ (MvPolynomial.X l) := by simp [z, j]
      rw [← hzj]
      exact ha (z j) (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    have hfix : (fun l ↦ MvPolynomial.eval a (Φ (MvPolynomial.X l))) = ζ • a := by
      ext l
      have heval_sum : MvPolynomial.eval a (Φ (MvPolynomial.X l)) =
          ∑ μ ∈ Polynomial.nthRootsFinset e (1 : K),
            μ * MvPolynomial.eval a (eigenProj K e Φlin μ (MvPolynomial.X l)) := by
        conv_lhs => rw [hsum_proj l, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ hμR ↦ ?_
        rw [hΦ_proj l μ hμR]
        change (MvPolynomial.aeval a) (μ • eigenProj K e Φlin μ (MvPolynomial.X l)) = _
        rw [map_smul, smul_eq_mul]
        rfl
      rw [heval_sum, Finset.sum_eq_single ζ]
      · have heval_x : a l = ∑ μ ∈ Polynomial.nthRootsFinset e (1 : K),
            MvPolynomial.eval a (eigenProj K e Φlin μ (MvPolynomial.X l)) := by
          have h := congrArg (MvPolynomial.eval a) (hsum_proj l)
          simpa [MvPolynomial.eval_X, map_sum] using h
        have heval_single : MvPolynomial.eval a (eigenProj K e Φlin ζ (MvPolynomial.X l)) =
            a l := by
          rw [heval_x, Finset.sum_eq_single ζ]
          · intro μ hμR hne; exact haZ_l l μ hμR hne
          · intro hnot; exact False.elim (hnot hζ)
        rw [heval_single]
        rfl
      · intro μ hμR hne
        rw [haZ_l l μ hμR hne, mul_zero]
      · intro hnot; exact False.elim (hnot hζ)
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact False.elim
        (hNoFix a haI ha0 ζ ((Polynomial.mem_nthRootsFinset he (1 : K)).mp hζ) hfix)
  have hk_exists : ∀ i : Fin n, ∃ k : ℕ, 1 ≤ k ∧
      ∃ (ai : MvPolynomial (Fin n) K) (bi : Fin s → MvPolynomial (Fin n) K),
        ai ∈ I ∧ (∀ j, (bi j).IsHomogeneous (k - 1)) ∧
        (MvPolynomial.X i) ^ k = ai + ∑ j : Fin s, bi j * z j := by
    intro i
    obtain ⟨k0, hk0⟩ := hrad i
    let k := max k0 1
    have hk_mem :
        (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ k ∈ I ⊔ Ideal.span (Set.range z) := by
      have hmul : (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ k =
          (MvPolynomial.X i) ^ k0 * (MvPolynomial.X i) ^ (k - k0) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
      rw [hmul]
      exact Ideal.mul_mem_right _ _ hk0
    rw [Submodule.mem_sup] at hk_mem
    obtain ⟨a0, ha0, u0, hu0, hu_eq⟩ := hk_mem
    rw [Ideal.mem_span_range_iff_exists_fun] at hu0
    obtain ⟨c0, hc0⟩ := hu0
    have hcomp_eq : MvPolynomial.homogeneousComponent k ((MvPolynomial.X i) ^ k) =
        MvPolynomial.homogeneousComponent k (a0 + u0) := by
      rw [hu_eq]
    have hX_pow_hom : ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ k).IsHomogeneous k := by
      simpa using (MvPolynomial.isHomogeneous_X K i).pow k
    rw [MvPolynomial.homogeneousComponent_eq_self hX_pow_hom, map_add, ← hc0] at hcomp_eq
    simp only [map_sum] at hcomp_eq
    refine ⟨k, le_max_right _ _, MvPolynomial.homogeneousComponent k a0,
      fun j ↦ MvPolynomial.homogeneousComponent (k - 1) (c0 j),
      hI a0 ha0 k, fun j ↦ MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [hcomp_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact homogeneousComponent_mul_degOne (c0 j) (z j) (hz_hom j) (le_max_right _ _)
  choose k hk_pos ai bi hai hbi_hom hX_eq using hk_exists
  have hfin_mod : Module.Finite (MvPolynomial (Fin s) K) (QuotModCarrier I z) := by
    let E_set : Finset (Fin n →₀ ℕ) :=
      (Finset.univ.pi fun i : Fin n ↦ Finset.range (k i)).map
        ⟨fun f ↦ Finsupp.onFinset Finset.univ (fun i ↦ f i (Finset.mem_univ i))
          (fun _ _ ↦ Finset.mem_univ _), fun f g h ↦ by
            ext i hi
            simpa using congrArg (fun φ : Fin n →₀ ℕ ↦ φ i) h⟩
    let B : Finset (QuotModCarrier I z) :=
      E_set.image fun e ↦ ⟨Ideal.Quotient.mk I (MvPolynomial.monomial e 1)⟩
    refine ⟨⟨B, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨x⟩ := x
    obtain ⟨q0, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdeg_span : ∀ d : ℕ, ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous d →
        (⟨Ideal.Quotient.mk I q⟩ : QuotModCarrier I z) ∈
          Submodule.span (MvPolynomial (Fin s) K) (B : Set (QuotModCarrier I z)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro q hq
        have hsum_q : (⟨Ideal.Quotient.mk I q⟩ : QuotModCarrier I z) =
            ∑ m ∈ q.support, ⟨Ideal.Quotient.mk I (MvPolynomial.monomial m (q.coeff m))⟩ := by
          apply QuotModCarrier.ext
          rw [quotCarrier_val_sum]
          change Ideal.Quotient.mk I q =
            ∑ m ∈ q.support, Ideal.Quotient.mk I (MvPolynomial.monomial m (q.coeff m))
          rw [← map_sum]
          exact congrArg (Ideal.Quotient.mk I) q.as_sum
        rw [hsum_q]
        refine Submodule.sum_mem _ fun e he ↦ ?_
        have hdeg_e : e.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact hq (MvPolynomial.mem_support_iff.mp he)
        by_cases hlt : ∀ i : Fin n, e i < k i
        · have he_mem : e ∈ E_set := by
            refine Finset.mem_map.mpr ⟨fun i _ ↦ e i, Finset.mem_pi.mpr ?_, ?_⟩
            · intro i _; exact Finset.mem_range.mpr (hlt i)
            · ext i; rfl
          have hmemB : (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e 1)⟩ :
              QuotModCarrier I z) ∈ B := Finset.mem_image.mpr ⟨e, he_mem, rfl⟩
          have hsm : (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e (q.coeff e))⟩ :
              QuotModCarrier I z) =
              (MvPolynomial.C (q.coeff e) : MvPolynomial (Fin s) K) •
                ⟨Ideal.Quotient.mk I (MvPolynomial.monomial e 1)⟩ := by
            apply QuotModCarrier.ext
            change Ideal.Quotient.mk I (MvPolynomial.monomial e (q.coeff e)) =
              MvPolynomial.aeval (fun j ↦ Ideal.Quotient.mk I (z j))
                (MvPolynomial.C (q.coeff e)) * Ideal.Quotient.mk I (MvPolynomial.monomial e 1)
            rw [MvPolynomial.aeval_C, ← Ideal.Quotient.mkₐ_eq_mk K I, ← Algebra.smul_def,
              ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hsm]
          exact Submodule.smul_mem _ (MvPolynomial.C (q.coeff e))
            (Submodule.subset_span (Finset.mem_coe.mpr hmemB))
        · push Not at hlt
          obtain ⟨i₀, hi₀⟩ := hlt
          let e' := e - Finsupp.single i₀ (k i₀)
          have he_split : e = Finsupp.single i₀ (k i₀) + e' := by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp [e', hi₀]
            · simp [e', hi]
          have hmon_split : MvPolynomial.monomial e (q.coeff e) =
              (MvPolynomial.X i₀) ^ (k i₀) * MvPolynomial.monomial e' (q.coeff e) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
              one_mul, ← he_split]
          have he'_deg : e'.degree + k i₀ = d := by
            have hdeg := congrArg Finsupp.degree he_split
            rw [map_add, Finsupp.degree_single] at hdeg
            omega
          have hq_eq : (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e (q.coeff e))⟩ :
              QuotModCarrier I z) =
              ∑ j : Fin s, (MvPolynomial.X j : MvPolynomial (Fin s) K) •
                ⟨Ideal.Quotient.mk I (bi i₀ j * MvPolynomial.monomial e' (q.coeff e))⟩ := by
            apply QuotModCarrier.ext
            rw [quotCarrier_val_sum, hmon_split, hX_eq i₀]
            have hai_zero : Ideal.Quotient.mk I (ai i₀) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (hai i₀)
            change Ideal.Quotient.mk I
                ((ai i₀ + ∑ j, bi i₀ j * z j) * MvPolynomial.monomial e' (q.coeff e)) =
              ∑ j : Fin s, MvPolynomial.aeval (fun l ↦ Ideal.Quotient.mk I (z l))
                (MvPolynomial.X j) *
                Ideal.Quotient.mk I (bi i₀ j * MvPolynomial.monomial e' (q.coeff e))
            simp only [add_mul, map_add, map_mul, hai_zero, zero_mul, zero_add,
              Finset.sum_mul, map_sum, MvPolynomial.aeval_X]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_left_comm, mul_assoc]
          rw [hq_eq]
          refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
          refine ih (d - 1) (by have := hk_pos i₀; omega) _ ?_
          have hhom_mul : (bi i₀ j * MvPolynomial.monomial e' (q.coeff e)).IsHomogeneous
              ((k i₀ - 1) + e'.degree) :=
            (hbi_hom i₀ j).mul (MvPolynomial.isHomogeneous_monomial _ rfl)
          have hdeg_eq : (k i₀ - 1) + e'.degree = d - 1 := by
            have := hk_pos i₀
            omega
          exact hdeg_eq ▸ hhom_mul
    have hq0_sum : (⟨Ideal.Quotient.mk I q0⟩ : QuotModCarrier I z) =
        ∑ d ∈ Finset.range (q0.totalDegree + 1),
          ⟨Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent d q0)⟩ := by
      apply QuotModCarrier.ext
      rw [quotCarrier_val_sum]
      change Ideal.Quotient.mk I q0 =
        ∑ d ∈ Finset.range (q0.totalDegree + 1),
          Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent d q0)
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
    rw [hq0_sum]
    exact Submodule.sum_mem _ fun d _ ↦
      hdeg_span d _ (MvPolynomial.homogeneousComponent_isHomogeneous d q0)
  let degSub : ℕ → Submodule K (QuotModCarrier I z) := fun d ↦
    Submodule.map (quotCarrierMap I z) (MvPolynomial.homogeneousSubmodule (Fin n) K d)
  let G : GradedFinMod K s :=
    { M := QuotModCarrier I z
      deg := degSub
      proj := quotCarrierProj I hI z
      finiteDeg := fun d ↦ by
        have hfin : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
          Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (R := K) (σ := Fin n) d)
        exact Module.Finite.map (MvPolynomial.homogeneousSubmodule (Fin n) K d)
          (quotCarrierMap I z)
      proj_mem := fun d x ↦ by
        obtain ⟨x⟩ := x
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨MvPolynomial.homogeneousComponent d p,
          MvPolynomial.homogeneousComponent_isHomogeneous d p, rfl⟩
      proj_of_mem := fun d {_x} hx ↦ by
        rcases hx with ⟨p, hp, rfl⟩
        apply QuotModCarrier.ext
        change Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent d p) = Ideal.Quotient.mk I p
        exact congrArg (Ideal.Quotient.mk I) (MvPolynomial.homogeneousComponent_eq_self hp)
      proj_of_ne := fun {_d _d' _x} hne hx ↦ by
        rcases hx with ⟨p, hp, rfl⟩
        apply QuotModCarrier.ext
        change Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent _ p) = 0
        rw [MvPolynomial.homogeneousComponent_of_mem hp]
        simp [hne]
      iSup_deg := by
        rw [eq_top_iff]
        rintro ⟨x⟩ _
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hp_sum : (⟨Ideal.Quotient.mk I p⟩ : QuotModCarrier I z) =
            ∑ d ∈ Finset.range (p.totalDegree + 1),
              quotCarrierMap I z (MvPolynomial.homogeneousComponent d p) := by
          apply QuotModCarrier.ext
          rw [quotCarrier_val_sum]
          change Ideal.Quotient.mk I p =
            ∑ d ∈ Finset.range (p.totalDegree + 1),
              Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent d p)
          rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
        change (⟨Ideal.Quotient.mk I p⟩ : QuotModCarrier I z) ∈ _
        rw [hp_sum]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d
          ⟨MvPolynomial.homogeneousComponent d p,
            MvPolynomial.homogeneousComponent_isHomogeneous d p, rfl⟩
      X_smul_mem := fun j d {_x} hx ↦ by
        rcases hx with ⟨p, hp, rfl⟩
        refine ⟨z j * p, ?_, ?_⟩
        · change (z j * p).IsHomogeneous (d + 1)
          rw [add_comm]
          exact (hz_hom j).mul hp
        · apply QuotModCarrier.ext
          change Ideal.Quotient.mk I (z j * p) =
            MvPolynomial.aeval (fun l ↦ Ideal.Quotient.mk I (z l))
              (MvPolynomial.X j : MvPolynomial (Fin s) K) * Ideal.Quotient.mk I p
          simp [map_mul] }
  let Φquot : G.M →ₗ[K] G.M :=
    { toFun := fun x ↦ Quotient.lift (fun p ↦ quotCarrierMap I z (Φ p)) (by
        intro p q h
        have hsub : p - q ∈ I := (Submodule.Quotient.eq _).mp (Quotient.sound h)
        apply QuotModCarrier.ext
        change Ideal.Quotient.mk I (Φ p) = Ideal.Quotient.mk I (Φ q)
        rw [Ideal.Quotient.eq, ← map_sub]
        exact hΦ_I (p - q) hsub) x.val
      map_add' := fun x y ↦ by
        obtain ⟨x⟩ := x; obtain ⟨y⟩ := y
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply QuotModCarrier.ext
        exact congrArg (Ideal.Quotient.mk I) (map_add Φ p q)
      map_smul' := fun c x ↦ by
        obtain ⟨x⟩ := x
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        apply QuotModCarrier.ext
        exact congrArg (Ideal.Quotient.mk I) (map_smul Φ c p) }
  let E : GradedEndo G :=
    { toLinearMap := Φquot
      map_deg := fun d {_x} hx ↦ by
        rcases hx with ⟨p, hp, rfl⟩
        refine ⟨Φ p, ?_, rfl⟩
        have hcomp : Φ.toAlgHom = MvPolynomial.aeval (fun i ↦ Φ (MvPolynomial.X i)) :=
          MvPolynomial.algHom_ext fun i ↦ by simp
        change (Φ.toAlgHom p).IsHomogeneous d
        change p.IsHomogeneous d at hp
        rw [hcomp]
        exact (one_mul d) ▸ MvPolynomial.IsHomogeneous.aeval (n := 1) hp _ hΦ_deg
      μ := μfn
      μ_ne_zero := fun j h0 ↦ by
        have hpow : (μfn j) ^ e = 1 :=
          (Polynomial.mem_nthRootsFinset he (1 : K)).mp (hμ_mem j)
        rw [h0, zero_pow (by omega)] at hpow
        exact zero_ne_one hpow
      smul_X := fun j x ↦ by
        obtain ⟨x⟩ := x
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hx_eq : ((MvPolynomial.X j : MvPolynomial (Fin s) K) •
            (⟨Ideal.Quotient.mk I p⟩ : QuotModCarrier I z)) =
            ⟨Ideal.Quotient.mk I (z j * p)⟩ := by
          apply QuotModCarrier.ext
          change MvPolynomial.aeval (fun l ↦ Ideal.Quotient.mk I (z l)) (MvPolynomial.X j) *
            Ideal.Quotient.mk I p = Ideal.Quotient.mk I (z j * p)
          rw [MvPolynomial.aeval_X, ← map_mul]
        rw [hx_eq]
        apply QuotModCarrier.ext
        change Ideal.Quotient.mk I (Φ (z j * p)) =
          μfn j • (MvPolynomial.aeval (fun l ↦ Ideal.Quotient.mk I (z l)) (MvPolynomial.X j) *
            Ideal.Quotient.mk I (Φ p))
        rw [MvPolynomial.aeval_X, map_mul, hΦ_z j, smul_mul_assoc,
          ← Ideal.Quotient.mkₐ_eq_mk K I, map_smul, Ideal.Quotient.mkₐ_eq_mk, map_mul] }
  have hpoly := poly_mul_traceSeries_of_gradedFinMod s G E
  have hcoeff : (poly : PowerSeries K) =
      ∏ j : Fin s, (1 - PowerSeries.C (E.μ j) * PowerSeries.X) := by
    let coeHom : K[X] →+* PowerSeries K :=
      { toFun := fun q ↦ (q : PowerSeries K)
        map_one' := Polynomial.coe_one
        map_mul' := Polynomial.coe_mul
        map_zero' := Polynomial.coe_zero
        map_add' := Polynomial.coe_add }
    change coeHom poly = _
    dsimp only [poly]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [coeHom, E, μfn]
  have htr_eq : E.traceSeries = PowerSeries.mk fun d ↦
      LinearMap.trace K (quotientDegSubmodule n I d) (quotientDegEndo n I Φ hΦ_deg hΦ_I d) := by
    ext d
    rw [GradedEndo.traceSeries_coeff, PowerSeries.coeff_mk]
    let eDeg : quotientDegSubmodule n I d ≃ₗ[K] G.deg d :=
      { toFun := fun x ↦ ⟨⟨x.1⟩, by
          rcases x.2 with ⟨p, hp, hpx⟩
          refine ⟨p, hp, ?_⟩
          apply QuotModCarrier.ext
          exact hpx⟩
        invFun := fun y ↦ ⟨y.1.val, by
          rcases y.2 with ⟨p, hp, hpy⟩
          exact ⟨p, hp, congrArg QuotModCarrier.val hpy⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hconj : LinearMap.trace K (quotientDegSubmodule n I d)
        (quotientDegEndo n I Φ hΦ_deg hΦ_I d) =
        LinearMap.trace K (G.deg d) (E.restrictDeg d) := by
      rw [← LinearMap.trace_conj' (quotientDegEndo n I Φ hΦ_deg hΦ_I d) eDeg]
      refine congrArg (LinearMap.trace K (G.deg d)) (LinearMap.ext fun x ↦ ?_)
      obtain ⟨⟨v, hv⟩, rfl⟩ := eDeg.surjective x
      rcases hv with ⟨p, hp, rfl⟩
      apply Subtype.ext
      apply QuotModCarrier.ext
      rfl
    exact hconj.symm
  rw [hcoeff, ← htr_eq]
  exact hpoly

/-- If a finite-order homogeneous degree-1 automorphism $\Phi$ of $K[x_0, \dots, x_{n-1}]$
preserving a homogeneous ideal $I$ has no fixed points on
$\mathrm{Proj}(K[x_0,\dots,x_{n-1}]/I)$, then the trace of $\Phi$ on
$(K[x_0,\dots,x_{n-1}]/I)_d$ vanishes for all sufficiently large $d$. -/
theorem trace_vanishes_large_degree_of_no_fixedPoint {K : Type u} [Field K] [CharZero K]
    [IsAlgClosed K] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ p ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I)
    (Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hΦ_deg : ∀ i : Fin n, (Φ (MvPolynomial.X i)).IsHomogeneous 1)
    (e : ℕ) (he : 1 ≤ e) (hΦ_ord : ∀ p, (Φ^[e]) p = p) (hΦ_I : ∀ p ∈ I, Φ p ∈ I)
    (hNoFix : ∀ a : Fin n → K, a ∈ MvPolynomial.zeroLocus K I → a ≠ 0 →
      ∀ μ : K, μ ^ e = 1 → (fun i ↦ MvPolynomial.eval a (Φ (MvPolynomial.X i))) ≠ μ • a) :
    ∃ D : ℕ, ∀ d ≥ D,
      LinearMap.trace K (quotientDegSubmodule n I d)
        (quotientDegEndo n I Φ hΦ_deg hΦ_I d) = 0 := by
  classical
  let F : PowerSeries K := PowerSeries.mk fun d ↦
    LinearMap.trace K (quotientDegSubmodule n I d) (quotientDegEndo n I Φ hΦ_deg hΦ_I d)
  let J : Ideal K[X] :=
    { carrier := {f : K[X] | IsPolySeries ((f : PowerSeries K) * F)}
      zero_mem' := by simp [isPolySeries_zero]
      add_mem' := fun hf hg ↦ by
        change IsPolySeries (((_ + _ : K[X]) : PowerSeries K) * F)
        rw [Polynomial.coe_add, add_mul]
        exact isPolySeries_add hf hg
      smul_mem' := fun r f hf ↦ by
        change IsPolySeries (((r • f : K[X]) : PowerSeries K) * F)
        rw [smul_eq_mul, Polynomial.coe_mul, mul_assoc]
        exact isPolySeries_polynomial_mul r hf }
  obtain ⟨g, hgJ⟩ := Submodule.IsPrincipal.principal J
  have hp_mem : ∀ ζ ∈ Polynomial.nthRootsFinset e (1 : K),
      let Idx := ↥((Polynomial.nthRootsFinset e (1 : K)).erase ζ) × Fin n
      let s := Fintype.card Idx
      let idxE : Fin s ≃ Idx := (Fintype.equivFin Idx).symm
      (∏ j : Fin s, (1 - Polynomial.C (idxE j).1.1 * Polynomial.X)) ∈ J :=
    fun ζ hζ ↦ trace_vanishes_fixed_root n I hI Φ hΦ_deg e he hΦ_ord hΦ_I hNoFix ζ hζ
  have hg_deg : g.degree = 0 := by
    by_contra hdeg_ne
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g hdeg_ne
    have hone_mem : (1 : K) ∈ Polynomial.nthRootsFinset e (1 : K) :=
      (Polynomial.mem_nthRootsFinset he (1 : K)).mpr (one_pow e)
    have hp1_mem := hp_mem 1 hone_mem
    let Idx1 := ↥((Polynomial.nthRootsFinset e (1 : K)).erase 1) × Fin n
    let idxE1 : Fin (Fintype.card Idx1) ≃ Idx1 := (Fintype.equivFin Idx1).symm
    have hg_dvd1 : g ∣ ∏ j : Fin (Fintype.card Idx1),
        (1 - Polynomial.C (idxE1 j).1.1 * Polynomial.X) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hgJ]
      exact hp1_mem
    have hroot1 : Polynomial.eval α (∏ j : Fin (Fintype.card Idx1),
        (1 - Polynomial.C (idxE1 j).1.1 * Polynomial.X)) = 0 := by
      obtain ⟨q, hq⟩ := hg_dvd1
      rw [hq, Polynomial.eval_mul, hα, zero_mul]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot1
    obtain ⟨j₀, -, hj₀⟩ := hroot1
    set μ₀ := (idxE1 j₀).1.1
    have hμ₀_mem : μ₀ ∈ Polynomial.nthRootsFinset e (1 : K) :=
      Finset.mem_of_mem_erase (idxE1 j₀).1.2
    have h1eq : 1 - μ₀ * α = 0 := by simpa using hj₀
    have hαinv : α⁻¹ = μ₀ := inv_eq_of_mul_eq_one_left (sub_eq_zero.mp h1eq).symm
    have hαinv_mem : α⁻¹ ∈ Polynomial.nthRootsFinset e (1 : K) := hαinv ▸ hμ₀_mem
    have hpα_mem := hp_mem (α⁻¹) hαinv_mem
    let Idxα := ↥((Polynomial.nthRootsFinset e (1 : K)).erase α⁻¹) × Fin n
    let idxEα : Fin (Fintype.card Idxα) ≃ Idxα := (Fintype.equivFin Idxα).symm
    have hg_dvdα : g ∣ ∏ j : Fin (Fintype.card Idxα),
        (1 - Polynomial.C (idxEα j).1.1 * Polynomial.X) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hgJ]
      exact hpα_mem
    have hrootα : Polynomial.eval α (∏ j : Fin (Fintype.card Idxα),
        (1 - Polynomial.C (idxEα j).1.1 * Polynomial.X)) = 0 := by
      obtain ⟨q, hq⟩ := hg_dvdα
      rw [hq, Polynomial.eval_mul, hα, zero_mul]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hrootα
    obtain ⟨j₁, -, hj₁⟩ := hrootα
    set μ₁ := (idxEα j₁).1.1
    have hμ₁_ne : μ₁ ≠ α⁻¹ := (Finset.mem_erase.mp (idxEα j₁).1.2).1
    have h1eq₁ : 1 - μ₁ * α = 0 := by simpa using hj₁
    apply hμ₁_ne
    exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h1eq₁).symm
  have hunit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr hg_deg
  have hone_in_J : (1 : K[X]) ∈ J := by
    have h1span : (1 : K[X]) ∈ Ideal.span {g} := by
      rw [Ideal.span_singleton_eq_top.mpr hunit]
      trivial
    rwa [← Ideal.submodule_span_eq, ← hgJ] at h1span
  have hpolyF : IsPolySeries F := by
    simpa [J] using hone_in_J
  obtain ⟨D, hD⟩ := hpolyF
  refine ⟨D, fun d hd ↦ ?_⟩
  simpa [F] using hD d hd

end

end AlgebraicGeometry
