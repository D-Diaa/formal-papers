module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.ChainFunctions
public import PaperLib.RingTheory.PrimeSpectrum.GeometricPoint

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Geometry of Affine Lines, Isolated Lines, and $\mathbb{A}^1$-Chain Connected Components

Building on `PaperLib.AlgebraicGeometry.MotivicHomotopy.ChainFunctions`, this module develops
the geometric theory of affine lines $g \colon \mathbb{A}^1_k \to \mathrm{Spec}(A)$ over a field
$k$: integrality of $k[T]$ over the image of any non-constant line, closedness of non-constant line
images on $k$-points, parallel and isolated lines, Chinese remainder interpolation along pairwise
parallel lines, non-triviality of $\mathcal{O}_{\mathrm{ch}}(A)$ in the presence of an isolated
line on a 2D affine UFD, and the characterization of $\mathcal{O}_{\mathrm{ch}}(A) = \bot$ via
Zariski-dense $\mathbb{A}^1$-chain connected components of $k$-points.

## Main declarations

* `Algebra.isIntegral_polynomial_over_range_of_isNonConstantLine`,
  `Algebra.exists_aeval_eq_of_ker_le`: integrality of $k[T]$ over non-constant line images and
  closedness of line images on $k$-points over an algebraically closed field.
* `Algebra.AreParallelLines`, `Algebra.areParallelLines_def`, `Algebra.areParallelLines_iff`,
  `Algebra.AreParallelLines.symm`, `Algebra.areParallelLines_iff_ker_sup_eq_top`,
  `Algebra.exists_mem_map_eq_C_of_pairwise_parallel`: parallel affine lines, comaximality
  characterization, and Chinese remainder interpolation along pairwise parallel lines.
* `Algebra.IsIsolatedLine`, `Algebra.isIsolatedLine_def`, `Algebra.isIsolatedLine_iff`,
  `Algebra.not_isChainRegularTrivial_of_exists_isIsolatedLine`: isolated affine lines and
  non-triviality of $\mathcal{O}_{\mathrm{ch}}(A)$ on a 2D affine UFD admitting an isolated line.
* `Algebra.a1PointChainRel`, `Algebra.a1PointChainRel_def`, `Algebra.a1PointChainRel_iff`,
  `Algebra.a1PointChainRel_refl`, `Algebra.a1PointChainRel_symm`,
  `Algebra.chainConnectedComponent`, `Algebra.chainConnectedComponent_def`,
  `Algebra.mem_chainConnectedComponent_iff`, `Algebra.self_mem_chainConnectedComponent`,
  `Algebra.apply_eq_of_mem_chainConnectedComponent`,
  `Algebra.IsZariskiDensePoints`, `Algebra.isZariskiDensePoints_def`,
  `Algebra.isZariskiDensePoints_iff`,
  `Algebra.isZariskiDensePoints_iff_dense_image_toPrimeSpectrum`,
  `Algebra.isChainRegularTrivial_iff_exists_dense_chainConnectedComponent`: $\mathbb{A}^1$-chain
  connected components of $k$-points and characterization of $\mathcal{O}_{\mathrm{ch}}(A) = \bot$
  via Zariski-dense chain components on 2D affine UFDs.
* `Algebra.exists_isNonConstantLine_and_not_isNonConstantLine`,
  `Algebra.exists_areParallelLines_and_not_areParallelLines`,
  `Algebra.isIsolatedLine_id_and_exists_not_isIsolatedLine`: separating nontriviality examples.
-/

noncomputable section

open Polynomial

namespace Algebra

/-! ### 1. Integrality, closedness, and parallel / isolated lines -/

section GeometricProperties

/-- Closed-image integrality lemma: for any non-constant affine line $g \colon A \to_k k[T]$ over a
field $k$, $k[T]$ is an integral extension of $g(A)$. -/
public theorem isIntegral_polynomial_over_range_of_isNonConstantLine {k A : Type*} [Field k]
    [CommRing A] [Algebra k A] {g : A →ₐ[k] Polynomial k} (hg : IsNonConstantLine g) :
    Algebra.IsIntegral g.range (Polynomial k) := by
  obtain ⟨a, ha⟩ := (isNonConstantLine_iff g).mp hg
  let q : Polynomial k := g a
  have hq_deg : 1 ≤ q.natDegree := ha
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  let c : k := q.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  let q₁ : Polynomial k := Polynomial.C c⁻¹ * q
  have hq₁_mem : q₁ ∈ g.range := by
    change Polynomial.C c⁻¹ * q ∈ g.range
    rw [← Polynomial.algebraMap_eq]
    exact Subalgebra.mul_mem g.range (g.range.algebraMap_mem c⁻¹) ⟨a, rfl⟩
  have hq₁_monic : q₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc_ne]
  have hq₁_deg : q₁.natDegree = q.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hc_ne)) hq_ne,
      Polynomial.natDegree_C, zero_add]
  have hX_int : IsIntegral g.range (Polynomial.X : Polynomial k) := by
    let P : Polynomial g.range :=
      Polynomial.C ⟨-q₁, g.range.neg_mem hq₁_mem⟩ +
        ∑ i ∈ Finset.range (q₁.natDegree + 1),
          Polynomial.C (algebraMap k g.range (q₁.coeff i)) * Polynomial.X ^ i
    have hP_monic : P.Monic := by
      have hlead : (∑ i ∈ Finset.range (q₁.natDegree + 1),
          Polynomial.C (algebraMap k g.range (q₁.coeff i)) * Polynomial.X ^ i).Monic := by
        rw [Finset.sum_range_succ, add_comm]
        have hlt : (∑ i ∈ Finset.range q₁.natDegree,
            Polynomial.C (algebraMap k g.range (q₁.coeff i)) * Polynomial.X ^ i).degree <
            (Polynomial.C (algebraMap k g.range (q₁.coeff q₁.natDegree)) *
              Polynomial.X ^ q₁.natDegree).degree := by
          have hcoeff_top : q₁.coeff q₁.natDegree = 1 := hq₁_monic
          rw [hcoeff_top, map_one, Polynomial.C_1, one_mul, Polynomial.degree_X_pow]
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe q₁.natDegree)).mpr fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hi)
        have htop_monic : (Polynomial.C (algebraMap k g.range (q₁.coeff q₁.natDegree)) *
            Polynomial.X ^ q₁.natDegree).Monic := by
          have hcoeff_top : q₁.coeff q₁.natDegree = 1 := hq₁_monic
          rw [hcoeff_top, map_one, Polynomial.C_1, one_mul]
          exact Polynomial.monic_X_pow q₁.natDegree
        exact htop_monic.add_of_left hlt
      have hdeg_pos : 0 < (∑ i ∈ Finset.range (q₁.natDegree + 1),
          Polynomial.C (algebraMap k g.range (q₁.coeff i)) * Polynomial.X ^ i).degree := by
        rw [Polynomial.degree_eq_natDegree hlead.ne_zero]
        have hnat : (∑ i ∈ Finset.range (q₁.natDegree + 1),
            Polynomial.C (algebraMap k g.range (q₁.coeff i)) * Polynomial.X ^ i).natDegree =
            q₁.natDegree := by
          apply le_antisymm
          · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact (Polynomial.natDegree_C_mul_X_pow_le _ i).trans (by omega)
          · by_contra hlt
            have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hlt)
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single q₁.natDegree
              (fun i _ hne ↦ by simp [hne.symm])
              (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
              Polynomial.coeff_C_mul_X_pow] at hc0
            simp only [↓reduceIte] at hc0
            have h1 : q₁.coeff q₁.natDegree = 1 := hq₁_monic
            rw [h1, map_one] at hc0
            exact one_ne_zero (congrArg Subtype.val hc0)
        rw [hnat, hq₁_deg]
        exact WithBot.coe_lt_coe.mpr hq_deg
      rw [show P = (∑ i ∈ Finset.range (q₁.natDegree + 1),
          Polynomial.C (algebraMap k g.range (q₁.coeff i)) * Polynomial.X ^ i) +
          Polynomial.C ⟨-q₁, g.range.neg_mem hq₁_mem⟩ from add_comm _ _]
      exact hlead.add_of_left (Polynomial.degree_C_le.trans_lt hdeg_pos)
    refine ⟨P, hP_monic, ?_⟩
    simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    have hsum : (∑ i ∈ Finset.range (q₁.natDegree + 1),
        algebraMap (↥g.range) k[X] (algebraMap k (↥g.range) (q₁.coeff i)) *
          Polynomial.X ^ i) = q₁ := by
      conv_rhs => rw [q₁.as_sum_range_C_mul_X_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← IsScalarTower.algebraMap_apply k g.range (Polynomial k), Polynomial.algebraMap_eq]
    rw [hsum]
    exact neg_add_cancel q₁
  refine ⟨fun p ↦ ?_⟩
  rw [p.as_sum_range_C_mul_X_pow]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  have hC : Polynomial.C (p.coeff i) = algebraMap g.range (Polynomial k)
      (algebraMap k g.range (p.coeff i)) := by
    rw [← IsScalarTower.algebraMap_apply k g.range (Polynomial k), Polynomial.algebraMap_eq]
  rw [hC]
  exact isIntegral_algebraMap.mul (hX_int.pow i)

/-- Closedness of non-constant affine line images on $k$-points: over an algebraically closed field
$k$, for any non-constant line $g \colon A \to_k k[T]$ and any $k$-point $p \colon A \to_k k$,
$p$ lies in the image of $g$ ($\exists t \in k,\, \mathrm{ev}_t \circ g = p$) if and only if
$\ker(g) \le \ker(p)$. -/
public theorem exists_aeval_eq_of_ker_le {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] {g : A →ₐ[k] Polynomial k} (hg : IsNonConstantLine g) (p : A →ₐ[k] k) :
    (∃ t : k, (Polynomial.aeval t).comp g = p) ↔
      RingHom.ker g.toRingHom ≤ RingHom.ker p.toRingHom := by
  refine ⟨fun ⟨t, ht⟩ a ha ↦ ?_, fun hle ↦ ?_⟩
  · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at ha ⊢
    rw [← ht, AlgHom.comp_apply, ha, map_zero]
  · have hsurj : Function.Surjective g.rangeRestrict := g.rangeRestrict_surjective
    have hker_eq : RingHom.ker g.rangeRestrict.toRingHom = RingHom.ker g.toRingHom := by
      ext a; simp [RingHom.mem_ker, Subtype.ext_iff]
    let p₀ : g.range →ₐ[k] k :=
      AlgHom.liftOfSurjective g.rangeRestrict hsurj p (hker_eq.trans_le hle)
    let m : Ideal g.range := RingHom.ker p₀.toRingHom
    have hm_max : m.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective p₀.toRingHom fun c ↦
        ⟨algebraMap k g.range c, p₀.commutes c⟩
    have : Algebra.IsIntegral g.range (Polynomial k) :=
      isIntegral_polynomial_over_range_of_isNonConstantLine hg
    have hker_bot : RingHom.ker (algebraMap g.range (Polynomial k)) ≤ m := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
      exact bot_le
    obtain ⟨M, hM_max, hM_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker_bot
    let _ : Field (Polynomial k ⧸ M) := Ideal.Quotient.field M
    have : M.LiesOver m := ⟨hM_under.symm⟩
    have : Algebra.IsIntegral (g.range ⧸ m) (Polynomial k ⧸ M) :=
      Ideal.Quotient.algebra_isIntegral_of_liesOver M m
    have hbij_base : Function.Bijective (algebraMap k (g.range ⧸ m)) := by
      refine ⟨RingHom.injective _, fun x ↦ ?_⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨p₀ y, ?_⟩
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
      change p₀ (algebraMap k g.range (p₀ y) - y) = 0
      simp [map_sub, p₀.commutes]
    have : Algebra.IsIntegral k (g.range ⧸ m) := ⟨fun x ↦ by
      obtain ⟨c, rfl⟩ := hbij_base.2 x
      exact isIntegral_algebraMap⟩
    have : Algebra.IsIntegral k (Polynomial k ⧸ M) := Algebra.IsIntegral.trans (g.range ⧸ m)
    have hbij_M : Function.Bijective (algebraMap k (Polynomial k ⧸ M)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    obtain ⟨t, ht⟩ := hbij_M.2 (Ideal.Quotient.mk M Polynomial.X)
    have hXt : Polynomial.X - Polynomial.C t ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← Polynomial.algebraMap_eq,
        Ideal.Quotient.mk_algebraMap, ht, sub_self]
    have hker_ev_le : RingHom.ker (Polynomial.aeval t : Polynomial k →ₐ[k] k).toRingHom ≤ M := by
      intro q hq
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id,
        ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot] at hq
      obtain ⟨r, rfl⟩ := hq
      exact M.mul_mem_right r hXt
    have hM_eq : RingHom.ker (Polynomial.aeval t : Polynomial k →ₐ[k] k).toRingHom = M := by
      have hmax_ev :
          (RingHom.ker (Polynomial.aeval t : Polynomial k →ₐ[k] k).toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨Polynomial.C c, by simp⟩
      exact hmax_ev.eq_of_le hM_max.ne_top hker_ev_le
    refine ⟨t, AlgHom.ext fun a ↦ ?_⟩
    have hp₀_eq : p₀ (g.rangeRestrict a) = p a :=
      AlgHom.liftOfSurjective_apply g.rangeRestrict hsurj p _ a
    have hmem_m : g.rangeRestrict a - algebraMap k g.range (p a) ∈ m := by
      change p₀ (g.rangeRestrict a - algebraMap k g.range (p a)) = 0
      rw [map_sub, hp₀_eq, p₀.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hmem_M : g a - Polynomial.C (p a) ∈ M := by
      rw [← hM_under] at hmem_m
      exact hmem_m
    rw [← hM_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem_M
    exact hmem_M

/-- Two affine lines $g_1, g_2 \colon A \to_k k[T]$ are *parallel* (disjoint on $k$-points) if
$\mathrm{ev}_{t_1} \circ g_1 \neq \mathrm{ev}_{t_2} \circ g_2$ for all $t_1, t_2 \in k$. -/
@[expose] public def AreParallelLines {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (g₁ g₂ : A →ₐ[k] Polynomial k) : Prop :=
  ∀ t₁ t₂ : k, (Polynomial.aeval t₁).comp g₁ ≠ (Polynomial.aeval t₂).comp g₂

/-- Definitional unfolding of `Algebra.AreParallelLines`. -/
public theorem areParallelLines_def {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (g₁ g₂ : A →ₐ[k] Polynomial k) :
    AreParallelLines g₁ g₂ =
      (∀ t₁ t₂ : k, (Polynomial.aeval t₁).comp g₁ ≠ (Polynomial.aeval t₂).comp g₂) := rfl

public theorem areParallelLines_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (g₁ g₂ : A →ₐ[k] Polynomial k) :
    AreParallelLines g₁ g₂ ↔
      ∀ t₁ t₂ : k, (Polynomial.aeval t₁).comp g₁ ≠ (Polynomial.aeval t₂).comp g₂ := Iff.rfl

/-- Symmetry of `Algebra.AreParallelLines`. -/
public theorem AreParallelLines.symm {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {g₁ g₂ : A →ₐ[k] Polynomial k} (h : AreParallelLines g₁ g₂) : AreParallelLines g₂ g₁ :=
  fun t₂ t₁ heq ↦ h t₁ t₂ heq.symm

/-- Over an algebraically closed field $k$ and a finitely generated $k$-algebra $A$, two
non-constant affine lines $g_1, g_2 \colon A \to_k k[T]$ are parallel if and only if their kernels
are comaximal ($\ker g_1 \sqcup \ker g_2 = \top$). -/
public theorem areParallelLines_iff_ker_sup_eq_top {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {g₁ g₂ : A →ₐ[k] Polynomial k}
    (hg₁ : IsNonConstantLine g₁) (hg₂ : IsNonConstantLine g₂) :
    AreParallelLines g₁ g₂ ↔ RingHom.ker g₁.toRingHom ⊔ RingHom.ker g₂.toRingHom = ⊤ := by
  refine ⟨fun hpar ↦ ?_, fun htop t₁ t₂ heq ↦ ?_⟩
  · by_contra hne
    have hnot_mem : (1 : A) ∉ (RingHom.ker g₁.toRingHom ⊔ RingHom.ker g₂.toRingHom).radical := by
      intro h1
      exact hne (Ideal.radical_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one))
    obtain ⟨p, hp_ker, -⟩ :=
      TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k)
        (RingHom.ker g₁.toRingHom ⊔ RingHom.ker g₂.toRingHom) hnot_mem
    obtain ⟨t₁, ht₁⟩ := (exists_aeval_eq_of_ker_le hg₁ p).mpr (le_sup_left.trans hp_ker)
    obtain ⟨t₂, ht₂⟩ := (exists_aeval_eq_of_ker_le hg₂ p).mpr (le_sup_right.trans hp_ker)
    exact hpar t₁ t₂ (ht₁.trans ht₂.symm)
  · have h1 : (1 : A) ∈ RingHom.ker g₁.toRingHom ⊔ RingHom.ker g₂.toRingHom :=
      htop ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    have hp₁ : ((Polynomial.aeval t₁).comp g₁) u = 0 := by
      rw [AlgHom.comp_apply, show g₁ u = 0 from hu, map_zero]
    have hp₂ : ((Polynomial.aeval t₂).comp g₂) v = 0 := by
      rw [AlgHom.comp_apply, show g₂ v = 0 from hv, map_zero]
    have hsum : ((Polynomial.aeval t₁).comp g₁) (u + v) = 0 := by
      rw [map_add, hp₁, zero_add, heq, hp₂]
    rw [huv, map_one] at hsum
    exact one_ne_zero hsum

/-- Chinese remainder interpolation along parallel lines: over an algebraically closed field $k$
and a finitely generated $k$-algebra $A$, given pairwise parallel non-constant affine lines
$g_1, \dots, g_n$ and constants $c_1, \dots, c_n \in k$, there exists $f \in A$ taking the constant
value $C(c_i)$ along each $g_i$. -/
public theorem exists_mem_map_eq_C_of_pairwise_parallel {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {n : ℕ}
    (g : Fin n → (A →ₐ[k] Polynomial k)) (hg : ∀ i, IsNonConstantLine (g i))
    (hpar : Pairwise fun i j ↦ AreParallelLines (g i) (g j)) (c : Fin n → k) :
    ∃ f : A, ∀ i : Fin n, g i f = Polynomial.C (c i) := by
  have hcoprime :
      Pairwise (Function.onFun IsCoprime fun i : Fin n ↦ RingHom.ker (g i).toRingHom) := by
    intro i j hij
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    exact (areParallelLines_iff_ker_sup_eq_top (hg i) (hg j)).mp (hpar hij)
  obtain ⟨f, hf⟩ := Ideal.pi_mkQ_surjective hcoprime
    (fun i : Fin n ↦ Ideal.Quotient.mk (RingHom.ker (g i).toRingHom) (algebraMap k A (c i)))
  refine ⟨f, fun i ↦ ?_⟩
  have hi := congrFun hf i
  simp only [LinearMap.pi_apply, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk,
    Ideal.Quotient.eq] at hi
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, (g i).commutes,
    Polynomial.algebraMap_eq, sub_eq_zero] at hi
  exact hi

/-- A non-constant affine line $g \colon A \to_k k[T]$ is *isolated* if it is non-constant and
every non-constant affine line $h \colon A \to_k k[T]$ whose $k$-point image differs from that of
$g$ is parallel to $g$. -/
@[expose] public def IsIsolatedLine {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] Polynomial k) : Prop :=
  IsNonConstantLine g ∧
    ∀ h : A →ₐ[k] Polynomial k, IsNonConstantLine h →
      Set.range (fun t : k ↦ (Polynomial.aeval t).comp h) ≠
        Set.range (fun t : k ↦ (Polynomial.aeval t).comp g) →
      AreParallelLines h g

/-- Definitional unfolding of `Algebra.IsIsolatedLine`. -/
public theorem isIsolatedLine_def {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] Polynomial k) :
    IsIsolatedLine g =
      (IsNonConstantLine g ∧
        ∀ h : A →ₐ[k] Polynomial k, IsNonConstantLine h →
          Set.range (fun t : k ↦ (Polynomial.aeval t).comp h) ≠
            Set.range (fun t : k ↦ (Polynomial.aeval t).comp g) →
          AreParallelLines h g) := rfl

public theorem isIsolatedLine_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] Polynomial k) :
    IsIsolatedLine g ↔
      IsNonConstantLine g ∧
        ∀ h : A →ₐ[k] Polynomial k, IsNonConstantLine h →
          Set.range (fun t : k ↦ (Polynomial.aeval t).comp h) ≠
            Set.range (fun t : k ↦ (Polynomial.aeval t).comp g) →
          AreParallelLines h g := Iff.rfl

private lemma ker_height_eq_one_of_isNonConstantLine {k A : Type*} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (htr : Algebra.trdeg k (FractionRing A) = 2) {g : A →ₐ[k] Polynomial k}
    (hg : IsNonConstantLine g) :
    (RingHom.ker g.toRingHom).height = 1 := by
  let P := RingHom.ker g.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime g.toRingHom
  have hdimA : ringKrullDim A = (2 : ℕ) := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A (FractionRing A), htr]
    simp
  have : Algebra.IsIntegral g.range (Polynomial k) :=
    isIntegral_polynomial_over_range_of_isNonConstantLine hg
  have : FaithfulSMul g.range (Polynomial k) :=
    (faithfulSMul_iff_algebraMap_injective g.range (Polynomial k)).mpr Subtype.val_injective
  have hdim_range : ringKrullDim g.range = 1 := by
    have heq := TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := g.range) (S := Polynomial k)
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at heq
    exact heq.symm
  have hdim_quot : ringKrullDim (A ⧸ P) = 1 := by
    have hP : P = RingHom.ker g := rfl
    rw [hP, ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange g).toRingEquiv, hdim_range]
  have hformula := Ideal.height_add_ringKrullDim_quotient_of_finiteType k P
  rw [hdim_quot, hdimA] at hformula
  have hP_ne_top : P.height ≠ ⊤ := by
    intro htop
    rw [htop] at hformula
    have htop' : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by simpa using hformula
    exact WithTop.top_ne_coe (WithBot.coe_inj.mp htop')
  lift P.height to ℕ using hP_ne_top with m hm
  have hm_eq : (m : WithBot ℕ∞) + 1 = (2 : ℕ) := by simpa [← hm] using hformula
  have hm_nat : m + 1 = 2 := by exact_mod_cast hm_eq
  have hm1 : m = 1 := by omega
  rw [← hm, hm1, Nat.cast_one]

private lemma prime_generator_of_ker_isNonConstantLine {k A : Type*} [Field k] [CommRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] [Algebra k A] [Algebra.FiniteType k A]
    (htr : Algebra.trdeg k (FractionRing A) = 2) {g : A →ₐ[k] Polynomial k}
    (hg : IsNonConstantLine g) :
    ∃ f : A, Prime f ∧ RingHom.ker g.toRingHom = Ideal.span {f} := by
  let P := RingHom.ker g.toRingHom
  have hP : P.IsPrime := RingHom.ker_isPrime g.toRingHom
  have hht : P.height = 1 := ker_height_eq_one_of_isNonConstantLine htr hg
  have hne : P ≠ ⊥ := P.ne_bot_of_height_eq_one hht
  obtain ⟨f, hf_mem, hf_prime⟩ := hP.exists_mem_prime_of_ne_bot hne
  exact ⟨f, hf_prime, P.eq_span_singleton_of_height_eq_one hht hf_mem hf_prime⟩

private lemma not_mem_bot_of_ne_zero_of_not_isUnit {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {f : A} (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) : f ∉ (⊥ : Subalgebra k A) := by
  rw [Algebra.mem_bot]
  rintro ⟨c, hc⟩
  by_cases hc0 : c = 0
  · subst hc0; rw [map_zero] at hc; exact hf0 hc.symm
  · exact hfu (hc ▸ (IsUnit.mk0 c hc0).map (algebraMap k A))

/-- Over an algebraically closed field $k$, if $A$ is a finitely generated $k$-algebra that is a
unique factorization domain of transcendence degree $2$ over $k$ and admits an isolated affine line,
then $\mathcal{O}_{\mathrm{ch}}(A)$ is non-trivial. -/
public theorem not_isChainRegularTrivial_of_exists_isIsolatedLine {k A : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Algebra k A]
    [Algebra.FiniteType k A] (htr : Algebra.trdeg k (FractionRing A) = 2)
    {g : A →ₐ[k] Polynomial k} (hg : IsIsolatedLine g) :
    ¬ IsChainRegularTrivial k A := by
  obtain ⟨f, hf_prime, hker_eq⟩ := prime_generator_of_ker_isNonConstantLine htr hg.1
  intro htriv
  have hf_mem : f ∈ chainRegularSubalgebra k A := by
    rw [mem_chainRegularSubalgebra_iff]
    intro h
    by_cases hh_nc : IsNonConstantLine h
    · by_cases himg : Set.range (fun t : k ↦ (Polynomial.aeval t).comp h) =
          Set.range (fun t : k ↦ (Polynomial.aeval t).comp g)
      · have hker_le : RingHom.ker g.toRingHom ≤ RingHom.ker h.toRingHom := by
          have hrad : (RingHom.ker g.toRingHom).radical ≤ (RingHom.ker h.toRingHom).radical := by
            intro x hx
            rw [TauCeti.mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k)] at hx ⊢
            intro p hp
            obtain ⟨t, ht⟩ := (exists_aeval_eq_of_ker_le hh_nc p).mpr hp
            have hp_in : p ∈ Set.range (fun s : k ↦ (Polynomial.aeval s).comp g) := by
              rw [← himg]; exact ⟨t, ht⟩
            obtain ⟨s, hs⟩ := hp_in
            exact hx p ((exists_aeval_eq_of_ker_le hg.1 p).mp ⟨s, hs⟩)
          rwa [(RingHom.ker_isPrime g.toRingHom).radical,
            (RingHom.ker_isPrime h.toRingHom).radical] at hrad
        have hf_ker : f ∈ RingHom.ker h.toRingHom :=
          hker_le (hker_eq ▸ Ideal.mem_span_singleton_self f)
        exact ⟨0, by simpa using hf_ker⟩
      · have hpar : AreParallelLines h g := hg.2 h hh_nc himg
        have hno_root : ∀ t : k, Polynomial.eval t (h f) ≠ 0 := by
          intro t hroot
          have hker_g_le : RingHom.ker g.toRingHom ≤
              RingHom.ker ((Polynomial.aeval t).comp h).toRingHom := by
            rw [hker_eq, Ideal.span_singleton_le_iff_mem]
            change Polynomial.aeval t (h f) = 0
            simpa [Polynomial.aeval_def] using hroot
          obtain ⟨s, hs⟩ := (exists_aeval_eq_of_ker_le hg.1 ((Polynomial.aeval t).comp h)).mpr
            hker_g_le
          exact hpar t s hs.symm
        have hdeg0 : (h f).natDegree = 0 := by
          rw [← IsAlgClosed.roots_eq_zero_iff_natDegree_eq_zero, Multiset.eq_zero_iff_forall_notMem]
          intro t ht
          exact hno_root t (Polynomial.isRoot_of_mem_roots ht)
        exact ⟨(h f).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg0⟩
    · rw [isNonConstantLine_iff_not_range_le_C, not_not] at hh_nc
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hh_nc ⟨f, rfl⟩)
      rw [Polynomial.algebraMap_eq] at hc
      exact ⟨c, hc.symm⟩
  rw [(isChainRegularTrivial_iff k A).mp htriv] at hf_mem
  exact not_mem_bot_of_ne_zero_of_not_isUnit hf_prime.ne_zero hf_prime.not_isUnit hf_mem

/-! ### 2. $\mathbb{A}^1$-chain connected components and chain-regular triviality -/

/-- Direct $\mathbb{A}^1$-link relation on $k$-points $A \to_k k$: two $k$-points $p, q$ are
directly linked by an affine line if there exist $g \colon A \to_k k[T]$ and $t_1, t_2 \in k$ with
$\mathrm{ev}_{t_1} \circ g = p$ and $\mathrm{ev}_{t_2} \circ g = q$. -/
@[expose] public def a1PointChainRel {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p q : A →ₐ[k] k) : Prop :=
  ∃ (g : A →ₐ[k] Polynomial k) (t₁ t₂ : k),
    (Polynomial.aeval t₁).comp g = p ∧ (Polynomial.aeval t₂).comp g = q

/-- Definitional unfolding of `Algebra.a1PointChainRel`. -/
public theorem a1PointChainRel_def {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p q : A →ₐ[k] k) :
    a1PointChainRel p q =
      (∃ (g : A →ₐ[k] Polynomial k) (t₁ t₂ : k),
        (Polynomial.aeval t₁).comp g = p ∧ (Polynomial.aeval t₂).comp g = q) := rfl

public theorem a1PointChainRel_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p q : A →ₐ[k] k) :
    a1PointChainRel p q ↔
      ∃ (g : A →ₐ[k] Polynomial k) (t₁ t₂ : k),
        (Polynomial.aeval t₁).comp g = p ∧ (Polynomial.aeval t₂).comp g = q := Iff.rfl

/-- Reflexivity of `Algebra.a1PointChainRel` via the constant line at $p$. -/
public theorem a1PointChainRel_refl {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p : A →ₐ[k] k) : a1PointChainRel p p :=
  ⟨Polynomial.CAlgHom.comp p, 0, 0, by ext a; simp, by ext a; simp⟩

/-- Symmetry of `Algebra.a1PointChainRel`. -/
public theorem a1PointChainRel_symm {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {p q : A →ₐ[k] k} (h : a1PointChainRel p q) : a1PointChainRel q p := by
  obtain ⟨g, t₁, t₂, h₁, h₂⟩ := h
  exact ⟨g, t₂, t₁, h₂, h₁⟩

/-- The *$\mathbb{A}^1$-chain connected component* of a $k$-point $p \colon A \to_k k$, consisting
of all $k$-points joined to $p$ by a finite chain of affine lines over $k$. -/
@[expose] public def chainConnectedComponent {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p : A →ₐ[k] k) : Set (A →ₐ[k] k) :=
  {q : A →ₐ[k] k | Relation.ReflTransGen a1PointChainRel p q}

/-- Definitional unfolding of `Algebra.chainConnectedComponent`. -/
public theorem chainConnectedComponent_def {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p : A →ₐ[k] k) :
    chainConnectedComponent p = {q : A →ₐ[k] k | Relation.ReflTransGen a1PointChainRel p q} := rfl

@[simp, grind =]
public theorem mem_chainConnectedComponent_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {p q : A →ₐ[k] k} :
    q ∈ chainConnectedComponent p ↔ Relation.ReflTransGen a1PointChainRel p q := Iff.rfl

/-- Every $k$-point belongs to its own $\mathbb{A}^1$-chain connected component. -/
public theorem self_mem_chainConnectedComponent {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (p : A →ₐ[k] k) : p ∈ chainConnectedComponent p :=
  Relation.ReflTransGen.refl

/-- Every element $f \in \mathcal{O}_{\mathrm{ch}}(A)$ is constant across any
$\mathbb{A}^1$-chain connected component of $k$-points. -/
public theorem apply_eq_of_mem_chainConnectedComponent {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {f : A} (hf : f ∈ chainRegularSubalgebra k A) {p q : A →ₐ[k] k}
    (hpq : q ∈ chainConnectedComponent p) :
    q f = p f := by
  induction hpq with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨g, t₁, t₂, h₁, h₂⟩ := hstep
    obtain ⟨c, hc⟩ := mem_chainRegularSubalgebra_iff.mp hf g
    rw [← h₂, AlgHom.comp_apply, hc, Polynomial.aeval_C, ← ih, ← h₁, AlgHom.comp_apply, hc,
      Polynomial.aeval_C]

/-- A subset $S \subseteq (A \to_k k)$ of $k$-points is *Zariski-dense* in $\mathrm{Spec}(A)$ if
its vanishing ideal $\bigcap_{p \in S} \ker(p)$ equals $\{0\}$. -/
def IsZariskiDensePoints {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (S : Set (A →ₐ[k] k)) : Prop :=
  PaperLib.AlgHom.vanishingIdeal S = ⊥

/-- Definitional unfolding of `Algebra.IsZariskiDensePoints`. -/
theorem isZariskiDensePoints_def {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (S : Set (A →ₐ[k] k)) :
    IsZariskiDensePoints S = (PaperLib.AlgHom.vanishingIdeal S = ⊥) := rfl

@[simp, grind =]
theorem isZariskiDensePoints_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (S : Set (A →ₐ[k] k)) :
    IsZariskiDensePoints S ↔ (∀ a : A, (∀ p ∈ S, p a = 0) → a = 0) := by
  rw [IsZariskiDensePoints, Submodule.eq_bot_iff]
  refine ⟨fun h a ha ↦ h a (PaperLib.AlgHom.mem_vanishingIdeal_iff.mpr ha),
    fun h a ha ↦ h a (PaperLib.AlgHom.mem_vanishingIdeal_iff.mp ha)⟩

/-- Equivalence between `Algebra.IsZariskiDensePoints S` and topological density of the image of $S$
in `PrimeSpectrum A` for reduced algebras. -/
theorem isZariskiDensePoints_iff_dense_image_toPrimeSpectrum {k A : Type*} [Field k] [CommRing A]
    [IsReduced A] [Algebra k A] (S : Set (A →ₐ[k] k)) :
    IsZariskiDensePoints S ↔
      Dense (PaperLib.AlgHom.toPrimeSpectrum '' S : Set (PrimeSpectrum A)) := by
  have heq : PrimeSpectrum.vanishingIdeal (PaperLib.AlgHom.toPrimeSpectrum '' S) =
      PaperLib.AlgHom.vanishingIdeal S := by
    ext a
    simp [PrimeSpectrum.mem_vanishingIdeal, PaperLib.AlgHom.mem_vanishingIdeal_iff]
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, heq,
    IsZariskiDensePoints]
  refine ⟨fun hbot ↦ by rw [hbot]; simp, fun huniv ↦ ?_⟩
  have hvan : PrimeSpectrum.vanishingIdeal
      (PrimeSpectrum.zeroLocus (PaperLib.AlgHom.vanishingIdeal S : Set A)) =
      PrimeSpectrum.vanishingIdeal (Set.univ : Set (PrimeSpectrum A)) :=
    congrArg PrimeSpectrum.vanishingIdeal huniv
  rw [PrimeSpectrum.vanishingIdeal_univ, nilradical_eq_zero, Ideal.zero_eq_bot] at hvan
  rw [← hvan]
  have hcl : PrimeSpectrum.vanishingIdeal (PaperLib.AlgHom.toPrimeSpectrum '' S) =
      PrimeSpectrum.vanishingIdeal (closure (PaperLib.AlgHom.toPrimeSpectrum '' S)) :=
    (PrimeSpectrum.vanishingIdeal_closure _).symm
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, heq] at hcl
  exact hcl

private lemma exists_isNonConstantLine_of_isChainRegularTrivial {k A : Type*} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] (htr : 1 ≤ Algebra.trdeg k (FractionRing A))
    (htriv : IsChainRegularTrivial k A) :
    ∃ g : A →ₐ[k] Polynomial k, IsNonConstantLine g := by
  by_contra! hconst
  have htop : chainRegularSubalgebra k A = ⊤ := by
    rw [chainRegularSubalgebra_eq_iInf, iInf_eq_top]
    intro g
    rw [eq_top_iff]
    intro a
    rw [mem_chainConstAlongSubalgebra_iff]
    have hle := hconst g
    rw [isNonConstantLine_iff_not_range_le_C, not_not] at hle
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hle ⟨a, rfl⟩)
    rw [Polynomial.algebraMap_eq] at hc
    exact ⟨c, hc.symm⟩
  have hbot_top : (⊥ : Subalgebra k A) = ⊤ :=
    ((isChainRegularTrivial_iff k A).mp htriv).symm.trans htop
  have halg_A : Algebra.IsAlgebraic k A := ⟨fun a ↦ by
    have hmem : a ∈ (⊥ : Subalgebra k A) := hbot_top.symm ▸ Algebra.mem_top
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hmem
    exact isAlgebraic_algebraMap c⟩
  have : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing A)).mpr
      (IsFractionRing.injective A (FractionRing A))
  have : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have : Algebra.IsAlgebraic k (FractionRing A) := Algebra.IsAlgebraic.trans k A (FractionRing A)
  rw [_root_.trdeg_eq_zero (R := k) (A := FractionRing A)] at htr
  norm_num at htr

/-- Characterization of $\mathbb{A}^1$-chain regular triviality on 2D affine UFDs: over an
algebraically closed field $k$, for any finitely generated $k$-algebra $A$ that is a unique
factorization domain of transcendence degree $2$ over $k$, $\mathcal{O}_{\mathrm{ch}}(A) = \bot$ if
and only if $\mathrm{Spec}(A)$ admits a Zariski-dense $\mathbb{A}^1$-chain connected component of
$k$-points. -/
theorem isChainRegularTrivial_iff_exists_dense_chainConnectedComponent {k A : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Algebra k A]
    [Algebra.FiniteType k A] (htr : Algebra.trdeg k (FractionRing A) = 2) :
    IsChainRegularTrivial k A ↔
      ∃ p : A →ₐ[k] k, IsZariskiDensePoints (chainConnectedComponent p) := by
  refine ⟨fun htriv ↦ ?_, fun ⟨p, hp_dense⟩ ↦ ?_⟩
  · have htr1 : (1 : Cardinal) ≤ Algebra.trdeg k (FractionRing A) := by
      rw [htr]; norm_num
    obtain ⟨g₀, hg₀⟩ := exists_isNonConstantLine_of_isChainRegularTrivial htr1 htriv
    let p₀ : A →ₐ[k] k := (Polynomial.aeval 0).comp g₀
    refine ⟨p₀, ?_⟩
    by_contra hnot_dense
    rw [IsZariskiDensePoints] at hnot_dense
    let T : Set (A →ₐ[k] k) := chainConnectedComponent p₀
    let I : Ideal A := PaperLib.AlgHom.vanishingIdeal T
    have hI_ne_bot : I ≠ ⊥ := hnot_dense
    have hline_all : ∀ q ∈ T, ∃ (g : A →ₐ[k] Polynomial k) (t : k),
        IsNonConstantLine g ∧ (Polynomial.aeval t).comp g = q := by
      intro q hq
      induction hq with
      | refl => exact ⟨g₀, 0, hg₀, rfl⟩
      | @tail r q' _ hstep ih =>
        obtain ⟨g, t₁, t₂, h₁, h₂⟩ := hstep
        by_cases hg : IsNonConstantLine g
        · exact ⟨g, t₂, hg, h₂⟩
        · rw [isNonConstantLine_iff_not_range_le_C, not_not] at hg
          have hqr : q' = r := by
            ext a
            obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hg ⟨a, rfl⟩)
            have hga : g a = Polynomial.C c := by
              rw [Polynomial.algebraMap_eq] at hc
              exact hc.symm
            rw [← h₂, ← h₁, AlgHom.comp_apply, AlgHom.comp_apply, hga,
              Polynomial.aeval_C, Polynomial.aeval_C]
          exact hqr ▸ ih
    have hI_le_ker : ∀ {g : A →ₐ[k] Polynomial k}, IsNonConstantLine g →
        (∃ t₀ : k, (Polynomial.aeval t₀).comp g ∈ T) → I ≤ RingHom.ker g.toRingHom := by
      intro g _ ⟨t₀, ht₀⟩ x hx
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_univ.mono fun t _ ↦ ?_
      have ht_mem : (Polynomial.aeval t).comp g ∈ T :=
        Relation.ReflTransGen.tail ht₀ ⟨g, t₀, t, rfl, rfl⟩
      have hx0 : ((Polynomial.aeval t).comp g) x = 0 :=
        PaperLib.AlgHom.mem_vanishingIdeal_iff.mp hx _ ht_mem
      simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hx0
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    let L : Set (Ideal A) :=
      {P : Ideal A | ∃ g : A →ₐ[k] Polynomial k,
        IsNonConstantLine g ∧ (∃ t₀ : k, (Polynomial.aeval t₀).comp g ∈ T) ∧
          P = RingHom.ker g.toRingHom}
    have hL_sub : L ⊆ I.minimalPrimes := by
      rintro P ⟨g, hg_nc, hg_meet, rfl⟩
      have hP_prime : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime g.toRingHom
      have hI_le : I ≤ RingHom.ker g.toRingHom := hI_le_ker hg_nc hg_meet
      have hht1 : (RingHom.ker g.toRingHom).height = 1 :=
        ker_height_eq_one_of_isNonConstantLine htr hg_nc
      refine ⟨⟨hP_prime, hI_le⟩, fun Q ⟨hQ_prime, hIQ⟩ hQP ↦ ?_⟩
      by_contra hnot_le
      have hlt : Q < RingHom.ker g.toRingHom := lt_of_le_not_ge hQP hnot_le
      have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ hI_ne_bot (le_bot_iff.mp (hIQ.trans_eq hbot))
      have hQ_pos : ⊥ < Q := bot_lt_iff_ne_bot.mpr hQ_ne_bot
      have h1 : 1 ≤ Q.height := by
        simpa using Ideal.height_add_one_le_of_lt_of_isPrime hQ_pos
      have h2 : Q.height + 1 ≤ (RingHom.ker g.toRingHom).height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [hht1] at h2
      have hbad : (2 : ℕ∞) ≤ 1 := by
        calc
          (2 : ℕ∞) = 1 + 1 := rfl
          _ ≤ Q.height + 1 := by gcongr
          _ ≤ 1 := h2
      norm_num at hbad
    have hL_fin : L.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).subset hL_sub
    have hP₀_mem : RingHom.ker g₀.toRingHom ∈ L :=
      ⟨g₀, hg₀, ⟨0, self_mem_chainConnectedComponent p₀⟩, rfl⟩
    let Lfin : Finset (Ideal A) := hL_fin.toFinset
    have hP₀_fin : RingHom.ker g₀.toRingHom ∈ Lfin := hL_fin.mem_toFinset.mpr hP₀_mem
    have hgen_ex : ∀ P ∈ Lfin, ∃ f : A, Prime f ∧ P = Ideal.span {f} := by
      intro P hP
      obtain ⟨g, hg_nc, -, rfl⟩ := hL_fin.mem_toFinset.mp hP
      exact prime_generator_of_ker_isNonConstantLine htr hg_nc
    classical
    let fGen : Ideal A → A := fun P ↦
      if hP : P ∈ Lfin then Classical.choose (hgen_ex P hP) else 1
    have hfGen_spec : ∀ P (_hP : P ∈ Lfin), Prime (fGen P) ∧ P = Ideal.span {fGen P} := by
      intro P hP
      simpa [fGen, hP] using Classical.choose_spec (hgen_ex P hP)
    let F : A := ∏ P ∈ Lfin, fGen P
    have hF_ne_zero : F ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hfGen_spec P hP).1.ne_zero
    have hF_not_unit : ¬ IsUnit F := by
      intro hu
      have hdvd : fGen (RingHom.ker g₀.toRingHom) ∣ F := Finset.dvd_prod_of_mem fGen hP₀_fin
      exact (hfGen_spec _ hP₀_fin).1.not_isUnit (isUnit_of_dvd_unit hdvd hu)
    have hF_mem_I : F ∈ I := by
      rw [PaperLib.AlgHom.mem_vanishingIdeal_iff]
      intro q hq
      obtain ⟨g, t, hg_nc, rfl⟩ := hline_all q hq
      have hP_fin : RingHom.ker g.toRingHom ∈ Lfin :=
        hL_fin.mem_toFinset.mpr ⟨g, hg_nc, ⟨t, hq⟩, rfl⟩
      have hmem_ker : F ∈ RingHom.ker g.toRingHom := by
        rw [(hfGen_spec _ hP_fin).2, Ideal.mem_span_singleton]
        exact Finset.dvd_prod_of_mem fGen hP_fin
      have hgF : g F = 0 := hmem_ker
      rw [AlgHom.comp_apply, hgF, map_zero]
    have hF_och : F ∈ chainRegularSubalgebra k A := by
      rw [mem_chainRegularSubalgebra_iff]
      intro h
      by_cases hh_nc : IsNonConstantLine h
      · by_cases hdeg0 : (h F).natDegree = 0
        · exact ⟨(h F).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg0⟩
        · exfalso
          have hdeg1 : 1 ≤ (h F).natDegree := Nat.one_le_iff_ne_zero.mpr hdeg0
          have hroots_ne : (h F).roots ≠ 0 := by
            intro hr0
            exact hdeg0 ((IsAlgClosed.roots_eq_zero_iff_natDegree_eq_zero (p := h F)).mp hr0)
          obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
          let q : A →ₐ[k] k := (Polynomial.aeval t).comp h
          have hqF : q F = 0 := by
            change Polynomial.aeval t (h F) = 0
            simpa [Polynomial.aeval_def] using Polynomial.isRoot_of_mem_roots ht
          rw [show q F = ∏ P ∈ Lfin, q (fGen P) from map_prod q fGen Lfin,
            Finset.prod_eq_zero_iff] at hqF
          obtain ⟨P, hP_fin, hqP⟩ := hqF
          obtain ⟨gP, hgP_nc, ⟨s₀, hs₀⟩, rfl⟩ := hL_fin.mem_toFinset.mp hP_fin
          have hker_le : RingHom.ker gP.toRingHom ≤ RingHom.ker q.toRingHom := by
            rw [(hfGen_spec _ hP_fin).2, Ideal.span_singleton_le_iff_mem]
            exact hqP
          obtain ⟨s, hs⟩ := (exists_aeval_eq_of_ker_le hgP_nc q).mpr hker_le
          have hq_mem_T : q ∈ T := by
            rw [← hs]
            exact Relation.ReflTransGen.tail hs₀ ⟨gP, s₀, s, rfl, rfl⟩
          have hhF0 : h F = 0 := hI_le_ker hh_nc ⟨t, hq_mem_T⟩ hF_mem_I
          rw [hhF0, Polynomial.natDegree_zero] at hdeg1
          omega
      · rw [isNonConstantLine_iff_not_range_le_C, not_not] at hh_nc
        obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hh_nc ⟨F, rfl⟩)
        rw [Polynomial.algebraMap_eq] at hc
        exact ⟨c, hc.symm⟩
    rw [(isChainRegularTrivial_iff k A).mp htriv] at hF_och
    exact not_mem_bot_of_ne_zero_of_not_isUnit hF_ne_zero hF_not_unit hF_och
  · rw [isChainRegularTrivial_iff, eq_bot_iff]
    intro f hf
    have hdiff : f - algebraMap k A (p f) = 0 := by
      refine (isZariskiDensePoints_iff (chainConnectedComponent p)).mp hp_dense _ fun q hq ↦ ?_
      rw [map_sub, q.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        apply_eq_of_mem_chainConnectedComponent hf hq, sub_self]
    rw [sub_eq_zero.mp hdiff]
    exact Subalgebra.algebraMap_mem ⊥ (p f)

end GeometricProperties

/-! ### 3. Separating `[Nontrivial]` witnesses -/

section Witnesses

/-- Separating `[Nontrivial]` witness for `Algebra.IsNonConstantLine`: on $k[T]$, the identity line
is non-constant whereas $\mathrm{ev}_0$ composed with $C$ is not non-constant. -/
theorem exists_isNonConstantLine_and_not_isNonConstantLine (k : Type*) [Field k] :
    (∃ g : Polynomial k →ₐ[k] Polynomial k, IsNonConstantLine g) ∧
      (∃ g : Polynomial k →ₐ[k] Polynomial k, ¬ IsNonConstantLine g) := by
  refine ⟨⟨AlgHom.id k (Polynomial k), (isNonConstantLine_iff _).mpr ⟨Polynomial.X, by simp⟩⟩,
    ⟨Polynomial.CAlgHom.comp (Polynomial.aeval 0), ?_⟩⟩
  rw [isNonConstantLine_iff]
  rintro ⟨p, hp⟩
  simp at hp

/-- Separating `[Nontrivial]` witness for `Algebra.AreParallelLines`: on $k[X_0, X_1]$, the
horizontal lines $y = 0$ and $y = 1$ are parallel, whereas the $x$-axis and $y$-axis are not
parallel. -/
theorem exists_areParallelLines_and_not_areParallelLines (k : Type*) [Field k] :
    (∃ g₁ g₂ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k, AreParallelLines g₁ g₂) ∧
      (∃ g₁ g₂ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k, ¬ AreParallelLines g₁ g₂) := by
  refine ⟨⟨MvPolynomial.aeval ![Polynomial.X, 0], MvPolynomial.aeval ![Polynomial.X, 1],
      fun t₁ t₂ heq ↦ ?_⟩,
    ⟨MvPolynomial.aeval ![Polynomial.X, 0], MvPolynomial.aeval ![0, Polynomial.X], ?_⟩⟩
  · have h1 := AlgHom.congr_fun heq (MvPolynomial.X 1)
    simp at h1
  · rw [areParallelLines_iff]
    push Not
    refine ⟨0, 0, MvPolynomial.algHom_ext fun i ↦ ?_⟩
    fin_cases i <;> simp

/-- Separating `[Nontrivial]` witness for `Algebra.IsIsolatedLine`: over an algebraically closed
field $k$, on $k[T]$ the identity line is isolated, whereas on $k[X_0, X_1]$ the $x$-axis is
non-constant and not isolated. -/
theorem isIsolatedLine_id_and_exists_not_isIsolatedLine (k : Type*) [Field k] [IsAlgClosed k] :
    IsIsolatedLine (AlgHom.id k (Polynomial k)) ∧
      ∃ g : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k,
        IsNonConstantLine g ∧ ¬ IsIsolatedLine g := by
  refine ⟨⟨(isNonConstantLine_iff _).mpr ⟨Polynomial.X, by simp⟩,
      fun h hh_nc himg ↦ False.elim (himg ?_)⟩,
    ⟨MvPolynomial.aeval ![Polynomial.X, 0],
      (isNonConstantLine_iff _).mpr ⟨MvPolynomial.X 0, by simp⟩, ?_⟩⟩
  · ext p
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨p Polynomial.X, ?_⟩, fun ⟨_t, _ht⟩ ↦ ?_⟩
    · apply Polynomial.algHom_ext; simp [← ht]
    · have hhX_deg : 1 ≤ (h Polynomial.X).natDegree := by
        by_contra! h0
        obtain ⟨a, ha⟩ := (isNonConstantLine_iff h).mp hh_nc
        obtain ⟨d, hd⟩ := (Polynomial.isConstant_algHom_iff h).mpr
          ⟨(h Polynomial.X).coeff 0,
            Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h0)⟩ a
        rw [hd, Polynomial.natDegree_C] at ha
        omega
      have hker : RingHom.ker h.toRingHom = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro q hq
        have hcomp : h q = q.comp (h Polynomial.X) := by
          have hEq : h = Polynomial.aeval (h Polynomial.X) := by
            apply Polynomial.algHom_ext; simp
          rw [hEq, Polynomial.aeval_def, Polynomial.comp]
          simp [Polynomial.algebraMap_eq]
        have hq0 : q.comp (h Polynomial.X) = 0 := by
          rw [← hcomp]; exact hq
        by_contra hqne
        by_cases hqdeg : q.natDegree = 0
        · have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
          have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hqne (by rw [hqC, hc, map_zero])
          rw [hqC, Polynomial.C_comp] at hq0
          exact hc0 (Polynomial.C_eq_zero.mp hq0)
        · have hdeg := congrArg Polynomial.natDegree hq0
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hdeg
          have : 0 < q.natDegree * (h Polynomial.X).natDegree :=
            Nat.mul_pos (Nat.pos_of_ne_zero hqdeg) (by omega)
          omega
      exact (exists_aeval_eq_of_ker_le hh_nc p).mpr (by rw [hker]; exact bot_le)
  · rw [isIsolatedLine_iff]
    rintro ⟨-, hpar⟩
    let h : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := MvPolynomial.aeval ![0, Polynomial.X]
    have hh_nc : IsNonConstantLine h :=
      (isNonConstantLine_iff h).mpr ⟨MvPolynomial.X 1, by simp [h]⟩
    have hne_img : Set.range (fun t : k ↦ (Polynomial.aeval t).comp h) ≠
        Set.range (fun t : k ↦ (Polynomial.aeval t).comp
          (MvPolynomial.aeval ![Polynomial.X, 0])) := by
      intro heq
      have hmem : (Polynomial.aeval 1).comp h ∈
          Set.range (fun t : k ↦ (Polynomial.aeval t).comp
            (MvPolynomial.aeval ![Polynomial.X, 0])) := by
        rw [← heq]; exact ⟨1, rfl⟩
      obtain ⟨t, ht⟩ := hmem
      have h1 := AlgHom.congr_fun ht (MvPolynomial.X 1)
      simp [h] at h1
    exact hpar h hh_nc hne_img 0 0 (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [h])

end Witnesses

end Algebra
