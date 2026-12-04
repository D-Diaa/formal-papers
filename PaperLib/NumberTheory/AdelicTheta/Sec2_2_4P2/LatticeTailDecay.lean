/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.SchwartzBruhat

/-!
# Fractional-Ideal Lattice Tail Decay and Uniform Archimedean Difference Quotients

For a number field $F$, this module establishes the lattice finiteness, power-series convergence,
and archimedean rapid-decay estimates needed to differentiate global adelic theta series termwise
along continuous one-parameter subgroups $\gamma : \mathbb{R}_{>0} \to \mathbb{A}_F^\times$.

Every compact subset $K_f \subseteq \mathbb{A}_{F,f}$ admits a common nonzero denominator
$b \in \mathcal{O}_F \setminus \{0\}$ such that $b \cdot K_f \subseteq \prod_v \mathcal{O}_v$,
forcing all diagonal field elements landing in $K_f$ to lie in a fixed fractional-ideal lattice
$\iota_\infty(J) \subset F_\infty$. Since $\iota_\infty(J)$ is a full $\mathbb{Z}$-lattice of rank
$[F : \mathbb{Q}]$ in $F_\infty$, its intersection with every compact set is finite and the
lattice series $\sum_{\xi \in \iota_\infty(J) \setminus \{0\}} \|\xi\|^{-N}$ converges for all
$N > [F : \mathbb{Q}]$. Combining this with uniform Schwartz decay along compact unit families and
the mean value theorem yields uniform tail bounds and uniform convergence of the difference
quotients for archimedean Schwartz functions summed over $\iota_\infty(J)$.

## Main declarations

* `TauCeti.GlobalNumberFields.exists_nonzero_int_mul_mem_integralAdeles_of_isCompact`,
  `TauCeti.GlobalNumberFields.exists_fractionalIdeal_of_isCompact_finiteAdele`: common integral
  denominators and bounding fractional-ideal lattices for compact subsets of $\mathbb{A}_{F,f}$.
* `TauCeti.GlobalNumberFields.finite_idealLattice_inter_isCompact`,
  `TauCeti.GlobalNumberFields.finite_idealLattice_ne_zero_inter_isCompact`,
  `TauCeti.GlobalNumberFields.finrank_idealLattice`,
  `TauCeti.GlobalNumberFields.summable_idealLattice_norm_inv_pow`,
  `TauCeti.GlobalNumberFields.summable_idealLattice_ne_zero_norm_inv_pow`,
  `TauCeti.GlobalNumberFields.exists_compact_ball_tail_tsum_lt`: discreteness, rank, absolute
  convergence of inverse-norm powers on fractional-ideal lattices, and compact-ball tail bounds.
* `TauCeti.GlobalNumberFields.exists_schwartz_mul_unit_bound`,
  `TauCeti.GlobalNumberFields.exists_schwartz_mul_unit_tail_bound`,
  `TauCeti.GlobalNumberFields.exists_diffQuot_sub_mixedDirDeriv_bound`,
  `TauCeti.GlobalNumberFields.exists_diffQuot_sub_mixedDirDeriv_tail_bound`: uniform archimedean
  rapid decay for Schwartz functions and their multiplicative difference quotients via the mean
  value theorem.
* `TauCeti.GlobalNumberFields.uniform_diffQuot_sub_mixedDirDeriv_on_compact`,
  `TauCeti.GlobalNumberFields.summable_norm_schwartz_idealLattice_mul`,
  `TauCeti.GlobalNumberFields.summable_schwartz_idealLattice_mul`,
  `TauCeti.GlobalNumberFields.summable_norm_schwartz_idealLattice_ne_zero_mul`,
  `TauCeti.GlobalNumberFields.summable_schwartz_idealLattice_ne_zero_mul`,
  `TauCeti.GlobalNumberFields.exists_delta_tsum_diffQuot_sub_mixedDirDeriv_lt`,
  `TauCeti.GlobalNumberFields.exists_delta_tsum_all_diffQuot_sub_mixedDirDeriv_lt`: uniform
  difference-quotient convergence on compacts, absolute summability of Schwartz functions over
  fractional-ideal lattices, and uniform lattice-sum convergence for termwise differentiation.

## Source correspondence

Formalizes the lattice power-series convergence (Proposition 2.2.1.3) and uniform lattice-sum
tail-decay and difference-quotient estimates (Section 2.2.4, equations (2.2.4.15)--(2.2.4.20)).
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NNReal NumberField SchwartzMap Topology nonZeroDivisors

namespace TauCeti.GlobalNumberFields

attribute [local instance] Classical.propDecidable

section FiniteAdeleCompactLattice

variable (F : Type*) [Field F] [NumberField F]

/-- Every compact subset of the finite adele ring admits a common nonzero algebraic-integer
denominator multiplying the entire set into the integral finite adeles. -/
theorem exists_nonzero_int_mul_mem_integralAdeles_of_isCompact
    {K_f : Set (FiniteAdeleRing (𝓞 F) F)} (hK : IsCompact K_f) :
    ∃ b ∈ (𝓞 F)⁰, ∀ a ∈ K_f,
      algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) b * a ∈
        FiniteAdeleRing.integralAdeles (𝓞 F) F := by
  classical
  let O : Set (FiniteAdeleRing (𝓞 F) F) := FiniteAdeleRing.integralAdeles (𝓞 F) F
  have hO_open : IsOpen O := FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F
  let U : FiniteAdeleRing (𝓞 F) F → Set (FiniteAdeleRing (𝓞 F) F) :=
    fun x ↦ (fun a ↦ a - x) ⁻¹' O
  have hU_open : ∀ x, IsOpen (U x) := fun x ↦
    hO_open.preimage (continuous_id.sub continuous_const)
  have hcover : K_f ⊆ ⋃ x : FiniteAdeleRing (𝓞 F) F, U x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by
      change x - x ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F
      rw [sub_self]
      exact zero_mem _⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU_open hcover
  choose b hb_mem hb_int using fun x : FiniteAdeleRing (𝓞 F) F ↦
    FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles x
  refine ⟨∏ x ∈ S, b x, prod_mem fun x _ ↦ hb_mem x, fun a ha ↦ ?_⟩
  obtain ⟨x, hxS, hax⟩ := Set.mem_iUnion₂.mp (hS ha)
  have hdiff : a - x ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := hax
  have hsplit : algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (∏ y ∈ S, b y) * a =
      algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (∏ y ∈ S, b y) * (a - x) +
        algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (∏ y ∈ S, b y) * x := by
    rw [← mul_add, sub_add_cancel]
  rw [hsplit]
  refine add_mem
    (mul_mem ((FiniteAdeleRing.integralAdeles (𝓞 F) F).algebraMap_mem _) hdiff) ?_
  have hprod : ∏ y ∈ S, b y = b x * ∏ y ∈ S.erase x, b y := (Finset.mul_prod_erase S b hxS).symm
  rw [hprod, map_mul]
  have hrearr :
      algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (b x) *
          algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (∏ y ∈ S.erase x, b y) * x =
        algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (∏ y ∈ S.erase x, b y) *
          (x * algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (b x)) := by
    ring
  rw [hrearr]
  exact mul_mem ((FiniteAdeleRing.integralAdeles (𝓞 F) F).algebraMap_mem _) (hb_int x)

/-- Every compact subset `K_f` of the finite adele ring bounds the diagonal image of `F` inside a
single fractional-ideal lattice `mixedEmbedding.idealLattice F J`. -/
theorem exists_fractionalIdeal_of_isCompact_finiteAdele
    {K_f : Set (FiniteAdeleRing (𝓞 F) F)} (hK : IsCompact K_f) :
    ∃ J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∀ ξ : F,
      algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ ∈ K_f →
        mixedEmbedding F ξ ∈ mixedEmbedding.idealLattice F J := by
  obtain ⟨b, hb_mem, hb_int⟩ := exists_nonzero_int_mul_mem_integralAdeles_of_isCompact F hK
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hbF_ne : algebraMap (𝓞 F) F b ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hb0
  let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    ⟨FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F b)⁻¹,
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F b),
      by rw [← map_mul, inv_mul_cancel₀ hbF_ne, map_one],
      by rw [← map_mul, mul_inv_cancel₀ hbF_ne, map_one]⟩
  refine ⟨J, fun ξ hξ ↦ (mixedEmbedding.mem_idealLattice F J).mpr ⟨ξ, ?_, rfl⟩⟩
  have hmul : algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F b * ξ) ∈
      FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 F) F (FiniteAdeleRing (𝓞 F) F)]
    exact hb_int _ hξ
  obtain ⟨r, hr⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 F) _).mp hmul
  change ξ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F b)⁻¹
  rw [FractionalIdeal.mem_spanSingleton]
  refine ⟨r, ?_⟩
  rw [Algebra.smul_def, hr, mul_comm (algebraMap (𝓞 F) F b) ξ, mul_assoc,
    mul_inv_cancel₀ hbF_ne, mul_one]

end FiniteAdeleCompactLattice

section IdealLatticeSummability

variable (F : Type*) [Field F] [NumberField F]

/-- Every compact subset of the Minkowski mixed space meets a fractional-ideal lattice in finitely
many points. -/
theorem finite_idealLattice_inter_isCompact (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {B : Set (mixedEmbedding.mixedSpace F)} (hB : IsCompact B) :
    {ξ : mixedEmbedding.idealLattice F J | (ξ : mixedEmbedding.mixedSpace F) ∈ B}.Finite := by
  have hclosed :
      IsClosed (mixedEmbedding.idealLattice F J : Set (mixedEmbedding.mixedSpace F)) := by
    let _ : DiscreteTopology (mixedEmbedding.idealLattice F J).toAddSubgroup :=
      inferInstanceAs (DiscreteTopology (mixedEmbedding.idealLattice F J))
    exact (mixedEmbedding.idealLattice F J).toAddSubgroup.isClosed_of_discreteTopology
  have hcomp : IsCompact
      {ξ : mixedEmbedding.idealLattice F J | (ξ : mixedEmbedding.mixedSpace F) ∈ B} :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hB
  exact hcomp.finite_of_discrete

/-- Every compact subset of the Minkowski mixed space contains finitely many nonzero elements of a
fractional-ideal lattice. -/
theorem finite_idealLattice_ne_zero_inter_isCompact (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {B : Set (mixedEmbedding.mixedSpace F)} (hB : IsCompact B) :
    {ξ : mixedEmbedding.idealLattice F J |
      ξ ≠ 0 ∧ (ξ : mixedEmbedding.mixedSpace F) ∈ B}.Finite :=
  (finite_idealLattice_inter_isCompact F J hB).subset fun _ h ↦ h.2

/-- The `ℤ`-rank of a fractional-ideal lattice in the Minkowski mixed space equals the degree
`[F : ℚ]`. -/
theorem finrank_idealLattice (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Module.finrank ℤ (mixedEmbedding.idealLattice F J) = Module.finrank ℚ F :=
  (ZLattice.rank ℝ (mixedEmbedding.idealLattice F J)).trans (mixedEmbedding.finrank F)

/-- For any fractional-ideal lattice and any integer exponent `N > [F : ℚ]`, the inverse-norm
power series `∑' ξ, ‖ξ‖⁻¹ ^ N` converges. -/
theorem summable_idealLattice_norm_inv_pow (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {N : ℕ} (hN : Module.finrank ℚ F < N) :
    Summable (fun ξ : mixedEmbedding.idealLattice F J ↦
      ‖(ξ : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N) := by
  have hN' : Module.finrank ℤ (mixedEmbedding.idealLattice F J) < N := by
    rwa [finrank_idealLattice F J]
  exact ZLattice.summable_norm_pow_inv (mixedEmbedding.idealLattice F J) N hN'

/-- For any fractional-ideal lattice and any integer exponent `N > [F : ℚ]`, the inverse-norm
power series over nonzero lattice points converges. -/
theorem summable_idealLattice_ne_zero_norm_inv_pow (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {N : ℕ} (hN : Module.finrank ℚ F < N) :
    Summable (fun ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} ↦
      ‖((ξ : mixedEmbedding.idealLattice F J) : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N) :=
  (summable_idealLattice_norm_inv_pow F J hN).subtype (· ≠ 0)

/-- For any fractional-ideal lattice, exponent `N > [F : ℚ]`, scale `C ≥ 0`, and tolerance `ε > 0`,
there exists a compact closed ball outside which the tail sum of `C * ‖ξ‖⁻¹ ^ N` over nonzero
lattice points is strictly smaller than `ε`. -/
theorem exists_compact_ball_tail_tsum_lt (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {N : ℕ} (hN : Module.finrank ℚ F < N) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ B : Set (mixedEmbedding.mixedSpace F), IsCompact B ∧
      ∑' ξ : {x : mixedEmbedding.idealLattice F J //
        x ≠ 0 ∧ (x : mixedEmbedding.mixedSpace F) ∉ B},
        C * ‖(ξ.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N < ε := by
  let g : {x : mixedEmbedding.idealLattice F J // x ≠ 0} → ℝ :=
    fun ξ ↦ ‖((ξ : mixedEmbedding.idealLattice F J) : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N
  have hg : Summable g := summable_idealLattice_ne_zero_norm_inv_pow F J hN
  have hC1 : 0 < C + 1 := by linarith
  have hδ_pos : 0 < ε / (C + 1) := div_pos hε hC1
  obtain ⟨S, hS⟩ := hg.tsum_vanishing (Iio_mem_nhds hδ_pos)
  let pts : Set (mixedEmbedding.mixedSpace F) :=
    (fun ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} ↦
      ((ξ : mixedEmbedding.idealLattice F J) : mixedEmbedding.mixedSpace F)) '' (S : Set _)
  have hpts_bdd : Bornology.IsBounded pts := (S.finite_toSet.image _).isCompact.isBounded
  obtain ⟨R, hR⟩ := hpts_bdd.subset_closedBall (0 : mixedEmbedding.mixedSpace F)
  let B : Set (mixedEmbedding.mixedSpace F) :=
    Metric.closedBall (0 : mixedEmbedding.mixedSpace F) R
  refine ⟨B, isCompact_closedBall (0 : mixedEmbedding.mixedSpace F) R, ?_⟩
  let t : Set {x : mixedEmbedding.idealLattice F J // x ≠ 0} :=
    {ξ | ((ξ : mixedEmbedding.idealLattice F J) : mixedEmbedding.mixedSpace F) ∉ B}
  have hdisj : Disjoint t (S : Set _) := Set.disjoint_left.mpr fun ξ hξt hξS ↦
    hξt (hR ⟨ξ, hξS, rfl⟩)
  have ht_lt : ∑' ξ : t, g ξ < ε / (C + 1) := hS t hdisj
  let e : {x : mixedEmbedding.idealLattice F J //
      x ≠ 0 ∧ (x : mixedEmbedding.mixedSpace F) ∉ B} ≃ t :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hEq :
      (∑' ξ : {x : mixedEmbedding.idealLattice F J //
        x ≠ 0 ∧ (x : mixedEmbedding.mixedSpace F) ∉ B},
        C * ‖(ξ.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N) = C * ∑' y : t, g y := by
    rw [← tsum_mul_left]
    exact Equiv.tsum_eq e (fun y : t ↦ C * g y)
  rw [hEq]
  calc
    C * ∑' y : t, g y ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht_lt.le hC
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) hδ_pos
    _ = ε := mul_div_cancel₀ ε hC1.ne'

end IdealLatticeSummability

section ArchimedeanRapidDecay

variable (F : Type*) [Field F] [NumberField F]

private lemma norm_mul_le_mixedSpace (a b : mixedEmbedding.mixedSpace F) :
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  rw [map_mul]
  refine mul_le_mul ?_ ?_ (mixedEmbedding.normAtPlace_nonneg w b) (norm_nonneg a)
  · rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun u ↦ mixedEmbedding.normAtPlace u a) (Finset.mem_univ w)
  · rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun u ↦ mixedEmbedding.normAtPlace u b) (Finset.mem_univ w)

private lemma continuous_ideleInfMixedUnit :
    Continuous (ideleInfMixedUnit F) := by
  have hval : Continuous (fun g : IdeleGroup (𝓞 F) F ↦ (g : AdeleRing (𝓞 F) F)) :=
    Units.continuous_val
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine ((InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp
      (continuous_fst.comp hval)).congr fun g ↦ (coe_ideleInfMixedUnit F g).symm
  · refine ((InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp
      (continuous_fst.comp (hval.comp continuous_inv))).congr fun g ↦ ?_
    change InfiniteAdeleRing.homeomorphMixedSpace F
        ((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).1 =
      (((ideleInfMixedUnit F g)⁻¹ : (mixedEmbedding.mixedSpace F)ˣ) : mixedEmbedding.mixedSpace F)
    rw [← coe_ideleInfMixedUnit F g⁻¹, ideleInfMixedUnit_def, ideleInfMixedUnit_def, map_inv]

private lemma hasDerivAt_schwartz_comp_mixedOneParamCurve_mul
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (z : mixedEmbedding.mixedSpace F) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ f_inf (mixedOneParamCurve γ u * z))
      (s⁻¹ • mixedDirDerivCLM F (oneParamGenerator γ) f_inf
        (mixedOneParamCurve γ s * z)) s := by
  have hc : HasDerivAt (fun u : ℝ ↦ mixedOneParamCurve γ u * z)
      ((s⁻¹ • oneParamGenerator γ) * (mixedOneParamCurve γ s * z)) s := by
    have h0 := hasDerivAt_mixedOneParamCurve_mul γ z hs
    rw [← mixedOneParamCurve_of_pos γ hs, ← smul_mul_assoc] at h0
    exact h0
  have hd := hasDerivAt_schwartz_comp_curve F f_inf hc
  have hval : mixedDirDerivCLM F (s⁻¹ • oneParamGenerator γ) f_inf
      (mixedOneParamCurve γ s * z) =
      s⁻¹ • mixedDirDerivCLM F (oneParamGenerator γ) f_inf (mixedOneParamCurve γ s * z) := by
    rw [mixedDirDerivCLM_apply, mixedDirDerivCLM_apply, smul_mul_assoc,
      ContinuousLinearMap.map_smul]
  rw [hval] at hd
  exact hd

/-- Uniform polynomial rapid decay for an archimedean Schwartz function scaled by a compact family
of units in the Minkowski mixed space. -/
theorem exists_schwartz_mul_unit_bound (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {K : Set (mixedEmbedding.mixedSpace F)ˣ} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ y : mixedEmbedding.mixedSpace F,
      ‖y‖ ^ N * ‖f_inf ((u : mixedEmbedding.mixedSpace F) * y)‖ ≤ C := by
  let φ : (mixedEmbedding.mixedSpace F)ˣ → ℝ :=
    fun u ↦ ‖((u⁻¹ : (mixedEmbedding.mixedSpace F)ˣ) : mixedEmbedding.mixedSpace F)‖
  have hφ_cont : Continuous φ :=
    continuous_norm.comp (Units.continuous_val.comp continuous_inv)
  obtain ⟨M', hM'⟩ := (hK.image hφ_cont).bddAbove
  let M : ℝ := max M' 0
  have hM_nonneg : 0 ≤ M := le_max_right M' 0
  have hM_bound : ∀ u ∈ K, φ u ≤ M := fun u hu ↦
    (hM' ⟨u, hu, rfl⟩).trans (le_max_left M' 0)
  let S : ℝ := SchwartzMap.seminorm ℝ N 0 f_inf
  have hS_nonneg : 0 ≤ S := apply_nonneg _ _
  refine ⟨M ^ N * S, mul_nonneg (pow_nonneg hM_nonneg N) hS_nonneg, fun u hu y ↦ ?_⟩
  have hy_eq : y = ((u⁻¹ : (mixedEmbedding.mixedSpace F)ˣ) : mixedEmbedding.mixedSpace F) *
      ((u : mixedEmbedding.mixedSpace F) * y) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hy_norm : ‖y‖ ≤ M * ‖(u : mixedEmbedding.mixedSpace F) * y‖ := by
    calc
      ‖y‖ = ‖((u⁻¹ : (mixedEmbedding.mixedSpace F)ˣ) : mixedEmbedding.mixedSpace F) *
            ((u : mixedEmbedding.mixedSpace F) * y)‖ := congrArg norm hy_eq
      _ ≤ φ u * ‖(u : mixedEmbedding.mixedSpace F) * y‖ := norm_mul_le_mixedSpace F _ _
      _ ≤ M * ‖(u : mixedEmbedding.mixedSpace F) * y‖ :=
        mul_le_mul_of_nonneg_right (hM_bound u hu) (norm_nonneg _)
  have hpow : ‖y‖ ^ N ≤ M ^ N * ‖(u : mixedEmbedding.mixedSpace F) * y‖ ^ N := by
    calc
      ‖y‖ ^ N ≤ (M * ‖(u : mixedEmbedding.mixedSpace F) * y‖) ^ N :=
        pow_le_pow_left₀ (norm_nonneg y) hy_norm N
      _ = M ^ N * ‖(u : mixedEmbedding.mixedSpace F) * y‖ ^ N := mul_pow _ _ N
  calc
    ‖y‖ ^ N * ‖f_inf ((u : mixedEmbedding.mixedSpace F) * y)‖
        ≤ (M ^ N * ‖(u : mixedEmbedding.mixedSpace F) * y‖ ^ N) *
            ‖f_inf ((u : mixedEmbedding.mixedSpace F) * y)‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = M ^ N * (‖(u : mixedEmbedding.mixedSpace F) * y‖ ^ N *
          ‖f_inf ((u : mixedEmbedding.mixedSpace F) * y)‖) := mul_assoc _ _ _
    _ ≤ M ^ N * S :=
      mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ f_inf N _)
        (pow_nonneg hM_nonneg N)

/-- Uniform inverse-power rapid decay on nonzero mixed-space vectors for an archimedean Schwartz
function scaled by a compact family of units. -/
theorem exists_schwartz_mul_unit_tail_bound (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {K : Set (mixedEmbedding.mixedSpace F)ˣ} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ y : mixedEmbedding.mixedSpace F, y ≠ 0 →
      ‖f_inf ((u : mixedEmbedding.mixedSpace F) * y)‖ ≤ C * ‖y‖⁻¹ ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_schwartz_mul_unit_bound F f_inf hK N
  refine ⟨C, hC, fun u hu y hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ ^ N := pow_pos (norm_pos_iff.mpr hy) N
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hy_pos, mul_comm]
  exact hbound u hu y

/-- Uniform polynomial rapid decay for the difference quotient minus Euler directional derivative
of an archimedean Schwartz function along a continuous one-parameter subgroup over a compact
interval `[a, b]` containing `1` and a compact unit set `E_inf`. -/
theorem exists_diffQuot_sub_mixedDirDeriv_bound
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    {E_inf : Set (mixedEmbedding.mixedSpace F)ˣ} (hE : IsCompact E_inf) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, t ≠ 1 → ∀ g_inf ∈ E_inf,
      ∀ y : mixedEmbedding.mixedSpace F,
        ‖y‖ ^ N *
          ‖(f_inf (mixedOneParamCurve γ t * (y * (g_inf : mixedEmbedding.mixedSpace F))) -
              f_inf (y * (g_inf : mixedEmbedding.mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
            mixedDirDerivCLM F (oneParamGenerator γ) f_inf
              (y * (g_inf : mixedEmbedding.mixedSpace F))‖ ≤ C := by
  let h : 𝓢(mixedEmbedding.mixedSpace F, ℂ) := mixedDirDerivCLM F (oneParamGenerator γ) f_inf
  let uMap : ℝ → (mixedEmbedding.mixedSpace F)ˣ :=
    fun s ↦ ideleInfMixedUnit F (γ (posRealExpHomeomorph (Real.log s)))
  have huMap_coe : ∀ {s : ℝ}, 0 < s →
      (uMap s : mixedEmbedding.mixedSpace F) = mixedOneParamCurve γ s := by
    intro s hs
    have hpos : posRealExpHomeomorph (Real.log s) = mkPos s hs := by
      refine Units.ext <| NNReal.eq ?_
      rw [posRealExpHomeomorph_apply, coe_mkPos, coe_mkPos, Real.exp_log hs]
    rw [show uMap s = ideleInfMixedUnit F (γ (posRealExpHomeomorph (Real.log s))) from rfl,
      hpos, coe_ideleInfMixedUnit, ← mixedOneParamVal_def, mixedOneParamCurve_of_pos γ hs]
  have huMap_cont : ContinuousOn uMap (Set.Icc a b) := by
    have hlog : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun s hs ↦ (lt_of_lt_of_le ha hs.1).ne'
    exact ((continuous_ideleInfMixedUnit F).comp
      (γ.continuous.comp posRealExpHomeomorph.continuous)).comp_continuousOn hlog
  let K₁ : Set (mixedEmbedding.mixedSpace F)ˣ := uMap '' Set.Icc a b
  have hK₁ : IsCompact K₁ := isCompact_Icc.image_of_continuousOn huMap_cont
  let K : Set (mixedEmbedding.mixedSpace F)ˣ :=
    (fun p : (mixedEmbedding.mixedSpace F)ˣ × (mixedEmbedding.mixedSpace F)ˣ ↦ p.1 * p.2) ''
      (K₁ ×ˢ E_inf)
  have hK : IsCompact K := (hK₁.prod hE).image continuous_mul
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_schwartz_mul_unit_bound F h hK N
  have h1_mem_K₁ : (1 : (mixedEmbedding.mixedSpace F)ˣ) ∈ K₁ := by
    refine ⟨1, ⟨ha1, hb1⟩, ?_⟩
    apply Units.ext
    rw [huMap_coe zero_lt_one, mixedOneParamCurve_one, Units.val_one]
  refine ⟨a⁻¹ * C₁ + C₁, by positivity, fun t ht ht1 g_inf hg_inf y ↦ ?_⟩
  let z : mixedEmbedding.mixedSpace F := y * (g_inf : mixedEmbedding.mixedSpace F)
  let φ : ℝ → ℂ := fun s ↦ f_inf (mixedOneParamCurve γ s * z)
  let Φ : ℝ → ℂ := fun s ↦ (‖y‖ ^ N : ℝ) • φ s
  have hΦ_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt Φ
        ((‖y‖ ^ N : ℝ) • (s⁻¹ • h (mixedOneParamCurve γ s * z))) (Set.Icc a b) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    exact ((hasDerivAt_schwartz_comp_mixedOneParamCurve_mul F γ f_inf z hs_pos).const_smul
      (‖y‖ ^ N : ℝ)).hasDerivWithinAt
  have hΦ_bound : ∀ s ∈ Set.Icc a b,
      ‖(‖y‖ ^ N : ℝ) • (s⁻¹ • h (mixedOneParamCurve γ s * z))‖ ≤ a⁻¹ * C₁ := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hu_mem : uMap s * g_inf ∈ K :=
      ⟨(uMap s, g_inf), ⟨⟨s, hs, rfl⟩, hg_inf⟩, rfl⟩
    have harg : mixedOneParamCurve γ s * z =
        ((uMap s * g_inf : (mixedEmbedding.mixedSpace F)ˣ) : mixedEmbedding.mixedSpace F) * y := by
      simp only [z, Units.val_mul, huMap_coe hs_pos]
      ring
    rw [_root_.norm_smul, _root_.norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) N),
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_left_comm, harg]
    exact mul_le_mul (inv_anti₀ ha hs.1) (hbound₁ _ hu_mem y)
      (mul_nonneg (pow_nonneg (norm_nonneg y) N) (norm_nonneg _)) (inv_nonneg.mpr ha.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hΦ_deriv hΦ_bound (convex_Icc a b) ⟨ha1, hb1⟩ ht
  have hΦ_sub : ‖Φ t - Φ 1‖ = ‖y‖ ^ N * ‖φ t - f_inf z‖ := by
    have hφ1 : φ 1 = f_inf z := by
      simp only [φ, mixedOneParamCurve_one, one_mul]
    rw [show Φ t - Φ 1 = (‖y‖ ^ N : ℝ) • (φ t - φ 1) by simp only [Φ, smul_sub],
      _root_.norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) N), hφ1]
  rw [hΦ_sub, Real.norm_eq_abs] at hmvt
  have hdiv_pos : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht1)
  have hq_bound : ‖y‖ ^ N * ‖(φ t - f_inf z) / ((t - 1 : ℝ) : ℂ)‖ ≤ a⁻¹ * C₁ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc, div_le_iff₀ hdiv_pos]
    exact hmvt
  have hterm2 : ‖y‖ ^ N * ‖h z‖ ≤ C₁ := by
    have hg_mem : (1 : (mixedEmbedding.mixedSpace F)ˣ) * g_inf ∈ K :=
      ⟨(1, g_inf), ⟨h1_mem_K₁, hg_inf⟩, rfl⟩
    have harg : z = (((1 : (mixedEmbedding.mixedSpace F)ˣ) * g_inf :
        (mixedEmbedding.mixedSpace F)ˣ) : mixedEmbedding.mixedSpace F) * y := by
      simp only [z, one_mul]
      ring
    rw [harg]
    exact hbound₁ _ hg_mem y
  calc
    ‖y‖ ^ N * ‖(φ t - f_inf z) / ((t - 1 : ℝ) : ℂ) - h z‖
        ≤ ‖y‖ ^ N * (‖(φ t - f_inf z) / ((t - 1 : ℝ) : ℂ)‖ + ‖h z‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (norm_nonneg y) N)
    _ = ‖y‖ ^ N * ‖(φ t - f_inf z) / ((t - 1 : ℝ) : ℂ)‖ + ‖y‖ ^ N * ‖h z‖ := mul_add _ _ _
    _ ≤ a⁻¹ * C₁ + C₁ := add_le_add hq_bound hterm2

/-- Uniform inverse-power rapid decay on nonzero mixed-space vectors for the difference quotient
minus Euler directional derivative of an archimedean Schwartz function. -/
theorem exists_diffQuot_sub_mixedDirDeriv_tail_bound
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    {E_inf : Set (mixedEmbedding.mixedSpace F)ˣ} (hE : IsCompact E_inf) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, t ≠ 1 → ∀ g_inf ∈ E_inf,
      ∀ y : mixedEmbedding.mixedSpace F, y ≠ 0 →
        ‖(f_inf (mixedOneParamCurve γ t * (y * (g_inf : mixedEmbedding.mixedSpace F))) -
            f_inf (y * (g_inf : mixedEmbedding.mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
          mixedDirDerivCLM F (oneParamGenerator γ) f_inf
            (y * (g_inf : mixedEmbedding.mixedSpace F))‖ ≤ C * ‖y‖⁻¹ ^ N := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_diffQuot_sub_mixedDirDeriv_bound F γ f_inf ha ha1 hb1 hE N
  refine ⟨C, hC, fun t ht ht1 g_inf hg_inf y hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ ^ N := pow_pos (norm_pos_iff.mpr hy) N
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hy_pos, mul_comm]
  exact hbound t ht ht1 g_inf hg_inf y

end ArchimedeanRapidDecay

section UniformLatticeConvergence

variable (F : Type*) [Field F] [NumberField F]

/-- On any compact subset of the Minkowski mixed space, the multiplicative difference quotient of
an archimedean Schwartz function along `γ` converges uniformly to its Euler directional derivative
as `t → 1`. -/
theorem uniform_diffQuot_sub_mixedDirDeriv_on_compact
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {K_z : Set (mixedEmbedding.mixedSpace F)} (hK : IsCompact K_z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t - 1| → |t - 1| < δ → 0 < t →
      ∀ z ∈ K_z,
        ‖(f_inf (mixedOneParamCurve γ t * z) - f_inf z) / ((t - 1 : ℝ) : ℂ) -
          mixedDirDerivCLM F (oneParamGenerator γ) f_inf z‖ ≤ ε := by
  let h : 𝓢(mixedEmbedding.mixedSpace F, ℂ) := mixedDirDerivCLM F (oneParamGenerator γ) f_inf
  let G : ℝ → mixedEmbedding.mixedSpace F → ℂ :=
    fun s z ↦ s⁻¹ • h (mixedOneParamCurve γ s * z)
  have hG_cont : ContinuousOn G.uncurry (Set.Ioi (0 : ℝ) ×ˢ K_z) := by
    have hinv : ContinuousOn (fun p : ℝ × mixedEmbedding.mixedSpace F ↦ p.1⁻¹)
        (Set.Ioi (0 : ℝ) ×ˢ K_z) :=
      continuousOn_fst.inv₀ fun p hp ↦ (Set.mem_Ioi.mp hp.1).ne'
    have hcurve : ContinuousOn (fun p : ℝ × mixedEmbedding.mixedSpace F ↦
        mixedOneParamCurve γ p.1) (Set.Ioi (0 : ℝ) ×ˢ K_z) :=
      (contDiffOn_mixedOneParamCurve γ).continuousOn.comp continuousOn_fst fun p hp ↦ hp.1
    have hprod : ContinuousOn (fun p : ℝ × mixedEmbedding.mixedSpace F ↦
        mixedOneParamCurve γ p.1 * p.2) (Set.Ioi (0 : ℝ) ×ˢ K_z) :=
      hcurve.mul continuousOn_snd
    exact hinv.smul (h.continuous.comp_continuousOn hprod)
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hG_cont
    (Set.mem_Ioi.mpr zero_lt_one) (Metric.dist_mem_uniformity hε)
  rw [isOpen_Ioi.nhdsWithin_eq zero_lt_one] at hv
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁_pos (by norm_num), fun t ht_dist ht_lt _ z hz ↦ ?_⟩
  let ψ : ℝ → ℂ := fun s ↦ f_inf (mixedOneParamCurve γ s * z) - s • h z
  have hψ_deriv : ∀ s ∈ Set.uIcc (1 : ℝ) t,
      HasDerivWithinAt ψ (G s z - h z) (Set.uIcc (1 : ℝ) t) s := by
    intro s hs
    have hs_dist : |s - 1| < min δ₁ (1 / 2) := by
      rw [abs_lt] at ht_lt ⊢
      rcases Set.mem_uIcc.mp hs with ⟨h1s, hst⟩ | ⟨hts, hs1⟩ <;> constructor <;> linarith
    have hs_pos : 0 < s := by
      have hhalf : |s - 1| < 1 / 2 := hs_dist.trans_le (min_le_right _ _)
      rw [abs_lt] at hhalf
      linarith
    have hd1 := hasDerivAt_schwartz_comp_mixedOneParamCurve_mul F γ f_inf z hs_pos
    have hd2 : HasDerivAt (fun u : ℝ ↦ u • h z) (h z) s := by
      simpa using (hasDerivAt_id s).smul_const (h z)
    exact (hd1.sub hd2).hasDerivWithinAt
  have hψ_bound : ∀ s ∈ Set.uIcc (1 : ℝ) t, ‖G s z - h z‖ ≤ ε := by
    intro s hs
    have hs_dist : |s - 1| < δ₁ := by
      have hle : |s - 1| < min δ₁ (1 / 2) := by
        rw [abs_lt] at ht_lt ⊢
        rcases Set.mem_uIcc.mp hs with ⟨h1s, hst⟩ | ⟨hts, hs1⟩ <;> constructor <;> linarith
      exact hle.trans_le (min_le_left _ _)
    have hs_v : s ∈ v := hδ₁_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs_dist)
    have hG1 : G 1 z = h z := by
      simp only [G, inv_one, one_smul, mixedOneParamCurve_one, one_mul]
    have hdist : dist (G s z) (G 1 z) < ε := hvu s hs_v z hz
    rw [dist_eq_norm, hG1] at hdist
    exact hdist.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ_bound (convex_uIcc 1 t) Set.left_mem_uIcc Set.right_mem_uIcc
  have hψ_sub : ψ t - ψ 1 =
      (f_inf (mixedOneParamCurve γ t * z) - f_inf z) - ((t - 1 : ℝ) : ℂ) * h z := by
    simp only [ψ, mixedOneParamCurve_one, one_mul, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have ht_neC : ((t - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mp ht_dist)
  have hquot :
      (f_inf (mixedOneParamCurve γ t * z) - f_inf z) / ((t - 1 : ℝ) : ℂ) - h z =
        (ψ t - ψ 1) / ((t - 1 : ℝ) : ℂ) := by
    rw [hψ_sub]
    field_simp [ht_neC]
  rw [hquot, norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ ht_dist]
  simpa [Real.norm_eq_abs] using hmvt

/-- The norms of an archimedean Schwartz function evaluated along any unit-scaled fractional-ideal
lattice are summable. -/
theorem summable_norm_schwartz_idealLattice_mul
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (g_inf : (mixedEmbedding.mixedSpace F)ˣ) :
    Summable (fun ξ : mixedEmbedding.idealLattice F J ↦
      ‖f_inf ((ξ : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))‖) := by
  let N : ℕ := Module.finrank ℚ F + 1
  have hN : Module.finrank ℚ F < N := Nat.lt_succ_self _
  obtain ⟨C, _, hbound⟩ :=
    exists_schwartz_mul_unit_tail_bound F f_inf (isCompact_singleton (x := g_inf)) N
  have hdom : Summable (fun ξ : mixedEmbedding.idealLattice F J ↦
      C * ‖(ξ : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N) :=
    (summable_idealLattice_norm_inv_pow F J hN).mul_left C
  refine Summable.of_norm_bounded_eventually hdom ?_
  have hfin : ({0} : Set (mixedEmbedding.idealLattice F J)).Finite := Set.finite_singleton 0
  have hmem : ({0} : Set (mixedEmbedding.idealLattice F J))ᶜ ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite, compl_compl]
    exact hfin
  filter_upwards [hmem] with ξ hξ
  have hξ_ne : (ξ : mixedEmbedding.mixedSpace F) ≠ 0 := by
    intro h0
    apply hξ
    exact Set.mem_singleton_iff.mpr (Subtype.ext h0)
  rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm]
  exact hbound g_inf rfl (ξ : mixedEmbedding.mixedSpace F) hξ_ne

/-- An archimedean Schwartz function is summable along any unit-scaled fractional-ideal
lattice. -/
theorem summable_schwartz_idealLattice_mul
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (g_inf : (mixedEmbedding.mixedSpace F)ˣ) :
    Summable (fun ξ : mixedEmbedding.idealLattice F J ↦
      f_inf ((ξ : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))) :=
  (summable_norm_schwartz_idealLattice_mul F f_inf J g_inf).of_norm

/-- The norms of an archimedean Schwartz function evaluated along the nonzero points of any
unit-scaled fractional-ideal lattice are summable. -/
theorem summable_norm_schwartz_idealLattice_ne_zero_mul
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (g_inf : (mixedEmbedding.mixedSpace F)ˣ) :
    Summable (fun ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} ↦
      ‖f_inf (((ξ : mixedEmbedding.idealLattice F J) : mixedEmbedding.mixedSpace F) *
        (g_inf : mixedEmbedding.mixedSpace F))‖) :=
  (summable_norm_schwartz_idealLattice_mul F f_inf J g_inf).subtype (· ≠ 0)

/-- An archimedean Schwartz function is summable along the nonzero points of any unit-scaled
fractional-ideal lattice. -/
theorem summable_schwartz_idealLattice_ne_zero_mul
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (g_inf : (mixedEmbedding.mixedSpace F)ˣ) :
    Summable (fun ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} ↦
      f_inf (((ξ : mixedEmbedding.idealLattice F J) : mixedEmbedding.mixedSpace F) *
        (g_inf : mixedEmbedding.mixedSpace F))) :=
  (summable_schwartz_idealLattice_mul F f_inf J g_inf).subtype (· ≠ 0)

/-- Uniform convergence of the summed difference quotient to the summed Euler directional
derivative over the nonzero points of a fractional-ideal lattice, uniformly over any compact
family of archimedean units `E_inf`. -/
theorem exists_delta_tsum_diffQuot_sub_mixedDirDeriv_lt
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {E_inf : Set (mixedEmbedding.mixedSpace F)ˣ} (hE : IsCompact E_inf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t - 1| → |t - 1| < δ → 0 < t →
      ∀ g_inf ∈ E_inf,
        ∑' ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0},
          ‖(f_inf (mixedOneParamCurve γ t *
              ((ξ.1 : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))) -
              f_inf ((ξ.1 : mixedEmbedding.mixedSpace F) *
                (g_inf : mixedEmbedding.mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
            mixedDirDerivCLM F (oneParamGenerator γ) f_inf
              ((ξ.1 : mixedEmbedding.mixedSpace F) *
                (g_inf : mixedEmbedding.mixedSpace F))‖ < ε := by
  classical
  let N : ℕ := Module.finrank ℚ F + 1
  have hN : Module.finrank ℚ F < N := Nat.lt_succ_self _
  obtain ⟨C, hC, htail_bound⟩ := exists_diffQuot_sub_mixedDirDeriv_tail_bound F γ f_inf
    (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hE N
  obtain ⟨B, hB, hB_tail⟩ := exists_compact_ball_tail_tsum_lt F J hN hC (half_pos hε)
  have hS_fin : {ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} |
      (ξ.1 : mixedEmbedding.mixedSpace F) ∈ B}.Finite := by
    have hpre : ((Subtype.val : {x : mixedEmbedding.idealLattice F J // x ≠ 0} →
        mixedEmbedding.idealLattice F J) ⁻¹'
        {x : mixedEmbedding.idealLattice F J | (x : mixedEmbedding.mixedSpace F) ∈ B}).Finite :=
      (finite_idealLattice_inter_isCompact F J hB).preimage Subtype.val_injective.injOn
    exact hpre
  let S : Finset {x : mixedEmbedding.idealLattice F J // x ≠ 0} := hS_fin.toFinset
  let S_pts : Set (mixedEmbedding.mixedSpace F) :=
    (fun ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} ↦
      (ξ.1 : mixedEmbedding.mixedSpace F)) '' (S : Set _)
  have hS_pts : IsCompact S_pts := (S.finite_toSet.image _).isCompact
  let K_z : Set (mixedEmbedding.mixedSpace F) :=
    (fun p : mixedEmbedding.mixedSpace F × (mixedEmbedding.mixedSpace F)ˣ ↦
      p.1 * (p.2 : mixedEmbedding.mixedSpace F)) '' (S_pts ×ˢ E_inf)
  have hK_z : IsCompact K_z :=
    (hS_pts.prod hE).image (continuous_fst.mul (Units.continuous_val.comp continuous_snd))
  let ε₁ : ℝ := ε / (2 * ((S.card : ℝ) + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    uniform_diffQuot_sub_mixedDirDeriv_on_compact F γ f_inf hK_z hε₁_pos
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁_pos (by norm_num),
    fun t ht_dist ht_lt ht_pos g_inf hg_inf ↦ ?_⟩
  have ht_ne : t ≠ 1 := sub_ne_zero.mp (abs_pos.mp ht_dist)
  have ht_Icc : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    have hhalf : |t - 1| < 1 / 2 := ht_lt.trans_le (min_le_right _ _)
    rw [abs_lt] at hhalf
    exact ⟨by linarith, by linarith⟩
  have ht_lt₁ : |t - 1| < δ₁ := ht_lt.trans_le (min_le_left _ _)
  let term : {x : mixedEmbedding.idealLattice F J // x ≠ 0} → ℝ := fun ξ ↦
    ‖(f_inf (mixedOneParamCurve γ t *
        ((ξ.1 : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))) -
        f_inf ((ξ.1 : mixedEmbedding.mixedSpace F) *
          (g_inf : mixedEmbedding.mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
      mixedDirDerivCLM F (oneParamGenerator γ) f_inf
        ((ξ.1 : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))‖
  have hterm_le : ∀ ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0},
      term ξ ≤ C * ‖(ξ.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N := by
    intro ξ
    have hξ_ne : (ξ.1 : mixedEmbedding.mixedSpace F) ≠ 0 := by
      intro h0
      exact ξ.2 (Subtype.ext h0)
    exact htail_bound t ht_Icc ht_ne g_inf hg_inf (ξ.1 : mixedEmbedding.mixedSpace F) hξ_ne
  have hdom : Summable (fun ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0} ↦
      C * ‖(ξ.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N) :=
    (summable_idealLattice_ne_zero_norm_inv_pow F J hN).mul_left C
  have hterm_sum : Summable term :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  rw [← hterm_sum.sum_add_tsum_subtype_compl S]
  have hfin_lt : ∑ ξ ∈ S, term ξ < ε / 2 := by
    have hle : ∑ ξ ∈ S, term ξ ≤ ∑ _ξ ∈ S, ε₁ := by
      refine Finset.sum_le_sum fun ξ hξS ↦ ?_
      have hz : (ξ.1 : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F) ∈ K_z :=
        ⟨((ξ.1 : mixedEmbedding.mixedSpace F), g_inf), ⟨⟨ξ, hξS, rfl⟩, hg_inf⟩, rfl⟩
      exact hδ₁ t ht_dist ht_lt₁ ht_pos _ hz
    have hcard_lt : (S.card : ℝ) * ε₁ < ε / 2 := by
      have hden : 0 < (S.card : ℝ) + 1 := by positivity
      calc
        (S.card : ℝ) * ε₁ = (ε / 2) * ((S.card : ℝ) / ((S.card : ℝ) + 1)) := by
          simp only [ε₁]
          field_simp [hden.ne']
        _ < (ε / 2) * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (half_pos hε)
          rw [div_lt_one hden]
          linarith
        _ = ε / 2 := mul_one _
    calc
      ∑ ξ ∈ S, term ξ ≤ ∑ _ξ ∈ S, ε₁ := hle
      _ = (S.card : ℝ) * ε₁ := by simp
      _ < ε / 2 := hcard_lt
  have htail_lt : ∑' ξ : {x // x ∉ S}, term ξ < ε / 2 := by
    have hle : ∑' ξ : {x // x ∉ S}, term ξ ≤
        ∑' ξ : {x // x ∉ S}, C * ‖(ξ.1.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N :=
      Summable.tsum_le_tsum (fun ξ ↦ hterm_le ξ.1) (hterm_sum.subtype _) (hdom.subtype _)
    let e : {x : {y : mixedEmbedding.idealLattice F J // y ≠ 0} // x ∉ S} ≃
        {x : mixedEmbedding.idealLattice F J //
          x ≠ 0 ∧ (x : mixedEmbedding.mixedSpace F) ∉ B} :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, by
          intro hxB
          exact x.2 (hS_fin.mem_toFinset.mpr hxB)⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, by
          intro hyS
          exact y.2.2 (hS_fin.mem_toFinset.mp hyS)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hEq :
        (∑' ξ : {x // x ∉ S}, C * ‖(ξ.1.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N) =
          ∑' ξ : {x : mixedEmbedding.idealLattice F J //
            x ≠ 0 ∧ (x : mixedEmbedding.mixedSpace F) ∉ B},
            C * ‖(ξ.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N :=
      Equiv.tsum_eq e (fun ξ ↦ C * ‖(ξ.1 : mixedEmbedding.mixedSpace F)‖⁻¹ ^ N)
    exact hle.trans_lt (hEq ▸ hB_tail)
  linarith

/-- Uniform convergence of the summed difference quotient to the summed Euler directional
derivative over all points of a fractional-ideal lattice, uniformly over any compact family of
archimedean units `E_inf`. -/
theorem exists_delta_tsum_all_diffQuot_sub_mixedDirDeriv_lt
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {E_inf : Set (mixedEmbedding.mixedSpace F)ˣ} (hE : IsCompact E_inf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < |t - 1| → |t - 1| < δ → 0 < t →
      ∀ g_inf ∈ E_inf,
        ∑' ξ : mixedEmbedding.idealLattice F J,
          ‖(f_inf (mixedOneParamCurve γ t *
              ((ξ : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))) -
              f_inf ((ξ : mixedEmbedding.mixedSpace F) *
                (g_inf : mixedEmbedding.mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
            mixedDirDerivCLM F (oneParamGenerator γ) f_inf
              ((ξ : mixedEmbedding.mixedSpace F) *
                (g_inf : mixedEmbedding.mixedSpace F))‖ < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_tsum_diffQuot_sub_mixedDirDeriv_lt F γ f_inf J hE hε
  refine ⟨δ, hδ_pos, fun t ht_dist ht_lt ht_pos g_inf hg_inf ↦ ?_⟩
  let g : mixedEmbedding.idealLattice F J → ℝ := fun ξ ↦
    ‖(f_inf (mixedOneParamCurve γ t *
        ((ξ : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))) -
        f_inf ((ξ : mixedEmbedding.mixedSpace F) *
          (g_inf : mixedEmbedding.mixedSpace F))) / ((t - 1 : ℝ) : ℂ) -
      mixedDirDerivCLM F (oneParamGenerator γ) f_inf
        ((ξ : mixedEmbedding.mixedSpace F) * (g_inf : mixedEmbedding.mixedSpace F))‖
  have hsupp : Function.support g ⊆ {x : mixedEmbedding.idealLattice F J | x ≠ 0} := by
    intro ξ hξ h0
    apply hξ
    subst h0
    simp [g]
  have hEq : (∑' ξ : {x : mixedEmbedding.idealLattice F J // x ≠ 0}, g ξ) = ∑' ξ, g ξ :=
    tsum_subtype_eq_of_support_subset hsupp
  rw [← hEq]
  exact hδ t ht_dist ht_lt ht_pos g_inf hg_inf

end UniformLatticeConvergence

end TauCeti.GlobalNumberFields

end
