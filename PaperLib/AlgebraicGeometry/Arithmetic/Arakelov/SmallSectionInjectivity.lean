/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.MoriwakiSmallSections
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ArakelovLatticeDegree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostMorphismSlope
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.DeterminantDegreeFormula
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Effective Adjoint Point Separation and Injectivity of Small-Section Evaluation Maps
Standalone module for effective adjoint point/jet separation and quantitative injectivity of
evaluation maps on small-section lattices $H^0_{\mathrm{small}}(\mathcal{X}, \overline{L}^{\otimes
k})$, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `HasAdjointSeparation`, stability, small-section span lattices, and Moriwaki-big $\Omega(k^d)$
   rank lower bounds.
2. Adelic operator-norm, determinant-bundle degree, covolume, and Bost slope distortion bounds for
   injective evaluations, plus exact Euclidean determinant-covolume and Hadamard bounds.
3. Headline theorem `moriwakiBig_smallSection_lattice_injective` and quantitative stability under
   sublattice restriction, rank-1 tensor twisting, tensor-power passing, and metric scaling.
4. Three closed `0`-binder ground witnesses ($\mathbb{P}^1_{\mathbb{Z}}$ Vandermonde, unimodular
   projective evaluation, $\mathrm{Spec}\,\mathbb{Z}$ Moriwaki-big realization) and three drop-one
   sharpness counterexamples.

## References
* H. Gillet, C. Soulé, *Invent. Math.* **110** (1992), 473–543 (MR1189489, Zbl 0777.14008).
* S. Zhang, *J. Amer. Math. Soc.* **8** (1995), 187–221 (MR1254133, Zbl 0861.14018).
* J.-B. Bost, *Astérisque* **237** (1996), 115–161; *Publ. Math. IHÉS* **93** (2001), 161–221.
* A. Moriwaki, *Invent. Math.* **140** (2000), 101–142; *J. Algebraic Geom.* **18** (2009),
  407–457 (MR2496453, Zbl 1167.14014).
* X. Yuan, *Invent. Math.* **173** (2008), 603–649 (MR2425137, Zbl 1146.14016).
-/

public section
open Filter MeasureTheory Module NumberField NumberField.InfinitePlace Set Submodule
open AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace TensorProduct Topology
open scoped nonZeroDivisors
namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Effective Adjoint Point Separation and Small-Section Span Lattices -/
section AdjointSeparationAndSmallSpan
/-- Effective adjoint point/jet separation: for all sufficiently large tensor powers `k ≥ k₀`,
`0 < h0_small k` and the evaluation map separates every small section (`h0_small k ≤ evalRank k`).
-/
@[expose] def HasAdjointSeparation (h0_small : ℕ → ℕ) (evalRank : ℕ → ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < h0_small k ∧ h0_small k ≤ evalRank k
/-- Monotonicity, shift/multiple stability, and obstruction criterion for `HasAdjointSeparation`. -/
theorem hasAdjointSeparation_mono_shift_and_mul (h0_small evalRank : ℕ → ℕ) :
    (∀ evalRank' : ℕ → ℕ, HasAdjointSeparation h0_small evalRank →
      (∀ᶠ k in atTop, evalRank k ≤ evalRank' k) → HasAdjointSeparation h0_small evalRank') ∧
    (∀ a : ℕ, HasAdjointSeparation h0_small evalRank →
      HasAdjointSeparation (fun k ↦ h0_small (k + a)) (fun k ↦ evalRank (k + a))) ∧
    (∀ m : ℕ, 1 ≤ m → HasAdjointSeparation h0_small evalRank →
      HasAdjointSeparation (fun k ↦ h0_small (m * k)) (fun k ↦ evalRank (m * k))) ∧
    ((∃ᶠ k in atTop, evalRank k < h0_small k ∨ h0_small k = 0) →
      ¬ HasAdjointSeparation h0_small evalRank) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro evalRank' ⟨k₀, hk₀⟩ hle; obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hle
    exact ⟨max k₀ k₁, fun k hk ↦ ⟨(hk₀ k (le_trans (le_max_left _ _) hk)).1,
      (hk₀ k (le_trans (le_max_left _ _) hk)).2.trans (hk₁ k (le_trans (le_max_right _ _) hk))⟩⟩
  · rintro a ⟨k₀, hk₀⟩; exact ⟨k₀, fun k hk ↦ hk₀ (k + a) (by omega)⟩
  · rintro m hm ⟨k₀, hk₀⟩
    exact ⟨k₀, fun k hk ↦ hk₀ (m * k) (hk.trans (by simpa using Nat.mul_le_mul_right k hm))⟩
  · rintro hfreq ⟨k₀, hk₀⟩; obtain ⟨k, hk, hbad⟩ := (Filter.frequently_atTop.mp hfreq) k₀
    obtain ⟨hpos, hle⟩ := hk₀ k hk; rcases hbad with hlt | h0 <;> omega
variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W]
/-- The $K$-linear subspace spanned by the radius-`R` small sections of `E`. -/
@[expose] noncomputable def smallSectionSubspace (E : HermitianLattice K V) (R : ℝ) :
    Submodule K V :=
  Submodule.span K ((Subtype.val : E.lattice → V) '' E.smallSections R)
/-- Effective rank of the small-section lattice of `E` at radius `R`. -/
@[expose] noncomputable def smallSectionRank (E : HermitianLattice K V) (R : ℝ) : ℕ :=
  Module.finrank K (smallSectionSubspace E R)
/-- The adelic Hermitian sublattice $H^0_{\mathrm{small}}(\overline{E}, R)$. -/
@[expose] noncomputable def smallSectionLattice (E : HermitianLattice K V) (R : ℝ) :
    HermitianLattice K (smallSectionSubspace E R) :=
  E.subspace (smallSectionSubspace E R)
/-- Rank of `ev : V →ₗ[K] W` restricted to `smallSectionSubspace E R`. -/
@[expose] noncomputable def evalRankOnSmall (E : HermitianLattice K V) (R : ℝ) (ev : V →ₗ[K] W) :
    ℕ :=
  Module.finrank K (LinearMap.range (ev.comp (smallSectionSubspace E R).subtype))
/-- The rank of `smallSectionLattice E R` equals `smallSectionRank E R`. -/
@[simp] theorem smallSectionLattice_rank (E : HermitianLattice K V) (R : ℝ) :
    (smallSectionLattice E R).rank = smallSectionRank E R := by
  rw [smallSectionLattice, HermitianLattice.rank_def, smallSectionRank]
private lemma mem_smallSectionSubspace_of_mem_smallSections (E : HermitianLattice K V) (R : ℝ)
    {s : E.lattice} (hs : s ∈ E.smallSections R) : (s : V) ∈ smallSectionSubspace E R :=
  Submodule.subset_span ⟨s, hs, rfl⟩
/-- Basic structural properties of `smallSectionLattice` and rank-nullity injectivity criterion. -/
theorem smallSectionLattice_basic_and_injective_iff (E : HermitianLattice K V) (R : ℝ)
    (ev : V →ₗ[K] W) :
    ((smallSectionLattice E R).rank = smallSectionRank E R ∧ smallSectionRank E R ≤ E.rank) ∧
      evalRankOnSmall E R ev ≤ smallSectionRank E R ∧
      (smallSectionLattice E R).smallSectionCount R = E.smallSectionCount R ∧
      (Function.Injective (ev.comp (smallSectionSubspace E R).subtype) ↔
        smallSectionRank E R ≤ evalRankOnSmall E R ev) ∧
      (0 < E.logSmallSectionCount R → 1 ≤ smallSectionRank E R) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hnull := LinearMap.finrank_range_add_finrank_ker (ev.comp (smallSectionSubspace E R).subtype)
  refine ⟨⟨smallSectionLattice_rank E R,
      by rw [smallSectionRank, HermitianLattice.rank_def]; exact Submodule.finrank_le _⟩,
    by rw [evalRankOnSmall, smallSectionRank]; omega, ?_,
    by rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, evalRankOnSmall, smallSectionRank]
       omega, fun hlog ↦ ?_⟩
  · refine le_antisymm (E.smallSectionCount_subspace_le (smallSectionSubspace E R) R) ?_
    rw [HermitianLattice.smallSectionCount_def, HermitianLattice.smallSectionCount_def]
    let g : E.smallSections R → (smallSectionLattice E R).lattice := fun s ↦
      ⟨⟨(s.1 : V), mem_smallSectionSubspace_of_mem_smallSections E R s.2⟩,
        (E.mem_subspace_lattice (smallSectionSubspace E R) _).mpr s.1.2⟩
    have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun x : (smallSectionLattice E R).lattice ↦ (x.1 : V)) h))
    rw [← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective hg]
    exact Set.ncard_le_ncard (fun _ ⟨s, hs⟩ ↦ by
      rw [← hs, HermitianLattice.mem_smallSections]; intro w
      simpa [g, smallSectionLattice] using (E.mem_smallSections R s.1).mp s.2 w)
      ((smallSectionLattice E R).finite_smallSections R)
  · have hgt : 1 < E.smallSectionCount R := by
      by_contra hle; push Not at hle; rw [E.logSmallSectionCount_def] at hlog
      linarith [Real.log_nonpos (Nat.cast_nonneg (α := ℝ) _) (by exact_mod_cast hle)]
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (E.finite_smallSections R)).mp
      (E.smallSectionCount_def R ▸ hgt)
    obtain ⟨s, hs, hs0⟩ : ∃ s : E.lattice, s ∈ E.smallSections R ∧ (s : V) ≠ 0 := by
      by_cases ha0 : (a : V) = 0
      · exact ⟨b, hb, fun hb0 ↦ hab (Subtype.ext (ha0.trans hb0.symm))⟩
      · exact ⟨a, ha, ha0⟩
    exact Submodule.one_le_finrank_iff.mpr fun hbot ↦ hs0 <|
      (Submodule.mem_bot K).mp (hbot ▸ mem_smallSectionSubspace_of_mem_smallSections E R hs)
private lemma gamma_half_add_one_le_fact :
    ∀ n : ℕ, Real.Gamma ((n : ℝ) / 2 + 1) ≤ (n.factorial : ℝ)
  | 0 => by simp
  | 1 => by
      rw [Nat.cast_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
        Real.Gamma_one_half_eq, Nat.factorial_one, Nat.cast_one]
      linarith [(Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))]
  | n + 2 => by
      rw [show (((n + 2 : ℕ) : ℝ) / 2 + 1) = ((n : ℝ) / 2 + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.factorial_succ,
        show (((n + 2) * ((n + 1) * n.factorial) : ℕ) : ℝ) =
          (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * (n.factorial : ℝ) by push_cast; ring]
      exact mul_le_mul (by have := Nat.cast_nonneg (α := ℝ) n; push_cast; nlinarith)
        (gamma_half_add_one_le_fact n) (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
private lemma tendsto_log_add_two_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 1) :=
    (show Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn).ne'])
  have hprod := h1.mul h2; rw [zero_mul] at hprod
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn).ne',
    (show (0 : ℝ) < (n : ℝ) + 2 by positivity).ne']
private lemma innerProductCore_ext_local {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) : c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  obtain rfl : f₁ = f₂ := funext fun x ↦ funext (h x); rfl
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma placeFiber_subspace_comp {𝕜 : Type*} [RCLike 𝕜] (ψ : K →+* 𝕜)
    (U : Submodule K V) (S : Submodule K U) (z : PlaceFiber ψ S) :
    placeFiberMap ψ (S.map U.subtype).subtype
        (placeFiberEquiv ψ (Submodule.equivMapOfInjective U.subtype U.subtype_injective S) z) =
      placeFiberMap ψ U.subtype (placeFiberMap ψ S.subtype z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a s => rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul,
      placeFiberMap_tmul]; rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
private lemma subspace_subspace_muHat_le_muMax (E : HermitianLattice K V) (U : Submodule K V)
    (hU : 0 < (E.subspace U).rank) : (E.subspace U).muMax ≤ E.muMax := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  obtain ⟨S, hS_ne, hS_eq⟩ := (E.subspace U).exists_subspace_muHat_eq_muMax hU
  let S' : Submodule K V := S.map U.subtype
  have hS'_ne : S' ≠ ⊥ := fun h0 ↦ hS_ne (by
    rw [← Submodule.comap_map_eq_of_injective U.subtype_injective S,
      show S.map U.subtype = ⊥ from h0, Submodule.comap_bot, Submodule.ker_subtype])
  let e : S ≃ₗ[K] S' := Submodule.equivMapOfInjective U.subtype U.subtype_injective S
  have heq : (E.subspace S').comapEquiv e = (E.subspace U).subspace S := by
    ext1
    · ext x; simp [HermitianLattice.comapEquiv_lattice]; rfl
    · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext_local <;> intro x y
      · rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner,
          HermitianLattice.subspace_metric, HermitianLattice.subspace_metric,
          HermitianLattice.subspace_metric, HermitianMetric.subspace_realCore_inner,
          HermitianMetric.subspace_realCore_inner, HermitianMetric.subspace_realCore_inner,
          placeFiber_subspace_comp, placeFiber_subspace_comp]
      · rw [HermitianLattice.comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner,
          HermitianLattice.subspace_metric, HermitianLattice.subspace_metric,
          HermitianLattice.subspace_metric, HermitianMetric.subspace_complexCore_inner,
          HermitianMetric.subspace_complexCore_inner, HermitianMetric.subspace_complexCore_inner,
          placeFiber_subspace_comp, placeFiber_subspace_comp]
  rw [← hS_eq, ← heq, HermitianLattice.muHat_comapEquiv]; exact E.subspace_muHat_le_muMax hS'_ne
private lemma log_h0Hat_tail_le (r : ℕ) :
    Real.log (1 + (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^
        (Module.finrank ℚ K * r) /
      (Real.pi ^ (((Module.finrank ℚ K * r : ℕ) : ℝ) / 2) /
        Real.Gamma (((Module.finrank ℚ K * r : ℕ) : ℝ) / 2 + 1))) ≤
      Real.log 2 + ((Module.finrank ℚ K * r : ℕ) : ℝ) *
        (Real.log 5 + Real.log (((Module.finrank ℚ K * r : ℕ) : ℝ) + 1)) := by
  set N : ℕ := Module.finrank ℚ K * r
  have hbase : 3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K) ≤ 5 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (Module.finrank ℚ K) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)))
    have h2 : Real.sqrt 2 ≤ 5 / 3 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3))
    exact (div_le_self (by positivity) h1).trans (by linarith)
  have hgam : Real.Gamma ((N : ℝ) / 2 + 1) ≤ ((N : ℝ) + 1) ^ N :=
    (gamma_half_add_one_le_fact N).trans (by
      exact_mod_cast (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N))
  have hquot : (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^ N /
      (Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1)) ≤ (5 * ((N : ℝ) + 1)) ^ N := by
    rw [div_div_eq_mul_div, mul_pow]
    exact (div_le_self (by positivity)
      (Real.one_le_rpow (by linarith [Real.two_le_pi]) (by positivity))).trans
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase N) hgam
        (Real.Gamma_pos_of_pos (by positivity)).le (by positivity))
  have hge1 : (1 : ℝ) ≤ (5 * ((N : ℝ) + 1)) ^ N :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  have hlog := Real.log_le_log (by positivity)
    (show 1 + (3 * Real.sqrt 2 / Real.sqrt (Module.finrank ℚ K)) ^ N /
      (Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1)) ≤
      2 * (5 * ((N : ℝ) + 1)) ^ N by linarith)
  rwa [Real.log_mul two_ne_zero (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)] at hlog
private noncomputable def unitDistortRing {d : ℕ}
    {Vs : ℕ → Type*} [∀ k, AddCommGroup (Vs k)] [∀ k, Module K (Vs k)]
    [∀ k, Module (𝓞 K) (Vs k)] [∀ k, IsScalarTower (𝓞 K) K (Vs k)]
    (G : GradedHermitianSectionRing K d Vs) : GradedHermitianSectionRing K d Vs :=
  let sn (n : ℕ) (x : Vs n) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun w ↦ (G.H0 n).placeNorm w x)
  have hnn : ∀ n x, 0 ≤ sn n x := fun n x ↦ by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact ((G.H0 n).placeNorm_nonneg w x).trans
      (Finset.le_sup' (f := fun u ↦ (G.H0 n).placeNorm u x) (Finset.mem_univ w))
  have hz : ∀ n, sn n 0 = 0 := fun n ↦
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (hnn n 0)
  { H0 := G.H0, mul := fun _ _ ↦ 0, mul_mem_lattice := fun _ _ _ _ _ _ ↦ Submodule.zero_mem _
    supNorm := sn, supNorm_nonneg := hnn, supNorm_zero := hz
    supNorm_submul := fun m n x y ↦ by simp [hz, mul_nonneg (hnn m x) (hnn n y)]
    distort := fun _ ↦ 1, one_le_distort := fun _ ↦ le_rfl
    supNorm_le_distort := fun _ _ _ h ↦ by rw [one_mul]; exact Finset.sup'_le _ _ fun w _ ↦ h w
    placeNorm_le_distort_supNorm := fun n w x ↦ by
      rw [one_mul]; exact Finset.le_sup' (f := fun u ↦ (G.H0 n).placeNorm u x) (Finset.mem_univ w)
    leadRankCoeff := G.leadRankCoeff, leadRankCoeff_nonneg := G.leadRankCoeff_nonneg
    rankErrConst := G.rankErrConst, rankErrConst_nonneg := G.rankErrConst_nonneg
    rank_growth := G.rank_growth }
private lemma rank_lb_step {v₀ ε fac M k kd sr cnt err_k : ℝ}
    (hk : 0 < k) (hkd : 0 < kd) (hfac : 0 < fac) (hM : 0 < M)
    (h1 : (v₀ - ε / 2) / fac * (kd * k) ≤ cnt)
    (h2 : cnt ≤ sr * (M * k) + (err_k / fac) * (kd * k)) (herr : err_k < ε / 2) :
    ((v₀ - ε) / (fac * M)) * kd ≤ sr := by
  have hle : (v₀ - ε) / fac * (kd * k) ≤ sr * (M * k) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show v₀ - ε ≤ v₀ - ε / 2 - err_k by
      linarith) hfac.le) (mul_nonneg hkd.le hk.le)).trans (by rw [sub_div, sub_mul]; linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hfac] at hle
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hfac hM)]
  exact le_of_mul_le_mul_right (by linarith) hk
/-- **Moriwaki-Big $\Omega(k^d)$ Small-Section Lattice Rank Lower Bound**: for a graded Hermitian
section ring `G` of relative dimension `d` with degree-$(d + 1)$ Arakelov degree growth (`v₀ > ε`)
and linear maximal-slope bound `≤ M * k` (`M > 0`), eventually
`((v₀ - ε) / ((d + 1)! * M)) * k^d ≤ smallSectionRank (G.H0 k) 1` and
`1 ≤ smallSectionRank (G.H0 k) 1`. -/
theorem smallSectionRank_lower_bound_of_moriwakiBig {d : ℕ}
    {Vs : ℕ → Type*} [∀ k, AddCommGroup (Vs k)] [∀ k, Module K (Vs k)]
    [∀ k, Module (𝓞 K) (Vs k)] [∀ k, IsScalarTower (𝓞 K) K (Vs k)]
    (G : GradedHermitianSectionRing K d Vs) {v₀ C_err M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hεv : ε < v₀)
    (hdeg : ∀ᶠ k : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
          C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg)
    (hmuMax : ∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ M * (k : ℝ)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ((v₀ - ε) / (((d + 1).factorial : ℝ) * M)) * (k : ℝ) ^ d ≤
          (smallSectionRank (G.H0 k) 1 : ℝ) ∧
        1 ≤ smallSectionRank (G.H0 k) 1 := by
  let G' := unitDistortRing G
  have hlog_eq : ∀ k, G'.logSupSmallSectionCount k = (G.H0 k).logSmallSectionCount 1 := fun k ↦ by
    rw [HermitianLattice.logSmallSectionCount_def, HermitianLattice.smallSectionCount_def]
    change Real.log ((G'.supSmallSections k 1).ncard : ℝ) =
      Real.log (((G'.H0 k).smallSections 1).ncard : ℝ)
    congr 3; ext s
    rw [GradedHermitianSectionRing.mem_supSmallSections_iff, HermitianLattice.mem_smallSections]
    simp [G', unitDistortRing]
  obtain ⟨k₁, hk₁⟩ := G'.eventually_logSupSmallSectionCount_ge_of_arakelovDeg_lower
    (by simp [G', unitDistortRing]) hdeg (half_pos hε)
  set A : ℝ := G.leadRankCoeff / (d.factorial : ℝ) + G.rankErrConst + 1
  have hA1 : 1 ≤ A := by
    have := div_nonneg G.leadRankCoeff_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial)
    linarith [G.rankErrConst_nonneg]
  set Kdeg : ℝ := (Module.finrank ℚ K : ℝ)
  have hK1 : 1 ≤ Kdeg := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set C_c : ℝ := Kdeg * Real.log 5 + Kdeg * Real.log (Kdeg * A + 1) + Real.pi * Kdeg + Real.log 2
  let errSeq : ℕ → ℝ := fun k ↦ ((d + 1).factorial : ℝ) *
    ((A * Kdeg * (d : ℝ)) * (Real.log ((k : ℝ) + 2) / (k : ℝ)) + (A * C_c) / (k : ℝ))
  have herr0 : Tendsto errSeq atTop (𝓝 0) := by
    simpa [errSeq] using ((tendsto_log_add_two_div_nat.const_mul (A * Kdeg * (d : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (A * C_c))).const_mul (((d + 1).factorial : ℕ) : ℝ)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp ((hmuMax.and
    (herr0.eventually (gt_mem_nhds (half_pos hε)))).and (eventually_ge_atTop 1))
  refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
  have hcnt_lb := hk₁ k (le_trans (le_max_left _ _) hk); rw [hlog_eq k, pow_succ] at hcnt_lb
  obtain ⟨⟨hmu_k, herr_k⟩, hk1⟩ := hk₂ k (le_trans (le_max_right _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hkd_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
  have hkd1 : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hk1)
  set sr : ℕ := smallSectionRank (G.H0 k) 1; set Lk := smallSectionLattice (G.H0 k) 1
  have hbasic := smallSectionLattice_basic_and_injective_iff (G.H0 k) 1
    (LinearMap.id : Vs k →ₗ[K] Vs k)
  have hsr : (sr : ℝ) ≤ A * (k : ℝ) ^ d := (Nat.cast_le.mpr hbasic.1.2).trans
    ((G.rank_le_linear_pow hk1).trans (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith)
      hkd_pos.le))
  have hlog_Ksr : Real.log (Kdeg * (sr : ℝ) + 1) ≤
      Real.log (Kdeg * A + 1) + (d : ℝ) * Real.log ((k : ℝ) + 2) := by
    have hpow : (k : ℝ) ^ d ≤ ((k : ℝ) + 2) ^ d := pow_le_pow_left₀ hk_pos.le (by linarith) d
    have h1p : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ d := one_le_pow₀ (by linarith)
    have hKsr : Kdeg * (sr : ℝ) ≤ Kdeg * A * ((k : ℝ) + 2) ^ d :=
      (mul_le_mul_of_nonneg_left hsr (by linarith)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity))
    have h := Real.log_le_log (by positivity)
      (show Kdeg * (sr : ℝ) + 1 ≤ (Kdeg * A + 1) * ((k : ℝ) + 2) ^ d by linarith)
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  have hcnt_ub : (G.H0 k).logSmallSectionCount 1 ≤ (sr : ℝ) * (M * (k : ℝ)) +
      (errSeq k / ((d + 1).factorial : ℝ)) * ((k : ℝ) ^ d * (k : ℝ)) := by
    have h1 := (show Lk.logSmallSectionCount 1 = (G.H0 k).logSmallSectionCount 1 by
      rw [HermitianLattice.logSmallSectionCount_def, HermitianLattice.logSmallSectionCount_def,
        hbasic.2.2.1]) ▸ Lk.logSmallSectionCount_one_sub_le_h0Hat
    have h2 := Lk.h0Hat_le_of_muMax; have h3 := log_h0Hat_tail_le (K := K) Lk.rank
    rw [hbasic.1.1, Nat.cast_mul] at h2 h3
    have hslope : (sr : ℝ) * max Lk.muMax 0 ≤ (sr : ℝ) * (M * (k : ℝ)) := by
      rcases Nat.eq_zero_or_pos sr with h0 | hpos
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (max_le ((subspace_subspace_muHat_le_muMax (G.H0 k) _
          (hbasic.1.1.symm ▸ hpos)).trans hmu_k) (mul_nonneg hM.le hk_pos.le)) (Nat.cast_nonneg _)
    have htail : Kdeg * (sr : ℝ) * (Real.log 5 + Real.log (Kdeg * (sr : ℝ) + 1)) ≤
        A * (k : ℝ) ^ d * (Kdeg * Real.log 5 + Kdeg * Real.log (Kdeg * A + 1) +
          Kdeg * (d : ℝ) * Real.log ((k : ℝ) + 2)) := by
      have hnn : 0 ≤ Kdeg * Real.log 5 + Kdeg * Real.log (Kdeg * A + 1) +
          Kdeg * (d : ℝ) * Real.log ((k : ℝ) + 2) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
        have := Real.log_nonneg (show (1 : ℝ) ≤ Kdeg * A + 1 by nlinarith)
        have := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith); positivity
      have hKlog := mul_le_mul_of_nonneg_left hlog_Ksr (by linarith : 0 ≤ Kdeg)
      calc _ = (sr : ℝ) * (Kdeg * Real.log 5 + Kdeg * Real.log (Kdeg * (sr : ℝ) + 1)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsr hnn)
    have hconst : Real.pi * Kdeg + Real.log 2 ≤ A * (k : ℝ) ^ d * (Real.pi * Kdeg + Real.log 2) :=
      le_mul_of_one_le_left (by
        have := Real.pi_pos; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity)
        (by nlinarith)
    have herr_eq : (errSeq k / ((d + 1).factorial : ℝ)) * ((k : ℝ) ^ d * (k : ℝ)) =
        A * (k : ℝ) ^ d * (Kdeg * Real.log 5 + Kdeg * Real.log (Kdeg * A + 1) +
          Kdeg * (d : ℝ) * Real.log ((k : ℝ) + 2)) +
        A * (k : ℝ) ^ d * (Real.pi * Kdeg + Real.log 2) := by
      dsimp only [errSeq, C_c]; field_simp [hfac_pos.ne', hk_pos.ne']; ring
    rw [herr_eq]; dsimp only [Kdeg, sr, Lk] at h2 h3 hslope htail hconst ⊢; linarith
  have hmain := rank_lb_step hk_pos hkd_pos hfac_pos hM hcnt_lb hcnt_ub herr_k
  exact ⟨hmain, Nat.cast_pos.mp <| lt_of_lt_of_le (by have := sub_pos.mpr hεv; positivity) hmain⟩
end AdjointSeparationAndSmallSpan

/-! ### Section 2: Operator-Norm, Determinant, and Covolume Distortion of Injective Evaluations -/
section EvaluationDistortion
variable {K V W : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
private lemma norm_subspace_realFiber_local (F : HermitianLattice K W) (U : Submodule K W)
    (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber (F.subspace U).metric w) :
    ‖ArchRealFiber.of (M := F.metric) (w := w) (placeFiberMap _ U.subtype x.val)‖ = ‖x‖ := by
  rcases x with ⟨xv⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
    norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, RCLike.re_to_real, ArchRealFiber.inner_of_eq,
    ArchRealFiber.inner_of_eq, F.subspace_metric U, HermitianMetric.subspace_realCore_inner]
private lemma norm_subspace_complexFiber_local (F : HermitianLattice K W) (U : Submodule K W)
    (w : {w : InfinitePlace K // w.IsComplex}) (x : ArchComplexFiber (F.subspace U).metric w) :
    ‖ArchComplexFiber.of (M := F.metric) (w := w) (placeFiberMap _ U.subtype x.val)‖ = ‖x‖ := by
  rcases x with ⟨xv⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq,
    F.subspace_metric U, HermitianMetric.subspace_complexCore_inner]
private lemma opNormAt_rangeRestrict_le (E : HermitianLattice K V) (F : HermitianLattice K W)
    (φ : V →ₗ[K] W) (w : InfinitePlace K) :
    HermitianLattice.opNormAt E (F.subspace (LinearMap.range φ)) φ.rangeRestrict w ≤
      HermitianLattice.opNormAt E F φ w := by
  refine HermitianLattice.opNormAt_le_of_bound E (F.subspace (LinearMap.range φ)) φ.rangeRestrict
    (HermitianLattice.opNormAt_nonneg E F φ) (fun u x ↦ ?_) (fun u x ↦ ?_) w
  · rw [← norm_subspace_realFiber_local F (LinearMap.range φ) u,
      HermitianLattice.opNormAt_of_isReal E F φ u.2, show ArchRealFiber.of (M := F.metric)
      (w := u) _ = HermitianLattice.realFiberCLM E F φ u x from ArchRealFiber.ext (by
        rw [HermitianLattice.realFiberCLM_apply, HermitianLattice.realFiberCLM_apply,
          ← LinearMap.comp_apply, ← placeFiberMap_comp]; rfl)]
    exact (HermitianLattice.realFiberCLM E F φ u).le_opNorm x
  · rw [← norm_subspace_complexFiber_local F (LinearMap.range φ) u,
      HermitianLattice.opNormAt_of_isComplex E F φ u.2, show ArchComplexFiber.of (M := F.metric)
      (w := u) _ = HermitianLattice.complexFiberCLM E F φ u x from ArchComplexFiber.ext (by
        rw [HermitianLattice.complexFiberCLM_apply, HermitianLattice.complexFiberCLM_apply,
          ← LinearMap.comp_apply, ← placeFiberMap_comp]; rfl)]
    exact (HermitianLattice.complexFiberCLM E F φ u).le_opNorm x
omit [NumberField K] in
private lemma mem_smul_subspace_local (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (Λ : Submodule (𝓞 K) W) (M : Submodule K W) (y : M) :
    (y : W) ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • Λ →
      y ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
        Λ.comap (M.subtype.restrictScalars (𝓞 K)) := by
  intro hy
  let J : FractionalIdeal (𝓞 K)⁰ K := I; let Ji : FractionalIdeal (𝓞 K)⁰ K := (I⁻¹ : _)
  have h1 : (1 : K) ∈ J.coeToSubmodule * Ji.coeToSubmodule := by
    rw [← FractionalIdeal.coeSubmoduleHom_apply, ← FractionalIdeal.coeSubmoduleHom_apply, ← map_mul,
      show J * Ji = 1 by rw [← Units.val_mul, mul_inv_cancel]; rfl,
      FractionalIdeal.coeSubmoduleHom_apply]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  have hinv : ∀ b ∈ Ji.coeToSubmodule, b • (y : W) ∈ Λ := fun b hb ↦
    Submodule.smul_induction_on hy (fun a ha z hz ↦ by
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).mp (by
        rw [show (1 : FractionalIdeal (𝓞 K)⁰ K) = Ji * J by
          rw [← Units.val_mul, inv_mul_cancel]; rfl]
        exact FractionalIdeal.mul_mem_mul hb ha)
      rw [smul_smul, ← hc, algebraMap_smul]; exact Λ.smul_mem c hz)
      fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact Λ.add_mem h₁ h₂
  have hm : ∀ c ∈ J.coeToSubmodule * Ji.coeToSubmodule,
      c • y ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule •
        Λ.comap (M.subtype.restrictScalars (𝓞 K)) := fun _ hc ↦
    Submodule.mul_induction_on hc
      (fun _ ha _ hb ↦ by rw [mul_smul]; exact Submodule.smul_mem_smul ha (hinv _ hb))
      (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact Submodule.add_mem _ h₁ h₂)
  simpa only [one_smul] using hm 1 h1
private lemma arakelovDeg_image_distortion_core (E : HermitianLattice K V)
    (F : HermitianLattice K W) {φ : V →ₗ[K] W} (hinj : Function.Injective φ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    let d_fin : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    E.arakelovDeg - (E.rank : ℝ) * HermitianLattice.arakelovHeight E F φ d_fin ≤
      (F.subspace (LinearMap.range φ)).arakelovDeg := by
  intro d_fin
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice F.lattice
  have hbost := HermitianLattice.bost_subspaceDegree_quotient_le E F φ I hint ⊤ ⊥
  have hker : (⊤ : Submodule K V) ⊓ LinearMap.ker ((⊥ : Submodule K W).mkQ.comp φ) = ⊥ := by
    rw [top_inf_eq, LinearMap.ker_comp, Submodule.ker_mkQ]; exact LinearMap.ker_eq_bot.mpr hinj
  have hmkQ : Function.Injective (⊥ : Submodule K W).mkQ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)
  have hQ : (((⊤ : Submodule K V).map φ).map (⊥ : Submodule K W).mkQ).comap
      (⊥ : Submodule K W).mkQ = LinearMap.range φ := by
    rw [Submodule.map_top, Submodule.comap_map_eq_of_injective hmkQ]
  have hfin : Module.finrank K (((⊤ : Submodule K V).map φ).map (⊥ : Submodule K W).mkQ) =
      E.rank := by
    rw [Submodule.map_top, (Submodule.equivMapOfInjective _ hmkQ _).symm.finrank_eq,
      (LinearEquiv.ofInjective φ hinj).symm.finrank_eq, HermitianLattice.rank_def]
  rwa [hker, E.subspaceDegree_top, E.subspaceDegree_bot, sub_zero, hfin,
    F.subspaceDegree_quotient_eq_quotientArakelovDegree ⊥, Submodule.quotientArakelovDegree_def,
    hQ, F.subspaceDegree_bot, sub_zero, F.subspaceDegree_def] at hbost
/-- **Quantitative Adelic Distortion Theorem for Injective Evaluation Maps**: rank preservation,
two-sided archimedean operator-norm bounds, determinant-bundle Arakelov degree and multiplicative
covolume bounds, and Bost slope bounds (`muHat`, `muMin`, `muMax`) on `F.subspace (range φ)`. -/
theorem injective_hermitianLattice_eval_distortion (E : HermitianLattice K V)
    (F : HermitianLattice K W) {φ : V →ₗ[K] W} (hinj : Function.Injective φ) (hrk : 0 < E.rank)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    let Fim := F.subspace (LinearMap.range φ)
    let d_fin : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    let e : V ≃ₗ[K] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
    Fim.rank = E.rank ∧
      (∀ w : InfinitePlace K,
        0 < HermitianLattice.opNormAt E F φ w ∧
        0 < HermitianLattice.opNormAt Fim E e.symm.toLinearMap w ∧
        (∀ v : V, F.placeNorm w (φ v) ≤ HermitianLattice.opNormAt E F φ w * E.placeNorm w v) ∧
        (∀ v : V, E.placeNorm w v ≤
          HermitianLattice.opNormAt Fim E e.symm.toLinearMap w * F.placeNorm w (φ v))) ∧
      E.detBundle.arakelovDeg - (E.rank : ℝ) * HermitianLattice.arakelovHeight E F φ d_fin ≤
        Fim.detBundle.arakelovDeg ∧
      Fim.covolume ≤ ((∏ w : InfinitePlace K, HermitianLattice.opNormAt E F φ w ^ w.mult) /
        d_fin) ^ E.rank * E.covolume ∧
      E.muHat - HermitianLattice.arakelovHeight E F φ d_fin ≤ Fim.muHat ∧
      E.muMin - HermitianLattice.arakelovHeight E F φ d_fin ≤ Fim.muMin ∧
      E.muMax ≤ Fim.muMax + HermitianLattice.arakelovHeight E F φ d_fin := by
  intro Fim d_fin e
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : FiniteDimensional K W := Module.Finite.of_isFullLattice F.lattice
  have hrk_im : Fim.rank = E.rank := by
    rw [HermitianLattice.rank_def, HermitianLattice.rank_def, e.finrank_eq]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (E.rank_def ▸ hrk)
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (hinj (by simp [h0]))
  have he_ne : e.symm.toLinearMap ≠ 0 := fun h0 ↦ by
    have _ : Nontrivial (LinearMap.range φ) :=
      Module.nontrivial_of_finrank_pos (R := K) (Fim.rank_def ▸ hrk_im.symm ▸ hrk)
    obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.range φ)
    exact hy (e.symm.injective (by simpa using LinearMap.congr_fun h0 y))
  have hdeg := arakelovDeg_image_distortion_core E F hinj I hint
  have hd_pos : 0 < d_fin := by
    dsimp only [d_fin]
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.ne.mpr (Units.ne_zero I)))
  have hexp_ht : Real.exp (HermitianLattice.arakelovHeight E F φ d_fin) =
      (∏ w : InfinitePlace K, HermitianLattice.opNormAt E F φ w ^ w.mult) / d_fin := by
    rw [HermitianLattice.arakelovHeight_def, Real.exp_sub, Real.exp_sum, Real.exp_log hd_pos]
    exact congrArg (· / d_fin) <| Finset.prod_congr rfl fun w _ ↦ by
      rw [Real.exp_nat_mul, Real.exp_log (HermitianLattice.opNormAt_pos_of_ne_zero E F hφ_ne w)]
  have hcov : Fim.covolume ≤ ((∏ w : InfinitePlace K,
      HermitianLattice.opNormAt E F φ w ^ w.mult) / d_fin) ^ E.rank * E.covolume := by
    rw [← hexp_ht, ← Real.exp_nat_mul, Fim.covolume_eq_exp_neg_arakelovDeg,
      E.covolume_eq_exp_neg_arakelovDeg, hrk_im, ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hmuMax : E.muMax ≤ Fim.muMax + HermitianLattice.arakelovHeight E F φ d_fin := by
    have hrr_inj : Function.Injective φ.rangeRestrict := fun _ _ h ↦ hinj (congrArg Subtype.val h)
    have hrr_ne : φ.rangeRestrict ≠ 0 := fun h0 ↦ hφ_ne (LinearMap.ext fun v ↦
      congrArg Subtype.val (LinearMap.congr_fun h0 v))
    have hbm := (HermitianLattice.muMax_le_muMax_add_arakelovHeight_of_injective E Fim hrr_inj hrk I
      fun v hv ↦ by
        rw [HermitianLattice.subspace_lattice]
        exact mem_smul_subspace_local I F.lattice _ _ (hint v hv)).1
    have hht_le : HermitianLattice.arakelovHeight E Fim φ.rangeRestrict d_fin ≤
        HermitianLattice.arakelovHeight E F φ d_fin := by
      rw [HermitianLattice.arakelovHeight_def, HermitianLattice.arakelovHeight_def]
      exact sub_le_sub_right (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (Real.log_le_log
        (HermitianLattice.opNormAt_pos_of_ne_zero E Fim hrr_ne w)
        (opNormAt_rangeRestrict_le E F φ w)) (Nat.cast_nonneg _)) _
    linarith
  refine ⟨hrk_im, fun w ↦ ⟨HermitianLattice.opNormAt_pos_of_ne_zero E F hφ_ne w,
      HermitianLattice.opNormAt_pos_of_ne_zero Fim E he_ne w,
      fun v ↦ HermitianLattice.placeNorm_map_le_opNormAt E F φ w v, fun v ↦ by
        have h := HermitianLattice.placeNorm_map_le_opNormAt Fim E e.symm.toLinearMap w (e v)
        have hev : (e.symm.toLinearMap (e v) : V) = v := e.symm_apply_apply v
        rw [hev, HermitianLattice.placeNorm_subspace] at h; exact h⟩,
    by simp only [HermitianLattice.arakelovDeg_detBundle]; exact hdeg, hcov, by
      have hrkR : (0 : ℝ) < (E.rank : ℝ) := by exact_mod_cast hrk
      rw [E.muHat_def, Fim.muHat_def, hrk_im, sub_le_iff_le_add, div_le_iff₀ hrkR, add_mul,
        div_mul_cancel₀ _ hrkR.ne']; linarith,
    HermitianLattice.muMin_sub_arakelovHeight_le_muMin_range E F hφ_ne I hint, hmuMax⟩
private lemma abs_det_le_opNorm_pow {r : ℕ}
    (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) :
    |LinearMap.det T| ≤ ‖T.toContinuousLinearMap‖ ^ r := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have hdet : b.toBasis.det (fun i ↦ T (b i)) = LinearMap.det T := by
    rw [← LinearMap.det_toMatrix b.toBasis T, Module.Basis.det_apply]; congr 1; ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  have hhad := OrthonormalBasis.norm_det_le_prod_norm b (fun i ↦ T (b i))
  rw [hdet, Real.norm_eq_abs] at hhad
  exact hhad.trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
    simpa [b.norm_eq_one i] using T.toContinuousLinearMap.le_opNorm (b i)).trans_eq (by simp))
private lemma linearEquiv_det_ne_zero {r : ℕ}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r)) :
    LinearMap.det e.toLinearMap ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b e.toLinearMap]; exact (e.isUnit_det b b).ne_zero
/-- **Exact Euclidean Determinant-Covolume and Two-Sided Hadamard Distortion Theorem**: for a full
$\mathbb{Z}$-lattice `Λ ⊆ ℝ^r` and an injective linear endomorphism `T`, `Λim := Λ.map T` is a
discrete full $\mathbb{Z}$-lattice with exact `covol(Λim) = |det T| · covol(Λ)`,
`χ̂(Λim) = χ̂(Λ) - log |det T|`, two-sided Hadamard bounds, and ball-scaled small-section embedding.
-/
theorem euclidean_injective_eval_covolume_and_hadamard {r : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (hinj : Function.Injective T) :
    let Te := LinearEquiv.ofInjectiveEndo T hinj
    let Te_clm : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
      Te.toContinuousLinearEquiv
    let Λim : Submodule ℤ (EuclideanSpace ℝ (Fin r)) := Λ.map (T.restrictScalars ℤ)
    (∃ _ : DiscreteTopology Λim, IsZLattice ℝ Λim) ∧
      ZLattice.covolume Λim volume = |LinearMap.det T| * ZLattice.covolume Λ volume ∧
      arithEulerChar Λim volume = arithEulerChar Λ volume - Real.log |LinearMap.det T| ∧
      (‖Te_clm.symm.toContinuousLinearMap‖ ^ r)⁻¹ * ZLattice.covolume Λ volume ≤
        ZLattice.covolume Λim volume ∧
      ZLattice.covolume Λim volume ≤ ‖T.toContinuousLinearMap‖ ^ r * ZLattice.covolume Λ volume ∧
      (0 < ‖T.toContinuousLinearMap‖ →
        smallSectionCount Λ (euclideanUnitBall r) ≤
          smallSectionCount Λim (‖T.toContinuousLinearMap‖ • euclideanUnitBall r)) := by
  intro Te Te_clm Λim
  have hcomap : Λim = ZLattice.comap ℝ Λ Te_clm.symm.toLinearMap := by
    ext y; simp only [Λim, Submodule.mem_map, ZLattice.mem_comap, LinearMap.coe_restrictScalars]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; change Te.symm (Te x) ∈ Λ; rwa [Te.symm_apply_apply],
      fun hy ↦ ⟨Te.symm y, hy, by change Te (Te.symm y) = y; exact Te.apply_symm_apply y⟩⟩
  have hdisc : DiscreteTopology Λim := by rw [hcomap]; infer_instance
  have hlat : IsZLattice ℝ Λim :=
    ⟨by rw [hcomap]; exact (inferInstance : IsZLattice ℝ (ZLattice.comap ℝ Λ _)).span_top⟩
  have hdet_eq : LinearMap.det Te_clm.symm.toLinearMap = (LinearMap.det T)⁻¹ := by
    change LinearMap.det Te.symm.toLinearMap = _; rw [LinearEquiv.det_coe_symm]; rfl
  have hcov : ZLattice.covolume Λim volume = |LinearMap.det T| * ZLattice.covolume Λ volume := by
    rw [hcomap, ZLattice.covolume_comap_continuousLinearEquiv Λ Te_clm.symm volume, hdet_eq,
      abs_inv, inv_inv]
  have hdet_pos : 0 < |LinearMap.det T| := abs_pos.mpr (linearEquiv_det_ne_zero Te)
  have hhad_up : ZLattice.covolume Λim volume ≤
      ‖T.toContinuousLinearMap‖ ^ r * ZLattice.covolume Λ volume :=
    hcov ▸ mul_le_mul_of_nonneg_right (abs_det_le_opNorm_pow T) (ZLattice.covolume_pos Λ volume).le
  have hhad_lo : (‖Te_clm.symm.toContinuousLinearMap‖ ^ r)⁻¹ * ZLattice.covolume Λ volume ≤
      ZLattice.covolume Λim volume := by
    rw [hcov]
    have hinv_le : |LinearMap.det T|⁻¹ ≤ ‖Te_clm.symm.toContinuousLinearMap‖ ^ r := by
      have h := abs_det_le_opNorm_pow Te_clm.symm.toLinearMap; rwa [hdet_eq, abs_inv] at h
    exact mul_le_mul_of_nonneg_right
      ((inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hdet_pos) hinv_le) hdet_pos).mpr hinv_le)
      (ZLattice.covolume_pos Λ volume).le
  refine ⟨⟨hdisc, hlat⟩, hcov, by
      rw [arithEulerChar_def, arithEulerChar_def, hcov,
        Real.log_mul hdet_pos.ne' (ZLattice.covolume_pos Λ volume).ne']; ring,
    hhad_lo, hhad_up, fun hnorm_pos ↦ ?_⟩
  rw [smallSectionCount_def, smallSectionCount_def,
    ← Set.ncard_image_of_injective (smallSectionSet Λ (euclideanUnitBall r)) hinj]
  refine Set.ncard_le_ncard (fun _ ⟨x, hx, hy⟩ ↦ ?_) (finite_smallSectionSet Λim <| by
    rw [ConvexBody.coe_smul, interior_smul₀ hnorm_pos.ne']
    exact ⟨0, zero_mem_interior_euclideanUnitBall r, smul_zero _⟩)
  rw [← hy, mem_smallSectionSet]; rw [mem_smallSectionSet] at hx
  refine ⟨⟨x, hx.1, rfl⟩, ⟨‖T.toContinuousLinearMap‖⁻¹ • T x, ?_, smul_inv_smul₀ hnorm_pos.ne' _⟩⟩
  change ‖T.toContinuousLinearMap‖⁻¹ • T x ∈ euclideanUnitBall r
  rw [mem_euclideanUnitBall, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    inv_mul_le_iff₀ hnorm_pos, mul_one]
  exact (T.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_of_le_one_right hnorm_pos.le (mem_euclideanUnitBall.mp hx.2))
end EvaluationDistortion

/-! ### Section 3: Moriwaki-Big Small-Section Lattice Injectivity and Quantitative Stability -/
section MoriwakiBigInjectivityAndStability
variable {K : Type*} [Field K] [NumberField K]
/-- **Effective Adjoint Point Separation & Injectivity of Small-Section Evaluation Maps**
(Gillet–Soulé 1992, Zhang 1995, Moriwaki 2009, Yuan 2008): under Moriwaki arithmetic bigness
(`0 < ε < v₀`, linear maximal slope `≤ M * k`) and `HasAdjointSeparation`, the evaluation map on
`smallSectionLattice (G.H0 k) 1` is eventually injective with nonvanishing evaluation on nonzero
small sections, `Ω(k^d)` image rank lower bound, operator-norm, determinant-bundle degree,
multiplicative covolume, and Bost slope distortion bounds. -/
theorem moriwakiBig_smallSection_lattice_injective {d : ℕ}
    {V W : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, Module (𝓞 K) (V k)] [∀ k, IsScalarTower (𝓞 K) K (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module K (W k)]
    [∀ k, Module (𝓞 K) (W k)] [∀ k, IsScalarTower (𝓞 K) K (W k)]
    (G : GradedHermitianSectionRing K d V) (F : ∀ k, HermitianLattice K (W k))
    (ev : ∀ k, V k →ₗ[K] W k) (I : ∀ _k, (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ k, ∀ v ∈ (G.H0 k).lattice,
      ev k v ∈ (I k : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (F k).lattice)
    {v₀ C_err M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεv : ε < v₀)
    (hdeg : ∀ᶠ k : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
          C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg)
    (hmuMax : ∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ M * (k : ℝ))
    (hsep : HasAdjointSeparation
      (fun k ↦ smallSectionRank (G.H0 k) 1) (fun k ↦ evalRankOnSmall (G.H0 k) 1 (ev k))) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let Sk := smallSectionSubspace (G.H0 k) 1
      let Lk := smallSectionLattice (G.H0 k) 1
      let φk := (ev k).comp Sk.subtype
      let Fim := (F k).subspace (LinearMap.range φk)
      let dk : ℝ := (FractionalIdeal.absNorm (I k : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
      Function.Injective φk ∧
        (∀ s ∈ (G.H0 k).smallSections 1, (s : V k) ≠ 0 → ev k (s : V k) ≠ 0) ∧
        Fim.rank = Lk.rank ∧ 1 ≤ Fim.rank ∧
        ((v₀ - ε) / (((d + 1).factorial : ℝ) * M)) * (k : ℝ) ^ d ≤ (Fim.rank : ℝ) ∧
        (∀ w : InfinitePlace K,
          0 < HermitianLattice.opNormAt Lk (F k) φk w ∧
          ∀ s : Sk, (F k).placeNorm w (φk s) ≤
            HermitianLattice.opNormAt Lk (F k) φk w * Lk.placeNorm w s) ∧
        Lk.detBundle.arakelovDeg - (Lk.rank : ℝ) * HermitianLattice.arakelovHeight Lk (F k) φk dk ≤
          Fim.detBundle.arakelovDeg ∧
        Fim.covolume ≤ ((∏ w : InfinitePlace K,
          HermitianLattice.opNormAt Lk (F k) φk w ^ w.mult) / dk) ^ Lk.rank * Lk.covolume ∧
        Lk.muMin - HermitianLattice.arakelovHeight Lk (F k) φk dk ≤ Fim.muMin ∧
        Lk.muMax ≤ Fim.muMax + HermitianLattice.arakelovHeight Lk (F k) φk dk := by
  obtain ⟨k₁, hk₁⟩ := hsep
  obtain ⟨k₂, hk₂⟩ := smallSectionRank_lower_bound_of_moriwakiBig G hM hε hεv hdeg hmuMax
  refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
  intro Sk Lk φk Fim dk
  have h1 := hk₁ k (le_trans (le_max_left _ _) hk)
  have h2 := hk₂ k (le_trans (le_max_right _ _) hk)
  have hbasic := smallSectionLattice_basic_and_injective_iff (G.H0 k) 1 (ev k)
  have hinj : Function.Injective φk := hbasic.2.2.2.1.mpr h1.2
  have hdist := injective_hermitianLattice_eval_distortion Lk (F k) hinj
    (by rw [hbasic.1.1]; exact h1.1) (I k)
    (fun s hs ↦ hint k s.1 (((G.H0 k).mem_subspace_lattice Sk s).mp hs))
  refine ⟨hinj, fun s hs hs0 hev0 ↦ hs0 ?_, hdist.1, by rw [hdist.1, hbasic.1.1]; exact h2.2,
    by rw [hdist.1, hbasic.1.1]; exact h2.1, fun w ↦ ⟨(hdist.2.1 w).1, (hdist.2.1 w).2.2.1⟩,
    hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2⟩
  let u : Sk := ⟨(s : V k), mem_smallSectionSubspace_of_mem_smallSections (G.H0 k) 1 hs⟩
  have hu : φk u = 0 := hev0
  exact congrArg Subtype.val (hinj (hu.trans (map_zero φk).symm))
section StabilityOperations
variable {V W VL : Type*}
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
variable [AddCommGroup VL] [Module K VL] [Module (𝓞 K) VL] [IsScalarTower (𝓞 K) K VL]
/-- **Quantitative Stability under Sublattice Restriction**: restricting an injective evaluation
`φ : V →ₗ[K] W` to any nonzero subspace `U ≤ V` preserves injectivity, never increases archimedean
operator norms or Arakelov height, and transfers the determinant-bundle distortion bound. -/
theorem eval_injectivity_stable_sublattice (E : HermitianLattice K V) (F : HermitianLattice K W)
    {φ : V →ₗ[K] W} (hinj : Function.Injective φ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (U : Submodule K V) (hU : U ≠ ⊥) :
    let d_fin : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    let φU := φ.comp U.subtype
    Function.Injective φU ∧
      (∀ w : InfinitePlace K,
        HermitianLattice.opNormAt (E.subspace U) F φU w ≤ HermitianLattice.opNormAt E F φ w) ∧
      HermitianLattice.arakelovHeight (E.subspace U) F φU d_fin ≤
        HermitianLattice.arakelovHeight E F φ d_fin ∧
      (E.subspace U).detBundle.arakelovDeg -
          ((E.subspace U).rank : ℝ) * HermitianLattice.arakelovHeight E F φ d_fin ≤
        (F.subspace (U.map φ)).detBundle.arakelovDeg := by
  intro d_fin φU
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hinjU : Function.Injective φU := hinj.comp U.subtype_injective
  have hrkU : 0 < (E.subspace U).rank := by
    rw [HermitianLattice.rank_def]; exact Submodule.one_le_finrank_iff.mpr hU
  have hφU_ne : φU ≠ 0 := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    intro h0; exact hu0 (hinj ((LinearMap.congr_fun h0 ⟨u, hu⟩).trans (map_zero φ).symm))
  have hop_le : ∀ w : InfinitePlace K,
      HermitianLattice.opNormAt (E.subspace U) F φU w ≤ HermitianLattice.opNormAt E F φ w := by
    refine HermitianLattice.opNormAt_le_of_bound (E.subspace U) F φU
      (HermitianLattice.opNormAt_nonneg E F φ) (fun u x ↦ ?_) (fun u x ↦ ?_)
    · rw [← norm_subspace_realFiber_local E U u x, HermitianLattice.opNormAt_of_isReal E F φ u.2,
        show HermitianLattice.realFiberCLM (E.subspace U) F φU u x = HermitianLattice.realFiberCLM
          E F φ u (ArchRealFiber.of (placeFiberMap _ U.subtype x.val)) from ArchRealFiber.ext (by
            rw [HermitianLattice.realFiberCLM_apply, HermitianLattice.realFiberCLM_apply,
              ← LinearMap.comp_apply, ← placeFiberMap_comp])]
      exact (HermitianLattice.realFiberCLM E F φ u).le_opNorm _
    · rw [← norm_subspace_complexFiber_local E U u x,
        HermitianLattice.opNormAt_of_isComplex E F φ u.2, show HermitianLattice.complexFiberCLM
          (E.subspace U) F φU u x = HermitianLattice.complexFiberCLM E F φ u
            (ArchComplexFiber.of (placeFiberMap _ U.subtype x.val)) from ArchComplexFiber.ext (by
              rw [HermitianLattice.complexFiberCLM_apply, HermitianLattice.complexFiberCLM_apply,
                ← LinearMap.comp_apply, ← placeFiberMap_comp])]
      exact (HermitianLattice.complexFiberCLM E F φ u).le_opNorm _
  have hht_le : HermitianLattice.arakelovHeight (E.subspace U) F φU d_fin ≤
      HermitianLattice.arakelovHeight E F φ d_fin := by
    rw [HermitianLattice.arakelovHeight_def, HermitianLattice.arakelovHeight_def]
    exact sub_le_sub_right (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (Real.log_le_log
      (HermitianLattice.opNormAt_pos_of_ne_zero (E.subspace U) F hφU_ne w) (hop_le w))
      (Nat.cast_nonneg _)) _
  have hrange : LinearMap.range φU = U.map φ := by
    ext y; simp [φU]
  have hdist := (injective_hermitianLattice_eval_distortion (E.subspace U) F hinjU hrkU I
    fun u hu ↦ hint u.1 ((E.mem_subspace_lattice U u).mp hu)).2.2.1
  rw [hrange] at hdist
  exact ⟨hinjU, hop_le, hht_le, by
    linarith [mul_le_mul_of_nonneg_left hht_le (Nat.cast_nonneg (α := ℝ) (E.subspace U).rank)]⟩
omit [NumberField K] [Module (𝓞 K) VL] [IsScalarTower (𝓞 K) K VL] in
private noncomputable def rankOneTensorEquiv {X : Type*} [AddCommGroup X] [Module K X]
    (b : Module.Basis (Fin 1) K VL) : X ≃ₗ[K] X ⊗[K] VL :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ x ⊗ₜ[K] b 0, map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _
      map_smul' := fun _ _ ↦ (TensorProduct.smul_tmul' _ _ _).symm }
    (TensorProduct.lift
      { toFun := fun x ↦ (b.coord 0).smulRight x
        map_add' := fun _ _ ↦ by ext u; simp [smul_add]
        map_smul' := fun _ _ ↦ by
          ext u; rw [LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
            RingHom.id_apply, smul_comm] })
    (by
      apply TensorProduct.ext'; intro x u; simp only [LinearMap.comp_apply, LinearMap.id_apply,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply,
        Module.Basis.coord_apply]
      rw [TensorProduct.smul_tmul, show b.repr u 0 • b 0 = u by
        simpa [Fin.sum_univ_one] using b.sum_repr u])
    (by ext x; simp)
omit [Module (𝓞 K) VL] [IsScalarTower (𝓞 K) K VL] in
private lemma placeFiberTensor_rankOneEquiv {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module K X]
    (ψ : K →+* 𝕜) (b : Module.Basis (Fin 1) K VL) (x : PlaceFiber ψ X) :
    placeFiberTensor ψ (placeFiberEquiv ψ (rankOneTensorEquiv b) x) =
      x ⊗ₜ[𝕜] ((1 : ScalarLift ψ) ⊗ₜ[K] b 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rw [placeFiberEquiv_tmul]; exact placeFiberTensor_tmul_tmul ψ a v (b 0)
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, TensorProduct.add_tmul]
omit [Module (𝓞 K) VL] [IsScalarTower (𝓞 K) K VL] in
private lemma placeFiberMap_rankOneEquiv {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (ψ : K →+* 𝕜) (b : Module.Basis (Fin 1) K VL) (φ : X →ₗ[K] Y)
    (x : PlaceFiber ψ X) :
    placeFiberMap ψ (TensorProduct.map φ (LinearMap.id : VL →ₗ[K] VL))
        (placeFiberEquiv ψ (rankOneTensorEquiv b) x) =
      placeFiberEquiv ψ (rankOneTensorEquiv b) (placeFiberMap ψ φ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul, placeFiberEquiv_tmul]; rfl
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
private lemma opNorm_eq_of_equiv_scale {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) (e : E₁ ≃ E₂) {cE cF : ℝ} (hcE : 0 < cE) (hcF : 0 < cF)
    (hE : ∀ x, ‖e x‖ = cE * ‖x‖) (hF : ∀ x, ‖T₂ (e x)‖ = cF * ‖T₁ x‖) :
    ‖T₂‖ = (cF / cE) * ‖T₁‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y; rw [hF, hE]
      exact (mul_le_mul_of_nonneg_left (T₁.le_opNorm x) hcF.le).trans_eq (by field_simp [hcE.ne']))
    (by
      rw [← le_div_iff₀' (div_pos hcF hcE)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have h := T₂.le_opNorm (e x); rw [hF, hE] at h
      exact le_of_mul_le_mul_left (h.trans_eq (by field_simp [hcE.ne', hcF.ne'])) hcF)
private lemma norm_rankOneTensor_real {X : Type*} [AddCommGroup X] [Module K X] [Module (𝓞 K) X]
    [IsScalarTower (𝓞 K) K X] (E : HermitianLattice K X) (L : HermitianLattice K VL)
    (b : Module.Basis (Fin 1) K VL) (u : {w : InfinitePlace K // w.IsReal})
    (x : PlaceFiber (u.1.embedding_of_isReal u.2) X) :
    ‖ArchRealFiber.of (M := (E.tensorProd L).metric) (w := u)
        (placeFiberEquiv _ (rankOneTensorEquiv b) x)‖ =
      L.placeNorm u.1 (b 0) * ‖ArchRealFiber.of (M := E.metric) (w := u) x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (L.placeNorm_nonneg u.1 (b 0)) (norm_nonneg _)),
    norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq,
    E.tensorProd_metric L, HermitianMetric.tensorProd_realCore_inner, placeFiberTensor_rankOneEquiv,
    TensorProduct.congr_tmul, real_inner_self_eq_norm_sq, TensorProduct.norm_tmul, mul_pow,
    ArchRealFiber.linearEquiv_symm_apply, ArchRealFiber.linearEquiv_symm_apply,
    L.placeNorm_of_isReal u.2 (b 0)]; ring
private lemma norm_rankOneTensor_complex {X : Type*} [AddCommGroup X] [Module K X] [Module (𝓞 K) X]
    [IsScalarTower (𝓞 K) K X] (E : HermitianLattice K X) (L : HermitianLattice K VL)
    (b : Module.Basis (Fin 1) K VL) (u : {w : InfinitePlace K // w.IsComplex})
    (x : PlaceFiber u.1.embedding X) :
    ‖ArchComplexFiber.of (M := (E.tensorProd L).metric) (w := u)
        (placeFiberEquiv _ (rankOneTensorEquiv b) x)‖ =
      L.placeNorm u.1 (b 0) * ‖ArchComplexFiber.of (M := E.metric) (w := u) x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (L.placeNorm_nonneg u.1 (b 0)) (norm_nonneg _)),
    norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, E.tensorProd_metric L,
    HermitianMetric.tensorProd_complexCore_inner, placeFiberTensor_rankOneEquiv,
    TensorProduct.congr_tmul, ← norm_sq_eq_re_inner (𝕜 := ℂ), TensorProduct.norm_tmul, mul_pow,
    ArchComplexFiber.linearEquiv_symm_apply, ArchComplexFiber.linearEquiv_symm_apply,
    L.placeNorm_of_isComplex u.2 (b 0)]; ring
/-- **Quantitative Stability under Line-Bundle Tensor Twisting**: tensoring an injective evaluation
`φ : V →ₗ[K] W` with the identity on a rank-1 Hermitian line bundle `L` (`L.rank = 1`) preserves
injectivity, denominators `I`, every archimedean operator norm, and Arakelov height, and gives the
twisted determinant-bundle degree lower bound. -/
theorem eval_injectivity_stable_tensorTwist (E : HermitianLattice K V) (F : HermitianLattice K W)
    (L : HermitianLattice K VL) (hE : 0 < E.rank) (hL : L.rank = 1)
    {φ : V →ₗ[K] W} (hinj : Function.Injective φ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice) :
    let φL := TensorProduct.map φ (LinearMap.id : VL →ₗ[K] VL)
    let d_fin : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    Function.Injective φL ∧
      (∀ z ∈ (E.tensorProd L).lattice,
        φL z ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (F.tensorProd L).lattice) ∧
      (∀ w : InfinitePlace K,
        HermitianLattice.opNormAt (E.tensorProd L) (F.tensorProd L) φL w =
          HermitianLattice.opNormAt E F φ w) ∧
      HermitianLattice.arakelovHeight (E.tensorProd L) (F.tensorProd L) φL d_fin =
        HermitianLattice.arakelovHeight E F φ d_fin ∧
      E.arakelovDeg + (E.rank : ℝ) * L.arakelovDeg -
          (E.rank : ℝ) * HermitianLattice.arakelovHeight E F φ d_fin ≤
        ((F.tensorProd L).subspace (LinearMap.range φL)).detBundle.arakelovDeg := by
  intro φL d_fin
  have _ : FiniteDimensional K VL := Module.Finite.of_isFullLattice L.lattice
  let b : Module.Basis (Fin 1) K VL := Module.finBasisOfFinrankEq K VL (L.rank_def ▸ hL)
  have hcomm : ∀ v : V, φL (rankOneTensorEquiv b v) = rankOneTensorEquiv b (φ v) := fun _ ↦ rfl
  have hinjL : Function.Injective φL := fun x y hxy ↦
    (rankOneTensorEquiv b).symm.injective (hinj <| (rankOneTensorEquiv b).injective <| by
      rw [← hcomm, ← hcomm, (rankOneTensorEquiv b).apply_symm_apply,
        (rankOneTensorEquiv b).apply_symm_apply, hxy])
  have hintL : ∀ z ∈ (E.tensorProd L).lattice,
      φL z ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (F.tensorProd L).lattice := by
    intro z hz; rw [HermitianLattice.tensorProd_lattice, HermitianLattice.tensorLattice_def] at hz
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by
        rw [← algebraMap_smul K, map_smul, algebraMap_smul]; exact Submodule.smul_mem _ c ha) hz
    rintro _ ⟨v, hv, l, hl, rfl⟩; change φ v ⊗ₜ[K] l ∈ _
    refine Submodule.smul_induction_on (hint v hv) (fun a ha w hw ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ h₁ h₂)
    rw [← TensorProduct.smul_tmul']
    exact Submodule.smul_mem_smul ha (F.tmul_mem_tensorProd_lattice L hw hl)
  have hop : ∀ w : InfinitePlace K,
      HermitianLattice.opNormAt (E.tensorProd L) (F.tensorProd L) φL w =
        HermitianLattice.opNormAt E F φ w := fun w ↦ by
    have hc : 0 < L.placeNorm w (b 0) := lt_of_le_of_ne (L.placeNorm_nonneg w (b 0))
      (Ne.symm ((L.placeNorm_eq_zero_iff w (b 0)).ne.mpr (b.ne_zero 0)))
    by_cases hw : w.IsReal
    · let u : {w : InfinitePlace K // w.IsReal} := ⟨w, hw⟩
      let eqv := placeFiberEquiv (w.embedding_of_isReal hw) (rankOneTensorEquiv (X := V) b)
      simp only [HermitianLattice.opNormAt_of_isReal _ _ _ hw]
      simpa [div_self hc.ne'] using opNorm_eq_of_equiv_scale (HermitianLattice.realFiberCLM E F φ u)
        (HermitianLattice.realFiberCLM (E.tensorProd L) (F.tensorProd L) φL u)
        { toFun := fun x ↦ ArchRealFiber.of (eqv x.val)
          invFun := fun y ↦ ArchRealFiber.of (eqv.symm y.val)
          left_inv := fun ⟨x⟩ ↦ ArchRealFiber.ext (eqv.symm_apply_apply x)
          right_inv := fun ⟨y⟩ ↦ ArchRealFiber.ext (eqv.apply_symm_apply y) }
        hc hc (fun ⟨x⟩ ↦ norm_rankOneTensor_real E L b u x) (fun ⟨x⟩ ↦ by
          simp only [Equiv.coe_fn_mk, HermitianLattice.realFiberCLM_apply]
          rw [placeFiberMap_rankOneEquiv, norm_rankOneTensor_real F L b u,
            ← HermitianLattice.realFiberCLM_apply E F φ u (ArchRealFiber.of x)])
    · have hcx := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let u : {w : InfinitePlace K // w.IsComplex} := ⟨w, hcx⟩
      let eqv := placeFiberEquiv w.embedding (rankOneTensorEquiv (X := V) b)
      simp only [HermitianLattice.opNormAt_of_isComplex _ _ _ hcx]
      simpa [div_self hc.ne'] using opNorm_eq_of_equiv_scale
        (HermitianLattice.complexFiberCLM E F φ u)
        (HermitianLattice.complexFiberCLM (E.tensorProd L) (F.tensorProd L) φL u)
        { toFun := fun x ↦ ArchComplexFiber.of (eqv x.val)
          invFun := fun y ↦ ArchComplexFiber.of (eqv.symm y.val)
          left_inv := fun ⟨x⟩ ↦ ArchComplexFiber.ext (eqv.symm_apply_apply x)
          right_inv := fun ⟨y⟩ ↦ ArchComplexFiber.ext (eqv.apply_symm_apply y) }
        hc hc (fun ⟨x⟩ ↦ norm_rankOneTensor_complex E L b u x) (fun ⟨x⟩ ↦ by
          simp only [Equiv.coe_fn_mk, HermitianLattice.complexFiberCLM_apply]
          rw [placeFiberMap_rankOneEquiv, norm_rankOneTensor_complex F L b u,
            ← HermitianLattice.complexFiberCLM_apply E F φ u (ArchComplexFiber.of x)])
  have hht : HermitianLattice.arakelovHeight (E.tensorProd L) (F.tensorProd L) φL d_fin =
      HermitianLattice.arakelovHeight E F φ d_fin := by
    simp only [HermitianLattice.arakelovHeight_def, hop]
  have hdist := (injective_hermitianLattice_eval_distortion (E.tensorProd L) (F.tensorProd L)
    hinjL (by rw [HermitianLattice.rank_tensorProd, hL, mul_one]; exact hE) I hintL).2.2.1
  rw [HermitianLattice.arakelovDeg_detBundle_tensorProd, HermitianLattice.rank_tensorProd, hL,
    mul_one, Nat.cast_one, one_mul, hht] at hdist
  exact ⟨hinjL, hintL, hop, hht, hdist⟩
/-- **Graded Tensor-Power Passing Stability**: passing to `m`-th tensor powers (`1 ≤ m`) of a
Moriwaki-big `GradedHermitianSectionRing` preserves `HasAdjointSeparation`, eventual injectivity on
small-section lattices, and scales the asymptotic rank lower bound by `m^d`. -/
theorem moriwakiBig_eval_stable_tensorPower {d m : ℕ} (hm : 1 ≤ m)
    {Vs Ws : ℕ → Type*} [∀ k, AddCommGroup (Vs k)] [∀ k, Module K (Vs k)]
    [∀ k, Module (𝓞 K) (Vs k)] [∀ k, IsScalarTower (𝓞 K) K (Vs k)]
    [∀ k, AddCommGroup (Ws k)] [∀ k, Module K (Ws k)]
    (G : GradedHermitianSectionRing K d Vs) (ev : ∀ k, Vs k →ₗ[K] Ws k)
    {v₀ C_err M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεv : ε < v₀)
    (hdeg : ∀ᶠ k : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
          C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg)
    (hmuMax : ∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ M * (k : ℝ))
    (hsep : HasAdjointSeparation
      (fun k ↦ smallSectionRank (G.H0 k) 1) (fun k ↦ evalRankOnSmall (G.H0 k) 1 (ev k))) :
    HasAdjointSeparation
      (fun k ↦ smallSectionRank (G.H0 (m * k)) 1)
      (fun k ↦ evalRankOnSmall (G.H0 (m * k)) 1 (ev (m * k))) ∧
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Function.Injective ((ev (m * k)).comp (smallSectionSubspace (G.H0 (m * k)) 1).subtype) ∧
      ((v₀ - ε) * (m : ℝ) ^ d / (((d + 1).factorial : ℝ) * M)) * (k : ℝ) ^ d ≤
        (smallSectionRank (G.H0 (m * k)) 1 : ℝ) ∧
      1 ≤ smallSectionRank (G.H0 (m * k)) 1 := by
  obtain ⟨k₁, hk₁⟩ := (hasAdjointSeparation_mono_shift_and_mul _ _).2.2.1 m hm hsep
  obtain ⟨k₂, hk₂⟩ := smallSectionRank_lower_bound_of_moriwakiBig G hM hε hεv hdeg hmuMax
  refine ⟨⟨k₁, hk₁⟩, max k₁ k₂, fun k hk ↦ ?_⟩
  have h1 := hk₁ k (le_trans (le_max_left _ _) hk)
  have h2 := hk₂ (m * k) ((le_trans (le_max_right _ _) hk).trans
    (by simpa using Nat.mul_le_mul_right k hm))
  refine ⟨(smallSectionLattice_basic_and_injective_iff (G.H0 (m * k)) 1 (ev (m * k))).2.2.2.1.mpr
    h1.2, ?_, h2.2⟩
  have h2a := h2.1; rw [Nat.cast_mul, mul_pow] at h2a; convert h2a using 1; ring
private lemma norm_scaleRealFiber {X : Type*} [AddCommGroup X] [Module K X] [Module (𝓞 K) X]
    [IsScalarTower (𝓞 K) K X] (E : HermitianLattice K X) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : {w : InfinitePlace K // w.IsReal})
    (x : PlaceFiber (w.1.embedding_of_isReal w.2) X) :
    ‖ArchRealFiber.of (M := (E.scaleMetric r hr).metric) (w := w) x‖ =
      r w.1 * ‖ArchRealFiber.of (M := E.metric) (w := w) x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hr w.1).le (norm_nonneg _)), mul_pow,
    norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
    RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq,
    HermitianLattice.scaleMetric_metric, HermitianMetric.scale_realCore_inner]
private lemma norm_scaleComplexFiber {X : Type*} [AddCommGroup X] [Module K X] [Module (𝓞 K) X]
    [IsScalarTower (𝓞 K) K X] (E : HermitianLattice K X) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : {w : InfinitePlace K // w.IsComplex})
    (x : PlaceFiber w.1.embedding X) :
    ‖ArchComplexFiber.of (M := (E.scaleMetric r hr).metric) (w := w) x‖ =
      r w.1 * ‖ArchComplexFiber.of (M := E.metric) (w := w) x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hr w.1).le (norm_nonneg _)), mul_pow,
    norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq,
    ArchComplexFiber.inner_of_eq, HermitianLattice.scaleMetric_metric,
    HermitianMetric.scale_complexCore_inner, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
private lemma opNormAt_scaleMetric_eq (E : HermitianLattice K V) (F : HermitianLattice K W)
    (φ : V →ₗ[K] W) (r s : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w) (hs : ∀ w, 0 < s w)
    (w : InfinitePlace K) :
    HermitianLattice.opNormAt (E.scaleMetric r hr) (F.scaleMetric s hs) φ w =
      (s w / r w) * HermitianLattice.opNormAt E F φ w := by
  by_cases hw : w.IsReal
  · let u : {w : InfinitePlace K // w.IsReal} := ⟨w, hw⟩
    simp only [HermitianLattice.opNormAt_of_isReal _ _ _ hw]
    exact opNorm_eq_of_equiv_scale (HermitianLattice.realFiberCLM E F φ u)
      (HermitianLattice.realFiberCLM (E.scaleMetric r hr) (F.scaleMetric s hs) φ u)
      { toFun := fun x ↦ ArchRealFiber.of x.val, invFun := fun y ↦ ArchRealFiber.of y.val
        left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl }
      (hr w) (hs w) (fun ⟨x⟩ ↦ norm_scaleRealFiber E r hr u x) (fun ⟨x⟩ ↦ by
        simp only [Equiv.coe_fn_mk, HermitianLattice.realFiberCLM_apply]
        exact norm_scaleRealFiber F s hs u _)
  · have hcx := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let u : {w : InfinitePlace K // w.IsComplex} := ⟨w, hcx⟩
    simp only [HermitianLattice.opNormAt_of_isComplex _ _ _ hcx]
    exact opNorm_eq_of_equiv_scale (HermitianLattice.complexFiberCLM E F φ u)
      (HermitianLattice.complexFiberCLM (E.scaleMetric r hr) (F.scaleMetric s hs) φ u)
      { toFun := fun x ↦ ArchComplexFiber.of x.val, invFun := fun y ↦ ArchComplexFiber.of y.val
        left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl }
      (hr w) (hs w) (fun ⟨x⟩ ↦ norm_scaleComplexFiber E r hr u x) (fun ⟨x⟩ ↦ by
        simp only [Equiv.coe_fn_mk, HermitianLattice.complexFiberCLM_apply]
        exact norm_scaleComplexFiber F s hs u _)
/-- **Quantitative Stability under Archimedean Metric Scaling**: rescaling domain and target
metrics by positive placewise factors `r, s` scales `opNormAt` by `s w / r w`, shifts
`arakelovHeight` by `∑_w n_w log(s w / r w)`, leaves both invariant when `s = r`, transfers the
determinant-bundle distortion bound, and expands `smallSectionSubspace` / `smallSectionRank` when
`r w ≤ 1`. -/
theorem eval_injectivity_stable_metricScale (E : HermitianLattice K V) (F : HermitianLattice K W)
    (hE : 0 < E.rank) {φ : V →ₗ[K] W} (hinj : Function.Injective φ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, φ v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    (r s : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w) (hs : ∀ w, 0 < s w) :
    let Er := E.scaleMetric r hr
    let Fs := F.scaleMetric s hs
    let d_fin : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
    (∀ w : InfinitePlace K,
      HermitianLattice.opNormAt Er Fs φ w = (s w / r w) * HermitianLattice.opNormAt E F φ w) ∧
    HermitianLattice.arakelovHeight Er Fs φ d_fin =
      HermitianLattice.arakelovHeight E F φ d_fin +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (s w / r w) ∧
    (∀ w : InfinitePlace K,
      HermitianLattice.opNormAt (E.scaleMetric r hr) (F.scaleMetric r hr) φ w =
        HermitianLattice.opNormAt E F φ w) ∧
    HermitianLattice.arakelovHeight (E.scaleMetric r hr) (F.scaleMetric r hr) φ d_fin =
      HermitianLattice.arakelovHeight E F φ d_fin ∧
    Er.detBundle.arakelovDeg -
        (E.rank : ℝ) * (HermitianLattice.arakelovHeight E F φ d_fin +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (s w / r w)) ≤
      (Fs.subspace (LinearMap.range φ)).detBundle.arakelovDeg ∧
    ((∀ w : InfinitePlace K, r w ≤ 1) → ∀ R : ℝ,
      smallSectionSubspace E R ≤ smallSectionSubspace Er R ∧
        smallSectionRank E R ≤ smallSectionRank Er R) := by
  intro Er Fs d_fin
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hφ : φ ≠ 0 := fun h0 ↦ by
    have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (E.rank_def ▸ hE)
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (hinj (by simp [h0]))
  have hop := opNormAt_scaleMetric_eq E F φ r s hr hs
  have hsim : ∀ w, HermitianLattice.opNormAt (E.scaleMetric r hr) (F.scaleMetric r hr) φ w =
      HermitianLattice.opNormAt E F φ w := fun w ↦ by
    rw [opNormAt_scaleMetric_eq E F φ r r hr hr w, div_self (hr w).ne', one_mul]
  have hht : HermitianLattice.arakelovHeight Er Fs φ d_fin =
      HermitianLattice.arakelovHeight E F φ d_fin +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (s w / r w) := by
    simp only [HermitianLattice.arakelovHeight_def]
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hop w, Real.log_mul (div_pos (hs w) (hr w)).ne'
      (HermitianLattice.opNormAt_pos_of_ne_zero E F hφ w).ne']; ring
  have hrk_eq : Er.rank = E.rank := by rw [HermitianLattice.rank_def, HermitianLattice.rank_def]
  have hdist := (injective_hermitianLattice_eval_distortion Er Fs hinj (hrk_eq.symm ▸ hE) I
    (fun v hv ↦ by rw [HermitianLattice.scaleMetric_lattice] at hv ⊢; exact hint v hv)).2.2.1
  rw [hrk_eq, hht] at hdist
  refine ⟨hop, hht, hsim, by simp only [HermitianLattice.arakelovHeight_def, hsim], hdist,
    fun hr1 R ↦ ?_⟩
  have hsub : smallSectionSubspace E R ≤ smallSectionSubspace Er R := Submodule.span_mono <| by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v.1, by rw [HermitianLattice.scaleMetric_lattice]; exact v.2⟩, ?_, rfl⟩
    rw [HermitianLattice.mem_smallSections]; intro w; rw [HermitianLattice.placeNorm_scaleMetric]
    exact (mul_le_of_le_one_left (E.placeNorm_nonneg w v.1) (hr1 w)).trans
      ((E.mem_smallSections R v).mp hv w)
  exact ⟨hsub, Submodule.finrank_mono hsub⟩
end StabilityOperations
end MoriwakiBigInjectivityAndStability
/-! ### Section 4: Concrete Ground Witnesses and Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
/-- Square `(m + 1) × (m + 1)` Vandermonde matrix at integer nodes `0, 1, ..., m`. -/
@[expose] noncomputable def p1VandermondeMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.vandermonde (fun i : Fin (m + 1) ↦ (i : ℝ))
/-- Entry formula for `p1VandermondeMatrix`. -/
@[simp] theorem p1VandermondeMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    p1VandermondeMatrix m i j = (i : ℝ) ^ (j : ℕ) := rfl
/-- Euclidean point-evaluation map on $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m))$. -/
@[expose] noncomputable def p1VandermondeEval (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' (p1VandermondeMatrix m)).comp
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toLinearMap)
/-- Projective Vandermonde evaluation matrix at `[0 : 1], [1 : 1], [1 : 0] ∈ ℙ¹(ℤ)`. -/
@[expose] noncomputable def p1ProjEvalMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.projVandermonde (![0, 1, 1] : Fin 3 → ℝ) (![1, 1, 0] : Fin 3 → ℝ)
/-- Euclidean projective evaluation map on $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(2))$. -/
@[expose] noncomputable def p1ProjEval :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' p1ProjEvalMatrix).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap)
/-- Underdetermined `m`-point evaluation on $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m))$. -/
@[expose] noncomputable def p1TruncatedEval (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' (Matrix.of fun (i : Fin m) (j : Fin (m + 1)) ↦ ((i : ℝ)) ^ (j : ℕ))).comp
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toLinearMap)
private lemma matrix_toLin'_injective_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) : Function.Injective (Matrix.toLin' M) := fun _ _ huv ↦ by
  simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using congrArg (M⁻¹.mulVec) huv
/-- Exact Vandermonde determinant positivity, injectivity, full rank, and determinant identity. -/
theorem p1Vandermonde_det_pos_and_injective (m : ℕ) :
    (p1VandermondeMatrix m).det =
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ)) ∧
      0 < (p1VandermondeMatrix m).det ∧ Function.Injective (p1VandermondeEval m) ∧
      Module.finrank ℝ (LinearMap.range (p1VandermondeEval m)) = m + 1 ∧
      LinearMap.det (p1VandermondeEval m) = (p1VandermondeMatrix m).det := by
  have hdet : (p1VandermondeMatrix m).det =
      ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ)) :=
    Matrix.det_vandermonde (fun i : Fin (m + 1) ↦ (i : ℝ))
  have hpos : 0 < (p1VandermondeMatrix m).det := hdet ▸ Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)))
  let eL := WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)
  have hinj : Function.Injective (p1VandermondeEval m) :=
    eL.symm.injective.comp ((matrix_toLin'_injective_of_det_ne_zero _ hpos.ne').comp eL.injective)
  refine ⟨hdet, hpos, hinj,
    by rw [(LinearEquiv.ofInjective _ hinj).symm.finrank_eq, finrank_euclideanSpace_fin],
    by rw [p1VandermondeEval, show eL.toLinearMap = eL.symm.symm.toLinearMap from rfl,
      LinearMap.det_conj _ eL.symm, LinearMap.det_toLin']⟩
/-- **Ground Realization 1 (`0`-Binder)**: $\mathbb{P}^1_{\mathbb{Z}}$ Vandermonde evaluation on
Fubini–Study monomial lattices satisfies `HasAdjointSeparation`, universal injectivity, exact
determinants `1` and `2`, image covolume factor `2`, and arithmetic volume `1 / 2`. -/
theorem p1_vandermonde_eval_realization :
    HasAdjointSeparation (fun m ↦ m + 1)
        (fun m ↦ Module.finrank ℝ (LinearMap.range (p1VandermondeEval m))) ∧
      (∀ m : ℕ, Function.Injective (p1VandermondeEval m)) ∧
      (p1VandermondeMatrix 1).det = 1 ∧ (p1VandermondeMatrix 2).det = 2 ∧
      ZLattice.covolume
          ((fubiniStudyMonomialLattice 2).map ((p1VandermondeEval 2).restrictScalars ℤ)) volume =
        2 * ZLattice.covolume (fubiniStudyMonomialLattice 2) volume ∧
      arithVolume 1 (fun m ↦ h0Hat (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1))) =
        1 / 2 := by
  have _ := discreteTopology_fubiniStudyMonomialLattice
  have _ := isZLattice_fubiniStudyMonomialLattice
  have hdet1 : (p1VandermondeMatrix 1).det = 1 := by
    rw [(p1Vandermonde_det_pos_and_injective 1).1, Fin.prod_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    norm_num
  have hdet2 : (p1VandermondeMatrix 2).det = 2 := by
    rw [(p1Vandermonde_det_pos_and_injective 2).1, Fin.prod_univ_three,
      show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, show Finset.Ioi (1 : Fin 3) = {2} by decide,
      show Finset.Ioi (2 : Fin 3) = ∅ by decide]; norm_num
  have heuc2 := euclidean_injective_eval_covolume_and_hadamard (fubiniStudyMonomialLattice 2)
    (p1VandermondeEval 2) (p1Vandermonde_det_pos_and_injective 2).2.2.1
  exact ⟨⟨0, fun m _ ↦ ⟨Nat.succ_pos m, by
      dsimp only; rw [(p1Vandermonde_det_pos_and_injective m).2.2.2.1]⟩⟩,
    fun m ↦ (p1Vandermonde_det_pos_and_injective m).2.2.1, hdet1, hdet2,
    by rw [heuc2.2.1, (p1Vandermonde_det_pos_and_injective 2).2.2.2.2, hdet2,
      abs_of_pos zero_lt_two],
    p1_fubiniStudy_volume_eq_selfIntersection.1.trans p1_fubiniStudy_volume_eq_selfIntersection.2⟩
/-- **Ground Realization 2 (`0`-Binder)**: Unimodular projective evaluation at `[0:1], [1:1], [1:0]`
on `fubiniStudyMonomialLattice 2` preserves exact covolume and arithmetic Euler characteristic. -/
theorem p1_projVandermonde_unimodular_realization :
    p1ProjEvalMatrix.det = 1 ∧ Function.Injective p1ProjEval ∧
      ZLattice.covolume
          ((fubiniStudyMonomialLattice 2).map (p1ProjEval.restrictScalars ℤ)) volume =
        ZLattice.covolume (fubiniStudyMonomialLattice 2) volume ∧
      arithEulerChar ((fubiniStudyMonomialLattice 2).map (p1ProjEval.restrictScalars ℤ)) volume =
        arithEulerChar (fubiniStudyMonomialLattice 2) volume := by
  have _ := discreteTopology_fubiniStudyMonomialLattice 2
  have _ := isZLattice_fubiniStudyMonomialLattice 2
  have hdet : p1ProjEvalMatrix.det = 1 := by
    rw [p1ProjEvalMatrix, Matrix.det_projVandermonde, Fin.prod_univ_three,
      show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, show Finset.Ioi (1 : Fin 3) = {2} by decide,
      show Finset.Ioi (2 : Fin 3) = ∅ by decide]; norm_num
  let eL := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hlin_det : LinearMap.det p1ProjEval = 1 := by
    rw [p1ProjEval, show eL.toLinearMap = eL.symm.symm.toLinearMap from rfl,
      LinearMap.det_conj _ eL.symm, LinearMap.det_toLin', hdet]
  have hinj : Function.Injective p1ProjEval :=
    eL.symm.injective.comp ((matrix_toLin'_injective_of_det_ne_zero _
      (by rw [hdet]; exact one_ne_zero)).comp eL.injective)
  have heuc := euclidean_injective_eval_covolume_and_hadamard
    (fubiniStudyMonomialLattice 2) p1ProjEval hinj
  exact ⟨hdet, hinj, by rw [heuc.2.1, hlin_det, abs_one, one_mul],
    by rw [heuc.2.2.1, hlin_det, abs_one, Real.log_one, sub_zero]⟩
private lemma rat_isReal_local (w : InfinitePlace ℚ) : w.IsReal := by
  have hw_le : w.mult ≤ 1 := (by rw [InfinitePlace.sum_mult_eq, Module.finrank_self] :
    ∑ u : InfinitePlace ℚ, u.mult = 1) ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  rcases w.isReal_or_isComplex with hr | hc
  · exact hr
  · have hm := InfinitePlace.mult_isComplex ⟨w, hc⟩; change w.mult = 2 at hm; omega
private lemma rat_placeNorm_trivial_local (w : InfinitePlace ℚ) (q : ℚ) :
    (HermitianLattice.trivial ℚ).placeNorm w q = |(q : ℝ)| := by
  have hw := rat_isReal_local w
  rw [HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
    ArakelovDivisor.zero_archNormAt, ← InfinitePlace.norm_embedding_of_isReal hw q,
    show w.embedding_of_isReal hw q = (q : ℝ) from map_ratCast _ q, Real.norm_eq_abs]
/-- **Ground Realization 3 (`0`-Binder)**: Adelic `moriwakiBig_smallSection_lattice_injective`
realization on `specZGradedSectionRing 1` into metric-scaled targets `F k := scaleMetric 2`,
attaining `HasAdjointSeparation`, exact operator norm `2`, and covolume distortion `≤ 2`. -/
theorem specZ_moriwakiBig_eval_realization :
    let G := specZGradedSectionRing 1
    let F : ℕ → HermitianLattice ℚ ℚ :=
      fun k ↦ (G.H0 k).scaleMetric (fun _ ↦ 2) (fun _ ↦ zero_lt_two)
    let ev : ℕ → ℚ →ₗ[ℚ] ℚ := fun _ ↦ LinearMap.id
    HasAdjointSeparation
        (fun k ↦ smallSectionRank (G.H0 k) 1) (fun k ↦ evalRankOnSmall (G.H0 k) 1 (ev k)) ∧
      (∀ k : ℕ, smallSectionRank (G.H0 k) 1 = 1) ∧
      (∀ k : ℕ, ∀ w : InfinitePlace ℚ, HermitianLattice.opNormAt (G.H0 k) (F k) (ev k) w = 2) ∧
      (∃ k₀ : ℕ, ∀ k ≥ k₀,
        let Sk := smallSectionSubspace (G.H0 k) 1
        let Lk := smallSectionLattice (G.H0 k) 1
        let φk := (ev k).comp Sk.subtype
        Function.Injective φk ∧
          ((F k).subspace (LinearMap.range φk)).rank = 1 ∧
          ((F k).subspace (LinearMap.range φk)).covolume ≤ 2 * Lk.covolume) := by
  intro G F ev
  have hsub_top : ∀ k : ℕ, smallSectionSubspace (G.H0 k) 1 = ⊤ := fun k ↦
    eq_top_iff.mpr fun q _ ↦ by
      have h1_mem : (1 : ℚ) ∈ (G.H0 k).lattice := by
        change (1 : ℚ) ∈ ((HermitianLattice.trivial ℚ).scaleMetric _ _).lattice
        simp [HermitianLattice.scaleMetric_lattice, HermitianLattice.trivial_def,
          HermitianLattice.ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero]
      have h1s : (⟨1, h1_mem⟩ : (G.H0 k).lattice) ∈ (G.H0 k).smallSections 1 :=
        (HermitianLattice.mem_smallSections _ _ _).mpr fun w ↦ by
          change ((HermitianLattice.trivial ℚ).scaleMetric _ _).placeNorm w 1 ≤ 1
          rw [HermitianLattice.placeNorm_scaleMetric, rat_placeNorm_trivial_local]
          simp only [Rat.cast_one, abs_one, mul_one, Real.exp_le_one_iff]
          linarith [Nat.cast_nonneg (α := ℝ) k]
      simpa using (smallSectionSubspace (G.H0 k) 1).smul_mem q
        (mem_smallSectionSubspace_of_mem_smallSections (G.H0 k) 1 h1s)
  have hsrk : ∀ k : ℕ, smallSectionRank (G.H0 k) 1 = 1 := fun k ↦ by
    rw [smallSectionRank, hsub_top k, finrank_top, Module.finrank_self]
  have hsep : HasAdjointSeparation
      (fun k ↦ smallSectionRank (G.H0 k) 1) (fun k ↦ evalRankOnSmall (G.H0 k) 1 (ev k)) :=
    ⟨0, fun k _ ↦ ⟨by dsimp only; rw [hsrk k]; exact zero_lt_one,
      (smallSectionLattice_basic_and_injective_iff (G.H0 k) 1 (ev k)).2.2.2.1.mp
        (Function.injective_id.comp (smallSectionSubspace (G.H0 k) 1).subtype_injective)⟩⟩
  have hop2 : ∀ k : ℕ, ∀ w : InfinitePlace ℚ,
      HermitianLattice.opNormAt (G.H0 k) (F k) (ev k) w = 2 := fun k w ↦ by
    have hw := rat_isReal_local w; rw [HermitianLattice.opNormAt_of_isReal _ _ _ hw]
    have hnorm : ∀ x : ArchRealFiber (G.H0 k).metric ⟨w, hw⟩,
        ‖HermitianLattice.realFiberCLM (G.H0 k) (F k) (ev k) ⟨w, hw⟩ x‖ = 2 * ‖x‖ := fun ⟨xv⟩ ↦ by
      rw [HermitianLattice.realFiberCLM_apply, placeFiberMap_id]
      exact norm_scaleRealFiber (G.H0 k) (fun _ ↦ 2) (fun _ ↦ zero_lt_two) ⟨w, hw⟩ xv
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ (hnorm x).le) ?_
    let x1 : ArchRealFiber (G.H0 k).metric ⟨w, hw⟩ := ArchRealFiber.of ((1 : _) ⊗ₜ[ℚ] (1 : ℚ))
    have hx1 : 0 < ‖x1‖ := by
      rw [← (G.H0 k).placeNorm_of_isReal hw 1]
      exact lt_of_le_of_ne ((G.H0 k).placeNorm_nonneg w 1)
        (Ne.symm (((G.H0 k).placeNorm_eq_zero_iff w 1).ne.mpr one_ne_zero))
    have hle := (HermitianLattice.realFiberCLM (G.H0 k) (F k) (ev k) ⟨w, hw⟩).le_opNorm x1
    rw [hnorm x1] at hle; exact le_of_mul_le_mul_right hle hx1
  have hdeg_eq : ∀ k : ℕ, (G.H0 k).arakelovDeg = (k : ℝ) := fun k ↦ by
    change ((HermitianLattice.trivial ℚ).scaleMetric
      (fun _ ↦ Real.exp (-(k : ℝ) * 1)) _).arakelovDeg = (k : ℝ)
    simp [HermitianLattice.arakelovDeg_scaleMetric, HermitianLattice.arakelovDeg_trivial,
      HermitianLattice.rank_def]
  have hint : ∀ k : ℕ, ∀ v ∈ (G.H0 k).lattice,
      ev k v ∈ ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ).coeToSubmodule •
        (F k).lattice := fun k v hv ↦ by
    have hvF : v ∈ (F k).lattice := by
      change v ∈ ((G.H0 k).scaleMetric (fun _ ↦ 2) _).lattice
      rw [HermitianLattice.scaleMetric_lattice]; exact hv
    simpa [ev, one_smul] using Submodule.smul_mem_smul
      (show (1 : ℚ) ∈ ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
        FractionalIdeal (𝓞 ℚ)⁰ ℚ).coeToSubmodule by simp) hvF
  obtain ⟨k₀, hk₀⟩ := moriwakiBig_smallSection_lattice_injective G F ev (fun _ ↦ 1) hint
    (v₀ := 1) (C_err := 0) (M := 1) (ε := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
    (Eventually.of_forall fun k ↦ by rw [hdeg_eq k]; simp)
    (Eventually.of_forall fun k ↦ by
      rw [HermitianLattice.muMax_of_rank_one _ (by rw [HermitianLattice.rank_def,
        Module.finrank_self]), hdeg_eq k]; simp) hsep
  refine ⟨hsep, hsrk, hop2, k₀, fun k hk ↦ ?_⟩
  have hmain := hk₀ k hk
  have hrk1 : (smallSectionLattice (G.H0 k) 1).rank = 1 := by
    rw [(smallSectionLattice_basic_and_injective_iff (G.H0 k) 1 (ev k)).1.1, hsrk k]
  refine ⟨hmain.1, by rw [hmain.2.2.1, hrk1], ?_⟩
  have hcov := hmain.2.2.2.2.2.2.2.1
  have hprod_le : (∏ w : InfinitePlace ℚ,
      HermitianLattice.opNormAt (smallSectionLattice (G.H0 k) 1) (F k)
        ((ev k).comp (smallSectionSubspace (G.H0 k) 1).subtype) w ^ w.mult) ≤ 2 :=
    (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (HermitianLattice.opNormAt_nonneg _ _ _ w) _)
      (fun w _ ↦ pow_le_pow_left₀ (HermitianLattice.opNormAt_nonneg _ _ _ w)
        (((eval_injectivity_stable_sublattice (G.H0 k) (F k) Function.injective_id 1 (hint k)
          (smallSectionSubspace (G.H0 k) 1) (by rw [hsub_top k]; exact top_ne_bot)).2.1 w
          ).trans_eq (hop2 k w)) _)).trans_eq (by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one])
  rw [show (FractionalIdeal.absNorm
      ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) = 1 by simp,
    div_one, hrk1, pow_one] at hcov
  exact hcov.trans (mul_le_mul_of_nonneg_right hprod_le
    (smallSectionLattice (G.H0 k) 1).covolume_pos.le)
/-- **Sharpness Counterexamples (`0`-Binder)**: drop-one necessity of (1) evaluation separation
(`p1TruncatedEval` kills a nonzero small section), (2) distinct nodes (colliding `[0, 0, 1]` gives
singular Vandermonde), and (3) Moriwaki bigness (negative twist collapses `smallSectionRank`). -/
theorem smallSection_separation_sharpness_counterexamples :
    (¬ HasAdjointSeparation (fun m ↦ m + 1)
        (fun m ↦ Module.finrank ℝ (LinearMap.range (p1TruncatedEval m))) ∧
      ¬ Function.Injective (p1TruncatedEval 1) ∧
      ∃ s : EuclideanSpace ℝ (Fin 2),
        s ∈ smallSectionSet (fubiniStudyMonomialLattice 1) (euclideanUnitBall 2) ∧
          s ≠ 0 ∧ p1TruncatedEval 1 s = 0) ∧
    ((Matrix.vandermonde (![0, 0, 1] : Fin 3 → ℝ)).det = 0 ∧
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (Matrix.vandermonde (![0, 0, 1] : Fin 3 → ℝ)).mulVec v = 0) ∧
    ((∀ k : ℕ, 1 ≤ k → smallSectionRank ((specZGradedSectionRing (-1)).H0 k) 1 = 0) ∧
      ¬ HasAdjointSeparation
        (fun k ↦ smallSectionRank ((specZGradedSectionRing (-1)).H0 k) 1) (fun _ ↦ 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnot_sep : ¬ HasAdjointSeparation (fun m ↦ m + 1)
        (fun m ↦ Module.finrank ℝ (LinearMap.range (p1TruncatedEval m))) :=
      (hasAdjointSeparation_mono_shift_and_mul _ _).2.2.2
        (Filter.Frequently.of_forall fun m ↦ Or.inl ((Submodule.finrank_le _).trans_lt
          (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_succ_self m)))
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((fubiniStudyBasisMatrix 1).col (1 : Fin 2))
    have hs_coords : s.ofLp 0 = 0 ∧ s.ofLp 1 = (Real.sqrt 2)⁻¹ := by
      simp [s, fubiniStudyBasisMatrix_def, Matrix.col_apply]
    have hs_ne : s ≠ 0 := fun h0 ↦
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)).ne' (hs_coords.2 ▸ by rw [h0]; rfl)
    have hs_ball : s ∈ euclideanUnitBall 2 := by
      rw [mem_euclideanUnitBall, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖s.ofLp 0‖ ^ 2 + ‖s.ofLp 1‖ ^ 2 ≤ 1
      rw [hs_coords.1, hs_coords.2, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)), inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hs_ker : p1TruncatedEval 1 s = 0 := by
      ext i; fin_cases i
      simp [p1TruncatedEval, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hs_coords.1]
    exact ⟨hnot_sep, fun hinj ↦ hs_ne (hinj (hs_ker.trans (map_zero _).symm)), s,
      mem_smallSectionSet.mpr ⟨by
        rw [fubiniStudyMonomialLattice_def]; exact Submodule.subset_span ⟨(1 : Fin 2), rfl⟩,
        hs_ball⟩, hs_ne, hs_ker⟩
  · refine ⟨Matrix.det_vandermonde_eq_zero_iff.mpr ⟨0, 1, by simp, Fin.zero_ne_one⟩,
      ![0, -1, 1], fun h0 ↦ by have := congrFun h0 2; norm_num at this, ?_⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vandermonde_apply]
  · have hzero : ∀ k : ℕ, 1 ≤ k → smallSectionRank ((specZGradedSectionRing (-1)).H0 k) 1 = 0 := by
      intro k hk
      have hss : ((specZGradedSectionRing (-1)).H0 k).smallSections 1 = {0} := by
        ext v; simp only [HermitianLattice.mem_smallSections, Set.mem_singleton_iff]
        refine ⟨fun hv ↦ ?_, fun hv w ↦ by rw [hv]; simp⟩
        obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
        have hvw : Real.exp (-(k : ℝ) * (-1)) * |((v : ℚ) : ℝ)| ≤ 1 := by
          have := hv w
          change ((HermitianLattice.trivial ℚ).scaleMetric _ _).placeNorm w (v : ℚ) ≤ 1 at this
          rwa [HermitianLattice.placeNorm_scaleMetric, rat_placeNorm_trivial_local] at this
        obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp
          (show (v : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) by
            have hmem := v.2
            change (v : ℚ) ∈ ((HermitianLattice.trivial ℚ).scaleMetric _ _).lattice at hmem
            simpa [HermitianLattice.scaleMetric_lattice, HermitianLattice.trivial_def,
              HermitianLattice.ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero]
              using hmem)
        let z : ℤ := Rat.ringOfIntegersEquiv a
        have hvz : (v : ℚ) = (z : ℚ) := ha.symm.trans (Rat.ringOfIntegersEquiv_apply_coe a).symm
        by_contra hv0
        have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
          exact_mod_cast Int.one_le_abs fun h ↦ hv0 (Subtype.ext (by rw [hvz, h]; simp))
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hexp : 1 < Real.exp (-(k : ℝ) * (-1)) := Real.one_lt_exp_iff.mpr (by linarith)
        rw [hvz, Rat.cast_intCast] at hvw; nlinarith
      rw [smallSectionRank, show smallSectionSubspace ((specZGradedSectionRing (-1)).H0 k) 1 = ⊥ by
        rw [smallSectionSubspace, hss, Set.image_singleton, ZeroMemClass.coe_zero,
          Submodule.span_singleton_eq_bot], finrank_bot]
    exact ⟨hzero, (hasAdjointSeparation_mono_shift_and_mul _ _).2.2.2
      ((Filter.eventually_ge_atTop 1).frequently.mono fun k hk ↦ Or.inr (hzero k hk))⟩
end ConcreteWitnessesAndSharpness
end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
