module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.InertU11Cartan
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.InertU11Macdonald
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Local Piatetski-Shapiro–Rallis Doubling Zeta Integrals

This module computes the exact unramified local Piatetski-Shapiro–Rallis doubling zeta
integrals over non-Archimedean local fields (at both split places and inert unramified
quadratic places in all residue characteristics, including $2$), proved unconditionally from
standard Lean axioms:

1. **General $K$-bi-invariant double-coset Haar integration**: for any compact open subgroup
   `K : OpenSubgroup G` with left-invariant measure $\mu$ ($\mu(K) < \infty$) and a countable
   disjoint double-coset decomposition $G = \bigsqcup_i K g_i K$, any $K$-bi-invariant
   function $\psi : G \to \mathbb{C}$ is continuous (`IsLocallyConstant`), integrable iff
   $\sum_i [K g_i K : K] \mu(K) \|\psi(g_i)\| < \infty$, and satisfies
   `HasSum (fun i ↦ [K g_i K : K] * μ.real K * ψ(g_i)) (∫ g, ψ g ∂μ)`.
2. **Split $\mathrm{GL}_1(F) \simeq U(H_1^{\mathrm{split}})$ local zeta integral**: proves
   Cartan cover and pairwise disjointness over $\mathbb{Z}$ and evaluates
   $$Z_{\mathrm{split}}(s) = \mu(K_1) \frac{1 - \alpha_1 \alpha_2 q_F^{-(2s+1)}}
   {(1 - \alpha_1 \beta q_F^{-(s+1/2)})(1 - \alpha_2 \beta^{-1} q_F^{-(s+1/2)})}.$$
3. **Inert $U(1, 1)(E/F)$ local zeta integral**: proves Cartan cover and pairwise
   disjointness over $\mathbb{N}$ ($U(J_2) = \bigsqcup_{k \ge 0} K_2 g_k K_2$) and evaluates
   $$Z_{\mathrm{inert}}(s) = \mu(K_2) \frac{(1 + \chi_0 q_F^{-(2s+1)})(1 - \chi_0 q_F^{-(2s+2)})}
   {(1 - \chi_0 \alpha q_F^{-(2s+1)})(1 - \chi_0 \alpha^{-1} q_F^{-(2s+1)})}$$
   valid for all $\alpha \in \mathbb{C}^\times$, including $\alpha = \pm 1$.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open MeasureTheory Representation UnitarySimilitude PaperLib.UnitarySiegelEisenstein
open scoped Pointwise Topology ENNReal

namespace UnitaryDoubling

private lemma fin2_cases' (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

/-! ### Section 1: General $K$-Bi-Invariant Double-Coset Haar Integration -/

section DoubleCosetHaarIntegration

private lemma continuous_of_right_invariant {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] (K : OpenSubgroup G) {ψ : G → E}
    (hright : ∀ k ∈ K, ∀ g : G, ψ (g * k) = ψ g) : Continuous ψ := by
  refine IsLocallyConstant.continuous fun U ↦ ?_
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hopen : IsOpen (g • (K : Set G)) := K.isOpen.smul g
  have hmem : g ∈ g • (K : Set G) := ⟨1, K.one_mem, mul_one g⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  rintro x ⟨k, hk, rfl⟩
  change ψ (g * k) ∈ U
  rw [hright k hk g]
  exact hg

private lemma doubleCoset_leftCosets_pairwiseDisjoint {G : Type*} [Group G]
    (K : Subgroup G) (a : G) :
    Pairwise (Function.onFun Disjoint fun q : DoubleCoset.DecompQuotient K K a ↦
      ((q.out : G) * a) • (K : Set G)) := by
  intro q₁ q₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨k₁, hk₁, hx₁⟩ ⟨k₂, hk₂, hx₂⟩
  apply hne
  have heq : (q₁.out : G) * a * k₁ = (q₂.out : G) * a * k₂ := hx₁.trans hx₂.symm
  have hconj : (q₁.out : G)⁻¹ * (q₂.out : G) = a * (k₁ * k₂⁻¹) * a⁻¹ := by
    calc (q₁.out : G)⁻¹ * (q₂.out : G)
        = (q₁.out : G)⁻¹ * ((q₁.out : G) * a * k₁) * k₂⁻¹ * a⁻¹ := by
          rw [heq]; group
      _ = a * (k₁ * k₂⁻¹) * a⁻¹ := by group
  have hmem : q₁.out⁻¹ * q₂.out ∈ (ConjAct.toConjAct a • K).subgroupOf K := by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    change a⁻¹ * ((q₁.out : G)⁻¹ * (q₂.out : G)) * a ∈ K
    rw [hconj]
    convert K.mul_mem hk₁ (K.inv_mem hk₂) using 1
    group
  have hmk : (QuotientGroup.mk q₁.out : DoubleCoset.DecompQuotient K K a) =
      QuotientGroup.mk q₂.out := QuotientGroup.eq.mpr hmem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmk

private lemma doubleCoset_eq_of_mem {G : Type*} [Group G] (K : Subgroup G) {a b : G}
    (hb : b ∈ DoubleCoset.doubleCoset a (K : Set G) K) :
    DoubleCoset.doubleCoset a (K : Set G) K = DoubleCoset.doubleCoset b (K : Set G) K := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hdeq⟩ := DoubleCoset.mem_doubleCoset.mp hb
  ext x
  simp only [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨l₁, hl₁, l₂, hl₂, rfl⟩
    refine ⟨l₁ * k₁⁻¹, K.mul_mem hl₁ (K.inv_mem hk₁), k₂⁻¹ * l₂,
      K.mul_mem (K.inv_mem hk₂) hl₂, ?_⟩
    rw [hdeq]; group
  · rintro ⟨l₁, hl₁, l₂, hl₂, rfl⟩
    refine ⟨l₁ * k₁, K.mul_mem hl₁ hk₁, k₂ * l₂, K.mul_mem hk₂ hl₂, ?_⟩
    rw [hdeq]; group

/-- On a single double coset $K a K$, a $K$-bi-invariant function $\psi$ is integrable with exact
integral `[K a K : K] * μ.real K * ψ a`. -/
theorem doubleCoset_integral_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (μ : Measure G) [μ.IsMulLeftInvariant] (hμK : μ (K : Set G) ≠ ∞) {ψ : G → ℂ}
    (hbi : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ψ (k₁ * g * k₂) = ψ g) (a : G) :
    let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
      OpenSubgroup.isHeckeTriple_top K hK
    let D := HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨a, Submonoid.mem_top a⟩
    IntegrableOn ψ (DoubleCoset.doubleCoset a (K : Set G) K) μ ∧
      ∫ x in DoubleCoset.doubleCoset a (K : Set G) K, ψ x ∂μ =
        (D.degree : ℂ) * (μ.real (K : Set G) : ℂ) * ψ a := by
  classical
  have : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K hK
  intro _ D
  have hrep_mem : (D.rep : G) ∈ DoubleCoset.doubleCoset a (K : Set G) K := by
    simpa only [D, HeckeCoset.toSet_mk, ← OpenSubgroup.coe_toSubgroup] using
      HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K.toSubgroup) (H₂ := K.toSubgroup)
        ⟨a, Submonoid.mem_top a⟩
  have hdc_eq : DoubleCoset.doubleCoset a (K : Set G) K =
      DoubleCoset.doubleCoset (D.rep : G) (K : Set G) K :=
    doubleCoset_eq_of_mem K.toSubgroup hrep_mem
  have hψ_rep : ψ (D.rep : G) = ψ a := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hdeq⟩ := DoubleCoset.mem_doubleCoset.mp hrep_mem
    rw [hdeq]
    exact hbi k₁ hk₁ k₂ hk₂ a
  let L : DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup (D.rep : G) → Set G :=
    fun q ↦ ((q.out : G) * (D.rep : G)) • (K : Set G)
  have hcov : DoubleCoset.doubleCoset (D.rep : G) (K : Set G) K = ⋃ q, L q :=
    DoubleCoset.doubleCoset_eq_iUnion_leftCosets K.toSubgroup K.toSubgroup (D.rep : G)
  have hmeas : ∀ q, MeasurableSet (L q) := fun q ↦ (K.isOpen.smul _).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint L) :=
    doubleCoset_leftCosets_pairwiseDisjoint K.toSubgroup (D.rep : G)
  have hL_meas : ∀ q, μ (L q) = μ (K : Set G) := fun q ↦
    MeasureTheory.measure_smul μ ((q.out : G) * (D.rep : G)) (K : Set G)
  have hL_real : ∀ q, μ.real (L q) = μ.real (K : Set G) := fun q ↦ by
    simp only [Measure.real, hL_meas q]
  have hL_const : ∀ q, ∀ x ∈ L q, ψ x = ψ a := by
    rintro q x ⟨k, hk, rfl⟩
    change ψ ((q.out : G) * (D.rep : G) * k) = ψ a
    rw [hbi q.out q.out.2 k hk (D.rep : G), hψ_rep]
  have hL_intble : ∀ q, IntegrableOn ψ (L q) μ := fun q ↦
    (integrableOn_const (C := ψ a) (by rw [hL_meas q]; exact hμK)).congr_fun
      (fun x hx ↦ (hL_const q x hx).symm) (hmeas q)
  have hL_int : ∀ q, ∫ x in L q, ψ x ∂μ = (μ.real (K : Set G) : ℂ) * ψ a := fun q ↦ by
    rw [setIntegral_congr_fun (hmeas q) (hL_const q), setIntegral_const, hL_real q,
      Complex.real_smul]
  rw [hdc_eq, hcov]
  refine ⟨?_, ?_⟩
  · exact (integrableOn_finset_iUnion.mpr fun q _ ↦ hL_intble q).mono_set (fun x hx ↦ by
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_biUnion (Finset.mem_univ q) hq)
  · rw [integral_iUnion_fintype hmeas hdisj hL_intble,
      Finset.sum_congr rfl fun q _ ↦ hL_int q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      HeckeCoset.degree_eq_card_decompQuotient D]
    ring

/-- Norm integral on a single double coset $K a K$. -/
theorem doubleCoset_integral_norm_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] (hμK : μ (K : Set G) ≠ ∞)
    {ψ : G → ℂ} (hbi : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ψ (k₁ * g * k₂) = ψ g) (a : G) :
    let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
      OpenSubgroup.isHeckeTriple_top K hK
    let D := HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨a, Submonoid.mem_top a⟩
    IntegrableOn (fun x ↦ ‖ψ x‖) (DoubleCoset.doubleCoset a (K : Set G) K) μ ∧
      ∫ x in DoubleCoset.doubleCoset a (K : Set G) K, ‖ψ x‖ ∂μ =
        (D.degree : ℝ) * μ.real (K : Set G) * ‖ψ a‖ := by
  classical
  have : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K hK
  intro _ D
  have hrep_mem : (D.rep : G) ∈ DoubleCoset.doubleCoset a (K : Set G) K := by
    simpa only [D, HeckeCoset.toSet_mk, ← OpenSubgroup.coe_toSubgroup] using
      HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K.toSubgroup) (H₂ := K.toSubgroup)
        ⟨a, Submonoid.mem_top a⟩
  have hdc_eq : DoubleCoset.doubleCoset a (K : Set G) K =
      DoubleCoset.doubleCoset (D.rep : G) (K : Set G) K :=
    doubleCoset_eq_of_mem K.toSubgroup hrep_mem
  have hψ_rep : ψ (D.rep : G) = ψ a := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hdeq⟩ := DoubleCoset.mem_doubleCoset.mp hrep_mem
    rw [hdeq]
    exact hbi k₁ hk₁ k₂ hk₂ a
  let L : DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup (D.rep : G) → Set G :=
    fun q ↦ ((q.out : G) * (D.rep : G)) • (K : Set G)
  have hcov : DoubleCoset.doubleCoset (D.rep : G) (K : Set G) K = ⋃ q, L q :=
    DoubleCoset.doubleCoset_eq_iUnion_leftCosets K.toSubgroup K.toSubgroup (D.rep : G)
  have hmeas : ∀ q, MeasurableSet (L q) := fun q ↦ (K.isOpen.smul _).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint L) :=
    doubleCoset_leftCosets_pairwiseDisjoint K.toSubgroup (D.rep : G)
  have hL_meas : ∀ q, μ (L q) = μ (K : Set G) := fun q ↦
    MeasureTheory.measure_smul μ ((q.out : G) * (D.rep : G)) (K : Set G)
  have hL_real : ∀ q, μ.real (L q) = μ.real (K : Set G) := fun q ↦ by
    simp only [Measure.real, hL_meas q]
  have hL_const : ∀ q, ∀ x ∈ L q, ‖ψ x‖ = ‖ψ a‖ := by
    rintro q x ⟨k, hk, rfl⟩
    change ‖ψ ((q.out : G) * (D.rep : G) * k)‖ = ‖ψ a‖
    rw [hbi q.out q.out.2 k hk (D.rep : G), hψ_rep]
  have hL_intble : ∀ q, IntegrableOn (fun x ↦ ‖ψ x‖) (L q) μ := fun q ↦
    (integrableOn_const (C := ‖ψ a‖) (by rw [hL_meas q]; exact hμK)).congr_fun
      (fun x hx ↦ (hL_const q x hx).symm) (hmeas q)
  have hL_int : ∀ q, ∫ x in L q, ‖ψ x‖ ∂μ = μ.real (K : Set G) * ‖ψ a‖ := fun q ↦ by
    rw [setIntegral_congr_fun (hmeas q) (hL_const q), setIntegral_const, hL_real q, smul_eq_mul]
  rw [hdc_eq, hcov]
  refine ⟨?_, ?_⟩
  · exact (integrableOn_finset_iUnion.mpr fun q _ ↦ hL_intble q).mono_set (fun x hx ↦ by
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_biUnion (Finset.mem_univ q) hq)
  · rw [integral_iUnion_fintype hmeas hdisj hL_intble,
      Finset.sum_congr rfl fun q _ ↦ hL_int q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      HeckeCoset.degree_eq_card_decompQuotient D]
    ring

/-- **General $K$-bi-invariant double-coset Haar integration theorem**: given a countable
disjoint cover $G = \bigsqcup_{i \in \iota} K r_i K$ and a $K$-bi-invariant $\psi : G \to
\mathbb{C}$,
summability of `[K r_i K : K] * μ.real K * ‖ψ(r_i)‖` implies integrability of $\psi$ and
`HasSum (fun i ↦ [K r_i K : K] * μ.real K * ψ(r_i)) (∫ g, ψ g ∂μ)`. -/
theorem hasSum_integral_of_biinvariant_doubleCosets {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Countable ι]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμK : μ (K : Set G) ≠ ∞) {ψ : G → ℂ}
    (hbi : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ψ (k₁ * g * k₂) = ψ g) (rep : ι → G)
    (hcover : (⋃ i : ι, DoubleCoset.doubleCoset (rep i) (K : Set G) K) = Set.univ)
    (hdisj : Pairwise (Function.onFun Disjoint fun i : ι ↦
      DoubleCoset.doubleCoset (rep i) (K : Set G) K))
    (hsum :
      let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K hK
      Summable fun i : ι ↦
        ((HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨rep i, Submonoid.mem_top _⟩).degree : ℝ) *
          μ.real (K : Set G) * ‖ψ (rep i)‖) :
    let _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
      OpenSubgroup.isHeckeTriple_top K hK
    Integrable ψ μ ∧
      HasSum (fun i : ι ↦
        ((HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨rep i, Submonoid.mem_top _⟩).degree : ℂ) *
          (μ.real (K : Set G) : ℂ) * ψ (rep i))
        (∫ g : G, ψ g ∂μ) := by
  have : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K hK
  have hm : ∀ i : ι, MeasurableSet (DoubleCoset.doubleCoset (rep i) (K : Set G) K) := fun i ↦ by
    let D := HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨rep i, Submonoid.mem_top (rep i)⟩
    have hrep_mem : (D.rep : G) ∈ DoubleCoset.doubleCoset (rep i) (K : Set G) K := by
      simpa only [D, HeckeCoset.toSet_mk, ← OpenSubgroup.coe_toSubgroup] using
        HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K.toSubgroup) (H₂ := K.toSubgroup)
          ⟨rep i, Submonoid.mem_top (rep i)⟩
    have hdc_eq : DoubleCoset.doubleCoset (rep i) (K : Set G) K =
        DoubleCoset.doubleCoset (D.rep : G) (K.toSubgroup : Set G) K.toSubgroup :=
      doubleCoset_eq_of_mem K.toSubgroup hrep_mem
    rw [hdc_eq, DoubleCoset.doubleCoset_eq_iUnion_leftCosets K.toSubgroup K.toSubgroup (D.rep : G)]
    exact MeasurableSet.iUnion fun q ↦ (K.isOpen.smul _).measurableSet
  have hpiece : ∀ i : ι,
      IntegrableOn ψ (DoubleCoset.doubleCoset (rep i) (K : Set G) K) μ ∧
      ∫ x in DoubleCoset.doubleCoset (rep i) (K : Set G) K, ψ x ∂μ =
        ((HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨rep i, Submonoid.mem_top _⟩).degree : ℂ) *
          (μ.real (K : Set G) : ℂ) * ψ (rep i) :=
    fun i ↦ doubleCoset_integral_eq K hK μ hμK hbi (rep i)
  have hnorm_sum : Summable fun i : ι ↦
      ∫ x in DoubleCoset.doubleCoset (rep i) (K : Set G) K, ‖ψ x‖ ∂μ := by
    refine hsum.congr fun i ↦ ?_
    exact (doubleCoset_integral_norm_eq K hK μ hμK hbi (rep i)).2.symm
  have hint_univ : IntegrableOn ψ Set.univ μ := by
    rw [← hcover]
    exact integrableOn_iUnion_of_summable_integral_norm (fun i ↦ (hpiece i).1) hnorm_sum
  have hint : Integrable ψ μ := integrableOn_univ.mp hint_univ
  refine ⟨hint, ?_⟩
  have hhas := hasSum_integral_iUnion hm hdisj (by rwa [hcover])
  rw [hcover, setIntegral_univ] at hhas
  exact hhas.congr_fun fun i ↦ (hpiece i).2.symm

end DoubleCosetHaarIntegration

/-! ### Section 2: Split $\mathrm{GL}_1(F)$ and $U(H_1^{\mathrm{split}})$ Local Zeta Integral -/

section SplitGL1LocalZeta

open Matrix.GeneralLinearGroup

/-- Every element of $\mathrm{GL}_1(F)$ lies in the double coset $K_1 \mathrm{diag}(\pi_F^m) K_1$
for a unique integer $m \in \mathbb{Z}$. -/
theorem gl1_cartan_cover {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    (⋃ m : ℤ, DoubleCoset.doubleCoset
        (cartanDiag π (Multiplicative.ofAdd ![m]))
        (integralSubgroup (Fin 1) 𝒪[F] : Set (GL (Fin 1) F))
        (integralSubgroup (Fin 1) 𝒪[F])) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let g₀ : Fˣ := Units.mk0 (g.val 0 0) (by
    intro h
    have h1 := congrFun (congrFun g.mul_inv 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, ↓reduceIte] at h1
    rw [h, zero_mul] at h1
    exact zero_ne_one h1)
  let m : ℤ := Multiplicative.toAdd (TauCeti.normalizedValuation F g₀)
  refine ⟨m, ?_⟩
  let u₀ : Fˣ := g₀ * π ^ (-m)
  have hu₀_val : TauCeti.normalizedValuation F u₀ = 1 := by
    rw [map_mul,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π).mp hπ),
      show TauCeti.normalizedValuation F g₀ = Multiplicative.ofAdd m from (ofAdd_toAdd _).symm,
      ← ofAdd_add, add_neg_cancel, ofAdd_zero]
  have hu₀_mem : (u₀ : F) ∈ 𝒪[F] ∧ ((u₀⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    have hv1 : valuation F (u₀ : F) = 1 :=
      (TauCeti.normalizedValuation_eq_one_iff u₀).mp hu₀_val
    exact ⟨by rw [Valuation.mem_integer_iff]; exact hv1.le,
      by rw [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀, hv1, inv_one]⟩
  let ku : GL (Fin 1) F :=
    { val := Matrix.diagonal ![((u₀ : F))]
      inv := Matrix.diagonal ![((u₀⁻¹ : Fˣ) : F)]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i; fin_cases j; simp [Units.val_inv_eq_inv_val]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i; fin_cases j; simp [Units.val_inv_eq_inv_val] }
  have hku : ku ∈ integralSubgroup (Fin 1) 𝒪[F] := by
    rw [mem_integralSubgroup_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> fin_cases i <;> fin_cases j
    · exact hu₀_mem.1
    · exact hu₀_mem.2
  refine DoubleCoset.mem_doubleCoset.mpr ⟨ku, hku, 1, (integralSubgroup _ _).one_mem, ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_one, Matrix.mul_one]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
  dsimp only [ku]
  rw [coe_cartanDiag]
  simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, toAdd_ofAdd]
  dsimp [u₀, g₀]
  rw [Units.val_zpow_eq_zpow_val, _root_.zpow_neg, mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero m (Units.ne_zero π)), mul_one]

/-- Pairwise disjointness of $\mathrm{GL}_1(F)$ double cosets $K_1 \mathrm{diag}(\pi_F^m) K_1$. -/
theorem gl1_cartan_disjoint {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    Pairwise (Function.onFun Disjoint fun m : ℤ ↦ DoubleCoset.doubleCoset
      (cartanDiag π (Multiplicative.ofAdd ![m]))
      (integralSubgroup (Fin 1) 𝒪[F] : Set (GL (Fin 1) F))
      (integralSubgroup (Fin 1) 𝒪[F])) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x h₁ h₂
  obtain ⟨k₁, hk₁, k₂, hk₂, hx₁⟩ := DoubleCoset.mem_doubleCoset.mp h₁
  obtain ⟨l₁, hl₁, l₂, hl₂, hx₂⟩ := DoubleCoset.mem_doubleCoset.mp h₂
  have heq := congrFun (congrFun (congrArg (fun u : GL (Fin 1) F ↦ u.val)
    (hx₁.symm.trans hx₂)) 0) 0
  simp only [SetLike.mem_coe, mem_integralSubgroup_iff] at hk₁ hk₂ hl₁ hl₂
  have hgl_ne : ∀ k : GL (Fin 1) F, k.val 0 0 ≠ 0 := fun k h ↦ by
    have hmul := congrFun (congrFun k.mul_inv 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, ↓reduceIte] at hmul
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  have hunit_val : ∀ k : GL (Fin 1) F, (∀ i j, k.val i j ∈ 𝒪[F]) →
      (∀ i j, (k⁻¹).val i j ∈ 𝒪[F]) →
      TauCeti.normalizedValuation F (Units.mk0 (k.val 0 0) (hgl_ne k)) = 1 := by
    intro k hk_int hkinv_int
    let uk : Fˣ := Units.mk0 (k.val 0 0) (hgl_ne k)
    have hinv_eq : ((uk⁻¹ : Fˣ) : F) = (k⁻¹).val 0 0 := by
      have hmul := congrFun (congrFun k.mul_inv 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, ↓reduceIte] at hmul
      apply mul_left_cancel₀ (Units.ne_zero uk)
      rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero uk)]
      exact hmul.symm
    let uO : 𝒪[F]ˣ :=
      { val := ⟨(uk : F), hk_int 0 0⟩
        inv := ⟨((uk⁻¹ : Fˣ) : F), hinv_eq ▸ hkinv_int 0 0⟩
        val_inv := Subtype.ext (by
          change (uk : F) * ((uk⁻¹ : Fˣ) : F) = 1
          rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero uk)])
        inv_val := Subtype.ext (by
          change ((uk⁻¹ : Fˣ) : F) * (uk : F) = 1
          rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero uk)]) }
    exact (TauCeti.normalizedValuation_eq_one_iff uk).mpr
      ((Valuation.integer.integers (valuation F)).one_of_isUnit uO.isUnit)
  have hk₁_v := hunit_val k₁ hk₁.1 hk₁.2
  have hk₂_v := hunit_val k₂ hk₂.1 hk₂.2
  have hl₁_v := hunit_val l₁ hl₁.1 hl₁.2
  have hl₂_v := hunit_val l₂ hl₂.1 hl₂.2
  let uk₁ : Fˣ := Units.mk0 (k₁.val 0 0) (hgl_ne k₁)
  let uk₂ : Fˣ := Units.mk0 (k₂.val 0 0) (hgl_ne k₂)
  let ul₁ : Fˣ := Units.mk0 (l₁.val 0 0) (hgl_ne l₁)
  let ul₂ : Fˣ := Units.mk0 (l₂.val 0 0) (hgl_ne l₂)
  have hu_eq : uk₁ * π ^ m₁ * uk₂ = ul₁ * π ^ m₂ * ul₂ := Units.ext <| by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    simpa [uk₁, uk₂, ul₁, ul₂, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one,
      coe_cartanDiag, toAdd_ofAdd] using heq
  have hv_eq := congrArg (TauCeti.normalizedValuation F) hu_eq
  rw [map_mul, map_mul, map_mul, map_mul, hk₁_v, hk₂_v, hl₁_v, hl₂_v, one_mul, mul_one,
    one_mul, mul_one,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π).mp hπ),
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π).mp hπ)] at hv_eq
  exact hne (Multiplicative.ofAdd.injective hv_eq)

private lemma cpow_natCast_mul_eq_pow {q : ℂ} (hq : q ≠ 0) (z : ℂ) (k : ℕ) :
    q ^ ((k : ℂ) * z) = (q ^ z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.cpow_add _ _ hq, ih, pow_succ]

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => Int.negSucc k
  invFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv x := by rcases x with k | k <;> rfl
  right_inv m := by cases m <;> rfl

/-- **Exact split $\mathrm{GL}_1(F) \simeq U(H_1^{\mathrm{split}})$ local doubling zeta
integral**: for unramified Siegel character $(\alpha_1, \alpha_2) \in (\mathbb{C}^\times)^2$,
unramified spherical representation $(\rho, v, \varphi)$ of $U(H_1^{\mathrm{split}})$ with
Satake parameter $\beta \in \mathbb{C}^\times$, and Haar measure $\mu$ on $\mathrm{GL}_1(F)$,
when $\|\alpha_1 \beta q_F^{-(s+1/2)}\| < 1$ and $\|\alpha_2 \beta^{-1} q_F^{-(s+1/2)}\| < 1$,
$$Z_{\mathrm{split}}(s, f_s^0, \Phi_\pi) = \mu(K_1) \,
\frac{1 - \alpha_1 \alpha_2 q_F^{-(2s+1)}}
{(1 - \alpha_1 \beta q_F^{-(s+1/2)})(1 - \alpha_2 \beta^{-1} q_F^{-(s+1/2)})}.$$ -/
theorem splitGL1_localZeta_eval {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]
    (μ : Measure (GL (Fin 1) F)) [μ.IsMulLeftInvariant]
    (hμK : μ (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) ≠ ∞)
    (ρ : Representation ℂ (U (splitUnitaryForm 1 F).val) V)
    (v : invariants ((ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (φ : invariants ((Representation.smoothDual
      (ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom)).comp
      (integralOpenSubgroup F 1).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (β : ℂˣ)
    (heig :
      let K₁ := integralOpenSubgroup F 1
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ (isCompact_integralOpenSubgroup F 1)
      let π₁ : GL (Fin 1) F := cartanDiag π (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          (β : ℂ) • v)
    (α₁ α₂ : ℂˣ) (s : ℂ)
    (hA : ‖(α₁ : ℂ) * (β : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1)
    (hB : ‖(α₂ : ℂ) * (β : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))‖ < 1) :
    let f₀ := sphericalSiegelSection (unitaryGroupNN 1 (SwapProd F))
      (siegelParabolic 1 (SwapProd F)) (splitSiegelCompact 1 F) exists_split_siegel_iwasawa
      (splitSiegelChar 1 F α₁ α₂) (splitSiegelModulus 1 F) 1 s (splitSiegelPK_trivial α₁ α₂ s)
    let ι₁ (g : U (splitUnitaryForm 1 F).val) :=
      cayleyDoublingEmbed (splitUnitaryForm 1 F) (conjTranspose_splitUnitaryForm 1 F)
        (splitTraceOne F) (splitTraceOne_add_star F) (g, 1)
    let Z (g : GL (Fin 1) F) : ℂ :=
      f₀ (ι₁ ((splitUnitaryEquivGL 1 F).symm g)) *
        (φ.1 : Module.Dual ℂ V) (ρ ((splitUnitaryEquivGL 1 F).symm g) v.1)
    Integrable Z μ ∧
      ∫ g : GL (Fin 1) F, Z g ∂μ =
        (μ.real (integralOpenSubgroup F 1 : Set (GL (Fin 1) F)) : ℂ) *
          ((1 - (α₁ : ℂ) * (α₂ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) /
            ((1 - (α₁ : ℂ) * (β : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))) *
              (1 - (α₂ : ℂ) * (β : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2))))) := by
  intro f₀ ι₁ Z
  let K₁ := integralOpenSubgroup F 1
  have hK₁ : IsCompact (K₁ : Set (GL (Fin 1) F)) := isCompact_integralOpenSubgroup F 1
  have hK₁_sub : (K₁ : Set (GL (Fin 1) F)) =
      (integralSubgroup (Fin 1) 𝒪[F] : Set (GL (Fin 1) F)) := by
    rw [← OpenSubgroup.coe_toSubgroup, integralOpenSubgroup_toSubgroup]
  have hbi : ∀ k₁ ∈ K₁, ∀ k₂ ∈ K₁, ∀ g : GL (Fin 1) F,
      Z (k₁ * g * k₂) = Z g := by
    intro k₁ hk₁ k₂ hk₂ g
    dsimp only [Z]
    have hk₁_split : (splitUnitaryEquivGL 1 F).symm k₁ ∈ splitUnitaryCompact 1 F := by
      rw [mem_splitUnitaryCompact_iff_equiv, MulEquiv.apply_symm_apply]
      exact (mem_integralOpenSubgroup_iff 1 k₁).mp hk₁
    have hk₂_split : (splitUnitaryEquivGL 1 F).symm k₂ ∈ splitUnitaryCompact 1 F := by
      rw [mem_splitUnitaryCompact_iff_equiv, MulEquiv.apply_symm_apply]
      exact (mem_integralOpenSubgroup_iff 1 k₂).mp hk₂
    have hf_bi : f₀ (ι₁ ((splitUnitaryEquivGL 1 F).symm (k₁ * g * k₂))) =
        f₀ (ι₁ ((splitUnitaryEquivGL 1 F).symm g)) := by
      rw [map_mul, map_mul]
      exact sphericalSiegelSection_doubling_biinvariant (splitUnitaryForm 1 F)
        (conjTranspose_splitUnitaryForm 1 F) (splitTraceOne F) (splitTraceOne_add_star F)
        (splitUnitaryCompact 1 F) (splitSiegelCompact 1 F)
        (fun a ha b hb ↦ cayleyDoublingEmbed_split_mem_compact ha hb)
        (splitSiegelChar 1 F α₁ α₂) (splitSiegelModulus 1 F) s (splitSiegelPK_trivial α₁ α₂ s)
        (sphericalSiegelSection_mem _ _ _ _ _ _ _ _ _)
        (fun x y ↦ sphericalSiegelSection_mul_right _ _ _ _ _ _ _ _ _ x y)
        hk₁_split hk₂_split ((splitUnitaryEquivGL 1 F).symm g)
    have hmc_bi : (φ.1 : Module.Dual ℂ V)
          (ρ ((splitUnitaryEquivGL 1 F).symm (k₁ * g * k₂)) v.1) =
        (φ.1 : Module.Dual ℂ V) (ρ ((splitUnitaryEquivGL 1 F).symm g) v.1) := by
      let ρ' := ρ.comp (splitUnitaryEquivGL 1 F).symm.toMonoidHom
      change smoothMatrixCoeff ρ' v.1 φ.1 (k₁ * g * k₂) = smoothMatrixCoeff ρ' v.1 φ.1 g
      exact smoothMatrixCoeff_mul_mul_of_mem_invariants v.2 φ.2 hk₂ hk₁ g
    rw [hf_bi, hmc_bi]
  let rep : ℤ → GL (Fin 1) F := fun m ↦ cartanDiag π (Multiplicative.ofAdd ![m])
  have hcover : (⋃ m : ℤ, DoubleCoset.doubleCoset (rep m) (K₁ : Set (GL (Fin 1) F)) K₁) =
      Set.univ := by
    simpa [hK₁_sub] using gl1_cartan_cover hπ
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ ↦
      DoubleCoset.doubleCoset (rep m) (K₁ : Set (GL (Fin 1) F)) K₁) := by
    simpa [hK₁_sub] using gl1_cartan_disjoint hπ
  have hdeg1 : ∀ m : ℤ,
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ hK₁
      (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨rep m, Submonoid.mem_top _⟩).degree = 1 :=
    fun m ↦ by
      simpa [K₁, integralOpenSubgroup_toSubgroup] using gl1_doubleCoset_degree_eq_one (rep m)
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  let A : ℂ := (α₁ : ℂ) * (β : ℂ) * q ^ (-(s + 1 / 2))
  let B : ℂ := (α₂ : ℂ) * (β : ℂ)⁻¹ * q ^ (-(s + 1 / 2))
  have hZ_nat : ∀ k : ℕ, Z (rep (k : ℤ)) = A ^ k := fun k ↦ by
    dsimp only [Z, rep, f₀, ι₁]
    have h1 := sphericalSiegelSection_split_cartanDiag (n := 1) (F := F) α₁ α₂ s hπ
      (Multiplicative.ofAdd ![(k : ℤ)])
    have h2 := splitU1_sphericalMatrixCoeff_eq_zpow ρ v φ hφ1 β heig (k : ℤ)
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, toAdd_ofAdd, Nat.cast_one] at h1
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.abs_natCast, Int.cast_natCast] at h1
    rw [h1, h2]
    have hq_pow : q ^ (-((k : ℂ) * (s + 1 / 2))) = (q ^ (-(s + 1 / 2))) ^ k := by
      rw [← mul_neg]; exact cpow_natCast_mul_eq_pow hq_ne _ k
    have hnorm1 : (α₁ : ℂ) ^ (k : ℤ) * q ^ (-(k : ℂ) * (s + 1 / 2)) * (β : ℂ) ^ (k : ℤ) =
        ((α₁ : ℂ) * (β : ℂ) * q ^ (-(s + 1 / 2))) ^ k := by
      rw [zpow_natCast, zpow_natCast, neg_mul, hq_pow]; ring
    dsimp only [A]
    exact hnorm1
  have hZ_neg : ∀ k : ℕ, Z (rep (Int.negSucc k)) = B ^ (k + 1) := fun k ↦ by
    dsimp only [Z, rep, f₀, ι₁]
    have hneg_eq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hneg_eq]
    have h1 := sphericalSiegelSection_split_cartanDiag (n := 1) (F := F) α₁ α₂ s hπ
      (Multiplicative.ofAdd ![-((k + 1 : ℕ) : ℤ)])
    have h2 := splitU1_sphericalMatrixCoeff_eq_zpow ρ v φ hφ1 β heig (-((k + 1 : ℕ) : ℤ))
    have hneg_not_nonneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, toAdd_ofAdd, Nat.cast_one] at h1
    simp only [hneg_not_nonneg, ↓reduceIte, neg_neg, abs_neg, Int.abs_natCast,
      Int.cast_natCast] at h1
    have hq_pow : q ^ (-(((k + 1 : ℕ) : ℂ)) * (s + 1 / 2)) = (q ^ (-(s + 1 / 2))) ^ (k + 1) := by
      rw [neg_mul, ← mul_neg]; exact cpow_natCast_mul_eq_pow hq_ne _ (k + 1)
    have hnorm2 : (α₂ : ℂ) ^ ((k + 1 : ℕ) : ℤ) * q ^ (-(((k + 1 : ℕ) : ℂ)) * (s + 1 / 2)) *
          (β : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) =
        ((α₂ : ℂ) * (β : ℂ)⁻¹ * q ^ (-(s + 1 / 2))) ^ (k + 1) := by
      rw [zpow_natCast, _root_.zpow_neg, zpow_natCast, ← inv_pow, hq_pow]; ring
    dsimp only [B]
    rw [show (Nat.card 𝓀[F] : ℂ) = q from rfl] at h1
    rw [h1, h2]
    exact hnorm2
  have hhas_nat : HasSum (fun k : ℕ ↦ Z (rep (k : ℤ))) (1 - A)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hA).congr_fun fun k ↦ hZ_nat k
  have hhas_neg : HasSum (fun k : ℕ ↦ Z (rep (Int.negSucc k))) (B * (1 - B)⁻¹) := by
    have h := (hasSum_geometric_of_norm_lt_one hB).mul_left B
    refine h.congr_fun fun k ↦ ?_
    rw [hZ_neg k, pow_succ']
  have hhas_sum : HasSum (fun x : ℕ ⊕ ℕ ↦ Z (rep (natSumNatEquivInt x)))
      ((1 - A)⁻¹ + B * (1 - B)⁻¹) := hhas_nat.sum hhas_neg
  have hhas_int : HasSum (fun m : ℤ ↦ Z (rep m)) ((1 - A)⁻¹ + B * (1 - B)⁻¹) :=
    (natSumNatEquivInt.hasSum_iff).mp hhas_sum
  have hsum_norm_nat : Summable fun k : ℕ ↦ ‖Z (rep (k : ℤ))‖ := by
    have h := summable_geometric_of_lt_one (norm_nonneg A) hA
    exact h.congr fun k ↦ by rw [hZ_nat k, norm_pow]
  have hsum_norm_neg : Summable fun k : ℕ ↦ ‖Z (rep (Int.negSucc k))‖ := by
    have h := (summable_geometric_of_lt_one (norm_nonneg B) hB).mul_left ‖B‖
    exact h.congr fun k ↦ by rw [hZ_neg k, norm_pow, pow_succ', mul_comm]
  have hsum_norm_int : Summable fun m : ℤ ↦ ‖Z (rep m)‖ :=
    (natSumNatEquivInt.summable_iff).mp (hsum_norm_nat.hasSum.sum hsum_norm_neg.hasSum).summable
  let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) F)) K₁.toSubgroup K₁.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K₁ hK₁
  have hsum_deg_norm : Summable fun m : ℤ ↦
      ((HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨rep m, Submonoid.mem_top _⟩).degree : ℝ) *
        μ.real (K₁ : Set (GL (Fin 1) F)) * ‖Z (rep m)‖ := by
    have h := hsum_norm_int.mul_left (μ.real (K₁ : Set (GL (Fin 1) F)))
    refine h.congr fun m ↦ ?_
    rw [hdeg1 m, Nat.cast_one, one_mul]
  obtain ⟨hint, hhas_int_Z⟩ :=
    hasSum_integral_of_biinvariant_doubleCosets K₁ hK₁ μ hμK hbi rep hcover hdisj hsum_deg_norm
  have hhas_scaled : HasSum (fun m : ℤ ↦
      (μ.real (K₁ : Set (GL (Fin 1) F)) : ℂ) * Z (rep m))
      ((μ.real (K₁ : Set (GL (Fin 1) F)) : ℂ) * ((1 - A)⁻¹ + B * (1 - B)⁻¹)) :=
    hhas_int.mul_left _
  have hhas_eq : HasSum (fun m : ℤ ↦ (μ.real (K₁ : Set (GL (Fin 1) F)) : ℂ) * Z (rep m))
      (∫ g : GL (Fin 1) F, Z g ∂μ) :=
    hhas_int_Z.congr_fun fun m ↦ by rw [hdeg1 m, Nat.cast_one, one_mul]
  have hint_eq := hhas_eq.unique hhas_scaled
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  congr 1
  have hA1 : 1 - A ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖A‖ = 1 := by rw [← h, norm_one]
    linarith
  have hB1 : 1 - B ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖B‖ = 1 := by rw [← h, norm_one]
    linarith
  have hAB : A * B = (α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1)) := by
    have hqq : q ^ (-(s + 1 / 2)) * q ^ (-(s + 1 / 2)) = q ^ (-(2 * s + 1)) := by
      rw [← Complex.cpow_add _ _ hq_ne]
      congr 1; ring
    have hβ : (β : ℂ) * (β : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero β)
    calc A * B = ((α₁ : ℂ) * (α₂ : ℂ)) * ((β : ℂ) * (β : ℂ)⁻¹) *
            (q ^ (-(s + 1 / 2)) * q ^ (-(s + 1 / 2))) := by
          dsimp [A, B]; ring
      _ = (α₁ : ℂ) * (α₂ : ℂ) * q ^ (-(2 * s + 1)) := by rw [hβ, mul_one, hqq]
  rw [← hAB]
  change (1 - A)⁻¹ + B * (1 - B)⁻¹ = (1 - A * B) / ((1 - A) * (1 - B))
  field_simp
  ring

end SplitGL1LocalZeta

/-! ### Section 3: Inert $U(1, 1)(E/F)$ Local Doubling Zeta Integral -/

section InertU11LocalZeta

/-- **Abstract inert $U(1, 1)(E/F)$ local doubling zeta integral** (valid for ALL
$\alpha \in \mathbb{C}^\times$, including $\alpha = \pm 1$, and all residue characteristics
including $2$): for any representation `(ρ, v, φ)` of `U(J₂)` with `φ v = 1` and the
unramified principal-series spherical Hecke eigenvalues at `g_k` ($k \ge 1$), when
`‖χ₀ α q_F^(-(2s+1))‖ < 1` and `‖χ₀ α⁻¹ q_F^(-(2s+1))‖ < 1`,
$$Z_{\mathrm{inert}}(s, f_s^0, \Phi) = \mu(K_2) \,
\frac{(1 + \chi_0 q_F^{-(2s+1)})(1 - \chi_0 q_F^{-(2s+2)})}
{(1 - \chi_0 \alpha q_F^{-(2s+1)})(1 - \chi_0 \alpha^{-1} q_F^{-(2s+1)})}.$$ -/
theorem inertU11_localZeta_eval_of_eigen {F E V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
    [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
    (hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
    (ρ : Representation ℂ (U (canonicalInertSkewForm 2 E 1).val) V)
    (v : invariants (ρ.comp (inertU11OpenCompact E).toSubgroup.subtype))
    (φ : invariants (ρ.smoothDual.comp (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : ℂˣ)
    (heig : ∀ k : ℕ, 1 ≤ k →
      let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val))
          (inertU11OpenCompact E).toSubgroup (inertU11OpenCompact E).toSubgroup :=
        OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E)
          (isCompact_inertU11OpenCompact σ hstar)
      let D := HeckeCoset.mk (inertU11OpenCompact E).toSubgroup
        (inertU11OpenCompact E).toSubgroup
        ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩
      HeckeCosetModule.single ℂ D 1 • v =
        ((Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
          ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
            ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) • v)
    (χ₀ : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    let hH : (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val :=
      canonicalInertSkewForm_even_conjTranspose (by decide) 1
    let f₀ := sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E)
      (inertSiegelCompact 2 E) (exists_inert_siegel_iwasawa σ hσ hstar 2)
      (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s)
    let ι₂ (g : U (canonicalInertSkewForm 2 E 1).val) :=
      cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ (g, 1)
    let Z (g : U (canonicalInertSkewForm 2 E 1).val) : ℂ :=
      f₀ (ι₂ g) * (φ.1 : Module.Dual ℂ V) (ρ g v.1)
    Integrable Z μ ∧
      ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
        (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
          (((1 + (χ₀ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) *
            (1 - (χ₀ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 2)))) /
           ((1 - (χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) *
            (1 - (χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))))) := by
  intro hH f₀ ι₂ Z
  let K₂ := inertU11OpenCompact E
  have hK₂ : IsCompact (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)) :=
    isCompact_inertU11OpenCompact σ hstar
  have hK₂_sub : (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)) =
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
        Set (U (canonicalInertSkewForm 2 E 1).val)) := by
    rw [← OpenSubgroup.coe_toSubgroup, inertU11OpenCompact_toSubgroup]
  have hstar_mem : ∀ z : E, z ∈ 𝒪[E] → star z ∈ 𝒪[E] := fun z hz ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hz
  have hHint : canonicalInertSkewForm 2 E 1 ∈ GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[E] :=
    canonicalInertSkewForm_mem_integral (𝒪[E]).one_mem (𝒪[E]).one_mem
  have hbi : ∀ k₁ ∈ K₂, ∀ k₂ ∈ K₂, ∀ g : U (canonicalInertSkewForm 2 E 1).val,
      Z (k₁ * g * k₂) = Z g := fun k₁ hk₁ k₂ hk₂ g ↦ by
    dsimp only [Z]
    have hk₁' : k₁ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := by
      rwa [← SetLike.mem_coe, ← OpenSubgroup.coe_toSubgroup, inertU11OpenCompact_toSubgroup] at hk₁
    have hk₂' : k₂ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := by
      rwa [← SetLike.mem_coe, ← OpenSubgroup.coe_toSubgroup, inertU11OpenCompact_toSubgroup] at hk₂
    have hf_bi : f₀ (ι₂ (k₁ * g * k₂)) = f₀ (ι₂ g) :=
      sphericalSiegelSection_doubling_biinvariant (canonicalInertSkewForm 2 E 1) hH (δ : E)
        hδ (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) (inertSiegelCompact 2 E)
        (fun a ha b hb ↦ cayleyDoublingEmbed_inert_mem_compact hH hHint hδ hstar_mem ha hb)
        (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) s (inertSiegelPK_trivial χ₀ s)
        (sphericalSiegelSection_mem _ _ _ _ _ _ _ _ _)
        (fun x y ↦ sphericalSiegelSection_mul_right _ _ _ _ _ _ _ _ _ x y)
        hk₁' hk₂' g
    have hmc_bi : (φ.1 : Module.Dual ℂ V) (ρ (k₁ * g * k₂) v.1) =
        (φ.1 : Module.Dual ℂ V) (ρ g v.1) := by
      change smoothMatrixCoeff ρ v.1 φ.1 (k₁ * g * k₂) = smoothMatrixCoeff ρ v.1 φ.1 g
      exact smoothMatrixCoeff_mul_mul_of_mem_invariants v.2 φ.2 hk₂ hk₁ g
    rw [hf_bi, hmc_bi]
  let rep : ℕ → U (canonicalInertSkewForm 2 E 1).val := fun k ↦
    inertU11CartanDiag σ hstar π (k : ℤ)
  have hcover : (⋃ k : ℕ, DoubleCoset.doubleCoset (rep k) (K₂ : Set _) K₂) = Set.univ := by
    simpa [hK₂_sub] using inertU11_cartan_cover σ hσ hstar hπ
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      DoubleCoset.doubleCoset (rep k) (K₂ : Set _) K₂) := by
    simpa [hK₂_sub] using inertU11_cartan_disjoint σ hstar hπ
  let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val))
      K₂.toSubgroup K₂.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K₂ hK₂
  let deg (k : ℕ) : ℕ :=
    (HeckeCoset.mk K₂.toSubgroup K₂.toSubgroup ⟨rep k, Submonoid.mem_top _⟩).degree
  have hdeg_val : ∀ k : ℕ, deg k =
      if k = 0 then 1 else (Nat.card 𝓀[F] + 1) * Nat.card 𝓀[F] ^ (2 * k - 1) := fun k ↦ by
    simpa [deg, K₂, inertU11OpenCompact_toSubgroup] using
      inertU11_doubleCoset_degree σ hσ hstar hπ k
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  let X : ℂ := (χ₀ : ℂ) * q ^ (-(2 * s + 1))
  have hX_pos' : ‖X * (α : ℂ)‖ < 1 := by
    have h : X * (α : ℂ) = (χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) := by
      dsimp [X, q]; ring
    rw [h]; exact hX_pos
  have hX_neg' : ‖X * (α : ℂ)⁻¹‖ < 1 := by
    have h : X * (α : ℂ)⁻¹ = (χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1)) := by
      dsimp [X, q]; ring
    rw [h]; exact hX_neg
  have hX_norm : ‖X‖ < 1 := by
    have hsq : ‖X‖ ^ 2 < 1 := by
      have hprod : X * (α : ℂ) * (X * (α : ℂ)⁻¹) = X ^ 2 := by
        calc X * (α : ℂ) * (X * (α : ℂ)⁻¹)
            = X ^ 2 * ((α : ℂ) * (α : ℂ)⁻¹) := by ring
          _ = X ^ 2 * 1 := by rw [mul_inv_cancel₀ (Units.ne_zero α)]
          _ = X ^ 2 := mul_one _
      calc ‖X‖ ^ 2 = ‖X ^ 2‖ := (norm_pow X 2).symm
        _ = ‖X * (α : ℂ)‖ * ‖X * (α : ℂ)⁻¹‖ := by rw [← hprod, norm_mul]
        _ < 1 * 1 := mul_lt_mul'' hX_pos' hX_neg' (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    nlinarith [norm_nonneg X]
  have hf_val : ∀ k : ℕ, f₀ (ι₂ (rep k)) =
      (χ₀ : ℂ) ^ (k : ℤ) * q ^ (-(2 * (k : ℂ) * (s + 1))) := fun k ↦
    sphericalSiegelSection_inert_u11_cartan σ hσ hstar χ₀ s hπ k δ hδ
  have hpowX : ∀ k : ℕ, q ^ (k : ℤ) * f₀ (ι₂ (rep k)) = X ^ k := fun k ↦ by
    rw [hf_val k]
    have hq_add : q ^ (k : ℤ) * q ^ (-(2 * (k : ℂ) * (s + 1))) =
        q ^ ((k : ℂ) * (-(2 * s + 1))) := by
      rw [zpow_natCast, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq_ne]
      congr 1; ring
    calc q ^ (k : ℤ) * ((χ₀ : ℂ) ^ (k : ℤ) * q ^ (-(2 * (k : ℂ) * (s + 1))))
        = (χ₀ : ℂ) ^ k * (q ^ (k : ℤ) * q ^ (-(2 * (k : ℂ) * (s + 1)))) := by
          rw [zpow_natCast, zpow_natCast]; ring
      _ = (χ₀ : ℂ) ^ k * (q ^ (-(2 * s + 1))) ^ k := by
          rw [hq_add, cpow_natCast_mul_eq_pow hq_ne]
      _ = X ^ k := by dsimp [X]; ring
  have hpowX_prev : ∀ {k : ℕ}, 1 ≤ k → q ^ ((k : ℤ) - 1) * f₀ (ι₂ (rep k)) = q⁻¹ * X ^ k := by
    intro k hk
    have hq1 : q ^ (k : ℤ) = q * q ^ ((k : ℤ) - 1) := by
      rw [← zpow_one_add₀ hq_ne]; congr 1; omega
    calc q ^ ((k : ℤ) - 1) * f₀ (ι₂ (rep k))
        = q⁻¹ * (q * q ^ ((k : ℤ) - 1) * f₀ (ι₂ (rep k))) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
      _ = q⁻¹ * (q ^ (k : ℤ) * f₀ (ι₂ (rep k))) := by rw [← hq1]
      _ = q⁻¹ * X ^ k := by rw [hpowX k]
  let T (k : ℕ) : ℂ := (deg k : ℂ) * Z (rep k)
  have hT0 : T 0 = 1 := by
    dsimp only [T, Z, rep]
    have hrep0 : inertU11CartanDiag σ hstar π ((0 : ℕ) : ℤ) = 1 := by
      apply Subtype.ext; apply Units.ext
      rw [inertU11CartanDiag_coe]; ext i j
      rcases fin2_cases' i with rfl | rfl <;> rcases fin2_cases' j with rfl | rfl <;> simp
    have hd0 : deg 0 = 1 := by rw [hdeg_val 0]; simp
    have hf0 : f₀ (ι₂ 1) = 1 := by
      have h0 := hf_val 0
      dsimp only [rep] at h0
      rw [hrep0] at h0
      simpa using h0
    have hmc0 : (φ.1 : Module.Dual ℂ V) (ρ 1 v.1) = 1 := by
      rw [map_one, one_apply_eq_self, hφ1]
    rw [hrep0, hd0, hf0, hmc0, Nat.cast_one, mul_one, mul_one]
  let target : ℂ :=
    ((1 + X) * (1 - q⁻¹ * X)) / ((1 - X * (α : ℂ)) * (1 - X * (α : ℂ)⁻¹))
  have hsum_T : Summable (fun k : ℕ ↦ ‖T k‖) ∧ HasSum T target := by
    by_cases hα : (α : ℂ) = 1
    · let S₀ (k : ℕ) : ℂ := (1 + q⁻¹) * X ^ k + 2 * (1 - q⁻¹) * ((k : ℂ) * X ^ k)
      have hT_eq : ∀ k : ℕ, T k = S₀ k + (if k = 0 then -q⁻¹ else 0) := fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [S₀, pow_zero, mul_one, CharP.cast_eq_zero, ↓reduceIte, hT0]
          ring
        · have hk1 : 1 ≤ k := hk
          simp only [hk.ne', ↓reduceIte, add_zero]
          have hpair := hecke_single_smul_pairing_of_mem_invariants ρ K₂ hK₂ v φ (rep k)
          dsimp only at hpair
          rw [heig k hk1] at hpair
          change (φ.1 : Module.Dual ℂ V) (_ • v.1) = _ at hpair
          rw [map_smul, hφ1, smul_eq_mul, mul_one] at hpair
          have hα_sum : ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) =
              2 * (k : ℂ) - 1 := by
            simp only [hα, _root_.one_zpow]
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              Nat.cast_sub (show 1 ≤ 2 * k by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          have hdeg_phi : (deg k : ℂ) * (φ.1 : Module.Dual ℂ V) (ρ (rep k) v.1) =
              2 * q ^ (k : ℤ) + (q - 1) * q ^ ((k : ℤ) - 1) * (2 * (k : ℂ) - 1) := by
            have heig_val : (deg k : ℂ) * smoothMatrixCoeff ρ v.1 φ.1 (rep k) =
                2 * q ^ (k : ℤ) + (q - 1) * q ^ ((k : ℤ) - 1) * (2 * (k : ℂ) - 1) := by
              rw [← hpair, hα_sum, hα, _root_.one_zpow, _root_.zpow_neg, _root_.one_zpow]
              ring
            simpa [smoothMatrixCoeff_apply] using heig_val
          calc T k = ((deg k : ℂ) * (φ.1 : Module.Dual ℂ V) (ρ (rep k) v.1)) * f₀ (ι₂ (rep k)) := by
                dsimp [T, Z]; ring
            _ = (2 * q ^ (k : ℤ) + (q - 1) * q ^ ((k : ℤ) - 1) * (2 * (k : ℂ) - 1)) *
                  f₀ (ι₂ (rep k)) := by rw [hdeg_phi]
            _ = 2 * (q ^ (k : ℤ) * f₀ (ι₂ (rep k))) +
                  (q - 1) * (2 * (k : ℂ) - 1) * (q ^ ((k : ℤ) - 1) * f₀ (ι₂ (rep k))) := by ring
            _ = 2 * X ^ k + (q - 1) * (2 * (k : ℂ) - 1) * (q⁻¹ * X ^ k) := by
                rw [hpowX k, hpowX_prev hk1]
            _ = S₀ k := by
                dsimp [S₀]
                have hqq : (q - 1) * q⁻¹ = 1 - q⁻¹ := by
                  rw [sub_mul, mul_inv_cancel₀ hq_ne, one_mul]
                calc 2 * X ^ k + (q - 1) * (2 * (k : ℂ) - 1) * (q⁻¹ * X ^ k)
                    = 2 * X ^ k + ((q - 1) * q⁻¹) * (2 * (k : ℂ) - 1) * X ^ k := by ring
                  _ = 2 * X ^ k + (1 - q⁻¹) * (2 * (k : ℂ) - 1) * X ^ k := by rw [hqq]
                  _ = (1 + q⁻¹) * X ^ k + 2 * (1 - q⁻¹) * ((k : ℂ) * X ^ k) := by ring
      have hhas_geom : HasSum (fun k : ℕ ↦ (1 + q⁻¹) * X ^ k) ((1 + q⁻¹) * (1 - X)⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hX_norm).mul_left (1 + q⁻¹)
      have hhas_lin : HasSum (fun k : ℕ ↦ 2 * (1 - q⁻¹) * ((k : ℂ) * X ^ k))
          (2 * (1 - q⁻¹) * (X / (1 - X) ^ 2)) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one hX_norm).mul_left (2 * (1 - q⁻¹))
      have hhas_S0 : HasSum S₀ ((1 + q⁻¹) * (1 - X)⁻¹ + 2 * (1 - q⁻¹) * (X / (1 - X) ^ 2)) :=
        hhas_geom.add hhas_lin
      have hhas_T_raw : HasSum T
          (((1 + q⁻¹) * (1 - X)⁻¹ + 2 * (1 - q⁻¹) * (X / (1 - X) ^ 2)) + (-q⁻¹)) :=
        (hhas_S0.add (hasSum_ite_eq (0 : ℕ) (-q⁻¹))).congr_fun fun k ↦ hT_eq k
      have htarget_eq : ((1 + q⁻¹) * (1 - X)⁻¹ + 2 * (1 - q⁻¹) * (X / (1 - X) ^ 2)) + (-q⁻¹) =
          target := by
        have h1X : 1 - X ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have hn : ‖X‖ = 1 := by rw [← h, norm_one]
          linarith
        dsimp [target]
        rw [hα, mul_one, inv_one, mul_one]
        field_simp
        ring
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖T k‖) := by
        have hs1 : Summable (fun k : ℕ ↦ ‖1 + q⁻¹‖ * ‖X‖ ^ k) :=
          (summable_geometric_of_lt_one (norm_nonneg X) hX_norm).mul_left _
        have hs2 : Summable (fun k : ℕ ↦ ‖2 * (1 - q⁻¹)‖ * ((k : ℝ) * ‖X‖ ^ k)) :=
          ((hasSum_coe_mul_geometric_of_norm_lt_one
            (show ‖‖X‖‖ < 1 by simpa using hX_norm)).summable).mul_left _
        have hs3 : Summable (fun k : ℕ ↦ if k = 0 then ‖-q⁻¹‖ else (0 : ℝ)) :=
          (hasSum_ite_eq (0 : ℕ) ‖-q⁻¹‖).summable
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((hs1.add hs2).add hs3)
        rw [hT_eq k]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_pow]
          · rw [norm_mul, norm_mul (k : ℂ) (X ^ k), norm_pow, Complex.norm_natCast]
        · split_ifs <;> simp
      exact ⟨hnorm_sum, htarget_eq ▸ hhas_T_raw⟩
    · have hα1 : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hα
      let c₁ : ℂ := (q * (α : ℂ) - 1) / (q * ((α : ℂ) - 1))
      let c₂ : ℂ := ((α : ℂ) - q) / (q * ((α : ℂ) - 1))
      let S₁ (k : ℕ) : ℂ := c₁ * (X * (α : ℂ)) ^ k + c₂ * (X * (α : ℂ)⁻¹) ^ k
      have hT_eq : ∀ k : ℕ, T k = S₁ k + (if k = 0 then -q⁻¹ else 0) := fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [S₁, pow_zero, mul_one, ↓reduceIte, hT0]
          dsimp [c₁, c₂]
          field_simp
          ring
        · have hk1 : 1 ≤ k := hk
          simp only [hk.ne', ↓reduceIte, add_zero]
          have hmac := inertU11_macdonald_of_eigen ρ σ hσ hstar α hπ v φ hφ1 k (Or.inr (heig k hk1))
          have hdeg_k : (deg k : ℂ) = (q + 1) * q ^ (2 * k - 1) := by
            rw [hdeg_val k, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne']; push_cast; rfl
          have hpow2k : q ^ (2 * k - 1) = q ^ ((k : ℤ) - 1) * q ^ (k : ℤ) := by
            rw [← zpow_natCast, ← zpow_add₀ hq_ne]; congr 1; omega
          have hmac' : ((α : ℂ) - 1) * ((deg k : ℂ) * smoothMatrixCoeff ρ v.1 φ.1 (rep k)) =
              q ^ ((k : ℤ) - 1) * ((q * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
                ((α : ℂ) - q) * (α : ℂ) ^ (-(k : ℤ))) := by
            calc ((α : ℂ) - 1) * ((deg k : ℂ) * smoothMatrixCoeff ρ v.1 φ.1 (rep k))
                = q ^ ((k : ℤ) - 1) * (((α : ℂ) - 1) * ((q + 1) * q ^ (k : ℤ)) *
                    smoothMatrixCoeff ρ v.1 φ.1 (rep k)) := by
                  rw [hdeg_k, hpow2k]; ring
              _ = q ^ ((k : ℤ) - 1) * ((q * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
                    ((α : ℂ) - q) * (α : ℂ) ^ (-(k : ℤ))) := by
                  rw [hmac]
          have hdeg_phi : (deg k : ℂ) * (φ.1 : Module.Dual ℂ V) (ρ (rep k) v.1) =
              q ^ ((k : ℤ) - 1) * ((q * (α : ℂ) - 1) * (α : ℂ) ^ k +
                ((α : ℂ) - q) * (α : ℂ)⁻¹ ^ k) / ((α : ℂ) - 1) := by
            rw [eq_div_iff hα1]
            have h' : ((deg k : ℂ) * (φ.1 : Module.Dual ℂ V) (ρ (rep k) v.1)) * ((α : ℂ) - 1) =
                ((α : ℂ) - 1) * ((deg k : ℂ) * smoothMatrixCoeff ρ v.1 φ.1 (rep k)) := by
              rw [smoothMatrixCoeff_apply]; ring
            rw [h', hmac', zpow_natCast, _root_.zpow_neg, zpow_natCast, inv_pow]
          calc T k = ((deg k : ℂ) * (φ.1 : Module.Dual ℂ V) (ρ (rep k) v.1)) * f₀ (ι₂ (rep k)) := by
                dsimp [T, Z]; ring
            _ = (q ^ ((k : ℤ) - 1) * ((q * (α : ℂ) - 1) * (α : ℂ) ^ k +
                  ((α : ℂ) - q) * (α : ℂ)⁻¹ ^ k) / ((α : ℂ) - 1)) * f₀ (ι₂ (rep k)) := by
                rw [hdeg_phi]
            _ = ((q * (α : ℂ) - 1) / ((α : ℂ) - 1)) * (α : ℂ) ^ k *
                  (q ^ ((k : ℤ) - 1) * f₀ (ι₂ (rep k))) +
                  (((α : ℂ) - q) / ((α : ℂ) - 1)) * (α : ℂ)⁻¹ ^ k *
                  (q ^ ((k : ℤ) - 1) * f₀ (ι₂ (rep k))) := by ring
            _ = ((q * (α : ℂ) - 1) / ((α : ℂ) - 1)) * (α : ℂ) ^ k * (q⁻¹ * X ^ k) +
                  (((α : ℂ) - q) / ((α : ℂ) - 1)) * (α : ℂ)⁻¹ ^ k * (q⁻¹ * X ^ k) := by
                rw [hpowX_prev hk1]
            _ = S₁ k := by dsimp [S₁, c₁, c₂]; field_simp; ring
      have hhas1 : HasSum (fun k : ℕ ↦ c₁ * (X * (α : ℂ)) ^ k)
          (c₁ * (1 - X * (α : ℂ))⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hX_pos').mul_left c₁
      have hhas2 : HasSum (fun k : ℕ ↦ c₂ * (X * (α : ℂ)⁻¹) ^ k)
          (c₂ * (1 - X * (α : ℂ)⁻¹)⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hX_neg').mul_left c₂
      have hhas_S1 : HasSum S₁ (c₁ * (1 - X * (α : ℂ))⁻¹ + c₂ * (1 - X * (α : ℂ)⁻¹)⁻¹) :=
        hhas1.add hhas2
      have hhas_T_raw : HasSum T
          ((c₁ * (1 - X * (α : ℂ))⁻¹ + c₂ * (1 - X * (α : ℂ)⁻¹)⁻¹) + (-q⁻¹)) :=
        (hhas_S1.add (hasSum_ite_eq (0 : ℕ) (-q⁻¹))).congr_fun fun k ↦ hT_eq k
      have htarget_eq : (c₁ * (1 - X * (α : ℂ))⁻¹ + c₂ * (1 - X * (α : ℂ)⁻¹)⁻¹) + (-q⁻¹) =
          target := by
        have h1pos : 1 - X * (α : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have hn : ‖X * (α : ℂ)‖ = 1 := by rw [← h, norm_one]
          linarith
        have h1neg : 1 - X * (α : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have hn : ‖X * (α : ℂ)⁻¹‖ = 1 := by rw [← h, norm_one]
          linarith
        dsimp [target]
        rw [eq_div_iff (mul_ne_zero h1pos h1neg)]
        calc (c₁ * (1 - X * (α : ℂ))⁻¹ + c₂ * (1 - X * (α : ℂ)⁻¹)⁻¹ + -q⁻¹) *
              ((1 - X * (α : ℂ)) * (1 - X * (α : ℂ)⁻¹))
            = c₁ * (1 - X * (α : ℂ)⁻¹) * ((1 - X * (α : ℂ)) * (1 - X * (α : ℂ))⁻¹) +
                c₂ * (1 - X * (α : ℂ)) * ((1 - X * (α : ℂ)⁻¹) * (1 - X * (α : ℂ)⁻¹)⁻¹) -
                q⁻¹ * ((1 - X * (α : ℂ)) * (1 - X * (α : ℂ)⁻¹)) := by ring
          _ = c₁ * (1 - X * (α : ℂ)⁻¹) + c₂ * (1 - X * (α : ℂ)) -
                q⁻¹ * ((1 - X * (α : ℂ)) * (1 - X * (α : ℂ)⁻¹)) := by
              rw [mul_inv_cancel₀ h1pos, mul_inv_cancel₀ h1neg, mul_one, mul_one]
          _ = (1 + X) * (1 - q⁻¹ * X) := by
              have hα_ne : (α : ℂ) ≠ 0 := Units.ne_zero α
              dsimp [c₁, c₂]
              field_simp
              ring
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖T k‖) := by
        have hs1 : Summable (fun k : ℕ ↦ ‖c₁‖ * ‖X * (α : ℂ)‖ ^ k) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hX_pos').mul_left _
        have hs2 : Summable (fun k : ℕ ↦ ‖c₂‖ * ‖X * (α : ℂ)⁻¹‖ ^ k) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hX_neg').mul_left _
        have hs3 : Summable (fun k : ℕ ↦ if k = 0 then ‖-q⁻¹‖ else (0 : ℝ)) :=
          (hasSum_ite_eq (0 : ℕ) ‖-q⁻¹‖).summable
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((hs1.add hs2).add hs3)
        rw [hT_eq k]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_pow]
          · rw [norm_mul, norm_pow]
        · split_ifs <;> simp
      exact ⟨hnorm_sum, htarget_eq ▸ hhas_T_raw⟩
  have hsum_deg_norm : Summable fun k : ℕ ↦
      (deg k : ℝ) * μ.real (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)) * ‖Z (rep k)‖ := by
    have h := hsum_T.1.mul_left (μ.real (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)))
    refine h.congr fun k ↦ ?_
    dsimp only [T]
    rw [norm_mul, Complex.norm_natCast]
    ring
  obtain ⟨hint, hhas_int_Z⟩ :=
    hasSum_integral_of_biinvariant_doubleCosets K₂ hK₂ μ hμK hbi rep hcover hdisj hsum_deg_norm
  have hhas_scaled : HasSum (fun k : ℕ ↦
      (μ.real (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) * T k)
      ((μ.real (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) * target) :=
    hsum_T.2.mul_left _
  have hhas_eq : HasSum (fun k : ℕ ↦
      (μ.real (K₂ : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) * T k)
      (∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ) :=
    hhas_int_Z.congr_fun fun k ↦ by dsimp only [T, deg]; ring
  have hint_eq := hhas_eq.unique hhas_scaled
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  congr 1
  have hq_sub2 : q ^ (-(2 * s + 2)) = q⁻¹ * q ^ (-(2 * s + 1)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq_ne]
    congr 1; ring
  calc target
      = ((1 + X) * (1 - q⁻¹ * X)) / ((1 - X * (α : ℂ)) * (1 - X * (α : ℂ)⁻¹)) := rfl
    _ = ((1 + (χ₀ : ℂ) * q ^ (-(2 * s + 1))) * (1 - (χ₀ : ℂ) * q ^ (-(2 * s + 2)))) /
          ((1 - (χ₀ : ℂ) * (α : ℂ) * q ^ (-(2 * s + 1))) *
           (1 - (χ₀ : ℂ) * (α : ℂ)⁻¹ * q ^ (-(2 * s + 1)))) := by
        dsimp [X]
        rw [hq_sub2]
        congr 1
        · congr 1; ring
        · ring

/-- **Exact inert $U(1, 1)(E/F)$ local doubling zeta integral on unramified principal series**
(valid for ALL $\alpha \in \mathbb{C}^\times$, including $\alpha = \pm 1$, and all residue
characteristics including $2$). -/
theorem inertU11_localZeta_eval {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    [MeasurableSpace (U (canonicalInertSkewForm 2 E 1).val)]
    [BorelSpace (U (canonicalInertSkewForm 2 E 1).val)]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (μ : Measure (U (canonicalInertSkewForm 2 E 1).val)) [μ.IsMulLeftInvariant]
    (hμK : μ (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) ≠ ∞)
    (α : ℂˣ)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (χ₀ : ℂˣ) (s : ℂ)
    (hX_pos : ‖(χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (hX_neg : ‖(χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))‖ < 1)
    (δ : 𝒪[E]) (hδ : (δ : E) + star (δ : E) = 1) :
    let hH : (canonicalInertSkewForm 2 E 1).valᴴ = -(canonicalInertSkewForm 2 E 1).val :=
      canonicalInertSkewForm_even_conjTranspose (by decide) 1
    let f₀ := sphericalSiegelSection (unitaryGroupNN 2 E) (siegelParabolic 2 E)
      (inertSiegelCompact 2 E) (exists_inert_siegel_iwasawa σ hσ hstar 2)
      (inertSiegelChar 2 E χ₀) (inertSiegelModulus 2 E) 2 s (inertSiegelPK_trivial χ₀ s)
    let ι₂ (g : U (canonicalInertSkewForm 2 E 1).val) :=
      cayleyDoublingEmbed (canonicalInertSkewForm 2 E 1) hH (δ : E) hδ (g, 1)
    let Z (g : U (canonicalInertSkewForm 2 E 1).val) : ℂ :=
      f₀ (ι₂ g) * (φ.1 : Module.Dual ℂ _)
        ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep g
          (inertU11SmoothSphericalVec σ hσ hstar α).1)
    Integrable Z μ ∧
      ∫ g : U (canonicalInertSkewForm 2 E 1).val, Z g ∂μ =
        (μ.real (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) : ℂ) *
          (((1 + (χ₀ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) *
            (1 - (χ₀ : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 2)))) /
           ((1 - (χ₀ : ℂ) * (α : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))) *
            (1 - (χ₀ : ℂ) * (α : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ (-(2 * s + 1))))) := by
  refine inertU11_localZeta_eval_of_eigen σ hσ hstar μ hμK
    (parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep
    (inertU11SmoothSphericalVec σ hσ hstar α) φ hφ1 hπ α ?_ χ₀ s hX_pos hX_neg δ hδ
  intro k hk
  have hsmul := inertU11_hecke_single_smul_sphericalVec σ hσ hstar α hπ hk
  let K₂ := (inertU11OpenCompact E).toSubgroup
  let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val)) K₂ K₂ :=
    OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E) (isCompact_inertU11OpenCompact σ hstar)
  let D := HeckeCoset.mk K₂ K₂ ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩
  apply Subtype.ext; apply Subtype.ext
  have hcoe : ((HeckeCosetModule.single ℂ D 1 • inertU11SmoothSphericalVec σ hσ hstar α).1 :
      parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
        (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))) =
      ((HeckeCosetModule.single ℂ D 1 • inertU11SphericalVec σ hσ hstar α).1 :
        parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))) := by
    rw [coe_hecke_single_smul_invariants_decomp, coe_hecke_single_smul_invariants_decomp,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_smoothRep_apply, coe_inertU11SmoothSphericalVec]
  have hsmul' : ((HeckeCosetModule.single ℂ D 1 • inertU11SphericalVec σ hσ hstar α).1 :
      parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
        (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))) =
      (((Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
        ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
          ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) •
        (inertU11SmoothSphericalVec σ hσ hstar α).1 :
        parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))) := by
    refine (congrArg Subtype.val hsmul).trans ?_
    rw [Submodule.coe_smul, ← coe_inertU11SmoothSphericalVec, ← Submodule.coe_smul,
      ← Submodule.coe_smul]
  exact hcoe.trans hsmul'

end InertU11LocalZeta

section Witnesses

open Matrix.GeneralLinearGroup

private lemma dyadicSqrtFive_frobenius_involutive' (x : TauCeti.DyadicSqrtFive) :
    TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x) = x := by
  obtain ⟨a, b, rfl⟩ := TauCeti.DyadicSqrtFive.exists_eq_add_mul_sqrtFive x
  simp [map_add, map_mul, AlgEquiv.commutes, TauCeti.DyadicSqrtFive.frobeniusAlgEquiv_sqrtFive]

@[instance_reducible] private noncomputable def dyadicSqrtFiveStarRing' :
    StarRing TauCeti.DyadicSqrtFive where
  star := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
  star_involutive := dyadicSqrtFive_frobenius_involutive'
  star_mul a b := by rw [map_mul, mul_comm]
  star_add := map_add _

private lemma dyadic_exists_trace_one :
    ∃ δ : 𝒪[TauCeti.DyadicSqrtFive],
      (δ : TauCeti.DyadicSqrtFive) +
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
          (δ : TauCeti.DyadicSqrtFive) = 1 :=
  exists_trace_one_mem_integerRing
    (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
    dyadic_frobenius_ne_one

/-- Non-degenerate $p = 2$ local zeta witness for split $\mathrm{GL}_1(\mathbb{Q}_2)$
with normalized Haar measure $\mu(K_1) = 1$, trivial representation ($\beta = 1$),
$\alpha_1 = \alpha_2 = 1$, and $s = 1/2$, evaluating to $3$. -/
theorem witness_splitGL1_localZeta_padic :
    let _ : MeasurableSpace (GL (Fin 1) ℚ_[2]) := borel _
    ∃ (μ : Measure (GL (Fin 1) ℚ_[2])),
      μ.IsMulLeftInvariant ∧
      μ.real (integralOpenSubgroup ℚ_[2] 1 : Set (GL (Fin 1) ℚ_[2])) = 1 ∧
      let ρ := Representation.trivial ℂ (U (splitUnitaryForm 1 ℚ_[2]).val) ℂ
      let v : invariants ((ρ.comp (splitUnitaryEquivGL 1 ℚ_[2]).symm.toMonoidHom).comp
          (integralOpenSubgroup ℚ_[2] 1).toSubgroup.subtype) :=
        ⟨(1 : ℂ), (Representation.mem_invariants _ _).mpr fun _ ↦ rfl⟩
      ∃ (φ : invariants ((Representation.smoothDual
          (ρ.comp (splitUnitaryEquivGL 1 ℚ_[2]).symm.toMonoidHom)).comp
          (integralOpenSubgroup ℚ_[2] 1).toSubgroup.subtype)),
        (φ.1 : Module.Dual ℂ ℂ) v.1 = 1 ∧
        ∫ g : GL (Fin 1) ℚ_[2],
          (sphericalSiegelSection (unitaryGroupNN 1 (SwapProd ℚ_[2]))
              (siegelParabolic 1 (SwapProd ℚ_[2])) (splitSiegelCompact 1 ℚ_[2])
              exists_split_siegel_iwasawa (splitSiegelChar 1 ℚ_[2] 1 1)
              (splitSiegelModulus 1 ℚ_[2]) 1 (1 / 2 : ℂ) (splitSiegelPK_trivial 1 1 (1 / 2 : ℂ)))
            (cayleyDoublingEmbed (splitUnitaryForm 1 ℚ_[2])
              (conjTranspose_splitUnitaryForm 1 ℚ_[2])
              (splitTraceOne ℚ_[2]) (splitTraceOne_add_star ℚ_[2])
              ((splitUnitaryEquivGL 1 ℚ_[2]).symm g, 1)) *
          (φ.1 : Module.Dual ℂ ℂ) (ρ ((splitUnitaryEquivGL 1 ℚ_[2]).symm g) v.1) ∂μ = 3 := by
  let _ : MeasurableSpace (GL (Fin 1) ℚ_[2]) := borel _
  have _ : BorelSpace (GL (Fin 1) ℚ_[2]) := ⟨rfl⟩
  let K₁ := integralOpenSubgroup ℚ_[2] 1
  have hK₁ : IsCompact (K₁ : Set (GL (Fin 1) ℚ_[2])) := isCompact_integralOpenSubgroup ℚ_[2] 1
  let K₁p : TopologicalSpace.PositiveCompacts (GL (Fin 1) ℚ_[2]) :=
    { carrier := K₁
      isCompact' := hK₁
      interior_nonempty' := ⟨1, by rw [K₁.isOpen.interior_eq]; exact K₁.one_mem⟩ }
  let μ : Measure (GL (Fin 1) ℚ_[2]) := Measure.haarMeasure K₁p
  have hμ_haar : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₁p
  have hμ_inv : μ.IsMulLeftInvariant := hμ_haar.toIsMulLeftInvariant
  have hμ_self : μ (K₁ : Set (GL (Fin 1) ℚ_[2])) = 1 := Measure.haarMeasure_self
  have hμ_real : μ.real (K₁ : Set (GL (Fin 1) ℚ_[2])) = 1 := by
    simp [Measure.real, hμ_self]
  have hμK : μ (K₁ : Set (GL (Fin 1) ℚ_[2])) ≠ ∞ := by rw [hμ_self]; exact ENNReal.one_ne_top
  let ρ := Representation.trivial ℂ (U (splitUnitaryForm 1 ℚ_[2]).val) ℂ
  let ρ' : Representation ℂ (GL (Fin 1) ℚ_[2]) ℂ :=
    ρ.comp (splitUnitaryEquivGL 1 ℚ_[2]).symm.toMonoidHom
  let v : invariants (ρ'.comp K₁.toSubgroup.subtype) :=
    ⟨(1 : ℂ), (Representation.mem_invariants _ _).mpr fun _ ↦ rfl⟩
  let φ₀ : Module.Dual ℂ ℂ := LinearMap.id
  have hφ₀_sm : φ₀ ∈ ρ'.dual.smoothSubmodule := (mem_smoothSubmodule_iff).mpr
    ⟨K₁, fun _ _ ↦ by ext; rfl⟩
  let φ : invariants (ρ'.smoothDual.comp K₁.toSubgroup.subtype) :=
    ⟨⟨φ₀, hφ₀_sm⟩, (mem_invariants _ _).mpr fun _ ↦ Subtype.ext (by ext; rfl)⟩
  refine ⟨μ, hμ_inv, hμ_real, φ, rfl, ?_⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  have hπ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ :=
    TauCeti.Padic.isUniformizer_natCast_self 2
  have heig :
      let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) ℚ_[2])) K₁.toSubgroup K₁.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₁ hK₁
      let π₁ : GL (Fin 1) ℚ_[2] :=
        Matrix.GeneralLinearGroup.cartanDiag π₂ (Multiplicative.ofAdd ![1])
      HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩) 1 • v =
          ((1 : ℂˣ) : ℂ) • v := by
    classical
    intro hT π₁
    have : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) ℚ_[2])) K₁.toSubgroup K₁.toSubgroup := hT
    let D := HeckeCoset.mk K₁.toSubgroup K₁.toSubgroup ⟨π₁, Submonoid.mem_top π₁⟩
    have hdeg1 : D.degree = 1 := by
      simpa [D, K₁, integralOpenSubgroup_toSubgroup] using gl1_doubleCoset_degree_eq_one π₁
    apply Subtype.ext
    rw [coe_hecke_single_smul_invariants_decomp]
    have hcard : Fintype.card (DoubleCoset.DecompQuotient K₁.toSubgroup K₁.toSubgroup (D.rep : _)) =
        1 := by
      rw [← HeckeCoset.degree_eq_card_decompQuotient D]; exact hdeg1
    have hrep_triv : ∀ q : DoubleCoset.DecompQuotient K₁.toSubgroup K₁.toSubgroup (D.rep : _),
        (ρ' ((q.out : GL (Fin 1) ℚ_[2]) * (D.rep : GL (Fin 1) ℚ_[2]))) v.1 = v.1 := fun _ ↦ rfl
    change ∑ i : DoubleCoset.DecompQuotient K₁.toSubgroup K₁.toSubgroup (D.rep : _),
        (ρ' ((i.out : GL (Fin 1) ℚ_[2]) * (D.rep : GL (Fin 1) ℚ_[2]))) v.1 =
      ((1 : ℂˣ) : ℂ) • v.1
    rw [Finset.sum_congr rfl fun i _ ↦ hrep_triv i, Finset.sum_const, Finset.card_univ,
      hcard, one_nsmul, Units.val_one, one_smul]
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by
    rw [Padic.natCard_residueField]; norm_num
  have hA : ‖((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^
      (-((1 / 2 : ℂ) + 1 / 2))‖ < 1 := by
    rw [hq, show -((1 / 2 : ℂ) + 1 / 2) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have hB : ‖((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ)⁻¹ * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^
      (-((1 / 2 : ℂ) + 1 / 2))‖ < 1 := by
    simpa using hA
  have heval := splitGL1_localZeta_eval μ hμK ρ v φ rfl hπ 1 heig 1 1 (1 / 2 : ℂ) hA hB
  refine (heval.2).trans ?_
  rw [hμ_real, hq,
    show -(2 * (1 / 2 : ℂ) + 1) = ((-2 : ℤ) : ℂ) by norm_num,
    show -((1 / 2 : ℂ) + 1 / 2) = ((-1 : ℤ) : ℂ) by norm_num,
    Complex.cpow_intCast, Complex.cpow_intCast]
  norm_num

private theorem witness_inertU11_localZeta_dyadic_aux
    (starE : StarRing TauCeti.DyadicSqrtFive)
    (hstar : ∀ x : TauCeti.DyadicSqrtFive, @Star.star _ starE.toStar x =
      TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x)
    (mSpace : MeasurableSpace
      (let _ := starE; U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val))
    (bSpace : let _ := starE; @BorelSpace _ _ mSpace) :
    let _ := starE
    let _ := mSpace
    let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
    have hH : (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).valᴴ =
        -(canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val :=
      canonicalInertSkewForm_even_conjTranspose (by decide) 1
    ∃ (μ : Measure (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val))
      (_ : μ.IsMulLeftInvariant)
      (δ : 𝒪[TauCeti.DyadicSqrtFive]) (hδ : (δ : TauCeti.DyadicSqrtFive) +
        star (δ : TauCeti.DyadicSqrtFive) = 1),
      μ.real (inertU11OpenCompact TauCeti.DyadicSqrtFive :
        Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) = 1 ∧
      ∃ φ : invariants
          ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
              (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
              (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
              (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive 1))).smoothRep.smoothDual.comp
            (inertU11OpenCompact TauCeti.DyadicSqrtFive).toSubgroup.subtype),
        (φ.1 : Module.Dual ℂ _)
          (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1 = 1 ∧
        ∫ g : U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val,
          (sphericalSiegelSection (unitaryGroupNN 2 TauCeti.DyadicSqrtFive)
              (siegelParabolic 2 TauCeti.DyadicSqrtFive)
              (inertSiegelCompact 2 TauCeti.DyadicSqrtFive)
              (exists_inert_siegel_iwasawa σ dyadic_frobenius_ne_one hstar 2)
              (inertSiegelChar 2 TauCeti.DyadicSqrtFive 1)
              (inertSiegelModulus 2 TauCeti.DyadicSqrtFive) 2 0
              (inertSiegelPK_trivial 1 0))
            (cayleyDoublingEmbed (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1) hH (δ : _)
              hδ (g, 1)) *
          (φ.1 : Module.Dual ℂ _)
            ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
              (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
              (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
              (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive 1))).smoothRep g
              (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1) ∂μ = 9 / 2 := by
  let _ := starE
  let _ := mSpace
  have _ := bSpace
  let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
  let K₂ := inertU11OpenCompact TauCeti.DyadicSqrtFive
  have hK₂ : IsCompact (K₂ : Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) :=
    isCompact_inertU11OpenCompact σ hstar
  let K₂p : TopologicalSpace.PositiveCompacts
      (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val) :=
    { carrier := K₂
      isCompact' := hK₂
      interior_nonempty' := ⟨1, by rw [K₂.isOpen.interior_eq]; exact K₂.one_mem⟩ }
  let μ : Measure (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val) :=
    Measure.haarMeasure K₂p
  have hμ_haar : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₂p
  have hμ_inv : μ.IsMulLeftInvariant := hμ_haar.toIsMulLeftInvariant
  have hμ_self : μ (K₂ : Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) = 1 :=
    Measure.haarMeasure_self
  have hμ_real :
      μ.real (K₂ : Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) = 1 := by
    simp [Measure.real, hμ_self]
  have hμK : μ (K₂ : Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) ≠ ∞ := by
    rw [hμ_self]; exact ENNReal.one_ne_top
  let δ : 𝒪[TauCeti.DyadicSqrtFive] := dyadic_exists_trace_one.choose
  have hδs : (δ : TauCeti.DyadicSqrtFive) + star (δ : TauCeti.DyadicSqrtFive) = 1 := by
    rw [hstar]; exact dyadic_exists_trace_one.choose_spec
  have hex := inertU11_exists_sphericalDual σ dyadic_frobenius_ne_one hstar 1
  let φ := hex.choose
  have hφ1 : (φ.1 : Module.Dual ℂ _)
      (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1 = 1 := hex.choose_spec
  refine ⟨μ, hμ_inv, δ, hδs, hμ_real, φ, hφ1, ?_⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
  have hπ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ :=
    TauCeti.Padic.isUniformizer_natCast_self 2
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by
    rw [Padic.natCard_residueField]; norm_num
  have hX : ‖((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(2 * (0 : ℂ) +
    1))‖ < 1 := by
    rw [hq, show -(2 * (0 : ℂ) + 1) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have hX' : ‖((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ)⁻¹ * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(2 * (0 : ℂ) + 1))‖ <
      1 := by simpa using hX
  have heval := inertU11_localZeta_eval σ dyadic_frobenius_ne_one hstar μ hμK 1 φ hφ1 hπ 1 0 hX hX'
    δ hδs
  refine (heval.2).trans ?_
  rw [hμ_real, hq,
    show -(2 * (0 : ℂ) + 1) = ((-1 : ℤ) : ℂ) by norm_num,
    show -(2 * (0 : ℂ) + 2) = ((-2 : ℤ) : ℂ) by norm_num,
    Complex.cpow_intCast, Complex.cpow_intCast]
  norm_num

/-- Non-degenerate dyadic ($p = 2$, residue characteristic $2$) local zeta witness for inert
$U(1, 1)(\mathbb{Q}_2(\sqrt{5})/\mathbb{Q}_2)$ at $\alpha = 1$, $\chi_0 = 1$, $s = 0$ with
normalized Haar measure $\mu(K_2) = 1$, evaluating to $9/2$. -/
theorem witness_inertU11_localZeta_dyadic :
    ∃ (starE : StarRing TauCeti.DyadicSqrtFive)
      (hstar : ∀ x : TauCeti.DyadicSqrtFive, @Star.star _ starE.toStar x =
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x),
      let _ := starE
      let _ : MeasurableSpace (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val) :=
        borel _
      ∃ (μ : Measure (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val))
        (_hμ : μ.IsMulLeftInvariant)
        (hH : (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).valᴴ =
          -(canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)
        (δ : 𝒪[TauCeti.DyadicSqrtFive]) (hδ : (δ : TauCeti.DyadicSqrtFive) +
          star (δ : TauCeti.DyadicSqrtFive) = 1),
        let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
        μ.real (inertU11OpenCompact TauCeti.DyadicSqrtFive :
          Set (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val)) = 1 ∧
        ∃ φ : invariants
            ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
                (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
                (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
                (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive 1))).smoothRep.smoothDual.comp
              (inertU11OpenCompact TauCeti.DyadicSqrtFive).toSubgroup.subtype),
          (φ.1 : Module.Dual ℂ _)
            (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1 = 1 ∧
          ∫ g : U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val,
            (sphericalSiegelSection (unitaryGroupNN 2 TauCeti.DyadicSqrtFive)
                (siegelParabolic 2 TauCeti.DyadicSqrtFive)
                (inertSiegelCompact 2 TauCeti.DyadicSqrtFive)
                (exists_inert_siegel_iwasawa σ dyadic_frobenius_ne_one hstar 2)
                (inertSiegelChar 2 TauCeti.DyadicSqrtFive 1)
                (inertSiegelModulus 2 TauCeti.DyadicSqrtFive) 2 0
                (inertSiegelPK_trivial 1 0))
              (cayleyDoublingEmbed (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1) hH
                (δ : _) hδ (g, 1)) *
            (φ.1 : Module.Dual ℂ _)
              ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
                (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
                (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
                (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive 1))).smoothRep g
                (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar 1).1) ∂μ = 9 / 2 := by
  let _ : StarRing TauCeti.DyadicSqrtFive := dyadicSqrtFiveStarRing'
  let mSpace : MeasurableSpace (U (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val) :=
    borel _
  have bSpace : @BorelSpace _ _ mSpace := ⟨rfl⟩
  have hstar : ∀ x : TauCeti.DyadicSqrtFive,
      @Star.star _ dyadicSqrtFiveStarRing'.toStar x =
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x := fun _ ↦ rfl
  have hH : (canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).valᴴ =
      -(canonicalInertSkewForm 2 TauCeti.DyadicSqrtFive 1).val :=
    canonicalInertSkewForm_even_conjTranspose (by decide) 1
  have haux := witness_inertU11_localZeta_dyadic_aux dyadicSqrtFiveStarRing' hstar mSpace bSpace
  rcases haux with ⟨μ, hμ, δ, hδ, hμ_real, φ, hφ1, hint⟩
  exact ⟨dyadicSqrtFiveStarRing', hstar, μ, hμ, hH, δ, hδ, hμ_real, φ, hφ1, hint⟩

end Witnesses

end UnitaryDoubling
