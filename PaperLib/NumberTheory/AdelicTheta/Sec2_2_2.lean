module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_2.FundamentalDomain
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_2.LatticeSum
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_2.SchwartzBruhat

import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Averaging over $\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$ under
$(F^\times \times F)$-Translation

This module re-exports the fundamental-domain, lattice-sum, and Schwartz--Bruhat infrastructure
in `PaperLib.NumberTheory.AdelicTheta.Sec2_2_2.*` and formalizes the adelic orbit average
$$\Psi_F(f)(g, x) := \sum_{\xi \in F^\times} f(g(\xi + x)), \qquad
(g, x) \in \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$$
for $f \in \mathcal{S}(\mathbb{A}_F)$ over a number field $F$.

## Main declarations

* `NumberField.AdelicTheta.continuous_adelicSchwartz_comp_coe`: restriction of any
  $f \in \mathcal{S}(\mathbb{A}_F)$ to $\mathrm{GL}_1(\mathbb{A}_F)$ is continuous.
* `NumberField.AdelicTheta.infiniteSectionSubgroup`,
  `NumberField.AdelicTheta.isClosed_infiniteSectionSubgroup`: closed subgroup
  $T_\infty = \tau(\mathbb{R}_{>0}) \le \mathrm{GL}_1(\mathbb{A}_{F,\infty})$ for any continuous
  homomorphic section $\tau$ of `infiniteIdeleNorm`.
* `NumberField.AdelicTheta.adelicOrbitAvg`: the $F^\times$-orbit sum $\Psi_F(f)(g, x)$ and its
  linearity and full-$F$ summation identity `adelicOrbitAvg_add_eval_zero_eq_tsum`.
* `NumberField.AdelicTheta.exists_summable_adelicOrbitAvg_uniformOn`,
  `NumberField.AdelicTheta.tendstoUniformlyOn_adelicOrbitAvg`,
  `NumberField.AdelicTheta.summable_norm_adelicOrbitAvg`: absolute convergence and uniform
  convergence of $\Psi_F(f)(g, x)$ over compact subsets of
  $\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$.
* `NumberField.AdelicTheta.continuous_adelicOrbitAvg`,
  `NumberField.AdelicTheta.adelicOrbitAvg_add_eval_zero_left_add_invariant`: continuity on
  $\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$ and invariance of
  $\Psi_F(f)(g, x) + f(gx)$ under left translation by $1 \times F$.
* `NumberField.AdelicTheta.continuous_adelicOrbitAvg_zero`,
  `NumberField.AdelicTheta.adelicOrbitAvg_unitEmbedding_mul_zero`,
  `NumberField.AdelicTheta.ideleClassOrbitAvg`,
  `NumberField.AdelicTheta.continuous_ideleClassOrbitAvg`: continuity on
  $\mathrm{GL}_1(\mathbb{A}_F)$, invariance under $F^\times$, and continuous descent to the idele
  class group $C_F$.
* `NumberField.AdelicTheta.exists_compact_orbit_cover_section_mul_ideleNormOneDomain`,
  `NumberField.AdelicTheta.exists_schwartz_mul_add_rpow_bound_idealLattice`: reduction of compact
  sets in $\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$ to $(K \cdot E_F^1) \times D_F$ and
  inverse-power domination for $N > [F : \mathbb{Q}]$.
* `NumberField.AdelicTheta.factorizableSupportIdeal`,
  `NumberField.AdelicTheta.tsum_norm_factorizableAdelicSchwartz_mul_add_le`,
  `NumberField.AdelicTheta.tsum_norm_factorizableAdelicSchwartz_mul_le`,
  `NumberField.AdelicTheta.exists_fractionalIdeal_factorizable_bound`: for factorizable $f$,
  a fractional ideal $I_f \subset F$ depending only on the finite-place factors and $E_F^1$ (not
  on $f_\infty$, $\tau$, or $K \subset \mathbb{R}_{>0}$) bounding the $F^\times$-sum for
  $g \in \tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1$ and $(g, x) \in
  (\tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1) \times D_F$.
* `NumberField.AdelicTheta.adelicOrbitAvg_adelicGaussian_rat_pos`,
  `NumberField.AdelicTheta.exists_idele_toInfiniteIdele_one_lt_tsum_adelicGaussian`: intended-domain
  positivity witness on $\mathbb{Q}$ and sharpness counterexample showing that the factorizable
  fractional-ideal bound fails when only $g_\infty \in T_\infty \cdot E_\infty$ is constrained
  without restricting $g_f$ to a compact subset of $\mathrm{GL}_1(\mathbb{A}_{F,f})$.
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Topology
open scoped NNReal NumberField.AdeleRing Pointwise SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

section AdelicOrbitAvg

attribute [local instance] Classical.propDecidable

variable (F : Type*) [Field F] [NumberField F]

/-! ### Restriction to $\mathrm{GL}_1(\mathbb{A}_F)$ and closed archimedean section subgroup -/

/-- Restricting an adelic Schwartz--Bruhat function $f \in \mathcal{S}(\mathbb{A}_F)$ to
$\mathrm{GL}_1(\mathbb{A}_F)$ yields a continuous function $\mathrm{GL}_1(\mathbb{A}_F) \to
\mathbb{C}$. -/
@[continuity]
theorem continuous_adelicSchwartz_comp_coe {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F) :
    Continuous fun g : IdeleGroup (𝓞 F) F ↦ f (g : 𝔸[F]) :=
  (continuous_of_mem_adelicSchwartz F hf).comp Units.continuous_val

/-- The subgroup $T_\infty = \tau(\mathbb{R}_{>0}) \le \mathrm{GL}_1(\mathbb{A}_{F,\infty})$
determined by a continuous homomorphic section $\tau$ of the archimedean idele norm. -/
@[expose]
def infiniteSectionSubgroup (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) :
    Subgroup (InfiniteAdeleRing F)ˣ :=
  MonoidHom.range τ.toMonoidHom

omit [NumberField F] in
@[simp]
theorem coe_infiniteSectionSubgroup (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) :
    (infiniteSectionSubgroup F τ : Set (InfiniteAdeleRing F)ˣ) = Set.range τ := by
  rw [infiniteSectionSubgroup]
  exact MonoidHom.coe_range τ.toMonoidHom

/-- For any continuous homomorphic section $\tau$ of `infiniteIdeleNorm`, its image
$T_\infty = \tau(\mathbb{R}_{>0})$ is a closed subgroup of
$\mathrm{GL}_1(\mathbb{A}_{F,\infty})$. -/
theorem isClosed_infiniteSectionSubgroup (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    (hτ : Function.RightInverse τ (infiniteIdeleNorm F)) :
    IsClosed (infiniteSectionSubgroup F τ : Set (InfiniteAdeleRing F)ˣ) := by
  rw [coe_infiniteSectionSubgroup]
  exact isClosed_range_section_infiniteIdeleNorm F τ hτ

/-! ### The $F^\times$-orbit average $\Psi_F(f)(g, x)$ -/

/-- The $F^\times$-orbit average $\Psi_F(f)(g, x) := \sum_{\xi \in F^\times} f(g(\xi + x))$ for
$(g, x) \in \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
@[expose]
def adelicOrbitAvg (f : 𝔸[F] → ℂ) (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) : ℂ :=
  ∑' ξ : Fˣ, f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))

/-- Unfolding formula for `adelicOrbitAvg`. -/
theorem adelicOrbitAvg_def (f : 𝔸[F] → ℂ) (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F f g x = ∑' ξ : Fˣ, f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)) :=
  rfl

/-- Reindexing `adelicOrbitAvg` over nonzero field elements $\{ \xi \in F \mid \xi \ne 0 \}$. -/
theorem adelicOrbitAvg_eq_tsum_ne_zero (f : 𝔸[F] → ℂ) (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F f g x =
      ∑' ξ : {ξ : F // ξ ≠ 0}, f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ.1 + x)) :=
  (unitsEquivNeZero (G₀ := F)).tsum_eq
    (fun ξ : {ξ : F // ξ ≠ 0} ↦ f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ.1 + x)))

@[simp]
theorem adelicOrbitAvg_zero (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F 0 g x = 0 := by
  simp [adelicOrbitAvg_def]

@[simp]
theorem adelicOrbitAvg_smul (c : ℂ) (f : 𝔸[F] → ℂ) (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F (c • f) g x = c * adelicOrbitAvg F f g x := by
  simp [adelicOrbitAvg_def, tsum_mul_left]

/-! ### Uniform Weierstrass $M$-test convergence on compact subsets -/

private theorem exists_summable_factorizable_uniformOn
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    {Z₁ : Set (IdeleGroup (𝓞 F) F)} (hZ₁ : IsCompact Z₁)
    {Z₂ : Set 𝔸[F]} (hZ₂ : IsCompact Z₂) :
    ∃ u : Fˣ → ℝ, Summable u ∧ (∀ ξ : Fˣ, 0 ≤ u ξ) ∧
      ∀ g ∈ Z₁, ∀ x ∈ Z₂, ∀ ξ : Fˣ,
        ‖factorizableAdelicSchwartz F fInf K
          ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖ ≤ u ξ := by
  let C : Set (FiniteAdeleRing (𝓞 F) F) := factorizableFiniteSet F K
  have hC : IsCompact C := isCompact_factorizableFiniteSet F hKc hKeq
  let Gf : Set (FiniteAdeleRing (𝓞 F) F)ˣ := IdeleGroup.toFiniteIdele (𝓞 F) F '' Z₁
  have hGf : IsCompact Gf := hZ₁.image (continuous_toFiniteIdele F)
  let Xf : Set (FiniteAdeleRing (𝓞 F) F) := Prod.snd '' Z₂
  have hXf : IsCompact Xf := hZ₂.image continuous_snd
  obtain ⟨I, hI⟩ := exists_fractionalIdeal_of_isCompact_mul_add F hC hGf hXf
  let Kg : Set (InfiniteAdeleRing F)ˣ := toInfiniteIdele F '' Z₁
  have hKg : IsCompact Kg := hZ₁.image (continuous_toInfiniteIdele F)
  let Kx : Set (InfiniteAdeleRing F) := Prod.fst '' Z₂
  have hKx : IsCompact Kx := hZ₂.image continuous_fst
  obtain ⟨u, hu, hu_nonneg, _, hle⟩ :=
    exists_summable_schwartz_fractionalIdeal_units_uniform F I fInf hKg hKx
  refine ⟨u, hu, hu_nonneg, fun g hg x hx ξ ↦ ?_⟩
  rw [factorizableAdelicSchwartz_apply, norm_mul]
  have hfin_eq : ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2 =
      (IdeleGroup.toFiniteIdele (𝓞 F) F g : FiniteAdeleRing (𝓞 F) F) *
        (algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ : F) + x.2) := by
    rw [IdeleGroup.coe_toFiniteIdele]
    rfl
  by_cases hmem : ∀ v, ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2 v ∈ K v
  · have hmemC : (IdeleGroup.toFiniteIdele (𝓞 F) F g : FiniteAdeleRing (𝓞 F) F) *
        (algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ : F) + x.2) ∈ C := by
      rw [← hfin_eq]
      exact (mem_factorizableFiniteSet F).mpr hmem
    have hξI : (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) :=
      hI (IdeleGroup.toFiniteIdele (𝓞 F) F g) ⟨g, hg, rfl⟩ x.2 ⟨x, hx, rfl⟩ (ξ : F) hmemC
    have hinf_eq : ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).1 =
        (toInfiniteIdele F g : InfiniteAdeleRing F) *
          (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1) := by
      rw [AdeleRing.fst_mul, coe_toInfiniteIdele]
      rfl
    have hbound_inf := hle ξ hξI (toInfiniteIdele F g) ⟨g, hg, rfl⟩ x.1 ⟨x, hx, rfl⟩
    have hbound_fin := norm_factorizableFiniteIndicator_le_one F K
      ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2
    calc ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).1)‖ *
          ‖factorizableFiniteIndicator F K
            ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2‖
        ≤ ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).1)‖ * 1 :=
          mul_le_mul_of_nonneg_left hbound_fin (norm_nonneg _)
      _ = ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((toInfiniteIdele F g : InfiniteAdeleRing F) *
              (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1)))‖ := by
          rw [mul_one, hinf_eq]
      _ ≤ u ξ := hbound_inf
  · rw [factorizableFiniteIndicator_apply_of_notMem F hmem, norm_zero, mul_zero]
    exact hu_nonneg ξ

/-- **Uniform Weierstrass $M$-test for $\Psi_F(f)$**: for every Schwartz--Bruhat function
$f \in \mathcal{S}(\mathbb{A}_F)$ and every compact subset $Z \subseteq
\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$, there exists a summable family
$u : F^\times \to \mathbb{R}_{\ge 0}$ dominating $\|f(g(\xi + x))\|$ uniformly for $(g, x) \in Z$.
-/
theorem exists_summable_adelicOrbitAvg_uniformOn {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    {Z : Set (IdeleGroup (𝓞 F) F × 𝔸[F])} (hZ : IsCompact Z) :
    ∃ u : Fˣ → ℝ, Summable u ∧ (∀ ξ : Fˣ, 0 ≤ u ξ) ∧
      ∀ p ∈ Z, ∀ ξ : Fˣ, ‖f ((p.1 : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + p.2))‖ ≤ u ξ := by
  let Z₁ : Set (IdeleGroup (𝓞 F) F) := Prod.fst '' Z
  let Z₂ : Set 𝔸[F] := Prod.snd '' Z
  have hZ₁ : IsCompact Z₁ := hZ.image continuous_fst
  have hZ₂ : IsCompact Z₂ := hZ.image continuous_snd
  suffices hprod : ∃ u : Fˣ → ℝ, Summable u ∧ (∀ ξ : Fˣ, 0 ≤ u ξ) ∧
      ∀ g ∈ Z₁, ∀ x ∈ Z₂, ∀ ξ : Fˣ,
        ‖f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖ ≤ u ξ by
    obtain ⟨u, hu, hu_nonneg, hle⟩ := hprod
    exact ⟨u, hu, hu_nonneg, fun p hp ξ ↦ hle p.1 ⟨p, hp, rfl⟩ p.2 ⟨p, hp, rfl⟩ ξ⟩
  refine adelicSchwartz_induction F
    (P := fun h : 𝔸[F] → ℂ ↦ ∃ u : Fˣ → ℝ, Summable u ∧ (∀ ξ : Fˣ, 0 ≤ u ξ) ∧
      ∀ g ∈ Z₁, ∀ x ∈ Z₂, ∀ ξ : Fˣ, ‖h ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖ ≤ u ξ)
    ?_ ?_ ?_ ?_ hf
  · intro fInf K hKc _ hKeq
    exact exists_summable_factorizable_uniformOn F fInf hKc hKeq hZ₁ hZ₂
  · refine ⟨0, summable_zero, fun _ ↦ le_rfl, fun _ _ _ _ _ ↦ by simp⟩
  · rintro h₁ h₂ ⟨u₁, hu₁, hu₁_nonneg, hle₁⟩ ⟨u₂, hu₂, hu₂_nonneg, hle₂⟩
    refine ⟨u₁ + u₂, hu₁.add hu₂, fun ξ ↦ add_nonneg (hu₁_nonneg ξ) (hu₂_nonneg ξ),
      fun g hg x hx ξ ↦ ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hle₁ g hg x hx ξ) (hle₂ g hg x hx ξ))
  · rintro c h ⟨u, hu, hu_nonneg, hle⟩
    refine ⟨fun ξ ↦ ‖c‖ * u ξ, hu.mul_left ‖c‖, fun ξ ↦ mul_nonneg (norm_nonneg c) (hu_nonneg ξ),
      fun g hg x hx ξ ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hle g hg x hx ξ) (norm_nonneg c)

/-- Pointwise absolute convergence of $\sum_{\xi \in F^\times} f(g(\xi + x))$ for
$f \in \mathcal{S}(\mathbb{A}_F)$. -/
theorem summable_norm_adelicOrbitAvg {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    Summable fun ξ : Fˣ ↦ ‖f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖ := by
  obtain ⟨u, hu, -, hle⟩ :=
    exists_summable_adelicOrbitAvg_uniformOn F hf (isCompact_singleton (x := (g, x)))
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ξ ↦ hle (g, x) rfl ξ

/-- Pointwise summability of $\sum_{\xi \in F^\times} f(g(\xi + x))$ for
$f \in \mathcal{S}(\mathbb{A}_F)$. -/
theorem summable_adelicOrbitAvg {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    Summable fun ξ : Fˣ ↦ f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)) :=
  (summable_norm_adelicOrbitAvg F hf g x).of_norm

private def complSingletonZeroEquiv : {ξ : F // ξ ∉ ({0} : Finset F)} ≃ {ξ : F // ξ ≠ 0} where
  toFun ξ := ⟨ξ.1, Finset.notMem_singleton.mp ξ.2⟩
  invFun ξ := ⟨ξ.1, Finset.notMem_singleton.mpr ξ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise absolute convergence of the full sum $\sum_{\xi \in F} f(g(\xi + x))$ (including
$\xi = 0$) for $f \in \mathcal{S}(\mathbb{A}_F)$. -/
theorem summable_norm_adelicOrbit_all {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    Summable fun ξ : F ↦ ‖f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ + x))‖ := by
  have hsub : Summable fun ξ : {ξ : F // ξ ≠ 0} ↦
      ‖f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ.1 + x))‖ := by
    have he := (unitsEquivNeZero (G₀ := F)).symm.summable_iff (f := fun ξ : Fˣ ↦
      ‖f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖)
    exact he.mpr (summable_norm_adelicOrbitAvg F hf g x)
  rw [← Finset.summable_compl_iff ({0} : Finset F)]
  exact ((complSingletonZeroEquiv F).summable_iff (f := fun ξ : {ξ : F // ξ ≠ 0} ↦
    ‖f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ.1 + x))‖)).mpr hsub

/-- Pointwise summability of the full sum $\sum_{\xi \in F} f(g(\xi + x))$ for
$f \in \mathcal{S}(\mathbb{A}_F)$. -/
theorem summable_adelicOrbit_all {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    Summable fun ξ : F ↦ f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ + x)) :=
  (summable_norm_adelicOrbit_all F hf g x).of_norm

/-- Additivity of `adelicOrbitAvg` in $f \in \mathcal{S}(\mathbb{A}_F)$. -/
theorem adelicOrbitAvg_add {f₁ f₂ : 𝔸[F] → ℂ}
    (hf₁ : f₁ ∈ adelicSchwartz F) (hf₂ : f₂ ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F (f₁ + f₂) g x = adelicOrbitAvg F f₁ g x + adelicOrbitAvg F f₂ g x := by
  rw [adelicOrbitAvg_def, adelicOrbitAvg_def, adelicOrbitAvg_def]
  exact (summable_adelicOrbitAvg F hf₁ g x).tsum_add (summable_adelicOrbitAvg F hf₂ g x)

/-- **Uniform convergence on compact subsets**: for $f \in \mathcal{S}(\mathbb{A}_F)$ and any
compact $Z \subseteq \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$, the finite partial sums of
$\Psi_F(f)$ converge uniformly on $Z$. -/
theorem tendstoUniformlyOn_adelicOrbitAvg {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    {Z : Set (IdeleGroup (𝓞 F) F × 𝔸[F])} (hZ : IsCompact Z) :
    TendstoUniformlyOn
      (fun s : Finset Fˣ ↦ fun p : IdeleGroup (𝓞 F) F × 𝔸[F] ↦
        ∑ ξ ∈ s, f ((p.1 : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + p.2)))
      (fun p : IdeleGroup (𝓞 F) F × 𝔸[F] ↦ adelicOrbitAvg F f p.1 p.2)
      atTop Z := by
  obtain ⟨u, hu, -, hle⟩ := exists_summable_adelicOrbitAvg_uniformOn F hf hZ
  simpa only [adelicOrbitAvg_def] using tendstoUniformlyOn_tsum hu fun ξ p hp ↦ hle p hp ξ

/-! ### Continuity and $(F^\times \times F)$-invariance properties -/

/-- Continuity of $\Psi_F(f)$ on every compact subset
$Z \subseteq \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
theorem continuousOn_adelicOrbitAvg {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    {Z : Set (IdeleGroup (𝓞 F) F × 𝔸[F])} (hZ : IsCompact Z) :
    ContinuousOn (fun p : IdeleGroup (𝓞 F) F × 𝔸[F] ↦ adelicOrbitAvg F f p.1 p.2) Z := by
  obtain ⟨u, hu, -, hle⟩ := exists_summable_adelicOrbitAvg_uniformOn F hf hZ
  have hterm (ξ : Fˣ) :
      ContinuousOn (fun p : IdeleGroup (𝓞 F) F × 𝔸[F] ↦
        f ((p.1 : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + p.2))) Z := by
    refine ((continuous_of_mem_adelicSchwartz F hf).comp ?_).continuousOn
    exact (Units.continuous_val.comp continuous_fst).mul (continuous_const.add continuous_snd)
  simpa only [adelicOrbitAvg_def] using continuousOn_tsum hterm hu fun ξ p hp ↦ hle p hp ξ

/-- **Joint continuity**: for $f \in \mathcal{S}(\mathbb{A}_F)$, $\Psi_F(f)(g, x)$ is a
continuous function of $(g, x) \in \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
@[continuity]
theorem continuous_adelicOrbitAvg {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F) :
    Continuous fun p : IdeleGroup (𝓞 F) F × 𝔸[F] ↦ adelicOrbitAvg F f p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨Z, hZ_comp, hZ_mem⟩ := exists_compact_mem_nhds p
  exact (continuousOn_adelicOrbitAvg F hf hZ_comp).continuousAt hZ_mem

/-- Adding the $\xi = 0$ term $f(gx)$ recovers the sum over all $\xi \in F$:
$\Psi_F(f)(g, x) + f(gx) = \sum_{\xi \in F} f(g(\xi + x))$. -/
theorem adelicOrbitAvg_add_eval_zero_eq_tsum {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F f g x + f ((g : 𝔸[F]) * x) =
      ∑' ξ : F, f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ + x)) := by
  have hsum := summable_adelicOrbit_all F hf g x
  have hsplit := hsum.sum_add_tsum_subtype_compl ({0} : Finset F)
  simp only [Finset.sum_singleton, map_zero, zero_add] at hsplit
  have htsum : (∑' ξ : {ξ : F // ξ ∉ ({0} : Finset F)},
      f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ.1 + x))) = adelicOrbitAvg F f g x := by
    rw [adelicOrbitAvg_eq_tsum_ne_zero]
    exact (complSingletonZeroEquiv F).tsum_eq
      fun ξ : {ξ : F // ξ ≠ 0} ↦ f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ.1 + x))
  rw [htsum, add_comm] at hsplit
  exact hsplit

/-- **Additive $(1 \times F)$-invariance**: for $f \in \mathcal{S}(\mathbb{A}_F)$, the function
$(g, x) \mapsto \Psi_F(f)(g, x) + f(gx)$ is invariant under the left translation action of
$1 \times F \subset \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
theorem adelicOrbitAvg_add_eval_zero_left_add_invariant {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (a : F) (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F f g (algebraMap F 𝔸[F] a + x) +
        f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] a + x)) =
      adelicOrbitAvg F f g x + f ((g : 𝔸[F]) * x) := by
  rw [adelicOrbitAvg_add_eval_zero_eq_tsum F hf, adelicOrbitAvg_add_eval_zero_eq_tsum F hf]
  have h := (Equiv.addRight a).tsum_eq fun η : F ↦
    f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] η + x))
  refine (tsum_congr fun ξ ↦ ?_).trans h
  change f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ξ + (algebraMap F 𝔸[F] a + x))) =
    f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ + a) + x))
  rw [map_add, add_assoc]

/-- Continuity of the completed sum $(g, x) \mapsto \Psi_F(f)(g, x) + f(gx)$ on
$\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
@[continuity]
theorem continuous_adelicOrbitAvg_add_eval_zero {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F) :
    Continuous fun p : IdeleGroup (𝓞 F) F × 𝔸[F] ↦
      adelicOrbitAvg F f p.1 p.2 + f ((p.1 : 𝔸[F]) * p.2) :=
  (continuous_adelicOrbitAvg F hf).add <| (continuous_of_mem_adelicSchwartz F hf).comp <|
    (Units.continuous_val.comp continuous_fst).mul continuous_snd

/-- **Continuity at $x = 0$**: for $f \in \mathcal{S}(\mathbb{A}_F)$, $g \mapsto \Psi_F(f)(g, 0)$
is a continuous function on $\mathrm{GL}_1(\mathbb{A}_F)$. -/
@[continuity]
theorem continuous_adelicOrbitAvg_zero {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F) :
    Continuous fun g : IdeleGroup (𝓞 F) F ↦ adelicOrbitAvg F f g 0 :=
  (continuous_adelicOrbitAvg F hf).comp (continuous_id.prodMk continuous_const)

/-- Joint $F^\times$-equivariance: $\Psi_F(f)(\gamma g, \gamma^{-1} x) = \Psi_F(f)(g, x)$ for all
$\gamma \in F^\times$ and $(g, x) \in \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
theorem adelicOrbitAvg_unitEmbedding_mul_inv_smul (f : 𝔸[F] → ℂ) (γ : Fˣ)
    (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F f (IdeleGroup.unitEmbedding (𝓞 F) F γ * g)
        ((((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) * x) =
      adelicOrbitAvg F f g x := by
  rw [adelicOrbitAvg_def, adelicOrbitAvg_def]
  have h := (Equiv.mulLeft γ).tsum_eq fun η : Fˣ ↦
    f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (η : F) + x))
  refine (tsum_congr fun ξ ↦ ?_).trans h
  change f (((IdeleGroup.unitEmbedding (𝓞 F) F γ * g : IdeleGroup (𝓞 F) F) : 𝔸[F]) *
      (algebraMap F 𝔸[F] (ξ : F) +
        (((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) * x)) =
    f ((g : 𝔸[F]) * (algebraMap F 𝔸[F] ((γ * ξ : Fˣ) : F) + x))
  congr 1
  rw [Units.val_mul, mul_assoc,
    mul_left_comm (IdeleGroup.unitEmbedding (𝓞 F) F γ : 𝔸[F]) (g : 𝔸[F]), mul_add]
  congr 2
  · rw [IdeleGroup.val_unitEmbedding_apply, ← map_mul, ← Units.val_mul]
  · rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- **Left $F^\times$-invariance**: for any $f : \mathbb{A}_F \to \mathbb{C}$, the function
$g \mapsto \Psi_F(f)(g, 0)$ is invariant under left translation by $F^\times \subset
\mathrm{GL}_1(\mathbb{A}_F)$. -/
theorem adelicOrbitAvg_unitEmbedding_mul_zero (f : 𝔸[F] → ℂ) (γ : Fˣ)
    (g : IdeleGroup (𝓞 F) F) :
    adelicOrbitAvg F f (IdeleGroup.unitEmbedding (𝓞 F) F γ * g) 0 =
      adelicOrbitAvg F f g 0 := by
  simpa only [mul_zero] using adelicOrbitAvg_unitEmbedding_mul_inv_smul F f γ g 0

/-- Joint $(F^\times \times F)$-invariance of $(g, x) \mapsto \Psi_F(f)(g, x) + f(gx)$. -/
theorem adelicOrbitAvg_add_eval_zero_equivariant {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F)
    (γ : Fˣ) (a : F) (g : IdeleGroup (𝓞 F) F) (x : 𝔸[F]) :
    adelicOrbitAvg F f (IdeleGroup.unitEmbedding (𝓞 F) F γ * g)
          (algebraMap F 𝔸[F] a +
            (((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) * x) +
        f (((IdeleGroup.unitEmbedding (𝓞 F) F γ * g : IdeleGroup (𝓞 F) F) : 𝔸[F]) *
          (algebraMap F 𝔸[F] a +
            (((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) * x)) =
      adelicOrbitAvg F f g x + f ((g : 𝔸[F]) * x) := by
  rw [adelicOrbitAvg_add_eval_zero_left_add_invariant F hf a]
  rw [adelicOrbitAvg_unitEmbedding_mul_inv_smul]
  congr 2
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel_comm]

/-- Descent of $g \mapsto \Psi_F(f)(g, 0)$ to a function on the idele class group
$C_F = \mathrm{GL}_1(\mathbb{A}_F) / F^\times$. -/
@[expose]
def ideleClassOrbitAvg (f : 𝔸[F] → ℂ) : IdeleClassGroup (𝓞 F) F → ℂ :=
  Quotient.lift (fun g : IdeleGroup (𝓞 F) F ↦ adelicOrbitAvg F f g 0) fun g₁ g₂ h ↦ by
    change QuotientGroup.leftRel (IdeleGroup.principalSubgroup (𝓞 F) F) g₁ g₂ at h
    rw [QuotientGroup.leftRel_apply] at h
    obtain ⟨γ, hγ⟩ := h
    have hg₂ : g₂ = IdeleGroup.unitEmbedding (𝓞 F) F γ * g₁ := by
      calc g₂ = g₁ * (g₁⁻¹ * g₂) := (mul_inv_cancel_left g₁ g₂).symm
        _ = g₁ * IdeleGroup.unitEmbedding (𝓞 F) F γ := by rw [← hγ]
        _ = IdeleGroup.unitEmbedding (𝓞 F) F γ * g₁ := mul_comm _ _
    rw [hg₂, adelicOrbitAvg_unitEmbedding_mul_zero]

@[simp]
theorem ideleClassOrbitAvg_mk (f : 𝔸[F] → ℂ) (g : IdeleGroup (𝓞 F) F) :
    ideleClassOrbitAvg F f (g : IdeleClassGroup (𝓞 F) F) = adelicOrbitAvg F f g 0 :=
  rfl

/-- Continuity of the descended idele-class-group average
`ideleClassOrbitAvg F f : C_F → ℂ` for $f \in \mathcal{S}(\mathbb{A}_F)$. -/
@[continuity]
theorem continuous_ideleClassOrbitAvg {f : 𝔸[F] → ℂ} (hf : f ∈ adelicSchwartz F) :
    Continuous (ideleClassOrbitAvg F f) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_adelicOrbitAvg_zero F hf)

/-! ### Reduction to $(K \cdot E_F^1) \times D_F$ and inverse-power bounds -/

/-- Any compact subset $Z \subseteq \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$ is covered
by finitely many $(F^\times \times F)$-translates of $(\tilde{\tau}(K) \cdot E_F^1) \times D_F$,
where $K \subseteq \mathbb{R}_{>0}$ is compact and $\tau$ is any continuous homomorphic section
of `infiniteIdeleNorm`. -/
theorem exists_compact_orbit_cover_section_mul_ideleNormOneDomain
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) (hτ : Function.RightInverse τ (infiniteIdeleNorm F))
    {Z : Set (IdeleGroup (𝓞 F) F × 𝔸[F])} (hZ : IsCompact Z) :
    ∃ (K : Set ℝ≥0ˣ) (S₁ : Finset Fˣ) (S₂ : Finset F), IsCompact K ∧
      ∀ p ∈ Z, ∃ γ ∈ S₁, ∃ a ∈ S₂,
        ∃ g₀ ∈ (liftInfiniteNormSection F τ '' K) * ideleNormOneDomain F,
        ∃ x₀ ∈ adeleFundamentalDomain F,
          p.1 = IdeleGroup.unitEmbedding (𝓞 F) F γ * g₀ ∧
          p.2 = (((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) *
            (algebraMap F 𝔸[F] a + x₀) := by
  classical
  have hZ₁ : IsCompact (Prod.fst '' Z) := hZ.image continuous_fst
  have hZ₂ : IsCompact (Prod.snd '' Z) := hZ.image continuous_snd
  obtain ⟨K, S₁, hK, hcov₁⟩ :=
    exists_finset_subset_iUnion_liftSection_mul_ideleNormOneDomain F τ hτ hZ₁
  let W₂ : Set 𝔸[F] :=
    ⋃ γ ∈ S₁, ((IdeleGroup.unitEmbedding (𝓞 F) F γ : 𝔸[F]) * ·) '' (Prod.snd '' Z)
  have hW₂ : IsCompact W₂ :=
    S₁.isCompact_biUnion fun γ _ ↦ hZ₂.image (continuous_const.mul continuous_id)
  obtain ⟨S₂, hcov₂⟩ := exists_finset_subset_iUnion_adeleFundamentalDomain F hW₂
  refine ⟨K, S₁, S₂, hK, fun p hp ↦ ?_⟩
  obtain ⟨γ, hγ, g₀, hg₀, hg_eq⟩ := Set.mem_iUnion₂.mp (hcov₁ ⟨p, hp, rfl⟩)
  have hmemW₂ : (IdeleGroup.unitEmbedding (𝓞 F) F γ : 𝔸[F]) * p.2 ∈ W₂ :=
    Set.mem_iUnion₂.mpr ⟨γ, hγ, p.2, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨a, ha, x₀, hx₀, hx_eq⟩ := Set.mem_iUnion₂.mp (hcov₂ hmemW₂)
  refine ⟨γ, hγ, a, ha, g₀, hg₀, x₀, hx₀, hg_eq.symm, ?_⟩
  calc p.2 = (((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) *
          ((IdeleGroup.unitEmbedding (𝓞 F) F γ : 𝔸[F]) * p.2) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = (((IdeleGroup.unitEmbedding (𝓞 F) F γ)⁻¹ : IdeleGroup (𝓞 F) F) : 𝔸[F]) *
          (algebraMap F 𝔸[F] a + x₀) := by
        rw [← hx_eq]

/-- **Archimedean inverse-power domination**: for any
$f_\infty \in \mathcal{S}(\mathbb{A}_{F,\infty})$, invertible fractional ideal $I \subset F$,
exponent $N > [F : \mathbb{Q}]$, and compact subsets
$K_g \subseteq \mathrm{GL}_1(\mathbb{A}_{F,\infty})$ and $K_x \subseteq \mathbb{A}_{F,\infty}$,
there exist $C \ge 0$ and a finite exclusion set $B \subset I$ such that $\|f_\infty(g_\infty(\xi +
x_\infty))\| \le C \|g_\infty(\xi + x_\infty)\|^{-N}$ uniformly for $\xi \in I \setminus B$ and
$(g_\infty, x_\infty) \in K_g \times K_x$, and the dominating series converges uniformly on
$K_g \times K_x$ to a continuous function. -/
theorem exists_schwartz_mul_add_rpow_bound_idealLattice
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {N : ℕ} (hN : Module.finrank ℚ F < N)
    {Kg : Set (InfiniteAdeleRing F)ˣ} (hKg : IsCompact Kg)
    {Kx : Set (InfiniteAdeleRing F)} (hKx : IsCompact Kx) :
    ∃ (C : ℝ) (B : Finset (mixedEmbedding.idealLattice F I)),
      0 ≤ C ∧
      (∀ ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B}, ∀ g ∈ Kg, ∀ x ∈ Kx,
        ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
          ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x))‖ ≤
          C * ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x)‖ ^ (-(N : ℝ))) ∧
      TendstoUniformlyOn
        (fun s : Finset {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B} ↦
          fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
            ∑ ℓ ∈ s, ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
              ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-(N : ℝ)))
        (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          ∑' ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B},
            ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
              ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-(N : ℝ)))
        atTop (Kg ×ˢ Kx) ∧
      ContinuousOn
        (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          ∑' ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B},
            ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
              ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-(N : ℝ)))
        (Kg ×ˢ Kx) := by
  have hNreal : (Module.finrank ℚ F : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨B, u, hu, -, hdom⟩ :=
    exists_finset_summable_norm_mul_add_rpow_idealLattice F I hNreal hKg hKx
  have hB_unif : TendstoUniformlyOn
      (fun s : Finset {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B} ↦
        fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          ∑ ℓ ∈ s, ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-(N : ℝ)))
      (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
        ∑' ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B},
          ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-(N : ℝ)))
      atTop (Kg ×ˢ Kx) := by
    refine tendstoUniformlyOn_tsum hu fun ℓ p hp ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hdom ℓ p.1 hp.1 p.2 hp.2).2
  have hB_cont : ContinuousOn
      (fun p : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
        ∑' ℓ : {ℓ : mixedEmbedding.idealLattice F I // ℓ ∉ B},
          ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F p.2)‖ ^ (-(N : ℝ)))
      (Kg ×ˢ Kx) := by
    refine continuousOn_tsum (fun ℓ p hp ↦ ContinuousAt.continuousWithinAt ?_) hu
      fun ℓ p hp ↦ ?_
    · have hcont_prod : Continuous fun q : (InfiniteAdeleRing F)ˣ × InfiniteAdeleRing F ↦
          InfiniteAdeleRing.ringEquiv_mixedSpace F (q.1 : InfiniteAdeleRing F) *
            ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F q.2) :=
        ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
          (Units.continuous_val.comp continuous_fst)).mul
          (continuous_const.add
            ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_snd))
      exact (hcont_prod.norm.continuousAt).rpow continuousAt_const
        (Or.inl (hdom ℓ p.1 hp.1 p.2 hp.2).1.ne')
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (hdom ℓ p.1 hp.1 p.2 hp.2).2
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ z : mixedSpace F, (1 + ‖z‖) ^ N * ‖fInf z‖ ≤ C₀ :=
    ⟨_, fun z ↦ by
      simpa using fInf.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
        le_rfl le_rfl z⟩
  have hC₀_nonneg : 0 ≤ C₀ := by
    have h0 := hC₀ 0
    have hpos : 0 ≤ (1 + ‖(0 : mixedSpace F)‖) ^ N * ‖fInf 0‖ := by positivity
    linarith
  refine ⟨C₀, B, hC₀_nonneg, fun ℓ g hg x hx ↦ ?_, hB_unif, hB_cont⟩
  set z : mixedSpace F :=
    InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) *
      ((ℓ.1 : mixedSpace F) + InfiniteAdeleRing.ringEquiv_mixedSpace F x)
  have hz_pos : 0 < ‖z‖ := (hdom ℓ g hg x hx).1
  have hpow : ‖z‖ ^ N ≤ (1 + ‖z‖) ^ N :=
    pow_le_pow_left₀ (norm_nonneg z) (by linarith) N
  have hmul : ‖z‖ ^ N * ‖fInf z‖ ≤ C₀ := by
    calc ‖z‖ ^ N * ‖fInf z‖
        ≤ (1 + ‖z‖) ^ N * ‖fInf z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C₀ := hC₀ z
  have hzN_pos : 0 < ‖z‖ ^ N := pow_pos hz_pos N
  rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hzN_pos]
  calc ‖fInf z‖ * ‖z‖ ^ N = ‖z‖ ^ N * ‖fInf z‖ := mul_comm _ _
    _ ≤ C₀ := hmul

/-! ### Factorizable fractional-ideal bound independent of $f_\infty$ and $K$ -/

/-- For a family of compact local subsets $K_v \subseteq F_v$ equal to $\mathcal{O}_{F_v}$
cofinitely often, a canonical invertible fractional ideal $I_f \subset F$ depending only on $F$,
$(K_v)_v$, and the fundamental domain $E_F^1$ (and independent of any archimedean Schwartz factor
$f_\infty$, any norm section $\tau$, or any compact $K_0 \subseteq \mathbb{R}_{>0}$). -/
def factorizableSupportIdeal
    (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F))
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  (exists_fractionalIdeal_of_isCompact_mul_add F
    (isCompact_factorizableFiniteSet F hKc hKeq)
    (isCompact_toFiniteIdele_ideleNormOneDomain F)
    FiniteAdeleRing.isCompact_integralAdeles).choose

/-- Membership specification for `factorizableSupportIdeal`: for every section $\tau$, every
$g \in \tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1$, every $x \in D_F$, and every $\xi \in F$, if
$\prod_v 1_{K_v}(g_v(\xi + x_v)) \ne 0$, then $\xi \in I_f$. -/
theorem factorizableSupportIdeal_spec
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    {g : IdeleGroup (𝓞 F) F}
    (hg : g ∈ Set.range (liftInfiniteNormSection F τ) * ideleNormOneDomain F)
    {x : 𝔸[F]} (hx : x ∈ adeleFundamentalDomain F) {ξ : F}
    (hsupp : factorizableFiniteIndicator F K
      ((g : 𝔸[F]).2 * (algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ + x.2)) ≠ 0) :
    ξ ∈ (factorizableSupportIdeal F K hKc hKeq : FractionalIdeal (𝓞 F)⁰ F) := by
  have hspec := (exists_fractionalIdeal_of_isCompact_mul_add F
    (isCompact_factorizableFiniteSet F hKc hKeq)
    (isCompact_toFiniteIdele_ideleNormOneDomain F)
    FiniteAdeleRing.isCompact_integralAdeles).choose_spec
  have hgfin : IdeleGroup.toFiniteIdele (𝓞 F) F g ∈
      IdeleGroup.toFiniteIdele (𝓞 F) F '' ideleNormOneDomain F := by
    rw [← image_toFiniteIdele_range_liftInfiniteNormSection_mul_ideleNormOneDomain F τ]
    exact ⟨g, hg, rfl⟩
  have hxfin : x.2 ∈ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    (mem_adeleFundamentalDomain F).mp hx |>.2
  have hmemC : (IdeleGroup.toFiniteIdele (𝓞 F) F g : FiniteAdeleRing (𝓞 F) F) *
      (algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ + x.2) ∈ factorizableFiniteSet F K := by
    rw [mem_factorizableFiniteSet, IdeleGroup.coe_toFiniteIdele]
    exact (factorizableFiniteIndicator_ne_zero_iff F).mp hsupp
  exact hspec (IdeleGroup.toFiniteIdele (𝓞 F) F g) hgfin x.2 hxfin ξ hmemC

/-- **Factorizable domination on $(\tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1) \times D_F$**:
with $I_f$ given by `factorizableSupportIdeal` (independent of $f_\infty$, $\tau$, $g$, and $x$),
$$\sum_{\xi \in F^\times} |f(g(\xi + x))| \le \sum_{\xi \in I_f \setminus \{0\}}
|f_\infty(g_\infty(\xi + x_\infty))|$$
for all $f_\infty \in \mathcal{S}(\mathbb{A}_{F,\infty})$, all sections $\tau$, all
$g \in \tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1$, and all $x \in D_F$. -/
theorem tsum_norm_factorizableAdelicSchwartz_mul_add_le
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    {g : IdeleGroup (𝓞 F) F}
    (hg : g ∈ Set.range (liftInfiniteNormSection F τ) * ideleNormOneDomain F)
    {x : 𝔸[F]} (hx : x ∈ adeleFundamentalDomain F) :
    ∑' ξ : Fˣ, ‖factorizableAdelicSchwartz F fInf K
        ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖ ≤
      ∑' ξ : {ξ : Fˣ //
          (ξ : F) ∈ (factorizableSupportIdeal F K hKc hKeq : FractionalIdeal (𝓞 F)⁰ F)},
        ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((toInfiniteIdele F g : InfiniteAdeleRing F) *
            (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) + x.1)))‖ := by
  classical
  set I := factorizableSupportIdeal F K hKc hKeq
  let a : Fˣ → ℝ := fun ξ ↦
    ‖factorizableAdelicSchwartz F fInf K ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x))‖
  let b : Fˣ → ℝ := fun ξ ↦
    if (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) then
      ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((toInfiniteIdele F g : InfiniteAdeleRing F) *
          (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1)))‖
    else 0
  have hb_sum : Summable b := by
    have hinf := summable_norm_schwartz_fractionalIdeal_units F I fInf (toInfiniteIdele F g) x.1
    let s : Set Fˣ := {ξ : Fˣ | (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}
    have hind : Summable (s.indicator fun ξ : Fˣ ↦
        ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((toInfiniteIdele F g : InfiniteAdeleRing F) *
            (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1)))‖) :=
      (summable_subtype_iff_indicator (s := s)).mp hinf
    refine hind.congr fun ξ ↦ ?_
    by_cases hξ : (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)
    · simp [b, s, hξ]
    · simp [b, s, hξ]
  have ha_le_b (ξ : Fˣ) : a ξ ≤ b ξ := by
    dsimp only [a, b]
    rw [factorizableAdelicSchwartz_apply, norm_mul]
    have hfin_eq : ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2 =
        (g : 𝔸[F]).2 * (algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ : F) + x.2) :=
      rfl
    have hinf_eq : ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).1 =
        (toInfiniteIdele F g : InfiniteAdeleRing F) *
          (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1) := by
      rw [AdeleRing.fst_mul, coe_toInfiniteIdele]
      rfl
    by_cases hsupp : factorizableFiniteIndicator F K
        ((g : 𝔸[F]).2 * (algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ : F) + x.2)) = 0
    · rw [hfin_eq, hsupp, norm_zero, mul_zero]
      split_ifs <;> positivity
    · have hξI : (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) :=
        factorizableSupportIdeal_spec F hKc hKeq τ hg hx hsupp
      simp only [hξI, ↓reduceIte]
      have h1 := norm_factorizableFiniteIndicator_le_one F K
        ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2
      calc ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
              ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).1)‖ *
            ‖factorizableFiniteIndicator F K
              ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).2‖
          ≤ ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
              ((g : 𝔸[F]) * (algebraMap F 𝔸[F] (ξ : F) + x)).1)‖ * 1 :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
              ((toInfiniteIdele F g : InfiniteAdeleRing F) *
                (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1)))‖ := by
            rw [mul_one, hinf_eq]
  have ha_sum : Summable a :=
    hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_le_b
  have hle_tsum : ∑' ξ : Fˣ, a ξ ≤ ∑' ξ : Fˣ, b ξ :=
    ha_sum.tsum_le_tsum ha_le_b hb_sum
  have hb_eq : ∑' ξ : Fˣ, b ξ =
      ∑' ξ : {ξ : Fˣ // (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)},
        ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((toInfiniteIdele F g : InfiniteAdeleRing F) *
            (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) + x.1)))‖ := by
    let s : Set Fˣ := {ξ : Fˣ | (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}
    have hts := (tsum_subtype s fun ξ : Fˣ ↦
      ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((toInfiniteIdele F g : InfiniteAdeleRing F) *
          (algebraMap F (InfiniteAdeleRing F) (ξ : F) + x.1)))‖).symm
    refine (tsum_congr fun ξ ↦ ?_).trans hts
    by_cases hξ : (ξ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F)
    · simp [b, s, hξ]
    · simp [b, s, hξ]
  exact hle_tsum.trans_eq hb_eq

/-- **Factorizable bound at $x = 0$**: for any factorizable Schwartz--Bruhat function
$f = f_\infty \otimes \prod_v 1_{K_v}$ with $I_f$ given by `factorizableSupportIdeal`
(depending only on $(K_v)_v$ and $E_F^1$),
$$\sum_{\xi \in F^\times} |f(\xi g)| \le \sum_{\xi \in I_f \setminus \{0\}}
|f_\infty(\xi g_\infty)|$$
for every $g \in \tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1$. -/
theorem tsum_norm_factorizableAdelicSchwartz_mul_le
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    {g : IdeleGroup (𝓞 F) F}
    (hg : g ∈ Set.range (liftInfiniteNormSection F τ) * ideleNormOneDomain F) :
    ∑' ξ : Fˣ, ‖factorizableAdelicSchwartz F fInf K (algebraMap F 𝔸[F] (ξ : F) * (g : 𝔸[F]))‖ ≤
      ∑' ξ : {ξ : Fˣ //
          (ξ : F) ∈ (factorizableSupportIdeal F K hKc hKeq : FractionalIdeal (𝓞 F)⁰ F)},
        ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) *
            (toInfiniteIdele F g : InfiniteAdeleRing F)))‖ := by
  have h := tsum_norm_factorizableAdelicSchwartz_mul_add_le F hKc hKeq fInf τ hg
    (zero_mem_adeleFundamentalDomain F)
  simpa only [add_zero, mul_comm (g : 𝔸[F]), Prod.fst_zero,
    mul_comm (toInfiniteIdele F g : InfiniteAdeleRing F)] using h

/-- Uniform existential formulation of the factorizable bound: given compact local factors
$(K_v)_v$ equal to $\mathcal{O}_{F_v}$ cofinitely often (in particular $K_v \subseteq
\mathcal{O}_{F_v}$ compact open), there exists an invertible fractional ideal $I_f$ independent of
$f_\infty$, $\tau$, and $g \in \tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1$ satisfying the
factorizable upper bound. -/
theorem exists_fractionalIdeal_factorizable_bound
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    ∃ I_f : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
        (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
        {g : IdeleGroup (𝓞 F) F},
        g ∈ Set.range (liftInfiniteNormSection F τ) * ideleNormOneDomain F →
          ∑' ξ : Fˣ, ‖factorizableAdelicSchwartz F fInf K
              (algebraMap F 𝔸[F] (ξ : F) * (g : 𝔸[F]))‖ ≤
            ∑' ξ : {ξ : Fˣ // (ξ : F) ∈ (I_f : FractionalIdeal (𝓞 F)⁰ F)},
              ‖fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F
                (algebraMap F (InfiniteAdeleRing F) (ξ.1 : F) *
                  (toInfiniteIdele F g : InfiniteAdeleRing F)))‖ :=
  ⟨factorizableSupportIdeal F K hKc hKeq,
    fun fInf τ _ hg ↦ tsum_norm_factorizableAdelicSchwartz_mul_le F hKc hKeq fInf τ hg⟩

/-! ### Non-vacuity witness and sharpness counterexample on $\mathbb{Q}$ -/

/-- **Intended-domain non-vacuity**: on $\mathbb{Q}$, the standard adelic Gaussian belongs to
$\mathcal{S}(\mathbb{A}_\mathbb{Q})$, the basepoint $(1, 0)$ lies in
$(s_\mathbb{Q}(\mathbb{R}_{>0}) \cdot E_\mathbb{Q}^1) \times D_\mathbb{Q}$, and its orbit
average at $(1, 0)$ has strictly positive real part. -/
theorem adelicOrbitAvg_adelicGaussian_rat_pos :
    ((1 : IdeleGroup (𝓞 ℚ) ℚ), (0 : 𝔸[ℚ])) ∈
      (canonicalSectionImage ℚ * ideleNormOneDomain ℚ) ×ˢ adeleFundamentalDomain ℚ ∧
    adelicGaussian ℚ ∈ adelicSchwartz ℚ ∧
    0 < (adelicOrbitAvg ℚ (adelicGaussian ℚ) 1 0).re := by
  have h1_mem : (1 : IdeleGroup (𝓞 ℚ) ℚ) ∈
      canonicalSectionImage ℚ * ideleNormOneDomain ℚ := by
    simpa only [one_mul] using Set.mul_mem_mul
      ((mem_canonicalSectionImage ℚ).mpr ⟨1, map_one _⟩)
      (one_mem_ideleNormOneDomain ℚ)
  have hmem : ((1 : IdeleGroup (𝓞 ℚ) ℚ), (0 : 𝔸[ℚ])) ∈
      (canonicalSectionImage ℚ * ideleNormOneDomain ℚ) ×ˢ adeleFundamentalDomain ℚ :=
    ⟨h1_mem, zero_mem_adeleFundamentalDomain ℚ⟩
  have hsch : adelicGaussian ℚ ∈ adelicSchwartz ℚ := adelicGaussian_mem_adelicSchwartz ℚ
  have hsum := summable_adelicOrbitAvg ℚ hsch 1 0
  have hterm (ξ : ℚˣ) :
      0 ≤ (adelicGaussian ℚ ((1 : 𝔸[ℚ]) * (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) + 0))).re := by
    rw [one_mul, add_zero, adelicGaussian_algebraMap]
    split_ifs
    · exact (TauCeti.LFunctions.archGaussian_re_pos _ _).le
    · exact le_rfl
  have h1pos :
      0 < (adelicGaussian ℚ ((1 : 𝔸[ℚ]) * (algebraMap ℚ 𝔸[ℚ] ((1 : ℚˣ) : ℚ) + 0))).re := by
    rw [one_mul, add_zero, Units.val_one, adelicGaussian_algebraMap]
    have hmemO : (1 : ℚ) ∈ (algebraMap (𝓞 ℚ) ℚ).range := ⟨1, map_one _⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmemO h]
    exact TauCeti.LFunctions.archGaussian_re_pos _ _
  have hre_sum : Summable fun ξ : ℚˣ ↦
      (adelicGaussian ℚ ((1 : 𝔸[ℚ]) * (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) + 0))).re :=
    Complex.reCLM.summable hsum
  have hre_eq : (adelicOrbitAvg ℚ (adelicGaussian ℚ) 1 0).re =
      ∑' ξ : ℚˣ, (adelicGaussian ℚ ((1 : 𝔸[ℚ]) * (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) + 0))).re := by
    rw [adelicOrbitAvg_def]
    exact Complex.reCLM.map_tsum hsum
  have hle : (adelicGaussian ℚ ((1 : 𝔸[ℚ]) * (algebraMap ℚ 𝔸[ℚ] ((1 : ℚˣ) : ℚ) + 0))).re ≤
      ∑' ξ : ℚˣ, (adelicGaussian ℚ ((1 : 𝔸[ℚ]) * (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) + 0))).re :=
    hre_sum.le_tsum (1 : ℚˣ) fun ξ _ ↦ hterm ξ
  exact ⟨hmem, hsch, by linarith⟩

/-- **Hypothesis sharpness for the factorizable bound**: if `g` is allowed to vary with an
unconstrained finite component while `toInfiniteIdele ℚ g = 1` (so `toInfiniteIdele ℚ g ∈
canonicalInfiniteSectionImage ℚ * infiniteNormOneDomain ℚ`), then for `f = adelicGaussian ℚ` no
fractional ideal `I_f` can satisfy the factorizable upper bound. -/
theorem exists_idele_toInfiniteIdele_one_lt_tsum_adelicGaussian
    (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
    ∃ g : IdeleGroup (𝓞 ℚ) ℚ,
      toInfiniteIdele ℚ g = 1 ∧
      toInfiniteIdele ℚ g ∈ canonicalInfiniteSectionImage ℚ * infiniteNormOneDomain ℚ ∧
      ∑' ξ : {ξ : ℚˣ // (ξ : ℚ) ∈ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)},
          ‖TauCeti.LFunctions.archGaussian (1 : mixedEmbedding.realSpace ℚ)
            (mixedEmbedding ℚ (ξ.1 : ℚ))‖ <
        ∑' ξ : ℚˣ, ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * (g : 𝔸[ℚ]))‖ := by
  classical
  let fInf : 𝓢(mixedEmbedding.mixedSpace ℚ, ℂ) :=
    TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ one_pos)
  have hR_sum : Summable fun ξ : {ξ : ℚˣ // (ξ : ℚ) ∈ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)} ↦
      ‖TauCeti.LFunctions.archGaussian (1 : mixedEmbedding.realSpace ℚ)
        (mixedEmbedding ℚ (ξ.1 : ℚ))‖ := by
    have h0 := summable_norm_schwartz_fractionalIdeal_units ℚ I fInf 1 0
    refine h0.congr fun ξ ↦ ?_
    simp only [Units.val_one, one_mul, add_zero, fInf,
      TauCeti.LFunctions.archGaussianSchwartz_apply]
    have hmap : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
        (algebraMap ℚ (InfiniteAdeleRing ℚ) (ξ.1 : ℚ)) = mixedEmbedding ℚ (ξ.1 : ℚ) :=
      (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp ℚ).symm
    rw [hmap]
  set R : ℝ := ∑' ξ : {ξ : ℚˣ // (ξ : ℚ) ∈ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)},
    ‖TauCeti.LFunctions.archGaussian (1 : mixedEmbedding.realSpace ℚ)
      (mixedEmbedding ℚ (ξ.1 : ℚ))‖
  have hR_nonneg : 0 ≤ R := tsum_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨m, hm⟩ := exists_nat_gt (R * Real.exp Real.pi)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (mul_nonneg hR_nonneg (Real.exp_pos _).le) hm
  have hm0 : m ≠ 0 := (Nat.cast_pos.mp hm_pos).ne'
  let u : ℚˣ := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm0)
  let g : IdeleGroup (𝓞 ℚ) ℚ :=
    IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ u)
  have hginf : toInfiniteIdele ℚ g = 1 := toInfiniteIdele_ofFiniteIdele ℚ _
  have hginf_mem : toInfiniteIdele ℚ g ∈
      canonicalInfiniteSectionImage ℚ * infiniteNormOneDomain ℚ := by
    rw [hginf]
    simpa only [one_mul] using Set.mul_mem_mul
      ((mem_canonicalInfiniteSectionImage ℚ).mpr ⟨1, map_one _⟩)
      (one_mem_infiniteNormOneDomain ℚ)
  refine ⟨g, hginf, hginf_mem, ?_⟩
  have hsum_g : Summable fun ξ : ℚˣ ↦
      ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * (g : 𝔸[ℚ]))‖ := by
    have h0 := summable_norm_adelicOrbitAvg ℚ (adelicGaussian_mem_adelicSchwartz ℚ) g 0
    refine h0.congr fun ξ ↦ ?_
    rw [add_zero, mul_comm]
  let φ : ℕ → ℚˣ := fun n ↦
    if hn : n = 0 then 1 else Units.mk0 ((n : ℚ) / (m : ℚ))
      (div_ne_zero (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hm0))
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hval := congrArg Units.val hab
    simp only [φ, ha0, hb0, ↓reduceDIte, Units.val_mk0] at hval
    have hm_rat : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have heq : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hm_rat).mp hval
    exact Nat.cast_injective heq
  let s : Finset ℚˣ := (Finset.Icc 1 m).image φ
  have hcard : s.card = m := by
    rw [Finset.card_image_of_injOn hφ_inj, Nat.card_Icc]
    omega
  have hterm_ge : ∀ n ∈ Finset.Icc 1 m,
      Real.exp (-Real.pi) ≤ ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ) * (g : 𝔸[ℚ]))‖ := by
    intro n hn
    have hn_le : 1 ≤ n ∧ n ≤ m := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hφ_val : (φ n : ℚ) = (n : ℚ) / (m : ℚ) := by
      simp [φ, hn0]
    have hprod_fst : (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ) * (g : 𝔸[ℚ])).1 =
        algebraMap ℚ (InfiniteAdeleRing ℚ) (φ n : ℚ) := by
      change (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ)).1 * (g : 𝔸[ℚ]).1 = _
      rw [← coe_toInfiniteIdele ℚ g, hginf, Units.val_one, mul_one]
      rfl
    have hprod_snd : (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ) * (g : 𝔸[ℚ])).2 =
        algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (n : ℚ) := by
      change (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ)).2 * (g : 𝔸[ℚ]).2 = _
      have hg2 : (g : 𝔸[ℚ]).2 = algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (m : ℚ) := by
        simp [g, IdeleGroup.coe_ofFiniteIdele, u]
      have hfst2 : (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ)).2 =
          algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (φ n : ℚ) := rfl
      rw [hfst2, hg2, ← map_mul, hφ_val, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm0)]
    have hn_int : (n : ℚ) ∈ (algebraMap (𝓞 ℚ) ℚ).range :=
      ⟨(n : 𝓞 ℚ), map_natCast (algebraMap (𝓞 ℚ) ℚ) n⟩
    have hmem_int : (algebraMap ℚ 𝔸[ℚ] (φ n : ℚ) * (g : 𝔸[ℚ])).2 ∈
        (integralAdeles (𝓞 ℚ) ℚ : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
      rw [hprod_snd, SetLike.mem_coe, algebraMap_mem_integralAdeles_iff]
      exact hn_int
    rw [adelicGaussian_apply, hprod_fst, Set.indicator_of_mem hmem_int, mul_one]
    have hmixed : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
        (algebraMap ℚ (InfiniteAdeleRing ℚ) (φ n : ℚ)) = mixedEmbedding ℚ (φ n : ℚ) :=
      (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp ℚ).symm
    rw [hmixed, TauCeti.LFunctions.archGaussian_apply, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le, Real.exp_le_exp]
    have hsum_w : (∑ w : InfinitePlace ℚ, normAtPlace w (mixedEmbedding ℚ (φ n : ℚ)) ^ 2) ≤ 1 := by
      calc ∑ w : InfinitePlace ℚ, normAtPlace w (mixedEmbedding ℚ (φ n : ℚ)) ^ 2
          = normAtPlace (default : InfinitePlace ℚ) (mixedEmbedding ℚ (φ n : ℚ)) ^ 2 := by
            simp [Finset.univ_unique]
        _ = ((default : InfinitePlace ℚ) (φ n : ℚ)) ^ 2 := by
            rw [normAtPlace_apply]
        _ = (|(n : ℝ) / (m : ℝ)|) ^ 2 := by
            rw [Rat.infinitePlace_apply, hφ_val]
            push_cast
            rfl
        _ = ((n : ℝ) / (m : ℝ)) ^ 2 := by
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hm_pos.le)]
        _ ≤ 1 := by
            have hle1 : (n : ℝ) / (m : ℝ) ≤ 1 :=
              (div_le_one hm_pos).mpr (by exact_mod_cast hn_le.2)
            have hn_nonneg : 0 ≤ (n : ℝ) / (m : ℝ) :=
              div_nonneg (Nat.cast_nonneg n) hm_pos.le
            nlinarith
    simp only [Pi.one_apply, one_mul]
    nlinarith [Real.pi_pos]
  have hs_ge : (m : ℝ) * Real.exp (-Real.pi) ≤
      ∑ ξ ∈ s, ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * (g : 𝔸[ℚ]))‖ := by
    calc (m : ℝ) * Real.exp (-Real.pi)
        = ∑ _ ∈ s, Real.exp (-Real.pi) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ s, ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * (g : 𝔸[ℚ]))‖ := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hξ
          exact hterm_ge n hn
  have hsum_ge : ∑ ξ ∈ s, ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * (g : 𝔸[ℚ]))‖ ≤
      ∑' ξ : ℚˣ, ‖adelicGaussian ℚ (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * (g : 𝔸[ℚ]))‖ :=
    hsum_g.sum_le_tsum s fun _ _ ↦ norm_nonneg _
  have hR_lt : R < (m : ℝ) * Real.exp (-Real.pi) := by
    calc R = (R * Real.exp Real.pi) * Real.exp (-Real.pi) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ < (m : ℝ) * Real.exp (-Real.pi) :=
          mul_lt_mul_of_pos_right hm (Real.exp_pos _)
  exact hR_lt.trans_le (hs_ge.trans hsum_ge)

end AdelicOrbitAvg

end NumberField.AdelicTheta
