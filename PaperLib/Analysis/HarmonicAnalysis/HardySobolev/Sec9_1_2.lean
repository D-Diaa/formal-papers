/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.Plancherel
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.SobolevSpace
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Spaces $W^{s,2}(G)$ of $\mathbb{R}_{>0}$-Modulated Locally Compact Abelian Groups

This module assembles the theory of weighted $L^2$ Sobolev spaces $W^{s,2}(G)$ and symmetric
Hardy–Sobolev spaces $W_{[-\alpha, \alpha]}^{s,2}(G)$ on an $\mathbb{R}_{>0}$-modulated Hausdorff
locally compact abelian group `G` (equipped with a continuous, proper, surjective modulus
`normHom : G →ₜ* ℝ≥0ˣ`, Haar measure `μ`, and section-independent Plancherel measure
`M.plancherelMeasure μ τ` on `PontryaginDual G`).

For $s = 2N$ an even nonnegative integer, the Sobolev space `M.SobolevSpace μ (2 * N)` embeds into
$L^2(G, \mu)$, and under the unitary Plancherel transform `M.plancherelₗᵢ μ τ`, each physical-side
logarithmic-moment operator `M.logMomentCLM μ N k` ($0 \le k \le N$) corresponds to the continuous
Fourier-side $k$-th invariant differential operator
`dualDerivFourierCLM M μ τ N k : M.SobolevSpace μ (2 * N) →L[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ)`.
This operator yields the unique intrinsic weak $k$-th dual derivative (`HasWeakDualDeriv`) of
$\widehat{f}$ along `M.dualOneParam`, agrees almost everywhere with the classical iterated
directional derivative `(M.dualDeriv^[k]) (l1FourierTransform μ f)` whenever $k < N$, and induces
the section-independent canonical seminorm family `dualDerivSeminorm M μ τ N`.

More generally, for any polynomial `p : Polynomial ℂ` we define the degree-`N`-truncated
Fourier-side polynomial differential operator `polyDualDerivFourierCLM M μ τ N p`
(agreeing with the exact operator $p(D_0)$ whenever `p.natDegree ≤ N`) and the associated seminorm
family `polyDualDerivSeminorm M μ τ N p` ($k \mapsto \|(p^k)_{\le N}(D_0) \widehat{f}\|_{L^2}$,
which equals $\|p(D_0)^k \widehat{f}\|_{L^2}$ whenever $k \cdot \deg p \le N$, in particular for
all affine polynomials). Specializing to affine generators $D = c D_0 + b I$
($c \in \mathbb{C}^\times$, $b \in \mathbb{C}$) yields `generatorDualDerivSeminorm M μ τ N c b`.
The main equivalence theorems prove that these finite seminorm families generate the Hilbert-space
topology on `M.SobolevSpace μ (2 * N)` for:
* the canonical invariant derivative $D_0$ (`withSeminorms_dualDerivSeminorm`),
* every affine generator $D = c D_0 + b I$ with $c \ne 0$
  (`withSeminorms_generatorDualDerivSeminorm`),
* every $\mathbb{C}$-algebra generator `p` of $\mathbb{C}[X]$
  (`withSeminorms_polyDualDerivSeminorm_of_adjoin_eq_top`), and
* every nontrivial continuous one-parameter subgroup $\gamma : \mathbb{R}_{>0} \to \widehat{G}$
  (`exists_withSeminorms_of_oneParam_ne_one`).

We also construct explicit examples showing that these spaces are nontrivial and that the inclusion
$W^{2,2}(\mathbb{R}_{>0}) \subsetneq L^2(\mathbb{R}_{>0})$ is strict, and specialize the seminorm
equivalence theorems to `ℝ≥0ˣ`, `ℝ≥0ˣ × Circle` (and general `ℝ≥0ˣ × K`), and the idele class group
`NumberField.IdeleClassGroup (𝓞 K) K` of any number field `K`.

## Main definitions

* `PaperLib.MeasureTheory.ModulatedGroup.dualDerivFourierCLM`: Fourier-side $k$-th invariant
  differential operator on $W^{2N,2}(G)$.
* `PaperLib.MeasureTheory.ModulatedGroup.dualDerivSeminorm`: canonical Fourier-side differential
  seminorm family on $W^{2N,2}(G)$.
* `PaperLib.MeasureTheory.ModulatedGroup.polyDualDerivFourierCLM`,
  `PaperLib.MeasureTheory.ModulatedGroup.polyDualDerivSeminorm`,
  `PaperLib.MeasureTheory.ModulatedGroup.generatorDualDerivSeminorm`: degree-`N`-truncated
  polynomial and affine Fourier-side differential operators and seminorm families.
* `PaperLib.MeasureTheory.ModulatedGroup.posRealCircleGaussian`,
  `PaperLib.MeasureTheory.ModulatedGroup.posRealInverseLogWeight`: concrete Gaussian test function
  on $\mathbb{R}_{>0} \times S^1$ and boundary decay function on $\mathbb{R}_{>0}$.
* `PaperLib.MeasureTheory.ModulatedGroup.ideleClassDualSplit`,
  `PaperLib.MeasureTheory.ModulatedGroup.ideleClassHardySobolevEquivSmooth`: Pontryagin dual
  splitting and smooth-weight Hardy–Sobolev equivalence on idele class groups.

## Main results

* `PaperLib.MeasureTheory.ModulatedGroup.hasWeakDualDeriv_dualDerivFourierCLM`,
  `PaperLib.MeasureTheory.ModulatedGroup.eq_dualDerivFourierCLM_of_hasWeakDualDeriv`,
  `PaperLib.MeasureTheory.ModulatedGroup.coeFn_dualDerivFourierCLM_eq_of_section`,
  `PaperLib.MeasureTheory.ModulatedGroup.coeFn_dualDerivFourierCLM_eq_iteratedDualDeriv`: weak,
  section-independent, and classical identifications of `dualDerivFourierCLM`.
* `PaperLib.MeasureTheory.ModulatedGroup.dualDerivSeminorm_eq_logMomentSeminorm`,
  `PaperLib.MeasureTheory.ModulatedGroup.dualDerivSeminorm_eq_classical_integral`,
  `PaperLib.MeasureTheory.ModulatedGroup.dualDerivSeminorm_eq_of_section`,
  `PaperLib.MeasureTheory.ModulatedGroup.norm_sq_eq_sum_choose_mul_dualDerivSeminorm_sq`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_dualDerivSeminorm`: scaling, section
  independence, exact Plancherel binomial norm identity, and topology generation on $W^{2N,2}(G)$.
* `PaperLib.MeasureTheory.ModulatedGroup.polyDualDerivSeminorm_eq_of_section`,
  `PaperLib.MeasureTheory.ModulatedGroup.norm_le_const_mul_sum_generatorDualDerivSeminorm`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_generatorDualDerivSeminorm`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_polyDualDerivSeminorm_of_adjoin_eq_top`,
  `PaperLib.MeasureTheory.ModulatedGroup.exists_withSeminorms_of_oneParam_ne_one`: quantitative norm
  bounds and topology generation for affine generators, $\mathbb{C}$-algebra generators, and
  nontrivial continuous one-parameter subgroups.
* `PaperLib.MeasureTheory.ModulatedGroup.memLp_posRealCircleGaussian_hardySobolev`,
  `PaperLib.MeasureTheory.ModulatedGroup.exists_nonzero_hardySobolev_posRealCircle`,
  `PaperLib.MeasureTheory.ModulatedGroup.exists_nonzero_sobolev_posRealCircle`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_dualDerivSeminorm_posRealCircle`:
  explicit nontriviality examples on $\mathbb{R}_{>0} \times S^1$.
* `PaperLib.MeasureTheory.ModulatedGroup.memLp_posRealInverseLogWeight_L2`,
  `PaperLib.MeasureTheory.ModulatedGroup.not_memLp_posRealInverseLogWeight_sobolevTwo`:
  strict inclusion $W^{2,2}(\mathbb{R}_{>0}) \subsetneq L^2(\mathbb{R}_{>0})$.
* `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_generatorDualDerivSeminorm_posReal`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_generatorDualDerivSeminorm_prodCompact`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_logMomentSeminorm_ideleClass`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_dualDerivSeminorm_ideleClass`,
  `PaperLib.MeasureTheory.ModulatedGroup.withSeminorms_polyDualDerivSeminorm_ideleClass`:
  specializations to $\mathbb{R}_{>0}$, $\mathbb{R}_{>0} \times K$, and idele class groups of
  number fields.

## References

* [J. B. Conway, *A course in functional analysis*][conway1990] (1990), Springer-Verlag, New York,
  Ch. I–II, ISBN 0-387-97245-5, Zbl 0706.46003.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), McGraw-Hill, New York, Ch. 1, 6–7, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [J. Neukirch, *Algebraic number theory*][Neukirch1992] (1999), Springer-Verlag, Berlin, Ch.
  VI–VII, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Birkhäuser / Springer New York, Ch. 9,
  doi:10.1007/978-1-4614-6956-8, ISBN 9781461469551.

## Tags

modulated LCA group, Sobolev space, Hardy–Sobolev space, Plancherel transform, Pontryagin duality,
seminorm family, idele class group
-/

public section

open Set Filter Topology MeasureTheory MeasureTheory.ModulatedGroup
open scoped NNReal ENNReal Polynomial NumberField

namespace PaperLib.MeasureTheory.ModulatedGroup

/-! ### Private auxiliary helpers -/

private lemma eq_rpow_one_div_two_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = y) :
    x = y ^ ((1 : ℝ) / 2) := by
  rw [← h, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

private lemma norm_neg_two_pi_I_pow (k : ℕ) :
    ‖(-(2 * Real.pi * Complex.I)) ^ k‖ = (2 * Real.pi) ^ k := by
  rw [norm_pow, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- If a finite family of seminorms `q` on a normed space is continuous and dominates a family `p`
generating the topology, then `q` also generates the topology. -/
private lemma withSeminorms_of_continuous_of_le_finset_sum
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]
    {p q : SeminormFamily ℂ E ι} (hp : WithSeminorms p)
    (hq_cont : ∀ j : ι, Continuous (q j))
    (hdom : ∀ i : ι, ∃ C : ℝ, 0 < C ∧ ∀ x : E, p i x ≤ C * ∑ j : ι, q j x) :
    WithSeminorms q := by
  refine q.withSeminorms_of_nhds (le_antisymm ?_ ?_)
  · -- Step 1: Continuity of each `q j` bounds `𝓝 0` above by the `q`-seminorm filter.
    rw [q.filter_eq_iInf]
    refine le_iInf fun j ↦ tendsto_iff_comap.mp ?_
    exact (hq_cont j).tendsto' 0 0 (map_zero _)
  · -- Step 2: Domination of `p` by `∑ q j` controls every `p`-ball by the supremum ball of `q`.
    rw [q.moduleFilterBasis.toFilterBasis.hasBasis.le_basis_iff hp.hasBasis_zero_ball]
    rintro ⟨s, r⟩ hr
    dsimp only at hr ⊢
    choose C hC_pos hC_le using hdom
    let M : ℝ := 1 + ∑ i ∈ s, C i
    have hM_pos : 0 < M := by
      have hsum : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
      linarith
    let N : ℝ := (Fintype.card ι : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    refine ⟨(Finset.univ.sup q).ball 0 (r / (M * N)),
      q.basisSets_mem Finset.univ (div_pos hr (mul_pos hM_pos hN_pos)), ?_⟩
    intro x hx
    dsimp only [id_eq] at hx
    rw [Seminorm.mem_ball_zero] at hx ⊢
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    have hCi_le : C i ≤ M := by
      have hle : C i ≤ ∑ j ∈ s, C j :=
        Finset.single_le_sum (fun j _ ↦ (hC_pos j).le) hi
      linarith
    have hsum_q : ∑ j : ι, q j x ≤ (Fintype.card ι : ℝ) * (Finset.univ.sup q) x := by
      calc ∑ j : ι, q j x
          ≤ ∑ _j : ι, (Finset.univ.sup q) x :=
            Finset.sum_le_sum fun j _ ↦ Finset.le_sup (f := q) (Finset.mem_univ j) x
        _ = (Fintype.card ι : ℝ) * (Finset.univ.sup q) x := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsup_nonneg : 0 ≤ (Finset.univ.sup q) x := apply_nonneg _ x
    calc p i x
        ≤ C i * ∑ j : ι, q j x := hC_le i x
      _ ≤ M * ((Fintype.card ι : ℝ) * (Finset.univ.sup q) x) :=
          mul_le_mul hCi_le hsum_q (Finset.sum_nonneg fun j _ ↦ apply_nonneg _ x) hM_pos.le
      _ ≤ M * (N * (Finset.univ.sup q) x) := by
          gcongr; dsimp only [N]; linarith
      _ = (M * N) * (Finset.univ.sup q) x := by ring
      _ < (M * N) * (r / (M * N)) := mul_lt_mul_of_pos_left hx (mul_pos hM_pos hN_pos)
      _ = r := mul_div_cancel₀ r (mul_pos hM_pos hN_pos).ne'

/-! ### Fourier-Side Differential Operators and Canonical Seminorms -/

section DualDerivSeminorms

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- The continuous Fourier-side $k$-th invariant differential operator on
`M.SobolevSpace μ (2 * N)` ($0 \le k \le N$), sending `f` to the Plancherel transform of
`(-(2π i) * log |·|_G)^k * f`. -/
noncomputable def dualDerivFourierCLM (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1)) :
    M.SobolevSpace μ (2 * (N : ℝ)) →L[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ) :=
  ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) •
    ((M.plancherelₗᵢ μ τ).toContinuousLinearEquiv.toContinuousLinearMap.comp (M.logMomentCLM μ N k))

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.dualDerivFourierCLM`. -/
theorem dualDerivFourierCLM_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1)) :
    dualDerivFourierCLM M μ τ N k =
      ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) •
        ((M.plancherelₗᵢ μ τ).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (M.logMomentCLM μ N k)) :=
  (rfl)

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.ModulatedGroup.dualDerivFourierCLM`. -/
theorem dualDerivFourierCLM_apply (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivFourierCLM M μ τ N k f =
      ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) • M.plancherelₗᵢ μ τ (M.logMomentCLM μ N k f) :=
  (rfl)

/-- At order `k = 0`, `dualDerivFourierCLM M` coincides with the composition of the Sobolev-to-$L^2$
inclusion with the Plancherel transform. -/
theorem dualDerivFourierCLM_zero (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivFourierCLM M μ τ N ⟨0, Nat.zero_lt_succ N⟩ f =
      M.plancherelₗᵢ μ τ (M.sobolevToL2CLM μ (by positivity) f) := by
  rw [dualDerivFourierCLM_apply, Fin.val_mk, pow_zero, one_smul,
    M.logMomentCLM_zero_eq_sobolevToL2CLM]

/-- For every `f ∈ M.SobolevSpace μ (2 * N)` and `k ≤ N`, `dualDerivFourierCLM M μ τ N k f` is an
intrinsic weak $k$-th dual derivative of the Plancherel transform of `f`. -/
theorem hasWeakDualDeriv_dualDerivFourierCLM (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    M.HasWeakDualDeriv (M.plancherelMeasure μ τ) (k : ℕ)
      (M.plancherelₗᵢ μ τ (M.sobolevToL2CLM μ (by positivity) f))
      (dualDerivFourierCLM M μ τ N k f) := by
  have hfg : (M.logMomentCLM μ N k f : G → ℂ) =ᵐ[μ]
      fun x ↦ ((Real.log (M.normReal x) : ℂ) ^ (k : ℕ)) *
        ((M.sobolevToL2CLM μ (by positivity) f : Lp ℂ 2 μ) : G → ℂ) x := by
    filter_upwards [M.coeFn_logMomentCLM μ N k f,
      M.coeFn_sobolevToL2CLM μ (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) f] with x h1 h2
    rw [h1, h2]
  rw [dualDerivFourierCLM_apply]
  exact M.hasWeakDualDeriv_plancherelₗᵢ_of_ae_eq μ τ (k : ℕ)
    (M.sobolevToL2CLM μ (by positivity) f) (M.logMomentCLM μ N k f) hfg

/-- Any intrinsic weak $k$-th dual derivative of the Plancherel transform of
`f ∈ M.SobolevSpace μ (2 * N)` equals `dualDerivFourierCLM M μ τ N k f`. -/
theorem eq_dualDerivFourierCLM_of_hasWeakDualDeriv (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    {f : M.SobolevSpace μ (2 * (N : ℝ))} {H : Lp ℂ 2 (M.plancherelMeasure μ τ)}
    (hH : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) (k : ℕ)
      (M.plancherelₗᵢ μ τ (M.sobolevToL2CLM μ (by positivity) f)) H) :
    H = dualDerivFourierCLM M μ τ N k f :=
  hH.unique (hasWeakDualDeriv_dualDerivFourierCLM M μ τ N k f)

/-- Section independence of `dualDerivFourierCLM`: for any two continuous sections `τ₁, τ₂`,
`dualDerivFourierCLM M μ τ₁ N k f` and `dualDerivFourierCLM M μ τ₂ N k f` agree almost
everywhere. -/
theorem coeFn_dualDerivFourierCLM_eq_of_section (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ₁ τ₂ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    (dualDerivFourierCLM M μ τ₁ N k f : PontryaginDual G → ℂ) =ᵐ[M.plancherelMeasure μ τ₁]
      (dualDerivFourierCLM M μ τ₂ N k f : PontryaginDual G → ℂ) := by
  have hmeas_eq := M.plancherelMeasure_eq_of_section μ τ₂ τ₁
  have h1 : (dualDerivFourierCLM M μ τ₁ N k f : PontryaginDual G → ℂ) =ᵐ[M.plancherelMeasure μ τ₁]
      ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) •
        (M.plancherelₗᵢ μ τ₁ (M.logMomentCLM μ N k f) : PontryaginDual G → ℂ) := by
    rw [dualDerivFourierCLM_apply]
    exact Lp.coeFn_smul _ _
  have h2_raw : (dualDerivFourierCLM M μ τ₂ N k f : PontryaginDual G → ℂ) =ᵐ[
      M.plancherelMeasure μ τ₂]
      ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) •
        (M.plancherelₗᵢ μ τ₂ (M.logMomentCLM μ N k f) : PontryaginDual G → ℂ) := by
    rw [dualDerivFourierCLM_apply]
    exact Lp.coeFn_smul _ _
  have h2 : (dualDerivFourierCLM M μ τ₂ N k f : PontryaginDual G → ℂ) =ᵐ[M.plancherelMeasure μ τ₁]
      ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) •
        (M.plancherelₗᵢ μ τ₂ (M.logMomentCLM μ N k f) : PontryaginDual G → ℂ) := by
    rwa [← hmeas_eq]
  filter_upwards [h1, h2,
    M.coeFn_plancherelₗᵢ_eq_of_section μ τ₁ τ₂ (M.logMomentCLM μ N k f)] with χ hχ1 hχ2 hχ
  rw [hχ1, hχ2, Pi.smul_apply, Pi.smul_apply, hχ]

/-- For `k < N`, `dualDerivFourierCLM M μ τ N k f` agrees almost everywhere with the classical
iterated directional derivative `(M.dualDeriv^[k]) (l1FourierTransform μ f)`. -/
theorem coeFn_dualDerivFourierCLM_eq_iteratedDualDeriv (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) {N : ℕ} {k : Fin (N + 1)}
    (hk : (k : ℕ) < N) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    (dualDerivFourierCLM M μ τ N k f : PontryaginDual G → ℂ) =ᵐ[M.plancherelMeasure μ τ]
      (M.dualDeriv^[(k : ℕ)]) (l1FourierTransform μ (f : G → ℂ)) := by
  have hint_all : ∀ j ≤ (k : ℕ),
      Integrable (fun g : G ↦ ((Real.log (M.normReal g) : ℂ) ^ j) * (f : G → ℂ) g) μ :=
    fun j hj ↦ M.integrable_log_pow_mul_of_sobolevSpace μ (lt_of_le_of_lt hj hk) τ f
  have hlog_int : Integrable (M.logMomentCLM μ N k f : G → ℂ) μ :=
    (hint_all (k : ℕ) le_rfl).congr (M.coeFn_logMomentCLM μ N k f).symm
  have hfour_ae := M.coeFn_plancherelₗᵢ_eq_l1FourierTransform μ τ (M.logMomentCLM μ N k f) hlog_int
  have hl1_congr : l1FourierTransform μ (M.logMomentCLM μ N k f : G → ℂ) =
      l1FourierTransform μ
        (fun g : G ↦ ((Real.log (M.normReal g) : ℂ) ^ (k : ℕ)) * (f : G → ℂ) g) :=
    l1FourierTransform_congr_ae (M.coeFn_logMomentCLM μ N k f)
  have hsmul_ae : (dualDerivFourierCLM M μ τ N k f : PontryaginDual G → ℂ) =ᵐ[
      M.plancherelMeasure μ τ]
      fun χ ↦ ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ)) *
        (M.plancherelₗᵢ μ τ (M.logMomentCLM μ N k f) : PontryaginDual G → ℂ) χ := by
    rw [dualDerivFourierCLM_apply]
    exact Lp.coeFn_smul ((-(2 * Real.pi * Complex.I)) ^ (k : ℕ))
      (M.plancherelₗᵢ μ τ (M.logMomentCLM μ N k f))
  filter_upwards [hsmul_ae, hfour_ae] with χ h1 h2
  rw [h1, h2, hl1_congr, M.iteratedDualDeriv_l1FourierTransform μ (f : G → ℂ) (k : ℕ) hint_all χ,
    ← l1FourierTransform_smul]
  refine congrFun (congrArg (l1FourierTransform μ) ?_) χ
  ext g
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]

/-- Exact $L^2$-norm formula linking `dualDerivFourierCLM` to `logMomentSeminorm`. -/
theorem norm_dualDerivFourierCLM (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖dualDerivFourierCLM M μ τ N k f‖ = (2 * Real.pi) ^ (k : ℕ) * M.logMomentSeminorm μ N k f := by
  rw [dualDerivFourierCLM_apply, norm_smul, norm_neg_two_pi_I_pow,
    M.norm_plancherelₗᵢ, M.logMomentSeminorm_apply]

/-- Squared $L^2$-norm integral representation of `dualDerivFourierCLM`. -/
theorem norm_dualDerivFourierCLM_sq_eq (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖dualDerivFourierCLM M μ τ N k f‖ ^ 2 =
      ∫ χ, ‖(dualDerivFourierCLM M μ τ N k f : PontryaginDual G → ℂ) χ‖ ^ 2
        ∂M.plancherelMeasure μ τ :=
  (Lp.integral_norm_sq_eq_norm_sq (dualDerivFourierCLM M μ τ N k f)).symm

/-- The canonical Fourier-side invariant differential seminorm family
`k ↦ ‖D_0^k f̂‖_{L^2(Ĝ)}` on `M.SobolevSpace μ (2 * N)`. -/
noncomputable def dualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) :
    SeminormFamily ℂ (M.SobolevSpace μ (2 * (N : ℝ))) (Fin (N + 1)) :=
  fun k ↦ (normSeminorm ℂ (Lp ℂ 2 (M.plancherelMeasure μ τ))).comp
    (dualDerivFourierCLM M μ τ N k).toLinearMap

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.dualDerivSeminorm`. -/
theorem dualDerivSeminorm_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1)) :
    dualDerivSeminorm M μ τ N k =
      (normSeminorm ℂ (Lp ℂ 2 (M.plancherelMeasure μ τ))).comp
        (dualDerivFourierCLM M μ τ N k).toLinearMap :=
  (rfl)

/-- Evaluation formula for `PaperLib.MeasureTheory.ModulatedGroup.dualDerivSeminorm`. -/
@[simp]
theorem dualDerivSeminorm_apply (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivSeminorm M μ τ N k f = ‖dualDerivFourierCLM M μ τ N k f‖ :=
  (rfl)

/-- Plancherel scaling relation between `dualDerivSeminorm` and `logMomentSeminorm`. -/
theorem dualDerivSeminorm_eq_logMomentSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivSeminorm M μ τ N k f = (2 * Real.pi) ^ (k : ℕ) * M.logMomentSeminorm μ N k f := by
  rw [dualDerivSeminorm_apply, norm_dualDerivFourierCLM]

/-- Integral representation of the Fourier-side differential seminorm `dualDerivSeminorm`. -/
theorem dualDerivSeminorm_eq_rpow_integral (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1))
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivSeminorm M μ τ N k f =
      (∫ χ, ‖(dualDerivFourierCLM M μ τ N k f : PontryaginDual G → ℂ) χ‖ ^ 2
        ∂M.plancherelMeasure μ τ) ^ ((1 : ℝ) / 2) := by
  rw [dualDerivSeminorm_apply]
  exact eq_rpow_one_div_two_of_sq_eq (norm_nonneg _) (norm_dualDerivFourierCLM_sq_eq M μ τ N k f)

/-- For `k < N`, the canonical dual derivative seminorm equals the classical $L^2$-integral of the
pointwise iterated derivative `(M.dualDeriv^[k]) (l1FourierTransform μ f)`. -/
theorem dualDerivSeminorm_eq_classical_integral (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) {N : ℕ} {k : Fin (N + 1)}
    (hk : (k : ℕ) < N) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivSeminorm M μ τ N k f =
      (∫ χ, ‖(M.dualDeriv^[(k : ℕ)]) (l1FourierTransform μ (f : G → ℂ)) χ‖ ^ 2
        ∂M.plancherelMeasure μ τ) ^ ((1 : ℝ) / 2) := by
  rw [dualDerivSeminorm_eq_rpow_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dualDerivFourierCLM_eq_iteratedDualDeriv M μ τ hk f] with χ hχ
  rw [hχ]

/-- Section independence of the Fourier-side differential seminorm family `dualDerivSeminorm`. -/
theorem dualDerivSeminorm_eq_of_section (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ₁ τ₂ : M.Section) (N : ℕ) :
    dualDerivSeminorm M μ τ₁ N = dualDerivSeminorm M μ τ₂ N := by
  funext k
  ext f
  rw [dualDerivSeminorm_eq_logMomentSeminorm M μ τ₁ N k f,
    dualDerivSeminorm_eq_logMomentSeminorm M μ τ₂ N k f]

/-- **Exact Plancherel binomial norm identity**: for $f \in W^{2N,2}(G)$,
$$\|f\|_{W^{2N,2}}^2 = \sum_{k=0}^{N} \binom{N}{k} (2\pi)^{-2k} \|D_0^k \widehat{f}\|_{L^2}^2.$$ -/
theorem norm_sq_eq_sum_choose_mul_dualDerivSeminorm_sq (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖f‖ ^ 2 =
      ∑ k : Fin (N + 1), (N.choose (k : ℕ) : ℝ) * ((2 * Real.pi) ^ (2 * (k : ℕ)))⁻¹ *
        (dualDerivSeminorm M μ τ N k f) ^ 2 := by
  rw [M.norm_sq_eq_sum_choose_mul_logMomentSeminorm_sq μ N f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpi : (2 * Real.pi) ^ (2 * (k : ℕ)) ≠ 0 := by positivity
  rw [dualDerivSeminorm_eq_logMomentSeminorm]
  have hsq : ((2 * Real.pi) ^ (k : ℕ) * M.logMomentSeminorm μ N k f) ^ 2 =
      (2 * Real.pi) ^ (2 * (k : ℕ)) * (M.logMomentSeminorm μ N k f) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) 2]
  rw [hsq, mul_assoc, ← mul_assoc ((2 * Real.pi) ^ (2 * (k : ℕ)))⁻¹, inv_mul_cancel₀ hpi, one_mul]

/-- The canonical Fourier-side differential seminorms `dualDerivSeminorm M μ τ N` generate the
Hilbert-space topology on `M.SobolevSpace μ (2 * N)`. -/
theorem withSeminorms_dualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) :
    WithSeminorms (dualDerivSeminorm M μ τ N) := by
  refine withSeminorms_of_continuous_of_le_finset_sum
    (M.withSeminorms_logMomentSeminorm μ N)
    (fun k ↦ continuous_norm.comp (dualDerivFourierCLM M μ τ N k).continuous)
    (fun k ↦ ⟨((2 * Real.pi) ^ (k : ℕ))⁻¹, inv_pos.mpr (pow_pos (mul_pos two_pos Real.pi_pos) _),
      fun f ↦ ?_⟩)
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ (k : ℕ) := pow_pos (mul_pos two_pos Real.pi_pos) _
  have hle : dualDerivSeminorm M μ τ N k f ≤ ∑ j : Fin (N + 1), dualDerivSeminorm M μ τ N j f :=
    Finset.single_le_sum (fun j _ ↦ apply_nonneg _ f) (Finset.mem_univ k)
  calc M.logMomentSeminorm μ N k f
      = ((2 * Real.pi) ^ (k : ℕ))⁻¹ * dualDerivSeminorm M μ τ N k f := by
          rw [dualDerivSeminorm_eq_logMomentSeminorm, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
            one_mul]
    _ ≤ ((2 * Real.pi) ^ (k : ℕ))⁻¹ * ∑ j : Fin (N + 1), dualDerivSeminorm M μ τ N j f :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpos).le

/-! ### Polynomial Differential Operators and Arbitrary Algebra Generators -/

/-- The Fourier-side polynomial differential operator `p(D_0)` truncated to degree at most `N`
on `M.SobolevSpace μ (2 * N)`, defined by `∑ j : Fin (N + 1), p.coeff j • dualDerivFourierCLM j`.
When `p.natDegree ≤ N`, this equals the exact polynomial operator `p(D_0)`. -/
noncomputable def polyDualDerivFourierCLM (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ) :
    M.SobolevSpace μ (2 * (N : ℝ)) →L[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ) :=
  ∑ j : Fin (N + 1), p.coeff (j : ℕ) • dualDerivFourierCLM M μ τ N j

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.polyDualDerivFourierCLM`. -/
theorem polyDualDerivFourierCLM_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ) :
    polyDualDerivFourierCLM M μ τ N p =
      ∑ j : Fin (N + 1), p.coeff (j : ℕ) • dualDerivFourierCLM M μ τ N j :=
  (rfl)

/-- Additivity of `polyDualDerivFourierCLM` in the polynomial argument. -/
theorem polyDualDerivFourierCLM_add (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p q : Polynomial ℂ) :
    polyDualDerivFourierCLM M μ τ N (p + q) =
      polyDualDerivFourierCLM M μ τ N p + polyDualDerivFourierCLM M μ τ N q := by
  simp only [polyDualDerivFourierCLM_def, Polynomial.coeff_add, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `polyDualDerivFourierCLM` in the polynomial argument. -/
theorem polyDualDerivFourierCLM_smul (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (a : ℂ) (p : Polynomial ℂ) :
    polyDualDerivFourierCLM M μ τ N (a • p) = a • polyDualDerivFourierCLM M μ τ N p := by
  simp only [polyDualDerivFourierCLM_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    mul_smul, Finset.smul_sum]

/-- Finite additivity of `polyDualDerivFourierCLM` over finite sums of polynomials. -/
theorem polyDualDerivFourierCLM_sum {ι : Type*} (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    (s : Finset ι) (p : ι → Polynomial ℂ) :
    polyDualDerivFourierCLM M μ τ N (∑ i ∈ s, p i) =
      ∑ i ∈ s, polyDualDerivFourierCLM M μ τ N (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [polyDualDerivFourierCLM_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, polyDualDerivFourierCLM_add, ih, Finset.sum_insert ha]

/-- On monomials `X ^ k` with `k ≤ N`, `polyDualDerivFourierCLM` recovers `dualDerivFourierCLM`. -/
@[simp]
theorem polyDualDerivFourierCLM_X_pow (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (k : Fin (N + 1)) :
    polyDualDerivFourierCLM M μ τ N (Polynomial.X ^ (k : ℕ)) =
      dualDerivFourierCLM M μ τ N k := by
  rw [polyDualDerivFourierCLM_def]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hjk
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
    simp [Polynomial.coeff_X_pow, hne]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- The seminorm family `k ↦ ‖polyDualDerivFourierCLM M μ τ N (p ^ k) f‖` associated to a
polynomial `p : ℂ[X]` on `M.SobolevSpace μ (2 * N)`. Each power `p ^ k` is truncated to degree at
most `N`, so this agrees with `‖p(D_0)^k f̂‖_{L^2(Ĝ)}` whenever `k * p.natDegree ≤ N` (in
particular for all affine polynomials). -/
noncomputable def polyDualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ) :
    SeminormFamily ℂ (M.SobolevSpace μ (2 * (N : ℝ))) (Fin (N + 1)) :=
  fun k ↦ (normSeminorm ℂ (Lp ℂ 2 (M.plancherelMeasure μ τ))).comp
    (polyDualDerivFourierCLM M μ τ N (p ^ (k : ℕ))).toLinearMap

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.polyDualDerivSeminorm`. -/
theorem polyDualDerivSeminorm_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ)
    (k : Fin (N + 1)) :
    polyDualDerivSeminorm M μ τ N p k =
      (normSeminorm ℂ (Lp ℂ 2 (M.plancherelMeasure μ τ))).comp
        (polyDualDerivFourierCLM M μ τ N (p ^ (k : ℕ))).toLinearMap :=
  (rfl)

/-- Evaluation formula for `PaperLib.MeasureTheory.ModulatedGroup.polyDualDerivSeminorm`. -/
@[simp]
theorem polyDualDerivSeminorm_apply (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    polyDualDerivSeminorm M μ τ N p k f =
      ‖polyDualDerivFourierCLM M μ τ N (p ^ (k : ℕ)) f‖ :=
  (rfl)

/-- For `p = X`, `polyDualDerivSeminorm` coincides with the canonical `dualDerivSeminorm`. -/
@[simp]
theorem polyDualDerivSeminorm_X (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) :
    polyDualDerivSeminorm M μ τ N Polynomial.X = dualDerivSeminorm M μ τ N := by
  funext k
  ext f
  rw [polyDualDerivSeminorm_apply, polyDualDerivFourierCLM_X_pow, dualDerivSeminorm_apply]

/-- Integral representation of `polyDualDerivSeminorm`. -/
theorem polyDualDerivSeminorm_eq_rpow_integral (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    polyDualDerivSeminorm M μ τ N p k f =
      (∫ χ, ‖(polyDualDerivFourierCLM M μ τ N (p ^ (k : ℕ)) f : PontryaginDual G → ℂ) χ‖ ^ 2
        ∂M.plancherelMeasure μ τ) ^ ((1 : ℝ) / 2) := by
  rw [polyDualDerivSeminorm_apply]
  exact eq_rpow_one_div_two_of_sq_eq (norm_nonneg _) (Lp.integral_norm_sq_eq_norm_sq _).symm

/-- Section independence of `polyDualDerivSeminorm`: for any polynomial `p` and any two continuous
sections `τ₁, τ₂`, `polyDualDerivSeminorm M μ τ₁ N p = polyDualDerivSeminorm M μ τ₂ N p`. -/
theorem polyDualDerivSeminorm_eq_of_section (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ₁ τ₂ : M.Section) (N : ℕ) (p : Polynomial ℂ) :
    polyDualDerivSeminorm M μ τ₁ N p = polyDualDerivSeminorm M μ τ₂ N p := by
  funext k
  ext f
  have hmeas_eq := M.plancherelMeasure_eq_of_section μ τ₂ τ₁
  have hcast : ∀ j : Fin (N + 1),
      dualDerivFourierCLM M μ τ₁ N j f =
        TauCeti.castLpₗᵢ (𝕜 := ℂ) hmeas_eq (dualDerivFourierCLM M μ τ₂ N j f) := fun j ↦ by
    refine Lp.ext ?_
    filter_upwards [coeFn_dualDerivFourierCLM_eq_of_section M μ τ₁ τ₂ N j f] with χ hχ
    rw [TauCeti.coeFn_castLpₗᵢ, hχ]
  have heq : polyDualDerivFourierCLM M μ τ₁ N (p ^ (k : ℕ)) f =
      TauCeti.castLpₗᵢ (𝕜 := ℂ) hmeas_eq (polyDualDerivFourierCLM M μ τ₂ N (p ^ (k : ℕ)) f) := by
    rw [polyDualDerivFourierCLM_def, polyDualDerivFourierCLM_def, sum_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_apply, map_smul, hcast]
  rw [polyDualDerivSeminorm_apply, polyDualDerivSeminorm_apply, heq,
    LinearIsometryEquiv.norm_map]

/-- The seminorm family `k ↦ ‖(c D_0 + b I)^k f̂‖_{L^2(Ĝ)}` associated to an affine generator
`c D_0 + b I` on `M.SobolevSpace μ (2 * N)`. -/
noncomputable def generatorDualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (c b : ℂ) :
    SeminormFamily ℂ (M.SobolevSpace μ (2 * (N : ℝ))) (Fin (N + 1)) :=
  polyDualDerivSeminorm M μ τ N (Polynomial.C c * Polynomial.X + Polynomial.C b)

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.generatorDualDerivSeminorm`. -/
theorem generatorDualDerivSeminorm_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (c b : ℂ) :
    generatorDualDerivSeminorm M μ τ N c b =
      polyDualDerivSeminorm M μ τ N (Polynomial.C c * Polynomial.X + Polynomial.C b) :=
  (rfl)

/-- For the normalized generator `D = D_0` (`c = 1, b = 0`), `generatorDualDerivSeminorm` coincides
with `dualDerivSeminorm`. -/
theorem generatorDualDerivSeminorm_one_zero (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) :
    generatorDualDerivSeminorm M μ τ N 1 0 = dualDerivSeminorm M μ τ N := by
  rw [generatorDualDerivSeminorm_def, map_one, one_mul, map_zero, add_zero,
    polyDualDerivSeminorm_X]

/-- For a pure scalar multiple `c D_0` (`b = 0`), the `k`-th generator seminorm scales the
canonical `dualDerivSeminorm` by `‖c‖ ^ k`. -/
theorem generatorDualDerivSeminorm_zero_right (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (c : ℂ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    generatorDualDerivSeminorm M μ τ N c 0 k f =
      ‖c‖ ^ (k : ℕ) * dualDerivSeminorm M μ τ N k f := by
  rw [generatorDualDerivSeminorm_def, polyDualDerivSeminorm_apply, map_zero, add_zero,
    mul_pow, ← map_pow, ← Polynomial.smul_eq_C_mul, polyDualDerivFourierCLM_smul,
    polyDualDerivFourierCLM_X_pow, smul_apply, norm_smul, norm_pow,
    dualDerivSeminorm_apply]

/-- Section independence of `generatorDualDerivSeminorm`. -/
theorem generatorDualDerivSeminorm_eq_of_section (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ₁ τ₂ : M.Section) (N : ℕ) (c b : ℂ) :
    generatorDualDerivSeminorm M μ τ₁ N c b = generatorDualDerivSeminorm M μ τ₂ N c b :=
  polyDualDerivSeminorm_eq_of_section M μ τ₁ τ₂ N (Polynomial.C c * Polynomial.X + Polynomial.C b)

/-- Explicit quantitative bound controlling each canonical dual derivative seminorm by the supremum
of the generator seminorms `generatorDualDerivSeminorm M μ τ N c b` whenever `c ≠ 0`. -/
theorem dualDerivSeminorm_le_const_mul_sup_generatorDualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    {c : ℂ} (hc : c ≠ 0) (b : ℂ) (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    dualDerivSeminorm M μ τ N k f ≤
      ((1 + ‖b‖) / ‖c‖) ^ (k : ℕ) *
        (Finset.univ.sup (generatorDualDerivSeminorm M μ τ N c b)) f := by
  -- Step 1: Express `X ^ k` as a binomial linear combination of powers `(c * X + b) ^ j`.
  let p : Polynomial ℂ := Polynomial.C c * Polynomial.X + Polynomial.C b
  have hX : Polynomial.X = c⁻¹ • (p + Polynomial.C (-b)) := by
    rw [Polynomial.smul_eq_C_mul]
    dsimp only [p]
    rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul]
  have hXpow : Polynomial.X ^ (k : ℕ) =
      ∑ j ∈ Finset.range ((k : ℕ) + 1),
        (c⁻¹ ^ (k : ℕ) * ((k : ℕ).choose j : ℂ) * (-b) ^ ((k : ℕ) - j)) • p ^ j := by
    conv_lhs => rw [hX]
    rw [smul_pow, add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_pow, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      ← Polynomial.C_eq_natCast, map_mul, map_mul]
    ring
  -- Step 2: Apply `polyDualDerivFourierCLM` and bound each term by the supremum seminorm.
  have hclm_eq : dualDerivFourierCLM M μ τ N k f =
      ∑ j ∈ Finset.range ((k : ℕ) + 1),
        (c⁻¹ ^ (k : ℕ) * ((k : ℕ).choose j : ℂ) * (-b) ^ ((k : ℕ) - j)) •
          polyDualDerivFourierCLM M μ τ N (p ^ j) f := by
    rw [← polyDualDerivFourierCLM_X_pow M μ τ N k, hXpow, polyDualDerivFourierCLM_sum,
      sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyDualDerivFourierCLM_smul, smul_apply]
  rw [dualDerivSeminorm_apply, hclm_eq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range ((k : ℕ) + 1),
      ‖(c⁻¹ ^ (k : ℕ) * ((k : ℕ).choose j : ℂ) * (-b) ^ ((k : ℕ) - j)) •
          polyDualDerivFourierCLM M μ τ N (p ^ j) f‖ ≤
        ((‖c‖ ^ (k : ℕ))⁻¹ * ((k : ℕ).choose j : ℝ) * ‖b‖ ^ ((k : ℕ) - j)) *
          (Finset.univ.sup (generatorDualDerivSeminorm M μ τ N c b)) f := by
    intro j hj
    have hjlt : j < N + 1 :=
      lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.isLt))
    rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_inv, inv_pow, norm_pow, norm_neg,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.le_sup (f := generatorDualDerivSeminorm M μ τ N c b)
      (Finset.mem_univ (⟨j, hjlt⟩ : Fin (N + 1))) f
  -- Step 3: Collapse the binomial coefficient sum to `((1 + ‖b‖) / ‖c‖) ^ k`.
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum :
      (∑ j ∈ Finset.range ((k : ℕ) + 1),
          (‖c‖ ^ (k : ℕ))⁻¹ * ((k : ℕ).choose j : ℝ) * ‖b‖ ^ ((k : ℕ) - j)) =
        ((1 + ‖b‖) / ‖c‖) ^ (k : ℕ) := by
    have hfactor :
        (∑ j ∈ Finset.range ((k : ℕ) + 1),
            (‖c‖ ^ (k : ℕ))⁻¹ * ((k : ℕ).choose j : ℝ) * ‖b‖ ^ ((k : ℕ) - j)) =
          (‖c‖ ^ (k : ℕ))⁻¹ * ∑ j ∈ Finset.range ((k : ℕ) + 1),
            ((1 : ℝ) ^ j * ‖b‖ ^ ((k : ℕ) - j) * ((k : ℕ).choose j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, one_mul]; ring
    rw [hfactor, ← add_pow (1 : ℝ) ‖b‖, div_pow, div_eq_inv_mul]
  rw [hsum]

/-- Explicit norm bound dominating the Hilbert-space norm on `M.SobolevSpace μ (2 * N)` by a
constant multiple of the sum of the generator seminorms `generatorDualDerivSeminorm M μ τ N c b`
whenever `c ≠ 0`. -/
theorem norm_le_const_mul_sum_generatorDualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    {c : ℂ} (hc : c ≠ 0) (b : ℂ) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖f‖ ≤ Real.sqrt ((2 : ℝ) ^ N) * (max 1 ((1 + ‖b‖) / ‖c‖)) ^ N *
      ∑ k : Fin (N + 1), generatorDualDerivSeminorm M μ τ N c b k f := by
  let p := generatorDualDerivSeminorm M μ τ N c b
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  let A : ℝ := max 1 ((1 + ‖b‖) / ‖c‖)
  have hA_ge : (1 : ℝ) ≤ A := le_max_left _ _
  have hsup_le_sum : (Finset.univ.sup p) f ≤ ∑ k : Fin (N + 1), p k f :=
    Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun j _ ↦ apply_nonneg (p j) f)
      fun k _ ↦ Finset.single_le_sum (fun j _ ↦ apply_nonneg (p j) f) (Finset.mem_univ k)
  have hlog_le : (Finset.univ.sup (M.logMomentSeminorm μ N)) f ≤
      A ^ N * (Finset.univ.sup p) f := by
    refine Seminorm.finset_sup_apply_le
      (mul_nonneg (pow_nonneg (zero_le_one.trans hA_ge) N) (apply_nonneg _ f)) ?_
    intro k _
    have hle_q : M.logMomentSeminorm μ N k f ≤ dualDerivSeminorm M μ τ N k f := by
      rw [dualDerivSeminorm_eq_logMomentSeminorm]
      exact le_mul_of_one_le_left (apply_nonneg _ f) (one_le_pow₀ h2pi_ge)
    have hle_p := dualDerivSeminorm_le_const_mul_sup_generatorDualDerivSeminorm M μ τ N hc b k f
    have hpow_le : ((1 + ‖b‖) / ‖c‖) ^ (k : ℕ) ≤ A ^ N :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) (k : ℕ)).trans
        (pow_le_pow_right₀ hA_ge (Nat.lt_succ_iff.mp k.isLt))
    exact (hle_q.trans hle_p).trans (mul_le_mul_of_nonneg_right hpow_le (apply_nonneg _ f))
  calc
    ‖f‖ ≤ Real.sqrt ((2 : ℝ) ^ N) * (Finset.univ.sup (M.logMomentSeminorm μ N)) f :=
      M.norm_le_sqrt_two_pow_mul_sup_logMomentSeminorm μ N f
    _ ≤ Real.sqrt ((2 : ℝ) ^ N) * (A ^ N * (Finset.univ.sup p) f) :=
      mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2 : ℝ) ^ N) * A ^ N * (Finset.univ.sup p) f := by ring
    _ ≤ Real.sqrt ((2 : ℝ) ^ N) * A ^ N * ∑ k : Fin (N + 1), p k f :=
      mul_le_mul_of_nonneg_left hsup_le_sum (by positivity)

/-- For every affine generator `D = c D_0 + b I` with `c ≠ 0`, the seminorm family
`k ↦ ‖D^k f̂‖_{L^2(Ĝ)}` ($0 \le k \le N$) generates the Hilbert-space topology on
`M.SobolevSpace μ (2 * N)`. -/
theorem withSeminorms_generatorDualDerivSeminorm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    WithSeminorms (generatorDualDerivSeminorm M μ τ N c b) := by
  let p : Polynomial ℂ := Polynomial.C c * Polynomial.X + Polynomial.C b
  refine withSeminorms_of_continuous_of_le_finset_sum
    (withSeminorms_dualDerivSeminorm M μ τ N)
    (fun j ↦ continuous_norm.comp
      (polyDualDerivFourierCLM M μ τ N (p ^ (j : ℕ))).continuous)
    (fun k ↦ ⟨((1 + ‖b‖) / ‖c‖) ^ (k : ℕ), by positivity, fun f ↦ ?_⟩)
  have hsup_le : (Finset.univ.sup (generatorDualDerivSeminorm M μ τ N c b)) f ≤
      ∑ j : Fin (N + 1), generatorDualDerivSeminorm M μ τ N c b j f :=
    Seminorm.finset_sup_apply_le
      (Finset.sum_nonneg fun j _ ↦ apply_nonneg _ f)
      fun j _ ↦ Finset.single_le_sum (fun l _ ↦ apply_nonneg _ f) (Finset.mem_univ j)
  exact (dualDerivSeminorm_le_const_mul_sup_generatorDualDerivSeminorm M μ τ N hc b k f).trans
    (mul_le_mul_of_nonneg_left hsup_le (by positivity))

/-- For every $\mathbb{C}$-algebra generator `p` of $\mathbb{C}[X]$ (equivalently of the invariant
differential operator algebra $\mathbb{C}[D_0]$), the seminorm family `k ↦ ‖p(D_0)^k f̂‖_{L^2(Ĝ)}`
generates the Hilbert-space topology on `M.SobolevSpace μ (2 * N)`. -/
theorem withSeminorms_polyDualDerivSeminorm_of_adjoin_eq_top (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ) (p : Polynomial ℂ)
    (hp : Algebra.adjoin ℂ ({p} : Set (Polynomial ℂ)) = ⊤) :
    WithSeminorms (polyDualDerivSeminorm M μ τ N p) := by
  obtain ⟨c, b, hc, rfl⟩ := (adjoin_singleton_eq_top_iff_linear p).mp hp
  exact withSeminorms_generatorDualDerivSeminorm M μ τ N hc b

/-- Every nontrivial continuous one-parameter subgroup `γ : ℝ≥0ˣ →ₜ* PontryaginDual G` factors
uniquely as a nonzero real rescaling `c ≠ 0` of `M.dualOneParam` composed with `log`, and the
associated directional-derivative seminorm family `k ↦ ‖(c D_0)^k f̂‖_{L^2(Ĝ)}` generates the
Hilbert-space topology on `M.SobolevSpace μ (2 * N)`. -/
theorem exists_withSeminorms_of_oneParam_ne_one (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (N : ℕ)
    (γ : ℝ≥0ˣ →ₜ* PontryaginDual G) (hγ : γ ≠ 1) :
    ∃! c : ℝ, c ≠ 0 ∧
      (∀ t : ℝ≥0ˣ, γ t = M.dualOneParam (Multiplicative.ofAdd (c * Real.log (t : ℝ)))) ∧
      WithSeminorms (generatorDualDerivSeminorm M μ τ N (c : ℂ) 0) := by
  obtain ⟨c, hc, huniq⟩ := M.existsUnique_continuousMonoidHom_from_posReal τ γ
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hγ
    ext t
    rw [hc t, h0, zero_mul, ofAdd_zero, map_one]
    rfl
  refine ⟨c, ⟨hc_ne, hc, withSeminorms_generatorDualDerivSeminorm M μ τ N
    (Complex.ofReal_ne_zero.mpr hc_ne) 0⟩, ?_⟩
  rintro c' ⟨_, hc', _⟩
  exact huniq c' hc'

end DualDerivSeminorms

/-! ### Examples, Strict Inclusion, and Specializations -/

section ConcreteRealizations

/-- A Gaussian-modulated test function `(t, z) ↦ exp(-(log t)^2) * z` on `ℝ≥0ˣ × Circle`. -/
noncomputable def posRealCircleGaussian (p : ℝ≥0ˣ × Circle) : ℂ :=
  Complex.exp (-(Real.log (p.1 : ℝ)) ^ 2) * (p.2 : ℂ)

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.posRealCircleGaussian`. -/
theorem posRealCircleGaussian_def (p : ℝ≥0ˣ × Circle) :
    posRealCircleGaussian p = Complex.exp (-(Real.log (p.1 : ℝ)) ^ 2) * (p.2 : ℂ) :=
  (rfl)

private lemma continuous_posRealCircleGaussian : Continuous posRealCircleGaussian := by
  have hlog : Continuous fun p : ℝ≥0ˣ × Circle ↦ Real.log ((p.1 : ℝ≥0) : ℝ) :=
    ((NNReal.continuous_coe.comp Units.continuous_val).comp continuous_fst).log fun p ↦
      (NNReal.coe_pos.mpr p.1.ne_zero.bot_lt).ne'
  have h1 : Continuous fun p : ℝ≥0ˣ × Circle ↦ Complex.exp (-(Real.log (p.1 : ℝ)) ^ 2) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hlog).pow 2).neg
  exact h1.mul (continuous_subtype_val.comp continuous_snd)

private lemma one_add_sq_rpow_le_const_mul_exp (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1 + x ^ 2) ^ (s / 2) ≤ C * Real.exp (x ^ 2 / 2) := by
  rcases le_or_gt (s / 2) 0 with hs | hs
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have h1 : (1 + x ^ 2) ^ (s / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) hs
    have h2 : 1 ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_gt (s / 2)
    have hk_pos : (0 : ℝ) < (k : ℝ) := hs.trans hk
    let C : ℝ := (2 * (k : ℝ)) ^ k * Real.exp (1 / 2)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun x ↦ ?_⟩
    have h1x : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hbase : (1 + x ^ 2) ^ (s / 2) ≤ (1 + x ^ 2) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le h1x hk.le).trans_eq (Real.rpow_natCast (1 + x ^ 2) k)
    have hstep : 1 + x ^ 2 ≤ (2 * (k : ℝ)) * Real.exp ((1 + x ^ 2) / (2 * (k : ℝ))) := by
      have hlin : (1 + x ^ 2) / (2 * (k : ℝ)) ≤ Real.exp ((1 + x ^ 2) / (2 * (k : ℝ))) := by
        linarith [Real.add_one_le_exp ((1 + x ^ 2) / (2 * (k : ℝ)))]
      have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      rwa [mul_div_cancel₀ _ (by positivity : (2 * (k : ℝ)) ≠ 0)] at hmul
    have hpow : (1 + x ^ 2) ^ k ≤
        (2 * (k : ℝ)) ^ k * Real.exp ((1 + x ^ 2) / 2) := by
      calc (1 + x ^ 2) ^ k
          ≤ ((2 * (k : ℝ)) * Real.exp ((1 + x ^ 2) / (2 * (k : ℝ)))) ^ k :=
            pow_le_pow_left₀ (by positivity) hstep k
        _ = (2 * (k : ℝ)) ^ k * (Real.exp ((1 + x ^ 2) / (2 * (k : ℝ)))) ^ k := mul_pow _ _ _
        _ = (2 * (k : ℝ)) ^ k * Real.exp ((k : ℝ) * ((1 + x ^ 2) / (2 * (k : ℝ)))) := by
            rw [← Real.exp_nat_mul]
        _ = (2 * (k : ℝ)) ^ k * Real.exp ((1 + x ^ 2) / 2) := by
            congr 2
            field_simp [hk_pos.ne']
    have hexp : Real.exp ((1 + x ^ 2) / 2) = Real.exp (1 / 2) * Real.exp (x ^ 2 / 2) := by
      rw [add_div, Real.exp_add]
    calc (1 + x ^ 2) ^ (s / 2)
        ≤ (1 + x ^ 2) ^ k := hbase
      _ ≤ (2 * (k : ℝ)) ^ k * Real.exp ((1 + x ^ 2) / 2) := hpow
      _ = C * Real.exp (x ^ 2 / 2) := by dsimp only [C]; rw [hexp]; ring

private lemma norm_sq_posRealCircleGaussian_mul_density (α s : ℝ) (x : ℝ) (z : Circle) :
    ‖posRealCircleGaussian (realToPosReal x, z)‖ ^ 2 *
        (ModulatedGroup.prodCompact Circle).hardySobolevDensity α s (realToPosReal x, z) =
      Real.exp (-(2 * x ^ 2)) *
        max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) *
        (1 + x ^ 2) ^ (s / 2) := by
  have hnorm : (ModulatedGroup.prodCompact Circle).normReal (realToPosReal x, z) = Real.exp x := by
    rw [ModulatedGroup.normReal_def, ModulatedGroup.prodCompact_normHom]
    exact coe_realToPosReal_apply x
  have hsq : ‖posRealCircleGaussian (realToPosReal x, z)‖ ^ 2 = Real.exp (-(2 * x ^ 2)) := by
    rw [posRealCircleGaussian_def, norm_mul, Circle.norm_coe, mul_one, coe_realToPosReal_apply,
      Real.log_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
      ← Real.exp_nat_mul]
    congr 1
    ring
  have hdens : (ModulatedGroup.prodCompact Circle).hardySobolevDensity α s (realToPosReal x, z) =
      max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) * (1 + x ^ 2) ^ (s / 2) := by
    rw [(ModulatedGroup.prodCompact Circle).hardySobolevDensity_def, hnorm, Real.log_exp,
      Real.rpow_def_of_pos (Real.exp_pos x), Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp,
      mul_comm x (-2 * α), mul_comm x (2 * α)]
  rw [hsq, hdens]
  ring

private lemma integrable_posRealCircleGaussian_hardySobolev_real (α s : ℝ) :
    Integrable
      (fun x : ℝ ↦ Real.exp (-(2 * x ^ 2)) *
        max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) *
        (1 + x ^ 2) ^ (s / 2))
      (volume : Measure ℝ) := by
  -- Step 1: Dominate `(1 + x ^ 2) ^ (s / 2)` by `C * exp (x ^ 2 / 2)` and set the Gaussian bound.
  obtain ⟨C, hC_pos, hC⟩ := one_add_sq_rpow_le_const_mul_exp s
  have hcont : Continuous fun x : ℝ ↦
      Real.exp (-(2 * x ^ 2)) *
        max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) *
        (1 + x ^ 2) ^ (s / 2) := by
    refine ((Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).neg)).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).max
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul ?_
    exact (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  have hdom : Integrable (fun x : ℝ ↦ (C * Real.exp (2 * α ^ 2)) * Real.exp (-(1 : ℝ) * x ^ 2))
      (volume : Measure ℝ) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul (C * Real.exp (2 * α ^ 2))
  -- Step 2: Complete the square on `± 2 * α * x` to close the pointwise domination estimate.
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ Real.exp (-(2 * x ^ 2)) *
      max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) * (1 + x ^ 2) ^ (s / 2) := by
    have hmax : 0 ≤ max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) :=
      le_trans (Real.exp_pos _).le (le_max_left _ _)
    have hrpow : 0 ≤ (1 + x ^ 2) ^ (s / 2) := Real.rpow_nonneg (by positivity) _
    positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hmax_le : max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) ≤
      Real.exp (2 * α ^ 2 + x ^ 2 / 2) := by
    refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · nlinarith [sq_nonneg (2 * α + x)]
    · nlinarith [sq_nonneg (2 * α - x)]
  calc Real.exp (-(2 * x ^ 2)) * max (Real.exp (-2 * α * x)) (Real.exp (2 * α * x)) *
          (1 + x ^ 2) ^ (s / 2)
      ≤ Real.exp (-(2 * x ^ 2)) * Real.exp (2 * α ^ 2 + x ^ 2 / 2) *
          (C * Real.exp (x ^ 2 / 2)) := by
        have h1 : 0 ≤ Real.exp (-(2 * x ^ 2)) := (Real.exp_pos _).le
        have h3 : 0 ≤ Real.exp (2 * α ^ 2 + x ^ 2 / 2) := (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_le h1) (hC x)
          (Real.rpow_nonneg (by positivity) _) (mul_nonneg h1 h3)
    _ = (C * Real.exp (2 * α ^ 2)) * Real.exp (-(1 : ℝ) * x ^ 2) := by
        have hexp : Real.exp (-(2 * x ^ 2)) * Real.exp (2 * α ^ 2 + x ^ 2 / 2) *
            Real.exp (x ^ 2 / 2) = Real.exp (2 * α ^ 2) * Real.exp (-(1 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination C * hexp

/-- The Gaussian-modulated function `posRealCircleGaussian` belongs to the Hardy–Sobolev space
`W_{[-α, α]}^{s,2}(ℝ≥0ˣ × Circle)` for every `α, s : ℝ`. -/
theorem memLp_posRealCircleGaussian_hardySobolev (α s : ℝ) :
    MemLp posRealCircleGaussian 2
      ((ModulatedGroup.prodCompact Circle).hardySobolevMeasure
        (posRealHaar.prod (TauCeti.haarProb Circle)) α s) := by
  let μ : Measure (ℝ≥0ˣ × Circle) := posRealHaar.prod (TauCeti.haarProb Circle)
  have hmeas_g : AEStronglyMeasurable posRealCircleGaussian
      ((ModulatedGroup.prodCompact Circle).hardySobolevMeasure μ α s) :=
    continuous_posRealCircleGaussian.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas_g,
    (ModulatedGroup.prodCompact Circle).hardySobolevMeasure_def]
  have hmeas_dens : Measurable fun p : ℝ≥0ˣ × Circle ↦
      ENNReal.ofReal ((ModulatedGroup.prodCompact Circle).hardySobolevDensity α s p) :=
    ((ModulatedGroup.prodCompact Circle).measurable_hardySobolevDensity α s).ennreal_ofReal
  rw [integrable_withDensity_iff hmeas_dens
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq_fn : (fun p : ℝ≥0ˣ × Circle ↦
      ‖posRealCircleGaussian p‖ ^ 2 *
        (ENNReal.ofReal ((ModulatedGroup.prodCompact Circle).hardySobolevDensity α s p)).toReal) =
      fun p : ℝ≥0ˣ × Circle ↦
        ‖posRealCircleGaussian p‖ ^ 2 *
          (ModulatedGroup.prodCompact Circle).hardySobolevDensity α s p := by
    ext p
    exact congrArg (‖posRealCircleGaussian p‖ ^ 2 * ·)
      (ENNReal.toReal_ofReal ((ModulatedGroup.prodCompact Circle).hardySobolevDensity_pos α s p).le)
  rw [heq_fn]
  let e : ℝ × Circle ≃ₜ ℝ≥0ˣ × Circle := realToPosReal.prodCongr (Homeomorph.refl Circle)
  have hmp : MeasurePreserving e ((volume : Measure ℝ).prod (TauCeti.haarProb Circle)) μ :=
    measurePreserving_realToPosReal.prod (MeasurePreserving.id (TauCeti.haarProb Circle))
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hprod : Integrable
      (fun q : ℝ × Circle ↦
        (Real.exp (-(2 * q.1 ^ 2)) * max (Real.exp (-2 * α * q.1)) (Real.exp (2 * α * q.1)) *
          (1 + q.1 ^ 2) ^ (s / 2)) * (1 : ℝ))
      ((volume : Measure ℝ).prod (TauCeti.haarProb Circle)) :=
    (integrable_posRealCircleGaussian_hardySobolev_real α s).mul_prod (integrable_const (1 : ℝ))
  refine hprod.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  have heq : e q = (realToPosReal q.1, q.2) := rfl
  simp only [Function.comp_apply, heq, mul_one]
  exact (norm_sq_posRealCircleGaussian_mul_density α s q.1 q.2).symm

/-- Non-degeneracy: for every `α, s : ℝ`, the Hardy–Sobolev space
`W_{[-α, α]}^{s,2}(ℝ≥0ˣ × Circle)` contains a nonzero element. -/
theorem exists_nonzero_hardySobolev_posRealCircle (α s : ℝ) :
    ∃ f : (ModulatedGroup.prodCompact Circle).HardySobolevSpace
      (posRealHaar.prod (TauCeti.haarProb Circle)) α s, f ≠ 0 := by
  let μ : Measure (ℝ≥0ˣ × Circle) := posRealHaar.prod (TauCeti.haarProb Circle)
  let ν : Measure (ℝ≥0ˣ × Circle) :=
    (ModulatedGroup.prodCompact Circle).hardySobolevMeasure μ α s
  have hmem : MemLp posRealCircleGaussian 2 ν :=
    memLp_posRealCircleGaussian_hardySobolev α s
  refine ⟨hmem.toLp posRealCircleGaussian, ?_⟩
  intro hzero
  have hae_ν : posRealCircleGaussian =ᵐ[ν] (0 : ℝ≥0ˣ × Circle → ℂ) :=
    hmem.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero ℂ 2 ν)
  have hae_μ : posRealCircleGaussian =ᵐ[μ] (0 : ℝ≥0ˣ × Circle → ℂ) :=
    ((ModulatedGroup.prodCompact Circle).absolutelyContinuous_hardySobolevMeasure μ α s).ae_eq hae_ν
  have hne : ∀ p : ℝ≥0ˣ × Circle, posRealCircleGaussian p ≠ 0 := fun p ↦ by
    rw [posRealCircleGaussian_def]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Circle.coe_ne_zero p.2)
  have hzero_univ : μ Set.univ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae_μ
    have huniv : {p : ℝ≥0ˣ × Circle | ¬ posRealCircleGaussian p = (0 : ℝ≥0ˣ × Circle → ℂ) p} =
        Set.univ := by
      ext p; simp [hne p]
    rwa [huniv] at hae_μ
  have hpos : (0 : ℝ≥0∞) < μ Set.univ := isOpen_univ.measure_pos μ ⟨(1, 1), trivial⟩
  exact hpos.ne' hzero_univ

/-- Non-degeneracy: for every `N : ℕ`, the even-order Sobolev space
`W^{2N,2}(ℝ≥0ˣ × Circle)` contains a nonzero element. -/
theorem exists_nonzero_sobolev_posRealCircle (N : ℕ) :
    ∃ f : (ModulatedGroup.prodCompact Circle).SobolevSpace
      (posRealHaar.prod (TauCeti.haarProb Circle)) (2 * (N : ℝ)), f ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_nonzero_hardySobolev_posRealCircle 0 (2 * (N : ℝ))
  refine ⟨(ModulatedGroup.prodCompact Circle).hardySobolevZeroEquivSobolev
    (posRealHaar.prod (TauCeti.haarProb Circle)) (2 * (N : ℝ)) f, ?_⟩
  intro h0
  exact hf ((LinearIsometryEquiv.map_eq_zero_iff _).mp h0)

/-- Intended-domain instantiation of the Fourier-side differential seminorm topology theorem on the
non-degenerate modulated group `ℝ≥0ˣ × Circle`. -/
theorem withSeminorms_dualDerivSeminorm_posRealCircle (N : ℕ) :
    let _ : MeasurableSpace (PontryaginDual (ℝ≥0ˣ × Circle)) :=
      borel (PontryaginDual (ℝ≥0ˣ × Circle))
    let _ : BorelSpace (PontryaginDual (ℝ≥0ˣ × Circle)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (ModulatedGroup.prodCompact Circle).kernel) :=
      borel (PontryaginDual (ModulatedGroup.prodCompact Circle).kernel)
    let _ : BorelSpace (PontryaginDual (ModulatedGroup.prodCompact Circle).kernel) := ⟨rfl⟩
    WithSeminorms
      (dualDerivSeminorm (ModulatedGroup.prodCompact Circle)
        (posRealHaar.prod (TauCeti.haarProb Circle))
        (ModulatedGroup.prodCompactSection Circle) N) := by
  let _ : MeasurableSpace (PontryaginDual (ℝ≥0ˣ × Circle)) :=
    borel (PontryaginDual (ℝ≥0ˣ × Circle))
  let _ : BorelSpace (PontryaginDual (ℝ≥0ˣ × Circle)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (ModulatedGroup.prodCompact Circle).kernel) :=
    borel (PontryaginDual (ModulatedGroup.prodCompact Circle).kernel)
  let _ : BorelSpace (PontryaginDual (ModulatedGroup.prodCompact Circle).kernel) := ⟨rfl⟩
  exact withSeminorms_dualDerivSeminorm (ModulatedGroup.prodCompact Circle)
    (posRealHaar.prod (TauCeti.haarProb Circle)) (ModulatedGroup.prodCompactSection Circle) N

/-- The boundary decay function `t ↦ (1 + (log t)^2)^(-1/2)` on `ℝ≥0ˣ`, which lies in
`L²(ℝ≥0ˣ, dt/t)` but not in `W^{2,2}(ℝ≥0ˣ, dt/t)`. -/
noncomputable def posRealInverseLogWeight (t : ℝ≥0ˣ) : ℂ :=
  (((1 + (Real.log (t : ℝ)) ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)

/-- Unfolding lemma for `PaperLib.MeasureTheory.ModulatedGroup.posRealInverseLogWeight`. -/
theorem posRealInverseLogWeight_def (t : ℝ≥0ˣ) :
    posRealInverseLogWeight t = (((1 + (Real.log (t : ℝ)) ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) :=
  (rfl)

private lemma continuous_posRealInverseLogWeight : Continuous posRealInverseLogWeight := by
  have hlog : Continuous fun t : ℝ≥0ˣ ↦ Real.log ((t : ℝ≥0) : ℝ) :=
    (NNReal.continuous_coe.comp Units.continuous_val).log fun t ↦
      (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'
  refine Complex.continuous_ofReal.comp ?_
  exact (continuous_const.add (hlog.pow 2)).rpow_const fun t ↦
    Or.inl (by positivity : (1 : ℝ) + (Real.log ((t : ℝ≥0) : ℝ)) ^ 2 ≠ 0)

private lemma norm_sq_posRealInverseLogWeight_realToPosReal (x : ℝ) :
    ‖posRealInverseLogWeight (realToPosReal x)‖ ^ 2 = (1 + x ^ 2)⁻¹ := by
  rw [posRealInverseLogWeight_def, coe_realToPosReal_apply, Real.log_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  have hexp : -(1 : ℝ) / 2 * (2 : ℕ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

/-- Sharpness (part 1): `posRealInverseLogWeight` belongs to `L²(ℝ≥0ˣ, posRealHaar)`. -/
theorem memLp_posRealInverseLogWeight_L2 :
    MemLp posRealInverseLogWeight 2 posRealHaar := by
  rw [memLp_two_iff_integrable_sq_norm continuous_posRealInverseLogWeight.aestronglyMeasurable,
    ← measurePreserving_realToPosReal.integrable_comp_emb realToPosReal.measurableEmbedding]
  refine integrable_inv_one_add_sq.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  exact (norm_sq_posRealInverseLogWeight_realToPosReal x).symm

/-- Sharpness (part 2): `posRealInverseLogWeight` does not belong to the Sobolev space
`W^{2,2}(ℝ≥0ˣ, posRealHaar)`, establishing the strict inclusion
$W^{2,2}(\mathbb{R}_{>0}) \subsetneq L^2(\mathbb{R}_{>0})$. -/
theorem not_memLp_posRealInverseLogWeight_sobolevTwo :
    ¬ MemLp posRealInverseLogWeight 2 (ModulatedGroup.posReal.sobolevMeasure posRealHaar 2) := by
  intro hmem
  rw [memLp_two_iff_integrable_sq_norm continuous_posRealInverseLogWeight.aestronglyMeasurable,
    ModulatedGroup.posReal.sobolevMeasure_def] at hmem
  have hmeas_dens : Measurable fun t : ℝ≥0ˣ ↦
      ENNReal.ofReal (ModulatedGroup.posReal.sobolevDensity 2 t) :=
    (ModulatedGroup.posReal.measurable_sobolevDensity 2).ennreal_ofReal
  rw [integrable_withDensity_iff hmeas_dens
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmem
  have hpull : Integrable
      (fun x : ℝ ↦ ‖posRealInverseLogWeight (realToPosReal x)‖ ^ 2 *
        (ENNReal.ofReal (ModulatedGroup.posReal.sobolevDensity 2 (realToPosReal x))).toReal)
      (volume : Measure ℝ) :=
    (measurePreserving_realToPosReal.integrable_comp_emb realToPosReal.measurableEmbedding).mpr hmem
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
    refine hpull.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_sq_posRealInverseLogWeight_realToPosReal,
      ENNReal.toReal_ofReal (ModulatedGroup.posReal.sobolevDensity_nonneg 2 _),
      ModulatedGroup.posReal.sobolevDensity_eq_log, ModulatedGroup.normReal_def,
      ModulatedGroup.posReal_normHom]
    change (1 + x ^ 2)⁻¹ * (1 + (Real.log ((realToPosReal x : ℝ≥0) : ℝ)) ^ 2) ^ ((2 : ℝ) / 2) = 1
    rw [coe_realToPosReal_apply, Real.log_exp, div_self two_ne_zero, Real.rpow_one,
      inv_mul_cancel₀ (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)]
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hconst
  exact hfin.measure_univ_lt_top.ne Real.volume_univ

/-- On the multiplicative positive reals `ℝ≥0ˣ` with canonical Haar measure `posRealHaar`, the dual
derivative seminorms for any generator `D = c D_0 + b I` (`c ≠ 0`) induce the Hilbert topology on
`W^{2N,2}(ℝ≥0ˣ)`. -/
theorem withSeminorms_generatorDualDerivSeminorm_posReal {c : ℂ} (hc : c ≠ 0) (b : ℂ) (N : ℕ) :
    let _ : MeasurableSpace (PontryaginDual ℝ≥0ˣ) := borel (PontryaginDual ℝ≥0ˣ)
    let _ : BorelSpace (PontryaginDual ℝ≥0ˣ) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual posReal.kernel) :=
      borel (PontryaginDual posReal.kernel)
    let _ : BorelSpace (PontryaginDual posReal.kernel) := ⟨rfl⟩
    WithSeminorms (generatorDualDerivSeminorm posReal posRealHaar posRealSection N c b) := by
  let _ : MeasurableSpace (PontryaginDual ℝ≥0ˣ) := borel (PontryaginDual ℝ≥0ˣ)
  let _ : BorelSpace (PontryaginDual ℝ≥0ˣ) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual posReal.kernel) := borel (PontryaginDual posReal.kernel)
  let _ : BorelSpace (PontryaginDual posReal.kernel) := ⟨rfl⟩
  exact withSeminorms_generatorDualDerivSeminorm posReal posRealHaar posRealSection N hc b

/-- On `ℝ≥0ˣ × K` for any compact second-countable Hausdorff abelian group `K` (such as `Circle`)
with product Haar measure `posRealHaar × haarProb K`, the dual derivative seminorms for any
generator `D = c D_0 + b I` (`c ≠ 0`) induce the Hilbert topology on `W^{2N,2}(ℝ≥0ˣ × K)`. -/
theorem withSeminorms_generatorDualDerivSeminorm_prodCompact
    (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual (ℝ≥0ˣ × K))] [BorelSpace (PontryaginDual (ℝ≥0ˣ × K))]
    [MeasurableSpace (PontryaginDual (prodCompact K).kernel)]
    [BorelSpace (PontryaginDual (prodCompact K).kernel)]
    {c : ℂ} (hc : c ≠ 0) (b : ℂ) (N : ℕ) :
    WithSeminorms
      (generatorDualDerivSeminorm (prodCompact K) (posRealHaar.prod (TauCeti.haarProb K))
        (prodCompactSection K) N c b) :=
  withSeminorms_generatorDualDerivSeminorm (prodCompact K)
    (posRealHaar.prod (TauCeti.haarProb K)) (prodCompactSection K) N hc b

/-! ### Specialization to the Idele Class Group of a Number Field -/

section IdeleClassGroup

variable (K : Type*) [Field K] [NumberField K]

/-- On the idele class group `IdeleClassGroup (𝓞 K) K` of any number field `K`, for any infinite
place `w` of `K` giving the continuous section `ideleClassSection w`, the Pontryagin dual splits as
`C_K̂ ≃ₜ* Multiplicative ℝ × (C_K^1)̂`. -/
noncomputable def ideleClassDualSplit (w : NumberField.InfinitePlace K) :
    PontryaginDual (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) ≃ₜ*
      Multiplicative ℝ × PontryaginDual (ideleClass K).kernel :=
  (ideleClass K).dualSplit (ideleClassSection w)

/-- For any number field `K` and any measure `μ` on `IdeleClassGroup (𝓞 K) K`, the Hardy–Sobolev
space `W_{[-α, α]}^{s,2}(C_K)` is continuously linearly equivalent to its smooth-weight
counterpart. -/
noncomputable def ideleClassHardySobolevEquivSmooth
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    (μ : Measure (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)) (α s : ℝ) :
    (ideleClass K).HardySobolevSpace μ α s ≃L[ℂ] (ideleClass K).HardySobolevSmoothSpace μ α s :=
  (ideleClass K).hardySobolevEquivSmooth μ α s

/-- On the idele class group of any number field `K`, the physical-side logarithmic-moment
seminorm family generates the Hilbert-space topology on `W^{2N,2}(C_K)`. -/
theorem withSeminorms_logMomentSeminorm_ideleClass
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    (μ : Measure (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)) (N : ℕ) :
    WithSeminorms ((ModulatedGroup.ideleClass K).logMomentSeminorm μ N) :=
  (ModulatedGroup.ideleClass K).withSeminorms_logMomentSeminorm μ N

/-- On the idele class group of any number field `K` (equipped with a Haar measure `μ` and an
infinite place `w`), the canonical Fourier-side differential seminorms generate the Hilbert-space
topology on `W^{2N,2}(C_K)`. -/
theorem withSeminorms_dualDerivSeminorm_ideleClass
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [SecondCountableTopology (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [MeasurableSpace
      (PontryaginDual (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))]
    [BorelSpace
      (PontryaginDual (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))]
    [MeasurableSpace (PontryaginDual (ModulatedGroup.ideleClass K).kernel)]
    [BorelSpace (PontryaginDual (ModulatedGroup.ideleClass K).kernel)]
    (μ : Measure (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))
    [μ.IsHaarMeasure] (w : NumberField.InfinitePlace K) (N : ℕ) :
    WithSeminorms
      (dualDerivSeminorm (ModulatedGroup.ideleClass K) μ
        (ModulatedGroup.ideleClassSection w) N) :=
  withSeminorms_dualDerivSeminorm (ModulatedGroup.ideleClass K) μ
    (ModulatedGroup.ideleClassSection w) N

/-- On the idele class group of any number field `K`, for any $\mathbb{C}$-algebra generator `p`
of $\mathbb{C}[X]$, the polynomial Fourier-side differential seminorms `k ↦ ‖p(D_0)^k f̂‖_{L^2}`
generate the Hilbert-space topology on `W^{2N,2}(C_K)`. -/
theorem withSeminorms_polyDualDerivSeminorm_ideleClass
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [SecondCountableTopology (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [MeasurableSpace
      (PontryaginDual (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))]
    [BorelSpace
      (PontryaginDual (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))]
    [MeasurableSpace (PontryaginDual (ModulatedGroup.ideleClass K).kernel)]
    [BorelSpace (PontryaginDual (ModulatedGroup.ideleClass K).kernel)]
    (μ : Measure (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K))
    [μ.IsHaarMeasure] (w : NumberField.InfinitePlace K) (N : ℕ) (p : Polynomial ℂ)
    (hp : Algebra.adjoin ℂ ({p} : Set (Polynomial ℂ)) = ⊤) :
    WithSeminorms
      (polyDualDerivSeminorm (ModulatedGroup.ideleClass K) μ
        (ModulatedGroup.ideleClassSection w) N p) :=
  withSeminorms_polyDualDerivSeminorm_of_adjoin_eq_top (ModulatedGroup.ideleClass K) μ
    (ModulatedGroup.ideleClassSection w) N p hp

end IdeleClassGroup

end ConcreteRealizations

end PaperLib.MeasureTheory.ModulatedGroup
