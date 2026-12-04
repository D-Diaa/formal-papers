module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_2.LatticeCount
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_2.SAdelicRing
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_2.SchwartzBounded
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Asymptotic Behavior of $S$-Local $\theta$-Functions as $|g|_{K,S} \to 0^+$

For a number field $K$ and a finite set $S$ of finite places of $K$ (so that the full set of
considered places is $S_\infty \cup S$, of cardinality $|S_\infty| + |S|$), this module defines the
$S$-local adelic theta function
$$\Phi_{K,S}(f)(g) := \sum_{\xi \in \mathcal{O}_{K,S}^\times} f(\xi \cdot g)$$
on the $S$-local Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_{K,S})$ (`SSchwartz K S`) and the
$S$-idele group $\mathbb{I}_{K,S} = \mathrm{GL}_1(\mathbb{A}_{K,S})$ (`SIdeles K S`), establishes
its absolute convergence, $\mathcal{O}_{K,S}^\times$-invariance, and $\mathbb{C}$-linearity, and
proves the uniform logarithmic asymptotic bound on von Neumann bounded subsets of
$\mathcal{S}(\mathbb{A}_{K,S})$ as $|g|_{K,S} \to 0^+$:

For every von Neumann bounded subset $B \subseteq \mathcal{S}(\mathbb{A}_{K,S})$ (equipped with
the canonical inductive tensor locally convex topology `sSchwartzTopology K S`), there exist
constants $C_{B,1}, C_{B,2} > 0$ such that for all $f \in B$ and all $g \in \mathbb{I}_{K,S}$ with
$|g|_{K,S} < 1$,
$$\|\Phi_{K,S}(f)(g)\| \le C_{B,1}\, |\log |g|_{K,S}|^{|S_\infty| + |S| - 1} + C_{B,2}.$$

We also establish the uniform boundedness of $\Phi_{K,S}(f)(g)$ on norm-bounded strips
$t_0 \le |g|_{K,S} \le t_1$ (and for $|g|_{K,S} \ge 1$), the indicator-function lattice-count
estimate for
$\sum_{\xi \in \mathcal{O}_{K,S}^\times} \mathbf{1}_{Q \times \widehat{\mathcal{O}}_{K,S}}(\xi g)$,
and concrete non-vacuity checks on $\mathbb{Q}$ with $S = \emptyset$.

## Main declarations

* `NumberField.AdelicTheta.sAdeleEval`: evaluation of an $S$-local Schwartz--Bruhat function on
  `SAdeles K S` via the canonical homeomorphism `sAdeleToMixed`.
* `NumberField.AdelicTheta.sLocalThetaSeries`: the $S$-local theta function
  $\Phi_{K,S}(f)(g) = \sum_{\xi \in \mathcal{O}_{K,S}^\times} f(\xi g)$.
* `NumberField.AdelicTheta.summable_sLocalTheta_norm` and
  `NumberField.AdelicTheta.summable_sLocalTheta`: absolute and unconditional summability of the
  $S$-local theta series for every $f \in \mathcal{S}(\mathbb{A}_{K,S})$ and
  $g \in \mathbb{I}_{K,S}$.
* `NumberField.AdelicTheta.sLocalThetaSeries_sUnit_mul`: left invariance under the $S$-unit group
  $\mathcal{O}_{K,S}^\times$.
* `NumberField.AdelicTheta.sLocalTheta_zero`, `NumberField.AdelicTheta.sLocalTheta_add`,
  `NumberField.AdelicTheta.sLocalTheta_smul`: $\mathbb{C}$-linearity of
  $f \mapsto \Phi_{K,S}(f)(g)$.
* `NumberField.AdelicTheta.exists_sUnit_indicator_count_le`: uniform logarithmic upper bound for
  the $S$-unit lattice count in a scaled archimedean box times the finite integral subring
  $\widehat{\mathcal{O}}_{K,S}$.
* `NumberField.AdelicTheta.exists_norm_sLocalTheta_le_of_isVonNBounded`: uniform asymptotic bound
  $\|\Phi_{K,S}(f)(g)\| \le C_{B,1} |\log |g|_{K,S}|^{|S_\infty| + |S| - 1} + C_{B,2}$ for all
  $f \in B$ and all $g \in \mathbb{I}_{K,S}$ with $|g|_{K,S} < 1$.
* `NumberField.AdelicTheta.exists_norm_sLocalTheta_le_of_norm_ge`: uniform constant bound for
  $f \in B$ and $|g|_{K,S} \ge t_0 > 0$ (covering compact norm intervals $[t_0, t_1]$ and the
  $|g|_{K,S} \ge 1$ regime).
* `NumberField.AdelicTheta.exists_nontrivial_sLocalTheta_rat`: concrete non-vacuity check on
  $K = \mathbb{Q}$, $S = \emptyset$.
-/

@[expose] public section

open Bornology Finset IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set
open scoped BigOperators NNReal NumberField Pointwise SchwartzMap TensorProduct

namespace NumberField.AdelicTheta

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Evaluation on `SAdeles K S` and the `S`-local theta function -/

section Definition

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Evaluation of an `S`-local Schwartz--Bruhat function `f : SSchwartz K S` at an `S`-adele
`a : SAdeles K S`, transferring the infinite component along
`InfiniteAdeleRing.ringEquiv_mixedSpace` via `sAdeleToMixed`. -/
def sAdeleEval (f : SSchwartz K S) (a : SAdeles K S) : ℂ :=
  evalSSchwartz K S f (sAdeleToMixed K S a)

/-- Definitional formula for `sAdeleEval`. -/
theorem sAdeleEval_def (f : SSchwartz K S) (a : SAdeles K S) :
    sAdeleEval K S f a = evalSSchwartz K S f (sAdeleToMixed K S a) :=
  rfl

/-- Evaluation of a pure tensor `f_∞ ⊗ f_f` on an `S`-adele splits into the product of the
archimedean and finite evaluations. -/
@[simp]
theorem sAdeleEval_tmul (f_inf : 𝓢(mixedEmbedding.mixedSpace K, ℂ))
    (f_fin : TauCeti.localSchwartz (FiniteSAdeles K S)) (a : SAdeles K S) :
    sAdeleEval K S (f_inf ⊗ₜ[ℂ] f_fin) a =
      f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) * f_fin.1 a.2 := by
  simp [sAdeleEval, sAdeleToMixed_apply]

/-- Evaluation at a fixed `S`-adele vanishes on the zero Schwartz--Bruhat function. -/
@[simp]
theorem sAdeleEval_zero (a : SAdeles K S) : sAdeleEval K S 0 a = 0 := by
  simp [sAdeleEval]

/-- Evaluation at a fixed `S`-adele is additive in the Schwartz--Bruhat function. -/
@[simp]
theorem sAdeleEval_add (f₁ f₂ : SSchwartz K S) (a : SAdeles K S) :
    sAdeleEval K S (f₁ + f₂) a = sAdeleEval K S f₁ a + sAdeleEval K S f₂ a := by
  simp [sAdeleEval]

/-- Evaluation at a fixed `S`-adele is `ℂ`-homogeneous in the Schwartz--Bruhat function. -/
@[simp]
theorem sAdeleEval_smul (c : ℂ) (f : SSchwartz K S) (a : SAdeles K S) :
    sAdeleEval K S (c • f) a = c * sAdeleEval K S f a := by
  simp [sAdeleEval, smul_eq_mul]

/-- The **`S`-local adelic theta function**
$$\Phi_{K,S}(f)(g) = \sum_{\xi \in \mathcal{O}_{K,S}^\times} f(\xi \cdot g)$$
for `f : SSchwartz K S` and `g : SIdeles K S`. -/
def sLocalThetaSeries (f : SSchwartz K S) (g : SIdeles K S) : ℂ :=
  ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
    sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)

/-- Definitional formula for `sLocalThetaSeries`. -/
theorem sLocalTheta_def (f : SSchwartz K S) (g : SIdeles K S) :
    sLocalThetaSeries K S f g =
      ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
        sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S) :=
  rfl

/-- The `S`-local theta function vanishes on the zero Schwartz--Bruhat function. -/
@[simp]
theorem sLocalTheta_zero (g : SIdeles K S) : sLocalThetaSeries K S 0 g = 0 := by
  simp [sLocalThetaSeries]

end Definition

/-! ### 2. Place-norm identities for `S`-unit translates -/

section PlaceNormHelpers

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- The archimedean place norm of the mixed-space image of `(ξ · g)_∞` equals `‖g_∞,w‖ · w(ξ)`. -/
private theorem normAtPlace_sUnit_mul_fst (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (g : SIdeles K S) (w : InfinitePlace K) :
    normAtPlace w
        (InfiniteAdeleRing.ringEquiv_mixedSpace K
          (((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1)) =
      ‖((g : SAdeles K S).1) w‖ * w ((ξ : Kˣ) : K) := by
  rw [normAtPlace_ringEquiv_mixedSpace_apply]
  change ‖(((sUnitToSIdele K S ξ : SAdeles K S).1) w) * ((g : SAdeles K S).1 w)‖ = _
  rw [norm_mul, coe_sUnitToSIdele_fst]
  have hnorm : ‖(algebraMap K (InfiniteAdeleRing K) ((ξ : Kˣ) : K)) w‖ = w ((ξ : Kˣ) : K) := by
    rw [InfiniteAdeleRing.algebraMap_apply, AbsoluteValue.Completion.norm_coe,
      WithAbs.ofAbs_toAbs]
    rfl
  rw [hnorm, mul_comm]

/-- The finite-place norm of `(ξ · g)_v` equals `FinitePlace.mk v ξ · ‖g_v‖`. -/
private theorem norm_sUnit_mul_snd (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (g : SIdeles K S) (v : S) :
    ‖(((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).2) v‖ =
      FinitePlace.mk v.1 ((ξ : Kˣ) : K) * ‖((g : SAdeles K S).2) v‖ := by
  change ‖(((sUnitToSIdele K S ξ : SAdeles K S).2) v) * ((g : SAdeles K S).2 v)‖ = _
  rw [norm_mul, coe_sUnitToSIdele_snd, FinitePlace.mk_apply, FinitePlace.embedding_apply,
    HeightOneSpectrum.algebraMap_adicCompletion]
  rfl

/-- Every infinite-place coordinate of an `S`-idele is nonzero, hence has strictly positive norm. -/
private theorem norm_sIdele_fst_pos (g : SIdeles K S) (w : InfinitePlace K) :
    0 < ‖((g : SAdeles K S).1) w‖ := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have h1 : (((g : SAdeles K S).1) w) * (((g⁻¹ : SIdeles K S) : SAdeles K S).1 w) = 1 := by
    have hmul : (g : SAdeles K S) * ((g⁻¹ : SIdeles K S) : SAdeles K S) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact congrFun (congrArg Prod.fst hmul) w
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Every finite-place coordinate of an `S`-idele is nonzero, hence has strictly positive norm. -/
private theorem norm_sIdele_snd_pos (g : SIdeles K S) (v : S) :
    0 < ‖((g : SAdeles K S).2) v‖ := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have h1 : (((g : SAdeles K S).2) v) * (((g⁻¹ : SIdeles K S) : SAdeles K S).2 v) = 1 := by
    have hmul : (g : SAdeles K S) * ((g⁻¹ : SIdeles K S) : SAdeles K S) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact congrFun (congrArg Prod.snd hmul) v
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Every compact subset of `FiniteSAdeles K S` has a uniform strictly positive finite-place norm
bound `R > 0`. -/
private theorem exists_norm_le_of_isCompact_finiteSAdeles {C : Set (FiniteSAdeles K S)}
    (hC : IsCompact C) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ C, ∀ v : S, ‖x v‖ ≤ R := by
  have hbound : ∀ v : S, ∃ R_v : ℝ, 0 < R_v ∧ ∀ x ∈ C, ‖x v‖ ≤ R_v := fun v ↦ by
    obtain ⟨M, hM⟩ :=
      (hC.image (continuous_norm.comp (continuous_apply v))).isBounded.subset_closedBall 0
    refine ⟨max 1 M, by positivity, fun x hx ↦ ?_⟩
    have hxM : ‖x v‖ ≤ M := by
      have hmem := hM ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      simpa only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] using hmem
    exact hxM.trans (le_max_right 1 M)
  choose R hRpos hRle using hbound
  have hsum_nonneg : 0 ≤ ∑ v : S, R v := Finset.sum_nonneg fun v _ ↦ (hRpos v).le
  refine ⟨1 + ∑ v : S, R v, by linarith, fun x hx v ↦ ?_⟩
  have hle : R v ≤ ∑ u : S, R u :=
    Finset.single_le_sum (fun u _ ↦ (hRpos u).le) (Finset.mem_univ v)
  linarith [hRle v x hx]

/-- Pointwise domination of `‖sAdeleEval f (ξ · g)‖` by the dyadic-summable `S`-unit weight when
`f` has finite support inside a compact set `C` (of norm radius `≤ R`) and satisfies the
archimedean product decay bound with exponent `m`. -/
private theorem norm_sAdeleEval_le_decay_weight
    {f : SSchwartz K S} {C : Set (FiniteSAdeles K S)} {R M : ℝ}
    (hC_supp : ∀ x_inf x_fin, x_fin ∉ C → evalSSchwartz K S f (x_inf, x_fin) = 0)
    (hC_rad : ∀ x ∈ C, ∀ v : S, ‖x v‖ ≤ R)
    {m : ℕ}
    (hdecay : ∀ x_inf x_fin,
      ‖evalSSchwartz K S f (x_inf, x_fin)‖ ≤
        M * ∏ w : InfinitePlace K, (1 + normAtPlace w x_inf) ^ (-(m : ℤ)))
    (g : SIdeles K S) (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ‖sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)‖ ≤
      M * (if (∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ R / ‖((g : SAdeles K S).2) v‖) then
        ∏ w : InfinitePlace K, (1 + ‖((g : SAdeles K S).1) w‖ * w ((ξ : Kˣ) : K)) ^ (-(m : ℤ))
      else 0) := by
  set a := ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)
  by_cases hcond : ∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ R / ‖((g : SAdeles K S).2) v‖
  · rw [ite_eq_left hcond, sAdeleEval_def, sAdeleToMixed_apply]
    refine (hdecay _ _).trans_eq ?_
    congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_sUnit_mul_fst]
  · rw [ite_eq_right hcond, mul_zero]
    have hnotC : a.2 ∉ C := by
      intro haC
      apply hcond
      intro v
      have hnorm : ‖a.2 v‖ ≤ R := hC_rad a.2 haC v
      rw [norm_sUnit_mul_snd] at hnorm
      exact (le_div_iff₀ (norm_sIdele_snd_pos g v)).mpr hnorm
    rw [sAdeleEval_def, sAdeleToMixed_apply, hC_supp _ _ hnotC, norm_zero]

/-- Rewriting the norm-product `P₀ = (∏_w ‖g_w‖^{-mult w}) * (∏_v (R / ‖g_v‖))` in terms of the
`S`-idelic norm `sIdeleNorm g`. -/
private theorem prod_inv_norm_mul_prod_div_eq (g : SIdeles K S) (R : ℝ) :
    (∏ w : InfinitePlace K, ‖((g : SAdeles K S).1) w‖ ^ (-(w.mult : ℤ))) *
        (∏ v : S, R / ‖((g : SAdeles K S).2) v‖) =
      R ^ #S / ((sIdeleNorm g : ℝ≥0) : ℝ) := by
  have hinf : (∏ w : InfinitePlace K, ‖((g : SAdeles K S).1) w‖ ^ (-(w.mult : ℤ))) =
      (∏ w : InfinitePlace K, completionNormalizedAbsValue w (((g : SAdeles K S).1) w))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [completionNormalizedAbsValue_apply, zpow_neg, zpow_natCast]
  have hfin : (∏ v : S, R / ‖((g : SAdeles K S).2) v‖) =
      R ^ #S * (∏ v : S, ‖((g : SAdeles K S).2) v‖)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.prod_inv_distrib]
  rw [hinf, hfin, coe_sIdeleNorm, div_eq_mul_inv, mul_inv]
  ring

end PlaceNormHelpers

/-! ### 3. Absolute convergence, `S`-unit invariance, and linearity of `sLocalThetaSeries` -/

section ConvergenceAndProperties

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- Every singleton subset `{f}` of `SSchwartz K S` is von Neumann bounded for
`sSchwartzTopology K S`. -/
private theorem isVonNBounded_singleton_sSchwartz (f : SSchwartz K S) :
    @Bornology.IsVonNBounded ℂ (SSchwartz K S) _ _ _ (sSchwartzTopology K S) {f} := by
  let _ : TopologicalSpace (SSchwartz K S) := sSchwartzTopology K S
  have _ : ContinuousSMul ℂ (SSchwartz K S) :=
    inductiveTensorTopology_continuousSMul
      (E := 𝓢(mixedEmbedding.mixedSpace K, ℂ)) (V := TauCeti.localSchwartz (FiniteSAdeles K S))
  exact Bornology.isVonNBounded_singleton (𝕜 := ℂ) (x := f)

/-- The `S`-local theta series `∑' ξ, ‖sAdeleEval f (ξ · g)‖` converges absolutely for every
`f : SSchwartz K S` and every `S`-idele `g : SIdeles K S`. -/
theorem summable_sLocalTheta_norm (f : SSchwartz K S) (g : SIdeles K S) :
    Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K ↦
      ‖sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)‖ := by
  have hsing := isVonNBounded_singleton_sSchwartz f
  obtain ⟨C, hC_comp, hC_supp, hdecay⟩ :=
    exists_isCompact_and_uniform_decay_of_isVonNBounded_sSchwartz hsing
  obtain ⟨R, hRpos, hRle⟩ := exists_norm_le_of_isCompact_finiteSAdeles hC_comp
  obtain ⟨M, _, hM⟩ := hdecay 1
  obtain ⟨_, _, _, _, hsum_bound⟩ :=
    exists_summable_and_tsum_sUnit_decay_le K S (m := 1) le_rfl
  have hsumF := (hsum_bound (fun w ↦ ‖((g : SAdeles K S).1) w‖)
      (fun v ↦ R / ‖((g : SAdeles K S).2) v‖)
      (fun w ↦ norm_sIdele_fst_pos g w)
      (fun v ↦ div_pos hRpos (norm_sIdele_snd_pos g v))).1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_) (hsumF.mul_left M)
  exact norm_sAdeleEval_le_decay_weight
    (fun x_inf x_fin hx ↦ hC_supp f (Set.mem_singleton f) x_inf x_fin hx) hRle
    (fun x_inf x_fin ↦ hM f (Set.mem_singleton f) x_inf x_fin) g ξ

/-- The `S`-local theta series `∑' ξ, sAdeleEval f (ξ · g)` is summable in `ℂ` for every
`f : SSchwartz K S` and every `S`-idele `g : SIdeles K S`. -/
theorem summable_sLocalTheta (f : SSchwartz K S) (g : SIdeles K S) :
    Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K ↦
      sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S) :=
  (summable_sLocalTheta_norm f g).of_norm

/-- The `S`-local theta function is invariant under left multiplication of the `S`-idele argument
by any `S`-unit `η ∈ 𝒪_{K,S}ˣ`. -/
theorem sLocalThetaSeries_sUnit_mul (f : SSchwartz K S)
    (η : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (g : SIdeles K S) :
    sLocalThetaSeries K S f (sUnitToSIdele K S η * g) = sLocalThetaSeries K S f g := by
  rw [sLocalTheta_def, sLocalTheta_def]
  have heq :
      (fun ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K ↦
        sAdeleEval K S f
          ((sUnitToSIdele K S ξ * (sUnitToSIdele K S η * g) : SIdeles K S) : SAdeles K S)) =
      (fun ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K ↦
        sAdeleEval K S f
          ((sUnitToSIdele K S (ξ * η) * g : SIdeles K S) : SAdeles K S)) := by
    funext ξ
    rw [map_mul, mul_assoc]
  rw [heq]
  exact (Equiv.mulRight η).tsum_eq (fun u ↦
    sAdeleEval K S f ((sUnitToSIdele K S u * g : SIdeles K S) : SAdeles K S))

/-- Additivity of `sLocalThetaSeries` in the Schwartz--Bruhat function. -/
theorem sLocalTheta_add (f₁ f₂ : SSchwartz K S) (g : SIdeles K S) :
    sLocalThetaSeries K S (f₁ + f₂) g =
      sLocalThetaSeries K S f₁ g + sLocalThetaSeries K S f₂ g := by
  simp_rw [sLocalTheta_def, sAdeleEval_add]
  exact (summable_sLocalTheta f₁ g).tsum_add (summable_sLocalTheta f₂ g)

/-- Complex scalar homogeneity of `sLocalThetaSeries` in the Schwartz--Bruhat function. -/
theorem sLocalTheta_smul (c : ℂ) (f : SSchwartz K S) (g : SIdeles K S) :
    sLocalThetaSeries K S (c • f) g = c * sLocalThetaSeries K S f g := by
  simp_rw [sLocalTheta_def, sAdeleEval_smul]
  exact tsum_mul_left

end ConvergenceAndProperties

/-! ### 4. Lattice-point count for the scaled box indicator function -/

section IndicatorCount

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- **Indicator-function `S`-unit count bound**: for any archimedean box radius `A > 0` (defining
`Q_A = {x ∈ K_∞ | ∀ w, ‖x_w‖ ≤ A}`) and the finite integral subring
`𝒪̂_{K,S} = sFiniteIntegers K S`, there exist constants `C₁, C₂ > 0` (depending only on `K`, `S`,
and `A`) such that for every `S`-idele `g : SIdeles K S` with `|g|_{K,S} < 1`, the set of
`S`-units `ξ` for which `ξ · g ∈ Q_A × 𝒪̂_{K,S}` is finite and has cardinality at most
`C₁ * |log |g|_{K,S}| ^ (|S_∞| + |S| - 1) + C₂`. -/
theorem exists_sUnit_indicator_count_le {A : ℝ} (hA : 0 < A) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ g : SIdeles K S, ((sIdeleNorm g : ℝ≥0) : ℝ) < 1 →
        let T : Set ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
          {ξ | (∀ w : InfinitePlace K,
                  ‖(((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1) w‖ ≤ A) ∧
                (((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).2) ∈
                  sFiniteIntegers K S}
        T.Finite ∧
          (T.ncard : ℝ) ≤
            C₁ * |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^
              (Fintype.card (InfinitePlace K) + #S - 1) + C₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbox⟩ := exists_ncard_sUnitBox_le K S
  set d := Fintype.card (InfinitePlace K) + #S - 1
  have hd : NumberField.Units.rank K + #S = d := sUnitRank_eq K S
  set L : ℝ := max 0 (Real.log (A ^ Module.finrank ℚ K))
  refine ⟨c₁ * 2 ^ d, c₁ * 2 ^ d * L ^ d + c₂, by positivity, by positivity, fun g hg_lt ↦ ?_⟩
  intro T
  let B_inf : InfinitePlace K → ℝ := fun w ↦ (A / ‖((g : SAdeles K S).1) w‖) ^ w.mult
  let B_fin : S → ℝ := fun v ↦ 1 / ‖((g : SAdeles K S).2) v‖
  have hB_inf_pos : ∀ w, 0 < B_inf w := fun w ↦ pow_pos (div_pos hA (norm_sIdele_fst_pos g w)) _
  have hB_fin_pos : ∀ v, 0 < B_fin v := fun v ↦ div_pos one_pos (norm_sIdele_snd_pos g v)
  have hTeq : T = sUnitBox K S B_inf B_fin := by
    ext ξ
    simp only [T, Set.mem_ofPred_eq, mem_sUnitBox_iff, mem_sFiniteIntegers_iff_norm_le_one]
    constructor
    · rintro ⟨hinf, hfin⟩
      refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
      · have hw : ‖((g : SAdeles K S).1) w‖ * w ((ξ : Kˣ) : K) ≤ A := by
          have := hinf w
          rw [← normAtPlace_ringEquiv_mixedSpace_apply, normAtPlace_sUnit_mul_fst] at this
          exact this
        have hle : w ((ξ : Kˣ) : K) ≤ A / ‖((g : SAdeles K S).1) w‖ :=
          (le_div_iff₀ (norm_sIdele_fst_pos g w)).mpr (by linarith)
        exact pow_le_pow_left₀ (apply_nonneg w _) hle w.mult
      · have hv := hfin v
        rw [norm_sUnit_mul_snd] at hv
        exact (le_div_iff₀ (norm_sIdele_snd_pos g v)).mpr hv
    · rintro ⟨hinf, hfin⟩
      refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
      · rw [← normAtPlace_ringEquiv_mixedSpace_apply, normAtPlace_sUnit_mul_fst]
        have hpow : w ((ξ : Kˣ) : K) ^ w.mult ≤ (A / ‖((g : SAdeles K S).1) w‖) ^ w.mult := hinf w
        have hle : w ((ξ : Kˣ) : K) ≤ A / ‖((g : SAdeles K S).1) w‖ :=
          le_of_pow_le_pow_left₀ w.mult_ne_zero (div_pos hA (norm_sIdele_fst_pos g w)).le hpow
        have := (le_div_iff₀ (norm_sIdele_fst_pos g w)).mp hle
        linarith
      · rw [norm_sUnit_mul_snd]
        exact (le_div_iff₀ (norm_sIdele_snd_pos g v)).mp (hfin v)
  have hP : (∏ w : InfinitePlace K, B_inf w) * (∏ v : S, B_fin v) =
      A ^ Module.finrank ℚ K / ((sIdeleNorm g : ℝ≥0) : ℝ) := by
    have h1 : (∏ w : InfinitePlace K, B_inf w) =
        A ^ Module.finrank ℚ K *
          (∏ w : InfinitePlace K, completionNormalizedAbsValue w (((g : SAdeles K S).1) w))⁻¹ := by
      simp only [B_inf, div_eq_mul_inv, mul_pow, inv_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq,
        Finset.prod_inv_distrib]
      congr 2
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [completionNormalizedAbsValue_apply]
    have h2 : (∏ v : S, B_fin v) = (∏ v : S, ‖((g : SAdeles K S).2) v‖)⁻¹ := by
      simp only [B_fin, one_div, Finset.prod_inv_distrib]
    rw [h1, h2, coe_sIdeleNorm, div_eq_mul_inv, mul_inv]
    ring
  obtain ⟨hfin, hcard⟩ := hbox B_inf B_fin hB_inf_pos hB_fin_pos
  rw [hd, hP] at hcard
  rw [hTeq]
  refine ⟨hfin, hcard.trans ?_⟩
  have hgpos : 0 < ((sIdeleNorm g : ℝ≥0) : ℝ) := sIdeleNorm_pos g
  have hlog_neg : Real.log ((sIdeleNorm g : ℝ≥0) : ℝ) < 0 := Real.log_neg hgpos hg_lt
  have hlog_div : Real.log (A ^ Module.finrank ℚ K / ((sIdeleNorm g : ℝ≥0) : ℝ)) =
      Real.log (A ^ Module.finrank ℚ K) + |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| := by
    rw [Real.log_div (pow_pos hA _).ne' hgpos.ne', abs_of_neg hlog_neg]
    ring
  have hmax_le :
      max 0 (Real.log (A ^ Module.finrank ℚ K / ((sIdeleNorm g : ℝ≥0) : ℝ))) ≤
        |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L := by
    rw [hlog_div]
    refine max_le (by positivity) ?_
    linarith [le_max_right (0 : ℝ) (Real.log (A ^ Module.finrank ℚ K))]
  have hpow_le :
      (max 0 (Real.log (A ^ Module.finrank ℚ K / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^ d ≤
        2 ^ d * (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d) := by
    have hstep1 :
        (max 0 (Real.log (A ^ Module.finrank ℚ K / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^ d ≤
          (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L) ^ d :=
      pow_le_pow_left₀ (le_max_left _ _) hmax_le d
    have hstep2 :
        (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L) ^ d ≤
          2 ^ d * (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d) := by
      have ha : 0 ≤ |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| := abs_nonneg _
      have hb : 0 ≤ L := le_max_left _ _
      have h1 : |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L ≤
          2 * max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L := by
        linarith [le_max_left |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L,
          le_max_right |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L]
      have h2 : (max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L) ^ d ≤
          |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d := by
        rcases le_total |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha d]
        · rw [max_eq_left h]; linarith [pow_nonneg hb d]
      calc (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L) ^ d
          ≤ (2 * max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L) ^ d :=
            pow_le_pow_left₀ (by linarith) h1 d
        _ = 2 ^ d * (max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L) ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    exact hstep1.trans hstep2
  have hmul := mul_le_mul_of_nonneg_left hpow_le hc₁.le
  linarith

end IndicatorCount

/-! ### 5. Main Theorem: Uniform asymptotic behavior of `sLocalThetaSeries` on bounded sets -/

section MainTheorem

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Unified master estimate on a von Neumann bounded subset `B ⊆ SSchwartz K S`: there exist
constants `C₁, C₂ > 0` and `R₀ > 0` depending only on `K`, `S`, and `B` such that for every
`f ∈ B` and EVERY `S`-idele `g : SIdeles K S`,
`‖sLocalThetaSeries K S f g‖ ≤ C₁ * (max 0 (Real.log (R₀ / |g|_{K,S}))) ^ (|S_∞| + |S| - 1) + C₂`.
-/
theorem exists_norm_sLocalTheta_le_master {B : Set (SSchwartz K S)}
    (hB : @Bornology.IsVonNBounded ℂ (SSchwartz K S) _ _ _ (sSchwartzTopology K S) B) :
    ∃ (C₁ C₂ R₀ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < R₀ ∧
      ∀ f ∈ B, ∀ g : SIdeles K S,
        ‖sLocalThetaSeries K S f g‖ ≤
          C₁ * (max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^
            (Fintype.card (InfinitePlace K) + #S - 1) + C₂ := by
  obtain ⟨C, hC_comp, hC_supp, hdecay⟩ :=
    exists_isCompact_and_uniform_decay_of_isVonNBounded_sSchwartz hB
  obtain ⟨R, hRpos, hRle⟩ := exists_norm_le_of_isCompact_finiteSAdeles hC_comp
  obtain ⟨M, hMpos, hM⟩ := hdecay 1
  obtain ⟨c₁, c₂, hc₁, hc₂, hsum_bound⟩ :=
    exists_summable_and_tsum_sUnit_decay_le K S (m := 1) le_rfl
  refine ⟨M * c₁, M * c₂, R ^ #S, by positivity, by positivity, pow_pos hRpos _,
    fun f hf g ↦ ?_⟩
  let a : InfinitePlace K → ℝ := fun w ↦ ‖((g : SAdeles K S).1) w‖
  let B_fin : S → ℝ := fun v ↦ R / ‖((g : SAdeles K S).2) v‖
  let F : (S : Set (HeightOneSpectrum (𝓞 K))).unit K → ℝ := fun ξ ↦
    if (∀ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K) ≤ B_fin v) then
      ∏ w : InfinitePlace K, (1 + a w * w ((ξ : Kˣ) : K)) ^ (-(1 : ℤ))
    else 0
  have ha_pos : ∀ w, 0 < a w := fun w ↦ norm_sIdele_fst_pos g w
  have hB_pos : ∀ v, 0 < B_fin v := fun v ↦ div_pos hRpos (norm_sIdele_snd_pos g v)
  obtain ⟨hsumF, htsumF⟩ := hsum_bound a B_fin ha_pos hB_pos
  have hP0 :
      (∏ w : InfinitePlace K, (a w) ^ (-(w.mult : ℤ))) * (∏ v : S, B_fin v) =
        R ^ #S / ((sIdeleNorm g : ℝ≥0) : ℝ) :=
    prod_inv_norm_mul_prod_div_eq g R
  rw [hP0] at htsumF
  have hpt : ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      ‖sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)‖ ≤ M * F ξ :=
    fun ξ ↦ norm_sAdeleEval_le_decay_weight (hC_supp f hf) hRle (hM f hf) g ξ
  have hnorm_sum :
      ‖sLocalThetaSeries K S f g‖ ≤
        ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
          ‖sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)‖ :=
    norm_tsum_le_tsum_norm (summable_sLocalTheta_norm f g)
  have htsum_le :
      (∑' ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
        ‖sAdeleEval K S f ((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S)‖) ≤
      ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K, M * F ξ :=
    (summable_sLocalTheta_norm f g).tsum_le_tsum hpt (hsumF.mul_left M)
  rw [tsum_mul_left] at htsum_le
  calc ‖sLocalThetaSeries K S f g‖
      ≤ M * ∑' ξ, F ξ := hnorm_sum.trans htsum_le
    _ ≤ M * (c₁ * (max 0 (Real.log (R ^ #S / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^
          (Fintype.card (InfinitePlace K) + #S - 1) + c₂) :=
        mul_le_mul_of_nonneg_left htsumF hMpos.le
    _ = M * c₁ * (max 0 (Real.log (R ^ #S / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^
          (Fintype.card (InfinitePlace K) + #S - 1) + M * c₂ := by ring

/-- **Asymptotic behavior of the `S`-local `θ`-functions as `|g|_{K,S} → 0^+` (general number
field case, uniform on bounded subsets of `𝒮(𝔸_{K,S})`)**:
For every number field `K`, every finite set `S` of finite places of `K`, and every von Neumann
bounded subset `B ⊆ SSchwartz K S`, there exist real constants `C₁, C₂ > 0` such that for every
`f ∈ B` and every `S`-idele `g ∈ SIdeles K S` with `|g|_{K,S} < 1`,
$$\|\Phi_{K,S}(f)(g)\| \le C_1\, |\log |g|_{K,S}|^{|S_\infty| + |S| - 1} + C_2.$$ -/
theorem exists_norm_sLocalTheta_le_of_isVonNBounded {B : Set (SSchwartz K S)}
    (hB : @Bornology.IsVonNBounded ℂ (SSchwartz K S) _ _ _ (sSchwartzTopology K S) B) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ f ∈ B, ∀ g : SIdeles K S, ((sIdeleNorm g : ℝ≥0) : ℝ) < 1 →
        ‖sLocalThetaSeries K S f g‖ ≤
          C₁ * |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^
            (Fintype.card (InfinitePlace K) + #S - 1) + C₂ := by
  obtain ⟨c₁, c₂, R₀, hc₁, hc₂, hR₀, hmaster⟩ := exists_norm_sLocalTheta_le_master K S hB
  set d := Fintype.card (InfinitePlace K) + #S - 1
  set L : ℝ := max 0 (Real.log R₀)
  refine ⟨c₁ * 2 ^ d, c₁ * 2 ^ d * L ^ d + c₂, by positivity, by positivity,
    fun f hf g hg_lt ↦ ?_⟩
  have hbase := hmaster f hf g
  have hgpos : 0 < ((sIdeleNorm g : ℝ≥0) : ℝ) := sIdeleNorm_pos g
  have hlog_neg : Real.log ((sIdeleNorm g : ℝ≥0) : ℝ) < 0 := Real.log_neg hgpos hg_lt
  have hlog_div : Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)) =
      Real.log R₀ + |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| := by
    rw [Real.log_div hR₀.ne' hgpos.ne', abs_of_neg hlog_neg]
    ring
  have hmax_le :
      max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ))) ≤
        |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L := by
    rw [hlog_div]
    refine max_le (by positivity) ?_
    linarith [le_max_right (0 : ℝ) (Real.log R₀)]
  have ha : 0 ≤ |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| := abs_nonneg _
  have hb : 0 ≤ L := le_max_left _ _
  have hpow_le :
      (max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^ d ≤
        2 ^ d * (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d) := by
    have hstep1 :
        (max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^ d ≤
          (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L) ^ d :=
      pow_le_pow_left₀ (le_max_left _ _) hmax_le d
    have h1 : |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L ≤
        2 * max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L := by
      linarith [le_max_left |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L,
        le_max_right |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L]
    have h2 : (max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L) ^ d ≤
        |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d := by
      rcases le_total |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg ha d]
      · rw [max_eq_left h]; linarith [pow_nonneg hb d]
    calc (max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^ d
        ≤ (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| + L) ^ d := hstep1
      _ ≤ (2 * max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L) ^ d :=
          pow_le_pow_left₀ (by linarith) h1 d
      _ = 2 ^ d * (max |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| L) ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d * (|Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^ d + L ^ d) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpow_le hc₁.le
  linarith

/-- **Uniform bound away from `0`**: for every von Neumann bounded subset `B ⊆ SSchwartz K S` and
every lower threshold `t₀ > 0`, there exists a constant `C > 0` such that
`‖sLocalThetaSeries K S f g‖ ≤ C` for all `f ∈ B` and all `g ∈ SIdeles K S` with
`t₀ ≤ |g|_{K,S}` (in particular on any compact norm strip `g ∈ τ([1/t, t]) · E_{K,S}^1` and for
all `|g|_{K,S} ≥ 1`). -/
theorem exists_norm_sLocalTheta_le_of_norm_ge {B : Set (SSchwartz K S)}
    (hB : @Bornology.IsVonNBounded ℂ (SSchwartz K S) _ _ _ (sSchwartzTopology K S) B)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f ∈ B, ∀ g : SIdeles K S, t₀ ≤ ((sIdeleNorm g : ℝ≥0) : ℝ) →
        ‖sLocalThetaSeries K S f g‖ ≤ C := by
  obtain ⟨c₁, c₂, R₀, hc₁, hc₂, hR₀, hmaster⟩ := exists_norm_sLocalTheta_le_master K S hB
  set d := Fintype.card (InfinitePlace K) + #S - 1
  set M₀ : ℝ := max 0 (Real.log (R₀ / t₀))
  refine ⟨c₁ * M₀ ^ d + c₂, by positivity, fun f hf g hg ↦ ?_⟩
  have hbase := hmaster f hf g
  have hdiv : R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ) ≤ R₀ / t₀ :=
    div_le_div_of_nonneg_left hR₀.le ht₀ hg
  have hlog : Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)) ≤ Real.log (R₀ / t₀) :=
    Real.log_le_log (div_pos hR₀ (sIdeleNorm_pos g)) hdiv
  have hmax : max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ))) ≤ M₀ :=
    max_le_max_left 0 hlog
  have hpow : (max 0 (Real.log (R₀ / ((sIdeleNorm g : ℝ≥0) : ℝ)))) ^ d ≤ M₀ ^ d :=
    pow_le_pow_left₀ (le_max_left _ _) hmax d
  have hmul := mul_le_mul_of_nonneg_left hpow hc₁.le
  linarith

/-- **Single-function specialization** of the asymptotic estimate as `|g|_{K,S} → 0^+`: for every
individual `f : SSchwartz K S`, there exist `C₁, C₂ > 0` such that
`‖sLocalThetaSeries K S f g‖ ≤ C₁ * |log |g|_{K,S}| ^ (|S_∞| + |S| - 1) + C₂` for all `g` with
`|g|_{K,S} < 1`. -/
theorem exists_norm_sLocalTheta_le_singleton (f : SSchwartz K S) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ g : SIdeles K S, ((sIdeleNorm g : ℝ≥0) : ℝ) < 1 →
        ‖sLocalThetaSeries K S f g‖ ≤
          C₁ * |Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)| ^
            (Fintype.card (InfinitePlace K) + #S - 1) + C₂ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    exists_norm_sLocalTheta_le_of_isVonNBounded K S (isVonNBounded_singleton_sSchwartz f)
  exact ⟨C₁, C₂, hC₁, hC₂, fun g hg ↦ hbound f (Set.mem_singleton f) g hg⟩

end MainTheorem

/-! ### 6. Concrete non-vacuity check on `ℚ` with `S = ∅` -/

section NonVacuity

/-- Concrete non-vacuity check on `K = ℚ`, `S = ∅`: the hypotheses of
`exists_norm_sLocalTheta_le_of_isVonNBounded` are jointly inhabited by a nonzero bounded subset
`B = {f} ⊆ SSchwartz ℚ ∅` and an `S`-idele `g : SIdeles ℚ ∅` with `|g|_{ℚ,∅} < 1`. -/
theorem exists_nontrivial_sLocalTheta_rat :
    ∃ (B : Set (SSchwartz ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))))
      (f : SSchwartz ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))))
      (g : SIdeles ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))),
      f ∈ B ∧ f ≠ 0 ∧
      @Bornology.IsVonNBounded ℂ _ _ _ _ (sSchwartzTopology ℚ ∅) B ∧
      ((sIdeleNorm g : ℝ≥0) : ℝ) < 1 := by
  obtain ⟨f, hf_ne, hf_bdd⟩ :=
    exists_nonzero_sSchwartz ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
  obtain ⟨g, hg⟩ := exists_sIdele_norm_lt_one_rat
  exact ⟨{f}, f, g, Set.mem_singleton f, hf_ne, hf_bdd, hg⟩

end NonVacuity

end

end NumberField.AdelicTheta
