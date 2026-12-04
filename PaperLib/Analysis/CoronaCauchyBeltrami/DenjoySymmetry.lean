module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Real-Symmetric Reduction, Low-Density Bézout Solutions, and $H^\infty(\mathbb{C}_+)$ Boundary
Values for Real Denjoy Domains

This module develops the real-symmetry and boundary-value infrastructure for the (Lean with standard
axioms) Garnett–Jones proof of the corona theorem on real Denjoy domains $\mathbb{C} \setminus E$
($E \subseteq \mathbb{R}$ compact):

- **Section 1**: `Complex.Denjoy.IsRealSymmetricOn` and the real-symmetric corona reduction
  `Complex.Denjoy.denjoy_realSymmetric_reduction`.
- **Section 2**: Low-harmonic-measure holomorphic Bézout solution
  `Complex.Denjoy.exists_low_density_bezout` on the open neighborhood where
  $\mathrm{Re}\sum_j F_j^2 > \delta^2 / 4$.
- **Section 3**: Existence of bounded $L^2_{\mathrm{loc}}$ Poisson boundary values for
  $H^\infty(\mathbb{C}_+)$ (`Complex.Denjoy.exists_uhp_boundary_values`), boundary Bézout
  preservation (`Complex.Denjoy.ae_bezout_uhp_boundary`), continuity of harmonic measure on
  $\mathbb{C}_+$ (`Complex.Denjoy.continuousOn_harmonicMeasureUHP`), and vertical boundary limits
  of harmonic measure (`Complex.Denjoy.tendsto_harmonicMeasureUHP_of_mem_interior`,
  `Complex.Denjoy.tendsto_harmonicMeasureUHP_of_mem_compl`).
-/

open Set Metric Filter MeasureTheory Topology InnerProductSpace
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal Real

namespace Complex.Denjoy

/-! ### Section 1: Real-Symmetric Reduction -/

public section

/-- A function $f : \mathbb{C} \to \mathbb{C}$ is real-symmetric on $\Omega \subseteq \mathbb{C}$
if $f(\bar z) = \overline{f(z)}$ for all $z \in \Omega$. -/
def IsRealSymmetricOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ Ω, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)

/-- Equational characterization of `IsRealSymmetricOn`. -/
lemma isRealSymmetricOn_def {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsRealSymmetricOn Ω f ↔ ∀ z ∈ Ω, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := Iff.rfl

/-- Every function is real-symmetric on the empty set. -/
@[simp]
theorem isRealSymmetricOn_empty (f : ℂ → ℂ) : IsRealSymmetricOn ∅ f :=
  fun _ hz ↦ hz.elim

end

private lemma mem_compl_ofReal_image_conj_iff {E : Set ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ (Complex.ofReal '' E)ᶜ ↔ z ∈ (Complex.ofReal '' E)ᶜ := by
  simp only [Set.mem_compl_iff, Set.mem_image]
  constructor <;> intro h ⟨x, hx, hxz⟩ <;>
    exact h ⟨x, hx, by simpa using congrArg (starRingEnd ℂ) hxz⟩

private lemma differentiableOn_schwarzRefl {Ω : Set ℂ}
    (hΩ : ∀ z, z ∈ Ω ↔ starRingEnd ℂ z ∈ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) Ω := by
  intro z hz
  have hzc : starRingEnd ℂ z ∈ Ω := (hΩ z).mp hz
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp (hf (starRingEnd ℂ z) hzc).hasDerivWithinAt
  have hmap : Tendsto (fun w : ℂ ↦ starRingEnd ℂ w)
      (𝓝[Ω \ {z}] z) (𝓝[Ω \ {starRingEnd ℂ z}] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_iff.mpr (.of_forall fun w ⟨hwΩ, hwne⟩ ↦ ⟨(hΩ w).mp hwΩ, ?_⟩)
    intro h
    exact hwne (by simpa using congrArg (starRingEnd ℂ) h)
  have hcomp : Tendsto (slope (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) z)
      (𝓝[Ω \ {z}] z) (𝓝 (starRingEnd ℂ (derivWithin f Ω (starRingEnd ℂ z)))) := by
    refine ((Complex.continuous_conj.continuousAt.tendsto.comp hlim).comp hmap).congr fun w ↦ ?_
    simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]
  exact (hasDerivWithinAt_iff_tendsto_slope.mpr hcomp).differentiableWithinAt

private lemma isBoundedHolomorphicOn_schwarzRefl {E : Set ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ f) :
    IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ
      (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) := by
  rcases hf with ⟨hd, M, hM0, hMb⟩
  refine ⟨differentiableOn_schwarzRefl (fun _ ↦ mem_compl_ofReal_image_conj_iff.symm) hd,
    M, hM0, fun z hz ↦ ?_⟩
  rw [RCLike.norm_conj]
  exact hMb _ (mem_compl_ofReal_image_conj_iff.mpr hz)

public section

/-- Real-symmetric reduction on a real Denjoy domain $\mathbb{C} \setminus E$: any
$\delta$-corona $n$-tuple $f$ yields a real-symmetric $(\delta^2 / 2)$-corona
$2 n^2$-tuple $F$ whose Bézout solutions with bound $C$ lift to Bézout solutions for $f$
with bound $2 n C$. -/
theorem denjoy_realSymmetric_reduction {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {E : Set ℝ} {f : Fin n → ℂ → ℂ} (hf : IsCoronaTupleOn (Complex.ofReal '' E)ᶜ δ f) :
    ∃ (F : Fin (2 * (n * n)) → ℂ → ℂ),
      IsCoronaTupleOn (Complex.ofReal '' E)ᶜ (δ ^ 2 / 2) F ∧
      (∀ m, IsRealSymmetricOn (Complex.ofReal '' E)ᶜ (F m)) ∧
      ∀ C : ℝ, HasCoronaBezoutSolutionOn (Complex.ofReal '' E)ᶜ C F →
        HasCoronaBezoutSolutionOn (Complex.ofReal '' E)ᶜ (2 * (n : ℝ) * C) f := by
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  rcases hf with ⟨_, _, hf_hol, hf_le, hf_low⟩
  let fS : Fin n → ℂ → ℂ := fun j z ↦ starRingEnd ℂ (f j (starRingEnd ℂ z))
  have hfS_hol : ∀ j, IsBoundedHolomorphicOn Ω (fS j) := fun j ↦
    isBoundedHolomorphicOn_schwarzRefl (hf_hol j)
  have hfS_le : ∀ j, ∀ z ∈ Ω, ‖fS j z‖ ≤ 1 := fun j z hz ↦ by
    simpa only [fS, RCLike.norm_conj] using hf_le j _ (mem_compl_ofReal_image_conj_iff.mpr hz)
  let u : Fin n → Fin n → ℂ → ℂ := fun j k z ↦
    (1 / 2 : ℂ) * (f j z * fS k z + f k z * fS j z)
  let v : Fin n → Fin n → ℂ → ℂ := fun j k z ↦
    (1 / (2 * Complex.I)) * (f j z * fS k z - f k z * fS j z)
  let e : Fin 2 × (Fin n × Fin n) ≃ Fin (2 * (n * n)) :=
    (Equiv.prodCongr (Equiv.refl (Fin 2)) (finProdFinEquiv (m := n) (n := n))).trans
      (finProdFinEquiv (m := 2) (n := n * n))
  let F : Fin (2 * (n * n)) → ℂ → ℂ := fun m z ↦
    if (e.symm m).1 = 0 then u (e.symm m).2.1 (e.symm m).2.2 z
    else v (e.symm m).2.1 (e.symm m).2.2 z
  have hu_sym : ∀ j k z, u j k (starRingEnd ℂ z) = starRingEnd ℂ (u j k z) := fun j k z ↦ by
    simp only [u, fS, map_mul, map_div₀, map_one, map_ofNat, map_add, starRingEnd_self_apply]
    ring
  have hv_sym : ∀ j k z, v j k (starRingEnd ℂ z) = starRingEnd ℂ (v j k z) := fun j k z ↦ by
    simp only [v, fS, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I, map_sub,
      starRingEnd_self_apply]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hI' : (2 : ℂ) * -Complex.I ≠ 0 :=
      mul_ne_zero (by norm_num) (neg_ne_zero.mpr Complex.I_ne_zero)
    field_simp [hI, hI']; ring
  have hprod_le : ∀ j k, ∀ z ∈ Ω, ‖f j z * fS k z‖ ≤ 1 := fun j k z hz ↦ by
    rw [norm_mul]
    exact (mul_le_mul (hf_le j z hz) (hfS_le k z hz) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  refine ⟨F, ⟨by positivity, by positivity, fun m ↦ ?_, fun m z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun m z _ ↦ ?_, fun C ⟨hC0, G, hG_hol, hG_le, hG_sum⟩ ↦ ?_⟩
  · dsimp only [F]; split_ifs
    · exact (((hf_hol _).mul (hfS_hol _)).add ((hf_hol _).mul (hfS_hol _))).smul (1 / 2 : ℂ)
    · exact (((hf_hol _).mul (hfS_hol _)).sub
        ((hf_hol _).mul (hfS_hol _))).smul (1 / (2 * Complex.I))
  · dsimp only [F]; split_ifs
    · simp only [u, norm_mul, norm_div, norm_one, norm_ofNat]
      have h1 := (norm_add_le (f (e.symm m).2.1 z * fS (e.symm m).2.2 z)
        (f (e.symm m).2.2 z * fS (e.symm m).2.1 z)).trans
        (add_le_add (hprod_le _ _ z hz) (hprod_le _ _ z hz))
      linarith
    · simp only [v, norm_mul, norm_div, norm_one, norm_ofNat, Complex.norm_I, mul_one]
      have h1 := (norm_sub_le (f (e.symm m).2.1 z * fS (e.symm m).2.2 z)
        (f (e.symm m).2.2 z * fS (e.symm m).2.1 z)).trans
        (add_le_add (hprod_le _ _ z hz) (hprod_le _ _ z hz))
      linarith
  · obtain ⟨j, hj⟩ := hf_low z hz
    obtain ⟨k, hk⟩ := hf_low (starRingEnd ℂ z) (mem_compl_ofReal_image_conj_iff.mpr hz)
    have hcomb : u j k z + Complex.I * v j k z = f j z * fS k z := by
      simp only [u, v]; field_simp [Complex.I_ne_zero]; ring
    have hsq : δ ^ 2 ≤ ‖u j k z‖ + ‖v j k z‖ := by
      have h1 : δ ^ 2 ≤ ‖f j z * fS k z‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul hj (by simpa only [fS, RCLike.norm_conj] using hk) hδ.le (norm_nonneg _)
      have h2 : ‖f j z * fS k z‖ ≤ ‖u j k z‖ + ‖v j k z‖ := by
        rw [← hcomb]
        simpa only [norm_mul, Complex.norm_I, one_mul] using
          norm_add_le (u j k z) (Complex.I * v j k z)
      exact h1.trans h2
    rcases le_total ‖u j k z‖ ‖v j k z‖ with huv | hvu
    · exact ⟨e (1, (j, k)), by simp only [F, Equiv.symm_apply_apply]; norm_num; linarith⟩
    · exact ⟨e (0, (j, k)), by simp only [F, Equiv.symm_apply_apply, ↓reduceIte]; linarith⟩
  · dsimp only [F]; split_ifs
    · exact hu_sym _ _ z
    · exact hv_sym _ _ z
  · let A : Fin n → Fin n → ℂ → ℂ := fun j k z ↦ G (e (0, (j, k))) z
    let B : Fin n → Fin n → ℂ → ℂ := fun j k z ↦ G (e (1, (j, k))) z
    let g : Fin n → ℂ → ℂ := fun j z ↦
      ∑ k : Fin n, fS k z * ((1 / 2 : ℂ) * (A j k z + A k j z) +
        (1 / (2 * Complex.I)) * (B j k z - B k j z))
    refine ⟨by positivity, g, fun j ↦ ?_, fun j z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hterm : ∀ k : Fin n, IsBoundedHolomorphicOn Ω (fun z ↦
          fS k z * ((1 / 2 : ℂ) * (A j k z + A k j z) +
            (1 / (2 * Complex.I)) * (B j k z - B k j z))) := fun k ↦
        (hfS_hol k).mul ((((hG_hol _).add (hG_hol _)).smul (1 / 2 : ℂ)).add
          (((hG_hol _).sub (hG_hol _)).smul (1 / (2 * Complex.I))))
      have hsum_bh : ∀ s : Finset (Fin n), IsBoundedHolomorphicOn Ω (fun z ↦
          ∑ k ∈ s, fS k z * ((1 / 2 : ℂ) * (A j k z + A k j z) +
            (1 / (2 * Complex.I)) * (B j k z - B k j z))) := by
        classical
        intro s; induction s using Finset.induction_on with
        | empty => simpa using isBoundedHolomorphicOn_zero Ω
        | insert a s ha ih =>
          have heq : (fun z ↦ ∑ k ∈ insert a s, fS k z * ((1 / 2 : ℂ) * (A j k z + A k j z) +
                (1 / (2 * Complex.I)) * (B j k z - B k j z))) =
              (fun z ↦ fS a z * ((1 / 2 : ℂ) * (A j a z + A a j z) +
                (1 / (2 * Complex.I)) * (B j a z - B a j z))) +
              (fun z ↦ ∑ k ∈ s, fS k z * ((1 / 2 : ℂ) * (A j k z + A k j z) +
                (1 / (2 * Complex.I)) * (B j k z - B k j z))) := by
            funext z; exact Finset.sum_insert ha
          rw [heq]; exact (hterm a).add ih
      exact hsum_bh Finset.univ
    · calc ‖g j z‖
          ≤ ∑ k : Fin n, ‖fS k z * ((1 / 2 : ℂ) * (A j k z + A k j z) +
              (1 / (2 * Complex.I)) * (B j k z - B k j z))‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, (2 * C) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            have hA1 := hG_le (e (0, (j, k))) z hz; have hA2 := hG_le (e (0, (k, j))) z hz
            have hB1 := hG_le (e (1, (j, k))) z hz; have hB2 := hG_le (e (1, (k, j))) z hz
            have hpart1 : ‖(1 / 2 : ℂ) * (A j k z + A k j z)‖ ≤ C := by
              rw [norm_mul, norm_div, norm_one, norm_ofNat]
              linarith [norm_add_le (A j k z) (A k j z)]
            have hpart2 : ‖(1 / (2 * Complex.I)) * (B j k z - B k j z)‖ ≤ C := by
              rw [norm_mul, norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_I, mul_one]
              linarith [norm_sub_le (B j k z) (B k j z)]
            have htri := norm_add_le ((1 / 2 : ℂ) * (A j k z + A k j z))
              ((1 / (2 * Complex.I)) * (B j k z - B k j z))
            exact (mul_le_mul (hfS_le k z hz) (by linarith)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = 2 * (n : ℝ) * C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · have hG_split : ∑ m : Fin (2 * (n * n)), F m z * G m z =
          ∑ j : Fin n, ∑ k : Fin n, (u j k z * A j k z + v j k z * B j k z) := by
        rw [← Equiv.sum_comp e (fun m ↦ F m z * G m z), Fintype.sum_prod_type, Fin.sum_univ_two,
          Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [F, A, B]
      have h1 : ∑ j : Fin n, f j z * g j z =
          (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℂ) * (f j z * fS k z * A j k z)) +
          (∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℂ) * (f j z * fS k z * A k j z)) +
          (∑ j : Fin n, ∑ k : Fin n, (1 / (2 * Complex.I)) * (f j z * fS k z * B j k z)) -
          (∑ j : Fin n, ∑ k : Fin n, (1 / (2 * Complex.I)) * (f j z * fS k z * B k j z)) := by
        simp only [g, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hswapA : ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℂ) * (f j z * fS k z * A k j z) =
          ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℂ) * (f k z * fS j z * A j k z) := Finset.sum_comm
      have hswapB : ∑ j : Fin n, ∑ k : Fin n,
            (1 / (2 * Complex.I)) * (f j z * fS k z * B k j z) =
          ∑ j : Fin n, ∑ k : Fin n, (1 / (2 * Complex.I)) * (f k z * fS j z * B j k z) :=
        Finset.sum_comm
      rw [h1, hswapA, hswapB]
      calc _ = ∑ j : Fin n, ∑ k : Fin n, (u j k z * A j k z + v j k z * B j k z) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by simp only [u, v]; ring
        _ = ∑ m : Fin (2 * (n * n)), F m z * G m z := hG_split.symm
        _ = 1 := hG_sum z hz

end

/-! ### Section 2: Low-Harmonic-Measure Holomorphic Bézout Solution -/

private lemma isOpen_compl_ofReal_image {E : Set ℝ} (hE : IsCompact E) :
    IsOpen (Complex.ofReal '' E)ᶜ :=
  (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl

private lemma mem_compl_ofReal_image_of_im_ne_zero {E : Set ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (Complex.ofReal '' E)ᶜ := by
  rintro ⟨x, _, rfl⟩; exact hz (Complex.ofReal_im x)

public section

/-- Low-harmonic-measure holomorphic Bézout solution for a real-symmetric $\delta$-corona $N$-tuple
on a real Denjoy domain $\mathbb{C} \setminus E$ ($E \subseteq \mathbb{R}$ compact). -/
theorem exists_low_density_bezout {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {E : Set ℝ} (hE : IsCompact E) {F : Fin N → ℂ → ℂ}
    (hF : IsCoronaTupleOn (Complex.ofReal '' E)ᶜ δ F)
    (hF_sym : ∀ j, IsRealSymmetricOn (Complex.ofReal '' E)ᶜ (F j)) :
    ∃ (U₀ : Set ℂ) (h0 : Fin N → ℂ → ℂ),
      IsOpen U₀ ∧
      U₀ ⊆ (Complex.ofReal '' E)ᶜ ∧
      (∀ z ∈ U₀, starRingEnd ℂ z ∈ U₀) ∧
      (∀ z ∈ (Complex.ofReal '' E)ᶜ,
        (z.im = 0 ∨
          (0 < z.im ∧
            harmonicMeasureUHP E z ≤ min (1 / 4) (δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2)))) ∨
          (z.im < 0 ∧
            harmonicMeasureUHP E (starRingEnd ℂ z) ≤
              min (1 / 4) (δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2))))) →
        z ∈ U₀) ∧
      (∀ j, DifferentiableOn ℂ (h0 j) U₀) ∧
      (∀ j, IsRealSymmetricOn U₀ (h0 j)) ∧
      (∀ j, ∀ z ∈ U₀, ‖h0 j z‖ ≤ 4 / δ ^ 2) ∧
      (∀ j, ∀ z ∈ (Complex.ofReal '' E)ᶜ,
        (z.im = 0 ∨
          (0 < z.im ∧
            harmonicMeasureUHP E z ≤ min (1 / 4) (δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2)))) ∨
          (z.im < 0 ∧
            harmonicMeasureUHP E (starRingEnd ℂ z) ≤
              min (1 / 4) (δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2))))) →
        ‖h0 j z‖ ≤ 2 / δ ^ 2) ∧
      ∀ z ∈ U₀, ∑ j : Fin N, F j z * h0 j z = 1 := by
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  set ε₀ : ℝ := min (1 / 4) (δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2)))
  have hΩ_open : IsOpen Ω := isOpen_compl_ofReal_image hE
  rcases hF with ⟨_, _, hF_hol, hF_le, hF_low⟩
  let S : ℂ → ℂ := fun z ↦ ∑ j : Fin N, (F j z) ^ 2
  have hS_diff : DifferentiableOn ℂ S Ω := fun z hz ↦
    DifferentiableWithinAt.fun_sum fun j _ ↦ ((hF_hol j).differentiableOn z hz).pow 2
  have hS_cont : ContinuousOn S Ω := hS_diff.continuousOn
  have hS_sym : IsRealSymmetricOn Ω S := fun z hz ↦ by
    simp only [S, map_sum, map_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hF_sym j z hz]
  have hS_norm : ∀ z ∈ Ω, ‖S z‖ ≤ (N : ℝ) := fun z hz ↦ by
    calc ‖S z‖ ≤ ∑ j : Fin N, ‖(F j z) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hF_le j z hz)
      _ = (N : ℝ) := by simp
  have hS_re_real : ∀ x : ℝ, x ∈ Eᶜ → δ ^ 2 ≤ (S (x : ℂ)).re := fun x hx ↦ by
    have hxΩ : (x : ℂ) ∈ Ω := fun ⟨t, ht, htx⟩ ↦ hx (Complex.ofReal_injective htx ▸ ht)
    have hre_sq : ∀ j : Fin N, ((F j (x : ℂ)) ^ 2).re = ‖F j (x : ℂ)‖ ^ 2 := fun j ↦ by
      have him0 : (F j (x : ℂ)).im = 0 := by
        have h2 := congrArg Complex.im (by simpa using hF_sym j (x : ℂ) hxΩ)
        simp only [Complex.conj_im] at h2; linarith
      rw [sq, Complex.mul_re, him0, mul_zero, sub_zero, Complex.sq_norm, Complex.normSq_apply,
        him0, mul_zero, add_zero]
    rw [show (S (x : ℂ)).re = ∑ j : Fin N, ‖F j (x : ℂ)‖ ^ 2 by
      simp only [S, Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ hre_sq j]
    obtain ⟨j, hj⟩ := hF_low (x : ℂ) hxΩ
    exact (pow_le_pow_left₀ hδ.le hj 2).trans
      (Finset.single_le_sum (f := fun k : Fin N ↦ ‖F k (x : ℂ)‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hS_re_uhp : ∀ z : ℂ, 0 < z.im →
      δ ^ 2 * (1 - harmonicMeasureUHP E z) - (N : ℝ) * harmonicMeasureUHP E z ≤ (S z).re := by
    intro z hz
    have hP_int := integrable_poissonKernelUHP hz
    have hP_nn : ∀ t : ℝ, 0 ≤ poissonKernelUHP z t := poissonKernelUHP_nonneg hz
    let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
    have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hstep : ∀ m : ℕ,
        -(N : ℝ) * harmonicMeasureUHP E z +
          ∫ t in Eᶜ, poissonKernelUHP z t * (S ((t : ℂ) + (ε m : ℂ) * Complex.I)).re ≤
        (S (z + (ε m : ℂ) * Complex.I)).re := fun m ↦ by
      let v : ℂ → ℝ := fun w ↦ (S (w + (ε m : ℂ) * Complex.I)).re
      have hshift_mem : ∀ w : ℂ, 0 ≤ w.im → w + (ε m : ℂ) * Complex.I ∈ Ω := fun w hw ↦
        mem_compl_ofReal_image_of_im_ne_zero (by simp; linarith [hε_pos m])
      have hv_harm : HarmonicOnNhd v {w : ℂ | 0 < w.im} := by
        have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        have hdiff_s : DifferentiableOn ℂ (fun w ↦ S (w + (ε m : ℂ) * Complex.I))
            {w : ℂ | 0 < w.im} :=
          hS_diff.comp (differentiableOn_id.add (differentiableOn_const _))
            fun w (hw : 0 < w.im) ↦ hshift_mem w hw.le
        exact fun w hw ↦ AnalyticAt.harmonicAt_re ((hdiff_s.analyticOnNhd hopen) w hw)
      have hv_cont : ContinuousOn v {w : ℂ | 0 ≤ w.im} :=
        Complex.continuous_re.comp_continuousOn
          (hS_cont.comp (continuousOn_id.add continuousOn_const) fun w (hw : 0 ≤ w.im) ↦
            hshift_mem w hw)
      have hv_bdd : ∀ w : ℂ, 0 ≤ w.im → |v w| ≤ (N : ℝ) := fun w hw ↦
        (Complex.abs_re_le_norm _).trans (hS_norm _ (hshift_mem w hw))
      have hpois := harmonic_eq_poissonIntegral_of_bounded hv_harm hv_cont hv_bdd hz
      have hint_Pv : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * v t) volume := by
        refine (hP_int.const_mul (N : ℝ)).mono'
          (hP_int.aestronglyMeasurable.mul
            (hv_cont.comp_continuous Complex.continuous_ofReal
              fun _ ↦ by simp).aestronglyMeasurable)
          (.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_bdd t (by simp)) (hP_nn t)
      have hsplit := integral_add_compl (s := E) hE.measurableSet hint_Pv
      have hE_ge : -(N : ℝ) * harmonicMeasureUHP E z ≤ ∫ t in E, poissonKernelUHP z t * v t := by
        rw [harmonicMeasureUHP_def, mul_comm, ← integral_mul_const]
        exact setIntegral_mono_on (hP_int.mul_const (-(N : ℝ))).integrableOn
          hint_Pv.integrableOn hE.measurableSet fun t _ ↦
            mul_le_mul_of_nonneg_left (abs_le.mp (hv_bdd t (by simp))).1 (hP_nn t)
      change -(N : ℝ) * harmonicMeasureUHP E z + ∫ t in Eᶜ, poissonKernelUHP z t * v t ≤ v z
      linarith
    have hlim_Ec : Tendsto
        (fun m : ℕ ↦ ∫ t in Eᶜ, poissonKernelUHP z t * (S ((t : ℂ) + (ε m : ℂ) * Complex.I)).re)
        atTop (𝓝 (∫ t in Eᶜ, poissonKernelUHP z t * (S (t : ℂ)).re)) := by
      refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ poissonKernelUHP z t * (N : ℝ))
        ?_ (hP_int.mul_const (N : ℝ)).integrableOn ?_ ?_
      · intro m
        have hcont_m : Continuous (fun t : ℝ ↦ (S ((t : ℂ) + (ε m : ℂ) * Complex.I)).re) :=
          Complex.continuous_re.comp (hS_cont.comp_continuous
            (Complex.continuous_ofReal.add continuous_const) fun _ ↦
              mem_compl_ofReal_image_of_im_ne_zero (by simp; linarith [hε_pos m]))
        exact (hP_int.aestronglyMeasurable.mul hcont_m.aestronglyMeasurable).restrict
      · intro m; refine .of_forall fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn t)]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hS_norm _
          (mem_compl_ofReal_image_of_im_ne_zero (by simp; linarith [hε_pos m])))) (hP_nn t)
      · refine (ae_restrict_iff' hE.measurableSet.compl).mpr (.of_forall fun t ht ↦ ?_)
        have htΩ : (t : ℂ) ∈ Ω := fun ⟨s, hs, hst⟩ ↦ ht (Complex.ofReal_injective hst ▸ hs)
        have harg : Tendsto (fun m : ℕ ↦ (t : ℂ) + (ε m : ℂ) * Complex.I) atTop (𝓝 (t : ℂ)) := by
          simpa using tendsto_const_nhds.add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).mul_const Complex.I)
        exact (Complex.continuous_re.continuousAt.tendsto.comp
          ((hS_cont.continuousAt (hΩ_open.mem_nhds htΩ)).tendsto.comp harg)).const_mul _
    have hlim_z : Tendsto (fun m : ℕ ↦ (S (z + (ε m : ℂ) * Complex.I)).re) atTop (𝓝 (S z).re) := by
      have harg : Tendsto (fun m : ℕ ↦ z + (ε m : ℂ) * Complex.I) atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).mul_const Complex.I)
      exact Complex.continuous_re.continuousAt.tendsto.comp
        ((hS_cont.continuousAt
          (hΩ_open.mem_nhds (mem_compl_ofReal_image_of_im_ne_zero hz.ne'))).tendsto.comp harg)
    have hlim_le := le_of_tendsto_of_tendsto (hlim_Ec.const_add _) hlim_z (.of_forall hstep)
    have hEc_int : IntegrableOn (fun t : ℝ ↦ poissonKernelUHP z t * (S (t : ℂ)).re) Eᶜ volume := by
      refine (hP_int.const_mul (N : ℝ)).integrableOn.mono' ?_ ?_
      · have hS_Ec : ContinuousOn (fun t : ℝ ↦ (S (t : ℂ)).re) Eᶜ :=
          Complex.continuous_re.comp_continuousOn
            (hS_cont.comp Complex.continuous_ofReal.continuousOn fun t ht ⟨s, hs, hst⟩ ↦
              ht (Complex.ofReal_injective hst ▸ hs))
        exact hP_int.aestronglyMeasurable.restrict.mul
          (hS_Ec.aestronglyMeasurable hE.measurableSet.compl)
      · refine (ae_restrict_iff' hE.measurableSet.compl).mpr (.of_forall fun t ht ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn t), mul_comm]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hS_norm _
          fun ⟨s, hs, hst⟩ ↦ ht (Complex.ofReal_injective hst ▸ hs))) (hP_nn t)
    have hEc_ge : δ ^ 2 * (1 - harmonicMeasureUHP E z) ≤
        ∫ t in Eᶜ, poissonKernelUHP z t * (S (t : ℂ)).re := by
      have hcompl_mass : ∫ t in Eᶜ, poissonKernelUHP z t = 1 - harmonicMeasureUHP E z := by
        have hadd := integral_add_compl (s := E) hE.measurableSet hP_int
        rw [integral_poissonKernelUHP hz] at hadd; rw [harmonicMeasureUHP_def]; linarith
      rw [← hcompl_mass, mul_comm, ← integral_mul_const]
      exact setIntegral_mono_on (hP_int.mul_const (δ ^ 2)).integrableOn hEc_int
        hE.measurableSet.compl fun t ht ↦ mul_le_mul_of_nonneg_left (hS_re_real t ht) (hP_nn t)
    linarith
  have hS_re_low : ∀ z ∈ Ω,
      (z.im = 0 ∨ (0 < z.im ∧ harmonicMeasureUHP E z ≤ ε₀) ∨
        (z.im < 0 ∧ harmonicMeasureUHP E (starRingEnd ℂ z) ≤ ε₀)) →
      δ ^ 2 / 2 ≤ (S z).re := by
    have hlin : ∀ ω : ℝ, ω ≤ ε₀ → δ ^ 2 / 2 ≤ δ ^ 2 * (1 - ω) - (N : ℝ) * ω := fun ω hω ↦ by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * ((N : ℝ) + δ ^ 2))).mp (min_le_right _ _ :
        ε₀ ≤ δ ^ 2 / (2 * ((N : ℝ) + δ ^ 2)))
      nlinarith
    intro z hz hcase
    rcases hcase with him0 | ⟨hpos, hω⟩ | ⟨hneg, hω⟩
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
      have h1 := hS_re_real z.re fun hE_mem ↦ hz ⟨z.re, hE_mem, hz_eq.symm⟩
      rw [← hz_eq] at h1; linarith [sq_pos_of_pos hδ]
    · exact (hlin _ hω).trans (hS_re_uhp z hpos)
    · have h1 := (hlin _ hω).trans (hS_re_uhp (starRingEnd ℂ z) (by simp [hneg]))
      rwa [hS_sym z hz, Complex.conj_re] at h1
  let U₀ : Set ℂ := {z ∈ Ω | δ ^ 2 / 4 < (S z).re}
  let h0 : Fin N → ℂ → ℂ := fun j z ↦ F j z / S z
  have hU₀_sub : U₀ ⊆ Ω := fun _ hz ↦ hz.1
  have hU₀_open : IsOpen U₀ :=
    (Complex.continuous_re.comp_continuousOn hS_cont).isOpen_inter_preimage hΩ_open isOpen_Ioi
  have hS_ne_zero : ∀ z ∈ U₀, S z ≠ 0 := fun z hz h0 ↦ by
    have hgt : δ ^ 2 / 4 < (S z).re := hz.2
    rw [h0, Complex.zero_re] at hgt; linarith [sq_pos_of_pos hδ]
  refine ⟨U₀, h0, hU₀_open, hU₀_sub, fun z hz ↦ ?_, fun z hz hcase ↦ ?_,
    fun j ↦ ((hF_hol j).differentiableOn.mono hU₀_sub).div (hS_diff.mono hU₀_sub) hS_ne_zero,
    fun j z hz ↦ by simp only [h0, map_div₀, hF_sym j z hz.1, hS_sym z hz.1],
    fun j z hz ↦ ?_, fun j z hz hcase ↦ ?_, fun z hz ↦ ?_⟩
  · refine ⟨mem_compl_ofReal_image_conj_iff.mpr hz.1, ?_⟩
    rw [hS_sym z hz.1, Complex.conj_re]; exact hz.2
  · exact ⟨hz, by linarith [hS_re_low z hz hcase, sq_pos_of_pos hδ]⟩
  · simp only [h0, norm_div]
    have hden : δ ^ 2 / 4 ≤ ‖S z‖ :=
      hz.2.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (S z)))
    exact (div_le_div₀ zero_le_one (hF_le j z hz.1) (by positivity) hden).trans_eq (by ring)
  · simp only [h0, norm_div]
    have hden : δ ^ 2 / 2 ≤ ‖S z‖ :=
      (hS_re_low z hz hcase).trans ((le_abs_self _).trans (Complex.abs_re_le_norm (S z)))
    exact (div_le_div₀ zero_le_one (hF_le j z hz) (by positivity) hden).trans_eq (by ring)
  · simp only [h0, mul_div_assoc', ← Finset.sum_div]
    rw [show ∑ j : Fin N, F j z * F j z = S z from
      Finset.sum_congr rfl fun j _ ↦ (sq (F j z)).symm, div_self (hS_ne_zero z hz)]

end

/-! ### Section 3: Upper Half-Plane $H^\infty$ Boundary Values in $L^2_{\mathrm{loc}}$ -/

private noncomputable def cauchyWeightMeasure : Measure ℝ :=
  volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹))

private lemma isFiniteMeasure_cauchyWeight : IsFiniteMeasure cauchyWeightMeasure := by
  refine ⟨?_⟩
  rw [cauchyWeightMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h1 := integrable_inv_one_add_sq.2; rw [HasFiniteIntegral] at h1
  convert h1 using 1
  exact lintegral_congr fun t ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]

private lemma cauchyWeight_ae_iff {p : ℝ → Prop} :
    (∀ᵐ t ∂cauchyWeightMeasure, p t) ↔ ∀ᵐ t ∂(volume : Measure ℝ), p t := by
  have hpos : ∀ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) ≠ 0 := fun t ↦
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [cauchyWeightMeasure, ae_withDensity_iff (by fun_prop)]
  exact ⟨fun h ↦ h.mono fun t ht ↦ ht (hpos t), fun h ↦ h.mono fun t ht _ ↦ ht⟩

private lemma integral_cauchyWeight_eq {f : ℝ → ℂ} :
    ∫ t : ℝ, f t ∂cauchyWeightMeasure = ∫ t : ℝ, ((1 + t ^ 2)⁻¹ : ℝ) • f t := by
  rw [cauchyWeightMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity)])

private lemma continuous_poissonKernelUHP {z : ℂ} (hz : 0 < z.im) :
    Continuous (poissonKernelUHP z) := by
  rw [show poissonKernelUHP z = fun t : ℝ ↦ (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2))
    from funext (poissonKernelUHP_def z)]
  exact continuous_const.mul (continuous_const.div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const) fun _ ↦ by positivity)

private lemma integrable_poissonKernelUHP_mul_of_bdd {z : ℂ} (hz : 0 < z.im) {f : ℝ → ℂ} {M : ℝ}
    (hf_sm : AEStronglyMeasurable f volume) (hf_le : ∀ t : ℝ, ‖f t‖ ≤ M) :
    Integrable (fun t : ℝ ↦ (poissonKernelUHP z t : ℂ) * f t) volume :=
  ((integrable_poissonKernelUHP hz).const_mul M).mono'
    ((Complex.continuous_ofReal.comp
      (continuous_poissonKernelUHP hz)).aestronglyMeasurable.mul hf_sm)
    (.of_forall fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hz t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_le t) (poissonKernelUHP_nonneg hz t))

private lemma poissonKernelUHP_mul_one_add_sq_le {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    poissonKernelUHP z t * (1 + t ^ 2) ≤
      (z.im / Real.pi) * (2 + (1 + 2 * z.re ^ 2) / z.im ^ 2) := by
  rw [poissonKernelUHP_def]
  have hden : 0 < (z.re - t) ^ 2 + z.im ^ 2 := by positivity
  have ht2 : t ^ 2 ≤ 2 * (z.re - t) ^ 2 + 2 * z.re ^ 2 := by nlinarith [sq_nonneg (2 * z.re - t)]
  have hnum : 1 + t ^ 2 ≤
      (2 + (1 + 2 * z.re ^ 2) / z.im ^ 2) * ((z.re - t) ^ 2 + z.im ^ 2) := by
    have hmul : ((1 + 2 * z.re ^ 2) / z.im ^ 2) * z.im ^ 2 = 1 + 2 * z.re ^ 2 :=
      div_mul_cancel₀ _ (sq_pos_of_pos hz).ne'
    have hnn : 0 ≤ ((1 + 2 * z.re ^ 2) / z.im ^ 2) * (z.re - t) ^ 2 := by positivity
    nlinarith [sq_nonneg z.im]
  calc (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) * (1 + t ^ 2)
      = (z.im / Real.pi) * ((1 + t ^ 2) / ((z.re - t) ^ 2 + z.im ^ 2)) := by ring
    _ ≤ (z.im / Real.pi) * (2 + (1 + 2 * z.re ^ 2) / z.im ^ 2) := by
        gcongr; exact (div_le_iff₀ hden).mpr hnum

private lemma exists_poisson_boundary_of_uhp {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hg_le : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) :
    ∃ g_b : ℝ → ℂ, StronglyMeasurable g_b ∧ (∀ x : ℝ, ‖g_b x‖ ≤ M) ∧
      ∀ z : ℂ, 0 < z.im → g z = ∫ t : ℝ, (poissonKernelUHP z t : ℂ) * g_b t := by
  have : IsFiniteMeasure cauchyWeightMeasure := isFiniteMeasure_cauchyWeight
  set ν := cauchyWeightMeasure
  let y : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hy_pos : ∀ m : ℕ, 0 < y m := fun m ↦ by positivity
  have hy_lim : Tendsto y atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hUHP_open : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  let gm : ℕ → ℝ → ℂ := fun m t ↦ g ((t : ℂ) + (y m : ℂ) * Complex.I)
  have hgm_cont : ∀ m : ℕ, Continuous (gm m) := fun m ↦
    hg.differentiableOn.continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun t ↦ by
        change 0 < ((t : ℂ) + (y m : ℂ) * Complex.I).im; simpa using hy_pos m
  have hgm_le : ∀ m t, ‖gm m t‖ ≤ M := fun m t ↦ hg_le _ (by simpa using hy_pos m)
  have hgm_mem2 : ∀ m : ℕ, MemLp (fun t ↦ starRingEnd ℂ (gm m t)) 2 ν := fun m ↦
    MemLp.of_bound (Complex.continuous_conj.comp (hgm_cont m)).aestronglyMeasurable M
      (.of_forall fun t ↦ by rw [RCLike.norm_conj]; exact hgm_le m t)
  let um : ℕ → Lp ℂ 2 ν := fun m ↦ (hgm_mem2 m).toLp (fun t ↦ starRingEnd ℂ (gm m t))
  let φm : ℕ → WeakDual ℂ (Lp ℂ 2 ν) := fun m ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν) (um m))
  let R : ℝ := M * (ν Set.univ).toReal ^ ((1 : ℝ) / 2)
  have hφm_in : ∀ m : ℕ,
      φm m ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 2 ν)) R := by
    intro m
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℂ (Lp ℂ 2 ν) (um m)‖ ≤ R
    rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
    have hbd := eLpNorm_le_of_ae_bound (μ := ν) (p := 2) (C := M)
      (hgm_mem2 m).aestronglyMeasurable (.of_forall fun t ↦ by
        rw [RCLike.norm_conj]; exact hgm_le m t)
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top ν Set.univ))
      ENNReal.ofReal_ne_top) hbd
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat, inv_eq_one_div, mul_comm, R] using hto
  obtain ⟨ψ, -, hψ_cl⟩ :=
    (WeakDual.isCompact_closedBall (E := Lp ℂ 2 ν) (𝕜 := ℂ) 0 R).exists_clusterPt
      (f := Filter.map φm atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hφm_in)))
  let u : Lp ℂ 2 ν := (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm (WeakDual.toStrongDual ψ)
  let gb0 : ℝ → ℂ := fun t ↦ starRingEnd ℂ ((Lp.aestronglyMeasurable u).mk u t)
  have hgb0_sm : StronglyMeasurable gb0 :=
    Complex.continuous_conj.comp_stronglyMeasurable
      (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hgb0_ae : (fun t ↦ starRingEnd ℂ (u t)) =ᵐ[ν] gb0 :=
    (Lp.aestronglyMeasurable u).ae_eq_mk.mono fun t ht ↦ by simp [gb0, ht]
  have hφm_eval : ∀ (m : ℕ) (v : Lp ℂ 2 ν), φm m v = ∫ t : ℝ, gm m t * v t ∂ν := fun m v ↦ by
    change inner ℂ (um m) v = ∫ t : ℝ, gm m t * v t ∂ν
    rw [L2.inner_def]
    refine integral_congr_ae ((hgm_mem2 m).coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, show (um m) t = (hgm_mem2 m).toLp _ t from rfl, ht,
      starRingEnd_self_apply, mul_comm]
  have hψ_eval : ∀ v : Lp ℂ 2 ν, ψ v = ∫ t : ℝ, gb0 t * v t ∂ν := fun v ↦ by
    have h1 : inner ℂ u v = ψ v :=
      InnerProductSpace.toDual_symm_apply (x := v) (y := WeakDual.toStrongDual ψ)
    rw [← h1, L2.inner_def]
    refine integral_congr_ae (hgb0_ae.mono fun t ht ↦ ?_)
    dsimp only at ht ⊢; rw [RCLike.inner_apply, ht, mul_comm]
  have hψ_cl_eval : ∀ v : Lp ℂ 2 ν, ClusterPt (ψ v) (Filter.map (fun m ↦ φm m v) atTop) :=
    fun v ↦ (hψ_cl.map (WeakDual.eval_continuous v).continuousAt tendsto_map).mono
      (by rw [Filter.map_map]; rfl)
  have hψ_le_L1 : ∀ v : Lp ℂ 2 ν, ‖ψ v‖ ≤ M * ∫ t : ℝ, ‖v t‖ ∂ν := fun v ↦ by
    have hclosed : IsClosed {w : ℂ | ‖w‖ ≤ M * ∫ t : ℝ, ‖v t‖ ∂ν} :=
      isClosed_le continuous_norm continuous_const
    have hmem : ∀ m : ℕ, φm m v ∈ {w : ℂ | ‖w‖ ≤ M * ∫ t : ℝ, ‖v t‖ ∂ν} := fun m ↦ by
      change ‖φm m v‖ ≤ M * ∫ t : ℝ, ‖v t‖ ∂ν
      rw [hφm_eval m v, ← integral_const_mul]
      have hint : Integrable (fun t ↦ gm m t * v t) ν :=
        ((Lp.memLp v).integrable one_le_two).bdd_mul (hgm_cont m).aestronglyMeasurable
          (.of_forall (hgm_le m))
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hint.norm (((Lp.memLp v).integrable one_le_two).norm.const_mul M) fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hgm_le m t) (norm_nonneg _))
    have hcl_mem : ψ v ∈ closure {w : ℂ | ‖w‖ ≤ M * ∫ t : ℝ, ‖v t‖ ∂ν} :=
      mem_closure_iff_clusterPt.mpr
        ((hψ_cl_eval v).mono (le_principal_iff.mpr
          (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem))))
    rwa [hclosed.closure_eq] at hcl_mem
  have hgb0_ae_le : ∀ᵐ t ∂ν, ‖gb0 t‖ ≤ M := by
    have hnull_k : ∀ k : ℕ, ν {t : ℝ | M + ((k : ℝ) + 1)⁻¹ ≤ ‖gb0 t‖} = 0 := fun k ↦ by
      set εk : ℝ := ((k : ℝ) + 1)⁻¹
      have hεk_pos : 0 < εk := by positivity
      set S : Set ℝ := {t : ℝ | M + εk ≤ ‖gb0 t‖}
      have hS_meas : MeasurableSet S := measurableSet_le measurable_const hgb0_sm.norm.measurable
      let w : ℝ → ℂ := S.indicator (fun t ↦ ((‖gb0 t‖ : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (gb0 t))
      have hw_norm : ∀ t : ℝ, ‖w t‖ = S.indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
        by_cases ht : t ∈ S
        · have hpos : 0 < ‖gb0 t‖ := by have : M + εk ≤ ‖gb0 t‖ := ht; linarith
          simp only [w, Set.indicator_of_mem ht, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, RCLike.norm_conj]
          exact inv_mul_cancel₀ hpos.ne'
        · simp [w, Set.indicator_of_notMem ht]
      have hw_mem2 : MemLp w 2 ν := MemLp.of_bound
        ((((Complex.continuous_ofReal.measurable.comp hgb0_sm.norm.measurable).inv.mul
          (Complex.continuous_conj.measurable.comp
            hgb0_sm.measurable)).stronglyMeasurable).indicator
          hS_meas).aestronglyMeasurable 1 (.of_forall fun t ↦ by
            rw [hw_norm t]; by_cases ht : t ∈ S <;> simp [ht])
      have hbd := hψ_le_L1 (hw_mem2.toLp w)
      have hL1 : ∫ t : ℝ, ‖(hw_mem2.toLp w) t‖ ∂ν = ν.real S := by
        have hae : (fun t ↦ ‖(hw_mem2.toLp w) t‖) =ᵐ[ν] S.indicator (fun _ ↦ (1 : ℝ)) :=
          hw_mem2.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht, hw_norm t]
        rw [integral_congr_ae hae, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
      have hprod : ψ (hw_mem2.toLp w) = ((∫ t in S, ‖gb0 t‖ ∂ν : ℝ) : ℂ) := by
        rw [hψ_eval (hw_mem2.toLp w), ← integral_indicator hS_meas, ← integral_complex_ofReal]
        refine integral_congr_ae (hw_mem2.coeFn_toLp.mono fun t ht ↦ ?_)
        dsimp only; rw [ht]
        by_cases htS : t ∈ S
        · have hpos : 0 < ‖gb0 t‖ := by have : M + εk ≤ ‖gb0 t‖ := htS; linarith
          have hne : ((‖gb0 t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          simp only [w, Set.indicator_of_mem htS]
          rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; field_simp [hne]
        · simp [w, Set.indicator_of_notMem htS]
      have hgb0_int1 : Integrable (fun t ↦ ‖gb0 t‖) ν :=
        (((Lp.memLp u).integrable one_le_two).norm).congr
          (hgb0_ae.mono fun t ht ↦ by simpa [RCLike.norm_conj] using congrArg norm ht)
      have hlow : (M + εk) * ν.real S ≤ ∫ t in S, ‖gb0 t‖ ∂ν := by
        simpa [integral_const, smul_eq_mul, mul_comm] using
          integral_mono_ae (integrable_const _) hgb0_int1.integrableOn
            ((ae_restrict_iff' hS_meas).mpr (.of_forall fun _ ht ↦ ht))
      rw [hprod, hL1, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbd
      exact ((ENNReal.toReal_eq_zero_iff _).mp
        (by nlinarith [show 0 ≤ ν.real S by simp [Measure.real]] : ν.real S = 0)).resolve_right
        (measure_ne_top ν S)
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_iUnion_null hnull_k)
    simp only [Set.mem_ofPred_eq, not_le] at ht
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ht); rw [one_div] at hk
    exact Set.mem_iUnion.mpr ⟨k, by change M + ((k : ℝ) + 1)⁻¹ ≤ ‖gb0 t‖; linarith⟩
  let T : Set ℝ := {t : ℝ | ‖gb0 t‖ ≤ M}
  have hT_meas : MeasurableSet T := measurableSet_le hgb0_sm.norm.measurable measurable_const
  let g_b : ℝ → ℂ := T.indicator gb0
  have hgb_ae_vol : g_b =ᵐ[volume] gb0 :=
    cauchyWeight_ae_iff.mp (hgb0_ae_le.mono fun t ht ↦ Set.indicator_of_mem ht gb0)
  refine ⟨g_b, hgb0_sm.indicator hT_meas, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hx : x ∈ T
    · rw [show g_b x = gb0 x from Set.indicator_of_mem hx gb0]; exact hx
    · rw [show g_b x = 0 from Set.indicator_of_notMem hx gb0, norm_zero]; exact hM
  · let kz : ℝ → ℂ := fun t ↦ ((poissonKernelUHP z t * (1 + t ^ 2) : ℝ) : ℂ)
    have hkz_cont : Continuous kz :=
      Complex.continuous_ofReal.comp ((continuous_poissonKernelUHP hz).mul
        (continuous_const.add (continuous_pow 2)))
    have hkz_mem2 : MemLp kz 2 ν := MemLp.of_bound hkz_cont.aestronglyMeasurable
      ((z.im / Real.pi) * (2 + (1 + 2 * z.re ^ 2) / z.im ^ 2)) (.of_forall fun t ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (poissonKernelUHP_nonneg hz t) (by positivity))]
        exact poissonKernelUHP_mul_one_add_sq_le hz t)
    let vz : Lp ℂ 2 ν := hkz_mem2.toLp kz
    have hφm_eq : ∀ m : ℕ, φm m vz = g (z + (y m : ℂ) * Complex.I) := fun m ↦ by
      have hvz_m : (fun t : ℝ ↦ gm m t * vz t) =ᵐ[ν] fun t : ℝ ↦ gm m t * kz t :=
        hkz_mem2.coeFn_toLp.mono fun t ht ↦ by
          dsimp only; rw [show vz t = hkz_mem2.toLp kz t from rfl, ht]
      rw [hφm_eval m vz, integral_congr_ae hvz_m, integral_cauchyWeight_eq]
      have hrew : (fun t : ℝ ↦ ((1 + t ^ 2)⁻¹ : ℝ) • (gm m t * kz t)) =
          fun t : ℝ ↦ (poissonKernelUHP z t : ℂ) * gm m t := funext fun t ↦ by
        rw [Complex.real_smul]; simp only [kz, Complex.ofReal_mul, Complex.ofReal_inv]
        have hne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
        field_simp [hne]
      rw [hrew]
      have hshift_diff : DifferentiableOn ℂ (fun w ↦ g (w + (y m : ℂ) * Complex.I))
          {w : ℂ | 0 < w.im} :=
        hg.differentiableOn.comp (differentiableOn_id.add (differentiableOn_const _))
          fun w (hw : 0 < w.im) ↦ by
            change 0 < (w + (y m : ℂ) * Complex.I).im; simp [add_pos hw (hy_pos m)]
      have hshift_cont : ContinuousOn (fun w ↦ g (w + (y m : ℂ) * Complex.I))
          {w : ℂ | 0 ≤ w.im} :=
        hg.differentiableOn.continuousOn.comp (continuousOn_id.add continuousOn_const)
          fun w (hw : 0 ≤ w.im) ↦ by
            change 0 < (w + (y m : ℂ) * Complex.I).im; simp; linarith [hy_pos m]
      have hre := harmonic_eq_poissonIntegral_of_bounded
        (fun w hw ↦ AnalyticAt.harmonicAt_re ((hshift_diff.analyticOnNhd hUHP_open) w hw))
        (Complex.continuous_re.comp_continuousOn hshift_cont)
        (fun w hw ↦ (Complex.abs_re_le_norm _).trans (hg_le _ (by simp; linarith [hy_pos m]))) hz
      have him := harmonic_eq_poissonIntegral_of_bounded
        (fun w hw ↦ AnalyticAt.harmonicAt_im ((hshift_diff.analyticOnNhd hUHP_open) w hw))
        (Complex.continuous_im.comp_continuousOn hshift_cont)
        (fun w hw ↦ (Complex.abs_im_le_norm _).trans (hg_le _ (by simp; linarith [hy_pos m]))) hz
      have hint_Pg := integrable_poissonKernelUHP_mul_of_bdd hz
        (hgm_cont m).aestronglyMeasurable (hgm_le m)
      apply Complex.ext
      · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_Pg]
        exact (integral_congr_ae (.of_forall fun t ↦ by
          simp [Complex.reCLM_apply, gm])).trans hre.symm
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_Pg]
        exact (integral_congr_ae (.of_forall fun t ↦ by
          simp [Complex.imCLM_apply, gm])).trans him.symm
    have hlim_g : Tendsto (fun m ↦ φm m vz) atTop (𝓝 (g z)) := by
      simp_rw [hφm_eq]
      have harg : Tendsto (fun m : ℕ ↦ z + (y m : ℂ) * Complex.I) atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hy_lim).mul_const Complex.I)
      exact (hg.differentiableOn.continuousOn.continuousAt
        (hUHP_open.mem_nhds hz)).tendsto.comp harg
    have hψ_eq_g : ψ vz = g z := eq_of_nhds_neBot ((hψ_cl_eval vz).mono hlim_g)
    have hvz_gb : (fun t : ℝ ↦ gb0 t * vz t) =ᵐ[ν] fun t : ℝ ↦ gb0 t * kz t :=
      hkz_mem2.coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [show vz t = hkz_mem2.toLp kz t from rfl, ht]
    rw [← hψ_eq_g, hψ_eval vz, integral_congr_ae hvz_gb, integral_cauchyWeight_eq]
    refine integral_congr_ae (hgb_ae_vol.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, Complex.real_smul]; simp only [kz, Complex.ofReal_mul, Complex.ofReal_inv]
    have hne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    field_simp [hne]

private lemma lp_two_norm_sq_eq_integral (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 := by
  have h1 : (‖u‖ ^ 2 : ℝ) = (inner ℂ u u).re := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [h1, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])

private lemma tendsto_setIntegral_norm_mul_of_L2 {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {u : ι → ℝ → ℂ} {v : ℝ → ℂ}
    (hu_mem : ∀ᶠ i in l, MemLp (u i) 2 (volume.restrict s))
    (hv_mem : MemLp v 2 (volume.restrict s))
    (hu_lim : Tendsto (fun i ↦ ∫ x in s, ‖u i x‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in s, ‖u i x‖ * ‖v x‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := ∫ x in s, ‖v x‖ ^ 2
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  set η : ℝ := ε / (2 * (B + 1))
  have hη_pos : 0 < η := by positivity
  have hsmall : ∀ᶠ i in l, ∫ x in s, ‖u i x‖ ^ 2 < ε * η :=
    ((Metric.tendsto_nhds.mp hu_lim) (ε * η) (by positivity)).mono fun i hi ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hi
  filter_upwards [hu_mem, hsmall] with i hui hlt
  have huv_int : IntegrableOn (fun x ↦ ‖u i x‖ * ‖v x‖) s volume :=
    hui.norm.integrable_mul hv_mem.norm
  have hu2_int : IntegrableOn (fun x ↦ ‖u i x‖ ^ 2) s volume :=
    (memLp_two_iff_integrable_sq_norm hui.aestronglyMeasurable).mp hui
  have hv2_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) s volume :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  have hpt : ∀ x : ℝ, ‖u i x‖ * ‖v x‖ ≤ (1 / (2 * η)) * ‖u i x‖ ^ 2 + (η / 2) * ‖v x‖ ^ 2 :=
    fun x ↦ by
      have hmul : (‖u i x‖ * ‖v x‖) * (2 * η) ≤ ‖u i x‖ ^ 2 + η ^ 2 * ‖v x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u i x‖ - η * ‖v x‖)]
      have hdiv : ‖u i x‖ * ‖v x‖ ≤ (‖u i x‖ ^ 2 + η ^ 2 * ‖v x‖ ^ 2) / (2 * η) :=
        (le_div_iff₀ (by positivity)).mpr hmul
      have hrhs : (‖u i x‖ ^ 2 + η ^ 2 * ‖v x‖ ^ 2) / (2 * η) =
          1 / (2 * η) * ‖u i x‖ ^ 2 + η / 2 * ‖v x‖ ^ 2 := by field_simp [hη_pos.ne']
      linarith
  have hle : ∫ x in s, ‖u i x‖ * ‖v x‖ ≤
      (1 / (2 * η)) * (∫ x in s, ‖u i x‖ ^ 2) + (η / 2) * B := by
    calc ∫ x in s, ‖u i x‖ * ‖v x‖
        ≤ ∫ x in s, ((1 / (2 * η)) * ‖u i x‖ ^ 2 + (η / 2) * ‖v x‖ ^ 2) :=
          integral_mono huv_int ((hu2_int.const_mul _).add (hv2_int.const_mul _)) hpt
      _ = (1 / (2 * η)) * (∫ x in s, ‖u i x‖ ^ 2) + (η / 2) * B := by
          rw [integral_add (hu2_int.const_mul _) (hv2_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hterm1 : (1 / (2 * η)) * (∫ x in s, ‖u i x‖ ^ 2) < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 1 / (2 * η))
    have hsimp : (1 / (2 * η)) * (ε * η) = ε / 2 := by field_simp [hη_pos.ne']
    linarith
  have hterm2 : (η / 2) * B < ε / 2 := by
    have h1 : B / (B + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h2 : (η / 2) * B = (ε / 4) * (B / (B + 1)) := by dsimp [η]; field_simp; ring
    nlinarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  linarith

private lemma memLp_uhp_slice {g : ℂ → ℂ} {M : ℝ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hg_le : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖g z‖ ≤ M)
    {s : Set ℝ} [IsFiniteMeasure (volume.restrict s)] {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * Complex.I)) 2 (volume.restrict s) := by
  have hgc : Continuous (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    hg.differentiableOn.continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun x ↦ by
        change 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im; simpa using hy
  exact MemLp.of_bound hgc.aestronglyMeasurable.restrict M
    (.of_forall fun x ↦ hg_le _ (by change 0 < _; simpa using hy))

private lemma tendsto_poissonKernelUHP_outside_ball {x r' : ℝ} (hr' : 0 < r') {T : Set ℝ}
    (hT : T ⊆ (Set.Icc (x - r') (x + r'))ᶜ) :
    Tendsto (fun y : ℝ ↦ ∫ t in T, poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htop : Tendsto (fun y : ℝ ↦ (2 / (Real.pi * r')) * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
      (2 / (Real.pi * r'))
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact integral_nonneg (poissonKernelUHP_nonneg (by simpa using hy))
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hw_im : 0 < w.im := by simpa [w] using hy
    have hsub : T ⊆ (Set.Icc (w.re - (r' / y) * w.im) (w.re + (r' / y) * w.im))ᶜ := by
      have hw_re : w.re = x := by simp [w]
      have hsimp : (r' / y) * w.im = r' := by
        rw [show w.im = y by simp [w]]; exact div_mul_cancel₀ r' hy.ne'
      rwa [hw_re, hsimp]
    calc ∫ t in T, poissonKernelUHP w t
        ≤ ∫ t in (Set.Icc (w.re - (r' / y) * w.im) (w.re + (r' / y) * w.im))ᶜ,
            poissonKernelUHP w t :=
          setIntegral_mono_set (integrable_poissonKernelUHP hw_im).integrableOn
            (.of_forall (poissonKernelUHP_nonneg hw_im)) hsub.eventuallySubset
      _ ≤ 2 / (Real.pi * (r' / y)) := poissonKernelUHP_tail_bound hw_im (by positivity)
      _ = (2 / (Real.pi * r')) * y := by field_simp [Real.pi_pos.ne', hr'.ne', hy.ne']

public section

/-- Every bounded holomorphic function $g \in H^\infty(\mathbb{C}_+)$ with $\|g\|_\infty \le M$
admits a strongly measurable boundary function $g_b : \mathbb{R} \to \mathbb{C}$ with
$\|g_b(x)\| \le M$, Poisson representation $g(z) = \int P_z(t) g_b(t)\,dt$ on $\mathbb{C}_+$,
and $L^2_{\mathrm{loc}}$ vertical convergence on every compact interval $[-A, A]$. -/
theorem exists_uhp_boundary_values {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hg_le : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) :
    ∃ g_b : ℝ → ℂ, StronglyMeasurable g_b ∧ (∀ x : ℝ, ‖g_b x‖ ≤ M) ∧
      (∀ z : ℂ, 0 < z.im → g z = ∫ t : ℝ, (poissonKernelUHP z t : ℂ) * g_b t) ∧
      ∀ A : ℝ, 0 < A →
        Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-A) A,
            ‖g ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨g_b, hgb_sm, hgb_le, hgb_pois⟩ := exists_poisson_boundary_of_uhp hM hg hg_le
  refine ⟨g_b, hgb_sm, hgb_le, hgb_pois, fun A hA ↦ ?_⟩
  set I := Set.Icc (-A) A
  set J := Set.Icc (-2 * A) (2 * A)
  let g₁ : ℝ → ℂ := J.indicator g_b
  let g₂ : ℝ → ℂ := Jᶜ.indicator g_b
  have hg₁_sm : StronglyMeasurable g₁ := hgb_sm.indicator measurableSet_Icc
  have hg₂_sm : StronglyMeasurable g₂ := hgb_sm.indicator measurableSet_Icc.compl
  have hg₁_le : ∀ t, ‖g₁ t‖ ≤ M := fun t ↦ by
    by_cases ht : t ∈ J
    · rw [show g₁ t = g_b t from Set.indicator_of_mem ht g_b]; exact hgb_le t
    · rw [show g₁ t = 0 from Set.indicator_of_notMem ht g_b, norm_zero]; exact hM
  have hg₂_le : ∀ t, ‖g₂ t‖ ≤ M := fun t ↦ by
    by_cases ht : t ∈ Jᶜ
    · rw [show g₂ t = g_b t from Set.indicator_of_mem ht g_b]; exact hgb_le t
    · rw [show g₂ t = 0 from Set.indicator_of_notMem ht g_b, norm_zero]; exact hM
  have hg₁_mem2 : MemLp g₁ 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm hg₁_sm.aestronglyMeasurable).mpr ?_
    have hfin : volume J ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hind : (fun t : ℝ ↦ ‖g₁ t‖ ^ 2) = J.indicator (fun t : ℝ ↦ ‖g_b t‖ ^ 2) :=
      funext fun t ↦ by by_cases ht : t ∈ J <;> simp [g₁, ht]
    rw [hind]
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    refine (integrableOn_const (C := M ^ 2) hfin).mono'
      (hgb_sm.norm.pow 2).aestronglyMeasurable.restrict ?_
    exact (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb_le t) 2)
  let G₁ : Lp ℂ 2 (volume : Measure ℝ) := hg₁_mem2.toLp g₁
  have hG₁_conv : ∀ x y : ℝ,
      ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * G₁ t =
      ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t := fun x y ↦
    integral_congr_ae (hg₁_mem2.coeFn_toLp.mono fun t ht ↦ by
      dsimp only; rw [show G₁ t = _ from rfl, ht])
  have hconv1_lim : Tendsto (fun y : ℝ ↦
      ∫ x in I, ‖(∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) -
        g₁ x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm2 : Tendsto (fun y : ℝ ↦
        ‖(if hy : 0 < y then (poissonConv_memLp G₁ hy).toLp _ else 0) - G₁‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (((tendsto_poissonConv_L2 G₁).sub (tendsto_const_nhds (x := G₁))).norm).pow 2
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hnorm2
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp only [dite_eq_left hy]
    set u : Lp ℂ 2 (volume : Measure ℝ) := (poissonConv_memLp G₁ hy).toLp _ - G₁
    rw [lp_two_norm_sq_eq_integral u]
    have hae : (fun x : ℝ ↦ ‖u x‖ ^ 2) =ᵐ[volume] fun x : ℝ ↦
        ‖(∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) -
          g₁ x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub ((poissonConv_memLp G₁ hy).toLp _) G₁,
        (poissonConv_memLp G₁ hy).coeFn_toLp, hg₁_mem2.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, hG₁_conv x y]
    rw [integral_congr_ae hae]
    exact setIntegral_le_integral
      (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).congr hae)
      (.of_forall fun _ ↦ sq_nonneg _)
  have htail2 : ∀ y : ℝ, 0 < y → ∀ x ∈ I,
      ‖∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₂ t‖ ≤
        (2 * M / (Real.pi * A)) * y := fun y hy x hx ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hw_im : 0 < w.im := by simpa [w] using hy
    have hP_int := integrable_poissonKernelUHP hw_im
    have hint_g2 := integrable_poissonKernelUHP_mul_of_bdd hw_im hg₂_sm.aestronglyMeasurable hg₂_le
    have hsub : Jᶜ ⊆ (Set.Icc (w.re - (A / y) * w.im) (w.re + (A / y) * w.im))ᶜ := by
      intro t ht hmem; apply ht
      have hsimp : (A / y) * w.im = A := by
        rw [show w.im = y by simp [w]]; exact div_mul_cancel₀ A hy.ne'
      rw [hsimp, show w.re = x by simp [w]] at hmem
      exact ⟨by linarith [hx.1, hmem.1], by linarith [hx.2, hmem.2]⟩
    have hind : (fun t : ℝ ↦ (poissonKernelUHP w t : ℂ) * g₂ t) =
        Jᶜ.indicator (fun t : ℝ ↦ (poissonKernelUHP w t : ℂ) * g_b t) :=
      funext fun t ↦ by by_cases ht : t ∈ Jᶜ <;> simp [g₂, ht]
    calc ‖∫ t : ℝ, (poissonKernelUHP w t : ℂ) * g₂ t‖
        = ‖∫ t in Jᶜ, (poissonKernelUHP w t : ℂ) * g_b t‖ := by
          rw [hind, integral_indicator measurableSet_Icc.compl]
      _ ≤ ∫ t in Jᶜ, ‖(poissonKernelUHP w t : ℂ) * g_b t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Jᶜ, poissonKernelUHP w t * M := by
          refine setIntegral_mono_on ?_ (hP_int.mul_const M).integrableOn measurableSet_Icc.compl
            fun t _ ↦ ?_
          · exact hint_g2.norm.integrableOn.congr_fun
              (fun t ht ↦ by simp [g₂, Set.indicator_of_mem ht]) measurableSet_Icc.compl
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hw_im t)]
            exact mul_le_mul_of_nonneg_left (hgb_le t) (poissonKernelUHP_nonneg hw_im t)
      _ = M * ∫ t in Jᶜ, poissonKernelUHP w t := by rw [integral_mul_const, mul_comm]
      _ ≤ M * ∫ t in (Set.Icc (w.re - (A / y) * w.im) (w.re + (A / y) * w.im))ᶜ,
            poissonKernelUHP w t :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hP_int.integrableOn
            (.of_forall (poissonKernelUHP_nonneg hw_im)) hsub.eventuallySubset) hM
      _ ≤ M * (2 / (Real.pi * (A / y))) :=
          mul_le_mul_of_nonneg_left (poissonKernelUHP_tail_bound hw_im (by positivity)) hM
      _ = (2 * M / (Real.pi * A)) * y := by field_simp [Real.pi_pos.ne', hA.ne', hy.ne']
  have hupper : Tendsto (fun y : ℝ ↦
      2 * (∫ x in I, ‖(∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) -
            g₁ x‖ ^ 2) +
      2 * ((2 * A) * ((2 * M / (Real.pi * A)) * y) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ ↦ 2 * ((2 * A) * ((2 * M / (Real.pi * A)) * y) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((((tendsto_id (x := 𝓝 (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
        (2 * M / (Real.pi * A))).pow 2).const_mul (2 * A)).const_mul 2
    simpa using (hconv1_lim.const_mul 2).add h2
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hupper
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hsplit_g : ∀ x ∈ I, g ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x =
      ((∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) - g₁ x) +
      (∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₂ t) := fun x hx ↦ by
    have hxJ : x ∈ J := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hg1x : g₁ x = g_b x := Set.indicator_of_mem hxJ g_b
    set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hw_im : 0 < w.im := by simpa [w] using hy
    have hint1 := integrable_poissonKernelUHP_mul_of_bdd hw_im hg₁_sm.aestronglyMeasurable hg₁_le
    have hint2 := integrable_poissonKernelUHP_mul_of_bdd hw_im hg₂_sm.aestronglyMeasurable hg₂_le
    have hadd_pt : ∀ t : ℝ, (poissonKernelUHP w t : ℂ) * g_b t =
        (poissonKernelUHP w t : ℂ) * g₁ t + (poissonKernelUHP w t : ℂ) * g₂ t := fun t ↦ by
      by_cases ht : t ∈ J <;> simp [g₁, g₂, ht]
    rw [hgb_pois w hw_im, integral_congr_ae (.of_forall hadd_pt), integral_add hint1 hint2, hg1x]
    ring
  have hfinI : volume I ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hvolI : volume.real I = 2 * A := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hint_lhs : IntegrableOn (fun x : ℝ ↦
      ‖g ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ ^ 2) I volume := by
    have hgc : Continuous (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      hg.differentiableOn.continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun x ↦ by
          change 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im; simpa using hy
    refine (integrableOn_const (C := (2 * M) ^ 2) hfinI).mono'
      ((hgc.stronglyMeasurable.sub hgb_sm).norm.pow 2).aestronglyMeasurable.restrict
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans
        (add_le_add (hg_le ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy)) (hgb_le x)))
      2).trans_eq (by ring)
  have hint_c1 : IntegrableOn (fun x : ℝ ↦
      ‖(∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) - g₁ x‖ ^ 2)
      I volume := by
    have hm1 : MemLp (fun x : ℝ ↦
        (∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) - g₁ x)
        2 volume :=
      ((poissonConv_memLp G₁ hy).sub hg₁_mem2).ae_eq (.of_forall fun x ↦ by
        simp only [Pi.sub_apply, hG₁_conv x y])
    exact ((memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1).integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((2 * M / (Real.pi * A)) * y) ^ 2) I volume :=
    integrableOn_const hfinI
  calc ∫ x in I, ‖g ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ ^ 2
      ≤ ∫ x in I, (2 * ‖(∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) -
            g₁ x‖ ^ 2 + 2 * ((2 * M / (Real.pi * A)) * y) ^ 2) := by
        refine setIntegral_mono_on hint_lhs ((hint_c1.const_mul 2).add (hconst_int.const_mul 2))
          measurableSet_Icc fun x hx ↦ ?_
        rw [hsplit_g x hx]
        set a := (∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) - g₁ x
        set b := ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₂ t
        have hsum_le : ‖a + b‖ ≤ ‖a‖ + (2 * M / (Real.pi * A)) * y :=
          (norm_add_le a b).trans (add_le_add le_rfl (htail2 y hy x hx))
        nlinarith [sq_nonneg (‖a‖ - (2 * M / (Real.pi * A)) * y), norm_nonneg (a + b),
          norm_nonneg a, hsum_le]
    _ = 2 * (∫ x in I, ‖(∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g₁ t) -
          g₁ x‖ ^ 2) + 2 * ((2 * A) * ((2 * M / (Real.pi * A)) * y) ^ 2) := by
        rw [integral_add (hint_c1.const_mul 2) (hconst_int.const_mul 2), integral_const_mul,
          integral_const_mul, setIntegral_const, smul_eq_mul, hvolI]

/-- Boundary Bézout identity on $\mathbb{R}$: if $F_j, g_j \in H^\infty(\mathbb{C}_+)$ satisfy
$\sum_j F_j g_j = 1$ on $\mathbb{C}_+$ and have $L^2_{\mathrm{loc}}$ vertical boundary values
$F_{j,b}, g_{j,b}$, then $\sum_j F_{j,b} g_{j,b} = 1$ a.e. on $\mathbb{R}$. -/
theorem ae_bezout_uhp_boundary {N : ℕ} {F g : Fin N → ℂ → ℂ} {F_b g_b : Fin N → ℝ → ℂ}
    (hF_hol : ∀ j, IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (F j))
    (hg_hol : ∀ j, IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (g j))
    (hbez : ∀ z : ℂ, 0 < z.im → ∑ j : Fin N, F j z * g j z = 1)
    (hFb_loc : ∀ j, ∀ A : ℝ, 0 < A → MemLp (F_b j) 2 (volume.restrict (Set.Icc (-A) A)))
    (hgb_loc : ∀ j, ∀ A : ℝ, 0 < A → MemLp (g_b j) 2 (volume.restrict (Set.Icc (-A) A)))
    (hFb_lim : ∀ j, ∀ A : ℝ, 0 < A →
      Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-A) A,
        ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hgb_lim : ∀ j, ∀ A : ℝ, 0 < A →
      Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-A) A,
        ‖g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∑ j : Fin N, F_b j x * g_b j x = 1 := by
  have hae_on : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1))),
      ∑ j : Fin N, F_b j x * g_b j x = 1 := by
    intro m
    set A : ℝ := (m : ℝ) + 1
    have hA : 0 < A := by positivity
    set s : Set ℝ := Set.Icc (-A) A
    have hfin : volume s ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (volume.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    choose MF hMF0 hMFb using fun j ↦ (hF_hol j).exists_norm_le
    choose Mg hMg0 hMgb using fun j ↦ (hg_hol j).exists_norm_le
    have hdiff_lim : ∀ j : Fin N, Tendsto (fun y : ℝ ↦
        ∫ x in s, ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) * g j ((x : ℂ) + (y : ℂ) * Complex.I) -
          F_b j x * g_b j x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun j ↦ by
      have hterm1 : Tendsto (fun y : ℝ ↦
          ∫ x in s, ‖g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x‖ * ‖(MF j : ℂ)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_setIntegral_norm_mul_of_L2
          (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
              exact (memLp_uhp_slice (hg_hol j) (hMgb j) hy).sub (hgb_loc j A hA))
          (memLp_const (p := 2) (MF j : ℂ)) (hgb_lim j A hA)
      have hterm2 : Tendsto (fun y : ℝ ↦
          ∫ x in s, ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x‖ * ‖g_b j x‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_setIntegral_norm_mul_of_L2
          (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
              exact (memLp_uhp_slice (hF_hol j) (hMFb j) hy).sub (hFb_loc j A hA))
          (hgb_loc j A hA) (hFb_lim j A hA)
      refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
        (by simpa only [add_zero] using hterm1.add hterm2)
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hF2 := memLp_uhp_slice (s := s) (hF_hol j) (hMFb j) hy
      have hg2 := memLp_uhp_slice (s := s) (hg_hol j) (hMgb j) hy
      have hintL : IntegrableOn (fun x : ℝ ↦
          ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) * g j ((x : ℂ) + (y : ℂ) * Complex.I) -
            F_b j x * g_b j x‖) s volume :=
        ((hF2.integrable_mul hg2).sub ((hFb_loc j A hA).integrable_mul (hgb_loc j A hA))).norm
      have hintR1 : IntegrableOn (fun x : ℝ ↦
          ‖g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x‖ * ‖(MF j : ℂ)‖) s volume :=
        (hg2.sub (hgb_loc j A hA)).norm.integrable_mul (memLp_const (p := 2) (MF j : ℂ)).norm
      have hintR2 : IntegrableOn (fun x : ℝ ↦
          ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x‖ * ‖g_b j x‖) s volume :=
        (hF2.sub (hFb_loc j A hA)).norm.integrable_mul (hgb_loc j A hA).norm
      rw [← integral_add hintR1 hintR2]
      refine integral_mono hintL (hintR1.add hintR2) fun x ↦ ?_
      have hsplit : F j ((x : ℂ) + (y : ℂ) * Complex.I) * g j ((x : ℂ) + (y : ℂ) * Complex.I) -
          F_b j x * g_b j x =
          F j ((x : ℂ) + (y : ℂ) * Complex.I) * (g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x) +
          (F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x) * g_b j x := by ring
      rw [hsplit]
      have htri := norm_add_le
        (F j ((x : ℂ) + (y : ℂ) * Complex.I) * (g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x))
        ((F j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x) * g_b j x)
      rw [norm_mul, norm_mul] at htri
      have hMFx : ‖F j ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ‖(MF j : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hMF0 j)]
        exact hMFb j _ (by change 0 < _; simpa using hy)
      have h1 : ‖F j ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x‖ ≤
          ‖g j ((x : ℂ) + (y : ℂ) * Complex.I) - g_b j x‖ * ‖(MF j : ℂ)‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hMFx (norm_nonneg _)
      linarith
    have hint_diff : IntegrableOn (fun x : ℝ ↦ ‖(1 : ℂ) - ∑ j : Fin N, F_b j x * g_b j x‖)
        s volume :=
      ((integrableOn_const hfin).sub
        (integrable_finsetSum Finset.univ fun j _ ↦
          (hFb_loc j A hA).integrable_mul (hgb_loc j A hA))).norm
    have hsum_lim : Tendsto (fun y : ℝ ↦ ∑ j : Fin N,
        ∫ x in s, ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) * g j ((x : ℂ) + (y : ℂ) * Complex.I) -
          F_b j x * g_b j x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hdiff_lim j
    have hle_y : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        ∫ x in s, ‖(1 : ℂ) - ∑ j : Fin N, F_b j x * g_b j x‖ ≤
        ∑ j : Fin N, ∫ x in s, ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) *
          g j ((x : ℂ) + (y : ℂ) * Complex.I) - F_b j x * g_b j x‖ := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hint_j : ∀ j : Fin N, IntegrableOn (fun x : ℝ ↦
          ‖F j ((x : ℂ) + (y : ℂ) * Complex.I) * g j ((x : ℂ) + (y : ℂ) * Complex.I) -
            F_b j x * g_b j x‖) s volume := fun j ↦
        (((memLp_uhp_slice (s := s) (hF_hol j) (hMFb j) hy).integrable_mul
          (memLp_uhp_slice (s := s) (hg_hol j) (hMgb j) hy)).sub
          ((hFb_loc j A hA).integrable_mul (hgb_loc j A hA))).norm
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      refine integral_mono hint_diff
        (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j) fun x ↦ ?_
      rw [← hbez ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy), ← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    have hzero : ∫ x in s, ‖(1 : ℂ) - ∑ j : Fin N, F_b j x * g_b j x‖ = 0 :=
      le_antisymm (ge_of_tendsto hsum_lim hle_y) (integral_nonneg fun _ ↦ norm_nonneg _)
    exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      hint_diff).mp hzero).mono fun x hx ↦ (sub_eq_zero.mp (norm_eq_zero.mp hx)).symm
  rw [ae_iff]
  have hcov : {x : ℝ | ¬ ∑ j : Fin N, F_b j x * g_b j x = 1} ⊆
      ⋃ m : ℕ, {x : ℝ | ¬ ∑ j : Fin N, F_b j x * g_b j x = 1} ∩
        Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := fun x hx ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt |x|; rw [abs_lt] at hm
    exact Set.mem_iUnion.mpr ⟨m, hx, by linarith, by linarith⟩
  refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
  have h1 := ae_iff.mp (hae_on m)
  rwa [Measure.restrict_apply' measurableSet_Icc] at h1

/-- Harmonic measure of a compact set $E \subseteq \mathbb{R}$ is continuous on the open upper
half-plane $\mathbb{C}_+$. -/
theorem continuousOn_harmonicMeasureUHP {E : Set ℝ} (hE : IsCompact E) :
    ContinuousOn (harmonicMeasureUHP E) {z : ℂ | 0 < z.im} := by
  intro z₀ (hz₀ : 0 < z₀.im)
  set r : ℝ := z₀.im / 2
  have hr : 0 < r := by positivity
  have hball_im : ∀ z ∈ Metric.ball z₀ r, r < z.im := fun z hz ↦ by
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have h2 : z₀.im - z.im ≤ |z.im - z₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
    dsimp [r] at hdist ⊢; linarith
  have hca : ContinuousAt (harmonicMeasureUHP E) z₀ := by
    rw [show harmonicMeasureUHP E = fun z ↦ ∫ t in E, poissonKernelUHP z t from
      funext (harmonicMeasureUHP_def E)]
    refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ 1 / (Real.pi * r)) ?_ ?_
      (integrableOn_const hE.measure_lt_top.ne) ?_
    · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      exact (continuous_poissonKernelUHP (hr.trans (hball_im z hz))).aestronglyMeasurable.restrict
    · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      refine .of_forall fun t ↦ ?_
      have hzim : 0 < z.im := hr.trans (hball_im z hz)
      rw [Real.norm_of_nonneg (poissonKernelUHP_nonneg hzim t)]
      exact (poissonKernelUHP_le hzim t).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (hball_im z hz).le Real.pi_pos.le))
    · refine .of_forall fun t ↦ ?_
      rw [show (fun z : ℂ ↦ poissonKernelUHP z t) =
          fun z : ℂ ↦ (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) from
        funext fun z ↦ poissonKernelUHP_def z t]
      refine continuousAt_const.mul (Complex.continuous_im.continuousAt.div ?_ (by positivity))
      exact ((Complex.continuous_re.continuousAt.sub continuousAt_const).pow 2).add
        (Complex.continuous_im.continuousAt.pow 2)
  exact hca.continuousWithinAt

/-- Vertical boundary limit of harmonic measure at an interior point $x \in \mathrm{int}(E)$:
$\omega(x + iy, E) \to 1$ as $y \to 0^+$. -/
theorem tendsto_harmonicMeasureUHP_of_mem_interior {E : Set ℝ} (hE : IsCompact E)
    {x : ℝ} (hx : x ∈ interior E) :
    Tendsto (fun y : ℝ ↦ harmonicMeasureUHP E ((x : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hsub : Eᶜ ⊆ (Set.Icc (x - r / 2) (x + r / 2))ᶜ := fun t ht hmem ↦ ht <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlim_sub : Tendsto (fun y : ℝ ↦ 1 - harmonicMeasureUHP E ((x : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (tendsto_poissonKernelUHP_outside_ball (by positivity : 0 < r / 2) hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hw_im : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    have hadd := integral_add_compl (s := E) hE.measurableSet (integrable_poissonKernelUHP hw_im)
    rw [integral_poissonKernelUHP hw_im] at hadd; rw [harmonicMeasureUHP_def]; linarith
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_sub

/-- Vertical boundary limit of harmonic measure outside a compact set $E$:
$\omega(x + iy, E) \to 0$ as $y \to 0^+$ for all $x \in E^c$. -/
theorem tendsto_harmonicMeasureUHP_of_mem_compl {E : Set ℝ} (hE : IsCompact E)
    {x : ℝ} (hx : x ∈ Eᶜ) :
    Tendsto (fun y : ℝ ↦ harmonicMeasureUHP E ((x : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hE.isClosed.isOpen_compl.mem_nhds hx)
  have hsub : E ⊆ (Set.Icc (x - r / 2) (x + r / 2))ᶜ := fun t ht hmem ↦ (hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩) ht
  simpa only [harmonicMeasureUHP_def] using
    tendsto_poissonKernelUHP_outside_ball (by positivity : 0 < r / 2) hsub

end

end Complex.Denjoy
