/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Complex Action-Angle Domains, Cauchy Estimates, and Periodic Complexification

This module builds the complex analytic phase-space infrastructure for Nekhoroshev's theorem:

1. Coordinate conversions `Dynamics.ofRealVecN`, `Dynamics.toRealVec`, `Dynamics.ofRealPhase`,
   `Dynamics.toRealPhase` between $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ and
   $\iota \to \mathbb{C}$, together with norm bounds and continuous $\mathbb{R}$-linear maps.
2. Complex strips `Dynamics.angleStrip`, thickened action neighborhoods `Dynamics.actionThick`,
   and product phase domains `Dynamics.complexDom` with openness, convexity, conjugation symmetry,
   and ball-shrinking containment lemmas.
3. Complex partial derivatives `Dynamics.partialTheta`, `Dynamics.partialI`, Poisson bracket
   `Dynamics.complexPoisson`, and Hamiltonian vector field `Dynamics.complexHamVF`, with Cauchy
   bounds, preservation of $2\pi$-periodicity and conjugation symmetry, and exact agreement with
   real gradients and `TauCeti.stdSymplecticForm.hamiltonianVectorField` at real points.
4. Global complexification of real-analytic action functions
   (`Dynamics.exists_complexification_action`) and global $2\pi$-periodic complexification of
   real-analytic angle-periodic perturbations (`Dynamics.exists_complexification_periodic`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped InnerProductSpace Real

namespace Dynamics

section RealComplexCoords

variable {ι : Type*}

/-- Embed a real Euclidean vector into $\iota \to \mathbb{C}$ coordinatewise. -/
noncomputable def ofRealVecN (x : EuclideanSpace ℝ ι) : ι → ℂ :=
  fun i ↦ (x.ofLp i : ℂ)

/-- Project a complex vector in $\iota \to \mathbb{C}$ to its real part in
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
noncomputable def toRealVec (z : ι → ℂ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (z i).re)

/-- Embed a real phase-space point into $(\iota \to \mathbb{C}) \times (\iota \to \mathbb{C})$. -/
noncomputable def ofRealPhase (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (ι → ℂ) × (ι → ℂ) :=
  (ofRealVecN x.1, ofRealVecN x.2)

/-- Project a complex phase-space point to its real part. -/
noncomputable def toRealPhase (z : (ι → ℂ) × (ι → ℂ)) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (toRealVec z.1, toRealVec z.2)

/-- Complex $2\pi\mathbb{Z}^\iota$-lattice shift vector in $\iota \to \mathbb{C}$. -/
noncomputable def twoPiLatticeC (k : ι → ℤ) : ι → ℂ :=
  fun i ↦ ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)

/-- Standard $j$-th basis vector in $\iota \to \mathbb{C}$, defined classically without requiring
`DecidableEq ι`. -/
noncomputable def stdBasisC (j : ι) : ι → ℂ :=
  fun i ↦ @ite _ (i = j) (Classical.propDecidable _) (1 : ℂ) 0

@[simp] lemma ofRealVecN_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    ofRealVecN x i = (x.ofLp i : ℂ) := rfl

@[simp] lemma toRealVec_ofLp (z : ι → ℂ) (i : ι) :
    (toRealVec z).ofLp i = (z i).re := rfl

@[simp] lemma ofRealPhase_fst (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (ofRealPhase x).1 = ofRealVecN x.1 := rfl

@[simp] lemma ofRealPhase_snd (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (ofRealPhase x).2 = ofRealVecN x.2 := rfl

@[simp] lemma toRealPhase_fst (z : (ι → ℂ) × (ι → ℂ)) :
    (toRealPhase z).1 = toRealVec z.1 := rfl

@[simp] lemma toRealPhase_snd (z : (ι → ℂ) × (ι → ℂ)) :
    (toRealPhase z).2 = toRealVec z.2 := rfl

@[simp] lemma toRealVec_ofRealVec (x : EuclideanSpace ℝ ι) : toRealVec (ofRealVecN x) = x := by
  ext i; simp

@[simp] lemma toRealPhase_ofRealPhase (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    toRealPhase (ofRealPhase x) = x :=
  Prod.ext (toRealVec_ofRealVec x.1) (toRealVec_ofRealVec x.2)

@[simp] lemma ofRealVecN_zero : ofRealVecN (0 : EuclideanSpace ℝ ι) = 0 := by funext i; simp

@[simp] lemma ofRealVecN_add (x y : EuclideanSpace ℝ ι) :
    ofRealVecN (x + y) = ofRealVecN x + ofRealVecN y := by funext i; simp

@[simp] lemma ofRealVecN_sub (x y : EuclideanSpace ℝ ι) :
    ofRealVecN (x - y) = ofRealVecN x - ofRealVecN y := by funext i; simp

@[simp] lemma ofRealVec_neg (x : EuclideanSpace ℝ ι) :
    ofRealVecN (-x) = -ofRealVecN x := by funext i; simp

@[simp] lemma ofRealVecN_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    ofRealVecN (c • x) = c • ofRealVecN x := by funext i; simp [Complex.real_smul]

@[simp] lemma toRealVec_zero : toRealVec (0 : ι → ℂ) = 0 := by ext i; simp

@[simp] lemma toRealVec_add (z w : ι → ℂ) :
    toRealVec (z + w) = toRealVec z + toRealVec w := by ext i; simp

@[simp] lemma toRealVec_sub (z w : ι → ℂ) :
    toRealVec (z - w) = toRealVec z - toRealVec w := by ext i; simp

@[simp] lemma toRealVec_neg (z : ι → ℂ) : toRealVec (-z) = -toRealVec z := by ext i; simp

@[simp] lemma toRealVec_smul (c : ℝ) (z : ι → ℂ) :
    toRealVec (c • z) = c • toRealVec z := by ext i; simp

@[simp] lemma star_ofRealVec (x : EuclideanSpace ℝ ι) :
    star (ofRealVecN x) = ofRealVecN x := by funext i; simp

@[simp] lemma star_ofRealPhase (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    star (ofRealPhase x) = ofRealPhase x :=
  Prod.ext (star_ofRealVec x.1) (star_ofRealVec x.2)

@[simp] lemma twoPiLatticeC_apply (k : ι → ℤ) (i : ι) :
    twoPiLatticeC k i = ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) := rfl

@[simp] lemma ofRealVec_twoPiLatticeVec (k : ι → ℤ) :
    ofRealVecN (twoPiLatticeVec k) = twoPiLatticeC k := by funext i; simp [twoPiLatticeVec_ofLp]

@[simp] lemma star_twoPiLatticeC (k : ι → ℤ) :
    star (twoPiLatticeC k) = twoPiLatticeC k := by funext i; simp

@[simp] lemma twoPiLatticeC_zero : twoPiLatticeC (0 : ι → ℤ) = 0 := by funext i; simp

@[simp] lemma twoPiLatticeC_neg (k : ι → ℤ) :
    twoPiLatticeC (-k) = -twoPiLatticeC k := by funext i; simp

lemma twoPiLatticeC_add (k l : ι → ℤ) :
    twoPiLatticeC (k + l) = twoPiLatticeC k + twoPiLatticeC l := by
  funext i; simp only [twoPiLatticeC_apply, Pi.add_apply, Int.cast_add]; push_cast; ring

@[simp] lemma stdBasisC_self (j : ι) : stdBasisC j j = 1 := by simp [stdBasisC]

lemma stdBasisC_ne {i j : ι} (h : i ≠ j) : stdBasisC j i = 0 := by simp [stdBasisC, h]

@[simp] lemma star_stdBasisC (j : ι) : star (stdBasisC j) = stdBasisC j := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [stdBasisC_ne h]

lemma ofRealVec_toRealVec_of_star_eq {z : ι → ℂ} (hz : star z = z) :
    ofRealVecN (toRealVec z) = z := by
  funext i
  have hi : star (z i) = z i := congrFun hz i
  have him : (z i).im = 0 := Complex.conj_eq_iff_im.mp hi
  exact Complex.ext rfl (by simp [him])

lemma ofRealPhase_toRealPhase_of_star_eq {z : (ι → ℂ) × (ι → ℂ)} (hz : star z = z) :
    ofRealPhase (toRealPhase z) = z :=
  Prod.ext (ofRealVec_toRealVec_of_star_eq (congrArg Prod.fst hz))
    (ofRealVec_toRealVec_of_star_eq (congrArg Prod.snd hz))

lemma norm_stdBasisC [Fintype ι] (j : ι) : ‖stdBasisC j‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [stdBasisC_ne h]
  · calc
      (1 : ℝ) = ‖stdBasisC j j‖ := by simp
      _ ≤ ‖stdBasisC j‖ := norm_le_pi_norm (stdBasisC j) j

lemma eq_sum_stdBasisC [Fintype ι] (v : ι → ℂ) :
    v = ∑ j : ι, v j • stdBasisC j := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [stdBasisC_ne hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

lemma clm_apply_eq_sum_partials [Fintype ι] (L : (ι → ℂ) × (ι → ℂ) →L[ℂ] ℂ)
    (u v : ι → ℂ) :
    L (u, v) =
      ∑ j : ι, u j * L (stdBasisC j, 0) + ∑ j : ι, v j * L (0, stdBasisC j) := by
  have huv : (u, v) =
      (∑ j : ι, u j • (stdBasisC j, (0 : ι → ℂ))) +
        (∑ j : ι, v j • ((0 : ι → ℂ), stdBasisC j)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      exact eq_sum_stdBasisC u
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      exact eq_sum_stdBasisC v
  conv_lhs => rw [huv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- The $\ell^\infty$ norm of `Dynamics.ofRealVecN x` is at most the Euclidean norm of `x`. -/
lemma norm_ofRealVec_le [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖ofRealVecN x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  simpa only [ofRealVecN_apply, Complex.norm_real] using PiLp.norm_apply_le x i

/-- The Euclidean norm of `Dynamics.toRealVec z` is at most $\sqrt{|\iota|} \|z\|_\infty$. -/
lemma norm_toRealVec_le [Fintype ι] (z : ι → ℂ) :
    ‖toRealVec z‖ ≤ Real.sqrt (Fintype.card ι) * ‖z‖ := by
  have hsq : ‖toRealVec z‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : ι, ‖(toRealVec z).ofLp i‖ ^ 2
          = ∑ i : ι, |(z i).re| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : ι, ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : |(z i).re| ≤ ‖z‖ := (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
        nlinarith [abs_nonneg (z i).re, norm_nonneg z]
      _ = (Fintype.card ι : ℝ) * ‖z‖ ^ 2 := by simp
  nlinarith [norm_nonneg (toRealVec z),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card ι)) (norm_nonneg z)]

/-- The product norm of `Dynamics.ofRealPhase x` is at most `‖x‖`. -/
lemma norm_ofRealPhase_le [Fintype ι] (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖ofRealPhase x‖ ≤ ‖x‖ :=
  max_le ((norm_ofRealVec_le x.1).trans (le_max_left _ _))
    ((norm_ofRealVec_le x.2).trans (le_max_right _ _))

/-- The product norm of `Dynamics.toRealPhase z` is at most $\sqrt{|\iota|} \|z\|$. -/
lemma norm_toRealPhase_le [Fintype ι] (z : (ι → ℂ) × (ι → ℂ)) :
    ‖toRealPhase z‖ ≤ Real.sqrt (Fintype.card ι) * ‖z‖ := by
  refine max_le ?_ ?_
  · exact (norm_toRealVec_le z.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _))
  · exact (norm_toRealVec_le z.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))

/-- `Dynamics.ofRealVecN` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def ofRealVecCLMN [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] (ι → ℂ) :=
  LinearMap.mkContinuous
    { toFun := ofRealVecN
      map_add' := ofRealVecN_add
      map_smul' := ofRealVecN_smul }
    1 (fun x ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_ofRealVec_le x)

/-- `Dynamics.toRealVec` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def toRealVecCLM [Fintype ι] :
    (ι → ℂ) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := toRealVec
      map_add' := toRealVec_add
      map_smul' := toRealVec_smul }
    (Real.sqrt (Fintype.card ι)) norm_toRealVec_le

/-- `Dynamics.ofRealPhase` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def ofRealPhaseCLM [Fintype ι] :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] (ι → ℂ) × (ι → ℂ) :=
  ofRealVecCLMN.prodMap ofRealVecCLMN

/-- `Dynamics.toRealPhase` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def toRealPhaseCLM [Fintype ι] :
    (ι → ℂ) × (ι → ℂ) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  toRealVecCLM.prodMap toRealVecCLM

@[simp] lemma ofRealVecCLMN_apply [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ofRealVecCLMN x = ofRealVecN x := rfl

@[simp] lemma toRealVecCLM_apply [Fintype ι] (z : ι → ℂ) :
    toRealVecCLM z = toRealVec z := rfl

@[simp] lemma ofRealPhaseCLM_apply [Fintype ι] (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ofRealPhaseCLM x = ofRealPhase x := rfl

@[simp] lemma toRealPhaseCLM_apply [Fintype ι] (z : (ι → ℂ) × (ι → ℂ)) :
    toRealPhaseCLM z = toRealPhase z := rfl

lemma continuous_ofRealVec [Finite ι] : Continuous (ofRealVecN (ι := ι)) := by
  cases nonempty_fintype ι
  exact ofRealVecCLMN.continuous

lemma continuous_toRealVec [Finite ι] : Continuous (toRealVec (ι := ι)) := by
  cases nonempty_fintype ι
  exact toRealVecCLM.continuous

lemma continuous_ofRealPhase [Finite ι] : Continuous (ofRealPhase (ι := ι)) :=
  (continuous_ofRealVec.comp continuous_fst).prodMk (continuous_ofRealVec.comp continuous_snd)

lemma continuous_toRealPhase [Finite ι] : Continuous (toRealPhase (ι := ι)) :=
  (continuous_toRealVec.comp continuous_fst).prodMk (continuous_toRealVec.comp continuous_snd)

end RealComplexCoords

section ComplexDomains

variable {ι : Type*}

/-- Complex angle strip
$\{\theta \in \mathbb{C}^\iota : \forall i, |\mathrm{Im}\,\theta_i| < s\}$. -/
def angleStrip (s : ℝ) : Set (ι → ℂ) :=
  {θ : ι → ℂ | ∀ i : ι, |(θ i).im| < s}

/-- Complex thickened action neighborhood
$\bigcup_{I \in G} B_{\ell^\infty}(\mathrm{ofRealVecN}\, I, r)$. -/
noncomputable def actionThick [Fintype ι] (G : Set (EuclideanSpace ℝ ι)) (r : ℝ) : Set (ι → ℂ) :=
  ⋃ I ∈ G, Metric.ball (ofRealVecN I) r

/-- Complex action-angle phase domain `angleStrip s ×ˢ actionThick G r`. -/
noncomputable def complexDom [Fintype ι] (G : Set (EuclideanSpace ℝ ι)) (r s : ℝ) :
    Set ((ι → ℂ) × (ι → ℂ)) :=
  angleStrip s ×ˢ actionThick G r

@[simp] lemma mem_angleStrip_iff {s : ℝ} {θ : ι → ℂ} :
    θ ∈ angleStrip s ↔ ∀ i : ι, |(θ i).im| < s := Iff.rfl

@[simp] lemma mem_actionThick_iff [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {I : ι → ℂ} :
    I ∈ actionThick G r ↔ ∃ I₀ ∈ G, I ∈ Metric.ball (ofRealVecN I₀) r := by
  simp [actionThick]

@[simp] lemma mem_complexDom_iff [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ}
    {z : (ι → ℂ) × (ι → ℂ)} :
    z ∈ complexDom G r s ↔ z.1 ∈ angleStrip s ∧ z.2 ∈ actionThick G r := Iff.rfl

lemma actionThick_eq_thickening [Fintype ι] (G : Set (EuclideanSpace ℝ ι)) (r : ℝ) :
    actionThick G r = Metric.thickening r (ofRealVecN '' G) := by
  ext z
  simp only [mem_actionThick_iff, Metric.mem_thickening_iff, Set.mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨I₀, hI₀, hz⟩
    exact ⟨ofRealVecN I₀, ⟨I₀, hI₀, rfl⟩, hz⟩
  · rintro ⟨_, ⟨I₀, hI₀, rfl⟩, hz⟩
    exact ⟨I₀, hI₀, hz⟩

lemma isOpen_angleStrip [Finite ι] (s : ℝ) : IsOpen (angleStrip (ι := ι) s) := by
  have heq : angleStrip (ι := ι) s =
      ⋂ i : ι, (fun θ : ι → ℂ ↦ |(θ i).im|) ⁻¹' Set.Iio s := by
    ext θ; simp [angleStrip]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage ?_
  exact continuous_abs.comp (Complex.continuous_im.comp (continuous_apply i))

lemma convex_angleStrip (s : ℝ) : Convex ℝ (angleStrip (ι := ι) s) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have htri : |a * (θ₁ i).im + b * (θ₂ i).im| ≤ a * |(θ₁ i).im| + b * |(θ₂ i).im| := by
    calc
      |a * (θ₁ i).im + b * (θ₂ i).im| ≤ |a * (θ₁ i).im| + |b * (θ₂ i).im| := abs_add_le _ _
      _ = a * |(θ₁ i).im| + b * |(θ₂ i).im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hstrict : a * |(θ₁ i).im| + b * |(θ₂ i).im| < s := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using h₂ i
    · have h1' : a * |(θ₁ i).im| < a * s := mul_lt_mul_of_pos_left (h₁ i) ha'
      have h2' : b * |(θ₂ i).im| ≤ b * s := mul_le_mul_of_nonneg_left (h₂ i).le hb
      have hs : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
      linarith
  exact lt_of_le_of_lt htri hstrict

lemma isOpen_actionThick [Fintype ι] (G : Set (EuclideanSpace ℝ ι)) (r : ℝ) :
    IsOpen (actionThick G r) := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

lemma isOpen_complexDom [Fintype ι] (G : Set (EuclideanSpace ℝ ι)) (r s : ℝ) :
    IsOpen (complexDom G r s) := (isOpen_angleStrip s).prod (isOpen_actionThick G r)

lemma angleStrip_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    angleStrip (ι := ι) s₁ ⊆ angleStrip s₂ :=
  fun _ hθ i ↦ (hθ i).trans_le h

lemma actionThick_mono [Fintype ι] {G₁ G₂ : Set (EuclideanSpace ℝ ι)} {r₁ r₂ : ℝ}
    (hG : G₁ ⊆ G₂) (hr : r₁ ≤ r₂) :
    actionThick G₁ r₁ ⊆ actionThick G₂ r₂ := by
  intro I hI
  obtain ⟨I₀, hI₀, hball⟩ := mem_actionThick_iff.mp hI
  exact mem_actionThick_iff.mpr ⟨I₀, hG hI₀, Metric.ball_subset_ball hr hball⟩

lemma complexDom_mono [Fintype ι] {G₁ G₂ : Set (EuclideanSpace ℝ ι)} {r₁ r₂ s₁ s₂ : ℝ}
    (hG : G₁ ⊆ G₂) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    complexDom G₁ r₁ s₁ ⊆ complexDom G₂ r₂ s₂ :=
  Set.prod_mono (angleStrip_mono hs) (actionThick_mono hG hr)

lemma star_mem_angleStrip_iff {s : ℝ} {θ : ι → ℂ} :
    star θ ∈ angleStrip s ↔ θ ∈ angleStrip s := by simp [angleStrip]

lemma star_mem_actionThick_iff [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {r : ℝ}
    {I : ι → ℂ} :
    star I ∈ actionThick G r ↔ I ∈ actionThick G r := by
  simp only [mem_actionThick_iff]
  exact exists_congr fun I₀ ↦ and_congr_right fun _ ↦ Complex.pi_star_mem_ball_iff

lemma star_mem_complexDom_iff [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ}
    {z : (ι → ℂ) × (ι → ℂ)} :
    star z ∈ complexDom G r s ↔ z ∈ complexDom G r s := by
  simp only [mem_complexDom_iff, Prod.fst_star, Prod.snd_star, star_mem_angleStrip_iff,
    star_mem_actionThick_iff]

lemma add_twoPiLatticeC_mem_angleStrip_iff {s : ℝ} {θ : ι → ℂ} (k : ι → ℤ) :
    θ + twoPiLatticeC k ∈ angleStrip s ↔ θ ∈ angleStrip s := by simp [angleStrip]

lemma ofRealVec_mem_angleStrip (θ : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    ofRealVecN θ ∈ angleStrip s := fun i ↦ by simpa using hs

lemma ofRealVec_mem_actionThick [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {I : EuclideanSpace ℝ ι} (hI : I ∈ G) {r : ℝ} (hr : 0 < r) :
    ofRealVecN I ∈ actionThick G r :=
  mem_actionThick_iff.mpr ⟨I, hI, Metric.mem_ball_self hr⟩

lemma ofRealPhase_mem_complexDom [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {θ I : EuclideanSpace ℝ ι} (hI : I ∈ G) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ofRealPhase (θ, I) ∈ complexDom G r s :=
  ⟨ofRealVec_mem_angleStrip θ hs, ofRealVec_mem_actionThick hI hr⟩

lemma ball_subset_angleStrip [Fintype ι] {θ : ι → ℂ} {s δs : ℝ}
    (hθ : θ ∈ angleStrip (s - δs)) :
    Metric.ball θ δs ⊆ angleStrip s := by
  intro w hw i
  have hdist : ‖w - θ‖ < δs := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have him : |(w i).im - (θ i).im| < δs := by
    calc
      |(w i).im - (θ i).im| = |((w - θ) i).im| := by simp
      _ ≤ ‖(w - θ) i‖ := Complex.abs_im_le_norm _
      _ ≤ ‖w - θ‖ := norm_le_pi_norm (w - θ) i
      _ < δs := hdist
  have htri : |(w i).im| ≤ |(θ i).im| + |(w i).im - (θ i).im| := by
    have := abs_add_le (θ i).im ((w i).im - (θ i).im)
    simpa [add_sub_cancel] using this
  linarith [hθ i]

lemma closedBall_subset_angleStrip [Fintype ι] {θ : ι → ℂ} {s δs : ℝ}
    (hθ : θ ∈ angleStrip (s - δs)) :
    Metric.closedBall θ δs ⊆ angleStrip s := by
  intro w hw i
  have hdist : ‖w - θ‖ ≤ δs := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have him : |(w i).im - (θ i).im| ≤ δs := by
    calc
      |(w i).im - (θ i).im| = |((w - θ) i).im| := by simp
      _ ≤ ‖(w - θ) i‖ := Complex.abs_im_le_norm _
      _ ≤ ‖w - θ‖ := norm_le_pi_norm (w - θ) i
      _ ≤ δs := hdist
  have htri : |(w i).im| ≤ |(θ i).im| + |(w i).im - (θ i).im| := by
    have := abs_add_le (θ i).im ((w i).im - (θ i).im)
    simpa [add_sub_cancel] using this
  linarith [hθ i]

lemma ball_subset_actionThick [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {I : ι → ℂ} {r δr : ℝ}
    (hI : I ∈ actionThick G (r - δr)) :
    Metric.ball I δr ⊆ actionThick G r := by
  obtain ⟨I₀, hI₀, hball⟩ := mem_actionThick_iff.mp hI
  intro w hw
  refine mem_actionThick_iff.mpr ⟨I₀, hI₀, ?_⟩
  rw [Metric.mem_ball] at hball hw ⊢
  linarith [dist_triangle w I (ofRealVecN I₀)]

lemma closedBall_subset_actionThick [Fintype ι] {G : Set (EuclideanSpace ℝ ι)} {I : ι → ℂ}
    {r δr : ℝ} (hI : I ∈ actionThick G (r - δr)) :
    Metric.closedBall I δr ⊆ actionThick G r := by
  obtain ⟨I₀, hI₀, hball⟩ := mem_actionThick_iff.mp hI
  intro w hw
  refine mem_actionThick_iff.mpr ⟨I₀, hI₀, ?_⟩
  rw [Metric.mem_ball] at hball ⊢
  rw [Metric.mem_closedBall] at hw
  linarith [dist_triangle w I (ofRealVecN I₀)]

lemma prod_ball_subset_complexDom [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {z : (ι → ℂ) × (ι → ℂ)} {r s δr δs : ℝ}
    (hz : z ∈ complexDom G (r - δr) (s - δs)) :
    Metric.ball z.1 δs ×ˢ Metric.ball z.2 δr ⊆ complexDom G r s :=
  Set.prod_mono (ball_subset_angleStrip hz.1) (ball_subset_actionThick hz.2)

lemma ball_subset_complexDom [Fintype ι] {G : Set (EuclideanSpace ℝ ι)}
    {z : (ι → ℂ) × (ι → ℂ)} {r s δ : ℝ}
    (hz : z ∈ complexDom G (r - δ) (s - δ)) :
    Metric.ball z δ ⊆ complexDom G r s := by
  intro w hw
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw
  exact ⟨ball_subset_angleStrip hz.1 hw.1, ball_subset_actionThick hz.2 hw.2⟩

lemma ofRealVec_mem_actionThick_of_mem_thickening [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Metric.thickening r G) :
    ofRealVecN x ∈ actionThick G r := by
  obtain ⟨I₀, hI₀, hdist⟩ := Metric.mem_thickening_iff.mp hx
  refine mem_actionThick_iff.mpr ⟨I₀, hI₀, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← ofRealVecN_sub]
  exact (norm_ofRealVec_le (x - I₀)).trans_lt (by simpa [dist_eq_norm] using hdist)

lemma actionThick_thickening_subset [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {ρ r : ℝ} :
    actionThick (Metric.thickening ρ G) r ⊆ actionThick G (r + ρ) := by
  intro I hI
  obtain ⟨y, hy, hIy⟩ := mem_actionThick_iff.mp hI
  obtain ⟨I₀, hI₀, hyI₀⟩ := Metric.mem_thickening_iff.mp hy
  refine mem_actionThick_iff.mpr ⟨I₀, hI₀, ?_⟩
  have h1 : dist (ofRealVecN y) (ofRealVecN I₀) < ρ := by
    rw [dist_eq_norm, ← ofRealVecN_sub]
    exact (norm_ofRealVec_le (y - I₀)).trans_lt (by simpa [dist_eq_norm] using hyI₀)
  rw [Metric.mem_ball] at hIy ⊢
  linarith [dist_triangle I (ofRealVecN y) (ofRealVecN I₀)]

lemma toRealVec_mem_cthickening_of_mem_actionThick [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r : ℝ} {I : ι → ℂ}
    (hI : I ∈ actionThick G r) :
    toRealVec I ∈ Metric.cthickening (Real.sqrt (Fintype.card ι) * r) G := by
  obtain ⟨I₀, hI₀, hball⟩ := mem_actionThick_iff.mp hI
  have hdist : dist (toRealVec I) I₀ ≤ Real.sqrt (Fintype.card ι) * r := by
    rw [dist_eq_norm, ← toRealVec_ofRealVec I₀, ← toRealVec_sub]
    have hlt : ‖I - ofRealVecN I₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    exact (norm_toRealVec_le _).trans
      (mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _))
  exact Metric.closedBall_subset_cthickening hI₀ _ hdist

end ComplexDomains

section ComplexCalculus

variable {ι : Type*}

/-- Complex $2\pi$-periodicity in the angle variable on a domain $S$. -/
def IsTwoPiPeriodicC {E : Type*} (F : (ι → ℂ) × (ι → ℂ) → E)
    (S : Set ((ι → ℂ) × (ι → ℂ))) : Prop :=
  ∀ z ∈ S, ∀ k : ι → ℤ, F (z.1 + twoPiLatticeC k, z.2) = F z

/-- Complex conjugation symmetry (reality on real points) on a domain $S$. -/
def IsRealSymmC {E : Type*} [Star E] (F : (ι → ℂ) × (ι → ℂ) → E)
    (S : Set ((ι → ℂ) × (ι → ℂ))) : Prop :=
  ∀ z ∈ S, F (star z) = star (F z)

/-- Partial complex derivative $\partial_{\theta_j} F(z)$. -/
noncomputable def partialTheta (F : (ι → ℂ) × (ι → ℂ) → ℂ) (j : ι)
    (z : (ι → ℂ) × (ι → ℂ)) : ℂ :=
  fderiv ℂ F z (stdBasisC j, 0)

/-- Partial complex derivative $\partial_{I_j} F(z)$. -/
noncomputable def partialI (F : (ι → ℂ) × (ι → ℂ) → ℂ) (j : ι)
    (z : (ι → ℂ) × (ι → ℂ)) : ℂ :=
  fderiv ℂ F z (0, stdBasisC j)

/-- Complex Poisson bracket $\{F, G\} = \sum_j (\partial_{\theta_j} F\,\partial_{I_j} G -
\partial_{I_j} F\,\partial_{\theta_j} G)$. -/
noncomputable def complexPoisson [Fintype ι] (F G : (ι → ℂ) × (ι → ℂ) → ℂ)
    (z : (ι → ℂ) × (ι → ℂ)) : ℂ :=
  ∑ j : ι, (partialTheta F j z * partialI G j z - partialI F j z * partialTheta G j z)

/-- Complex Hamiltonian vector field $X_\chi = (\partial_I \chi, -\partial_\theta \chi)$,
matching `TauCeti.stdSymplecticForm.hamiltonianVectorField` at real points. -/
noncomputable def complexHamVF (χ : (ι → ℂ) × (ι → ℂ) → ℂ)
    (z : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (fun j ↦ partialI χ j z, fun j ↦ -partialTheta χ j z)

lemma partialTheta_def (F : (ι → ℂ) × (ι → ℂ) → ℂ) (j : ι) (z : (ι → ℂ) × (ι → ℂ)) :
    partialTheta F j z = fderiv ℂ F z (stdBasisC j, 0) := rfl

lemma partialI_def (F : (ι → ℂ) × (ι → ℂ) → ℂ) (j : ι) (z : (ι → ℂ) × (ι → ℂ)) :
    partialI F j z = fderiv ℂ F z (0, stdBasisC j) := rfl

lemma complexPoisson_def [Fintype ι] (F G : (ι → ℂ) × (ι → ℂ) → ℂ) (z : (ι → ℂ) × (ι → ℂ)) :
    complexPoisson F G z =
      ∑ j : ι, (partialTheta F j z * partialI G j z - partialI F j z * partialTheta G j z) := rfl

lemma complexHamVF_def (χ : (ι → ℂ) × (ι → ℂ) → ℂ) (z : (ι → ℂ) × (ι → ℂ)) :
    complexHamVF χ z = (fun j ↦ partialI χ j z, fun j ↦ -partialTheta χ j z) := rfl

lemma IsTwoPiPeriodicC.mono {E : Type*} {F : (ι → ℂ) × (ι → ℂ) → E}
    {S₁ S₂ : Set ((ι → ℂ) × (ι → ℂ))} (h : IsTwoPiPeriodicC F S₂) (hsub : S₁ ⊆ S₂) :
    IsTwoPiPeriodicC F S₁ := fun z hz k ↦ h z (hsub hz) k

lemma IsRealSymmC.mono {E : Type*} [Star E] {F : (ι → ℂ) × (ι → ℂ) → E}
    {S₁ S₂ : Set ((ι → ℂ) × (ι → ℂ))} (h : IsRealSymmC F S₂) (hsub : S₁ ⊆ S₂) :
    IsRealSymmC F S₁ := fun z hz ↦ h z (hsub hz)

lemma fderiv_apply_eq_sum_partials [Fintype ι] (F : (ι → ℂ) × (ι → ℂ) → ℂ)
    (z : (ι → ℂ) × (ι → ℂ)) (u v : ι → ℂ) :
    fderiv ℂ F z (u, v) =
      ∑ j : ι, u j * partialTheta F j z + ∑ j : ι, v j * partialI F j z :=
  clm_apply_eq_sum_partials (fderiv ℂ F z) u v

lemma fderiv_complexHamVF_eq_complexPoisson [Fintype ι] (F χ : (ι → ℂ) × (ι → ℂ) → ℂ)
    (z : (ι → ℂ) × (ι → ℂ)) :
    fderiv ℂ F z (complexHamVF χ z) = complexPoisson F χ z := by
  rw [complexHamVF, fderiv_apply_eq_sum_partials, complexPoisson, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma hasDerivAt_comp_complexHamVF [Fintype ι] {F χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    {γ : ℝ → (ι → ℂ) × (ι → ℂ)} {t : ℝ}
    (hF : DifferentiableAt ℂ F (γ t))
    (hγ : HasDerivAt γ (complexHamVF χ (γ t)) t) :
    HasDerivAt (fun s ↦ F (γ s)) (complexPoisson F χ (γ t)) t := by
  have h1 : HasDerivAt (fun s ↦ F (γ s)) (fderiv ℂ F (γ t) (complexHamVF χ (γ t))) t :=
    (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  rwa [fderiv_complexHamVF_eq_complexPoisson] at h1

lemma differentiableOn_fderiv_of_differentiableOn [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) :
    DifferentiableOn ℂ (fderiv ℂ F) W := by
  cases nonempty_fintype ι
  have hC2 : ContDiffOn ℂ 2 F W := hF.contDiffOn_of_finiteDimensional hW
  have hC1 : ContDiffOn ℂ 1 (fderiv ℂ F) W := hC2.fderiv_of_isOpen hW (by norm_num)
  exact hC1.differentiableOn one_ne_zero

lemma differentiableOn_partialTheta [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (j : ι) :
    DifferentiableOn ℂ (partialTheta F j) W := by
  cases nonempty_fintype ι
  exact (ContinuousLinearMap.apply ℂ ℂ
    (stdBasisC j, (0 : ι → ℂ))).differentiable.comp_differentiableOn
    (differentiableOn_fderiv_of_differentiableOn hW hF)

lemma differentiableOn_partialI [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (j : ι) :
    DifferentiableOn ℂ (partialI F j) W := by
  cases nonempty_fintype ι
  exact (ContinuousLinearMap.apply ℂ ℂ
    ((0 : ι → ℂ), stdBasisC j)).differentiable.comp_differentiableOn
    (differentiableOn_fderiv_of_differentiableOn hW hF)

lemma differentiableOn_complexPoisson [Fintype ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F G : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) :
    DifferentiableOn ℂ (complexPoisson F G) W := by
  refine DifferentiableOn.fun_sum fun j _ ↦ ?_
  exact ((differentiableOn_partialTheta hW hF j).mul (differentiableOn_partialI hW hG j)).sub
    ((differentiableOn_partialI hW hF j).mul (differentiableOn_partialTheta hW hG j))

lemma differentiableOn_complexHamVF [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hχ : DifferentiableOn ℂ χ W) :
    DifferentiableOn ℂ (complexHamVF χ) W := by
  cases nonempty_fintype ι
  refine DifferentiableOn.prodMk ?_ ?_
  · exact differentiableOn_pi.mpr fun j ↦ differentiableOn_partialI hW hχ j
  · exact differentiableOn_pi.mpr fun j ↦ (differentiableOn_partialTheta hW hχ j).neg

private lemma fderiv_apply_eq_of_real_line [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W)
    {z : (ι → ℂ) × (ι → ℂ)} (hz : z ∈ W) (v : (ι → ℂ) × (ι → ℂ)) :
    HasDerivAt (fun t : ℝ ↦ F (z + t • v)) (fderiv ℂ F z v) 0 := by
  cases nonempty_fintype ι
  let L : ℝ →L[ℝ] ((ι → ℂ) × (ι → ℂ)) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hline : HasFDerivAt (fun t : ℝ ↦ z + t • v) L 0 :=
    (hasFDerivAt_const_add_iff z).mpr (L.hasFDerivAt (x := (0 : ℝ)))
  have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hW.mem_nhds hz)
  have hFz' : HasFDerivAt F ((fderiv ℂ F z).restrictScalars ℝ) (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hFz.hasFDerivAt.restrictScalars ℝ
  have hret := (hFz'.comp 0 hline).hasDerivAt
  refine (hret.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · exact congrArg F (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
  · simp [L]

lemma isTwoPiPeriodicC_fderiv_apply [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W)
    (hWper : ∀ z ∈ W, ∀ k : ι → ℤ, (z.1 + twoPiLatticeC k, z.2) ∈ W)
    (hF : DifferentiableOn ℂ F W) (hFper : IsTwoPiPeriodicC F W)
    (v : (ι → ℂ) × (ι → ℂ)) :
    IsTwoPiPeriodicC (fun z ↦ fderiv ℂ F z v) W := by
  intro z hz k
  let z' : (ι → ℂ) × (ι → ℂ) := (z.1 + twoPiLatticeC k, z.2)
  have hz' : z' ∈ W := hWper z hz k
  have hd1 := fderiv_apply_eq_of_real_line hW hF hz v
  have hd2 := fderiv_apply_eq_of_real_line hW hF hz' v
  have hev : (fun t : ℝ ↦ F (z' + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ F (z + t • v)) := by
    have hcont : Continuous (fun t : ℝ ↦ z + t • v) := by fun_prop
    have hnhds : (fun t : ℝ ↦ z + t • v) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hz)
    filter_upwards [hnhds] with t ht
    have heq : z' + t • v = ((z + t • v).1 + twoPiLatticeC k, (z + t • v).2) := by
      ext i <;> simp [z', add_right_comm]
    rw [heq, hFper _ ht k]
  exact hd2.unique (hd1.congr_of_eventuallyEq hev)

lemma isRealSymmC_fderiv_apply [Finite ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hW : IsOpen W) (hWstar : ∀ z, star z ∈ W ↔ z ∈ W)
    (hF : DifferentiableOn ℂ F W) (hFstar : IsRealSymmC F W)
    {v : (ι → ℂ) × (ι → ℂ)} (hv : star v = v) :
    IsRealSymmC (fun z ↦ fderiv ℂ F z v) W := by
  intro z hz
  have hz' : star z ∈ W := (hWstar z).mpr hz
  have hd1 := fderiv_apply_eq_of_real_line hW hF hz v
  have hd2 := fderiv_apply_eq_of_real_line hW hF hz' v
  have hd1_star : HasDerivAt (fun t : ℝ ↦ star (F (z + t • v)))
      (star (fderiv ℂ F z v)) 0 :=
    hd1.star
  have hev : (fun t : ℝ ↦ F (star z + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ star (F (z + t • v))) := by
    have hcont : Continuous (fun t : ℝ ↦ z + t • v) := by fun_prop
    have hnhds : (fun t : ℝ ↦ z + t • v) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hz)
    filter_upwards [hnhds] with t ht
    have heq : star z + t • v = star (z + t • v) := by
      simp [star_add, star_smul, hv]
    rw [heq, hFstar _ ht]
  exact hd2.unique (hd1_star.congr_of_eventuallyEq hev)

lemma isTwoPiPeriodicC_partialTheta [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hFper : IsTwoPiPeriodicC F (complexDom G r s)) (j : ι) :
    IsTwoPiPeriodicC (partialTheta F j) (complexDom G r s) :=
  isTwoPiPeriodicC_fderiv_apply (isOpen_complexDom G r s)
    (fun _ hz k ↦ ⟨(add_twoPiLatticeC_mem_angleStrip_iff k).mpr hz.1, hz.2⟩) hF hFper _

lemma isTwoPiPeriodicC_partialI [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hFper : IsTwoPiPeriodicC F (complexDom G r s)) (j : ι) :
    IsTwoPiPeriodicC (partialI F j) (complexDom G r s) :=
  isTwoPiPeriodicC_fderiv_apply (isOpen_complexDom G r s)
    (fun _ hz k ↦ ⟨(add_twoPiLatticeC_mem_angleStrip_iff k).mpr hz.1, hz.2⟩) hF hFper _

lemma isRealSymmC_partialTheta [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hFstar : IsRealSymmC F (complexDom G r s)) (j : ι) :
    IsRealSymmC (partialTheta F j) (complexDom G r s) :=
  isRealSymmC_fderiv_apply (isOpen_complexDom G r s) (fun _ ↦ star_mem_complexDom_iff) hF hFstar
    (Prod.ext (star_stdBasisC j) (star_zero _))

lemma isRealSymmC_partialI [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hFstar : IsRealSymmC F (complexDom G r s)) (j : ι) :
    IsRealSymmC (partialI F j) (complexDom G r s) :=
  isRealSymmC_fderiv_apply (isOpen_complexDom G r s) (fun _ ↦ star_mem_complexDom_iff) hF hFstar
    (Prod.ext (star_zero _) (star_stdBasisC j))

lemma isTwoPiPeriodicC_complexPoisson [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {F H : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hH : DifferentiableOn ℂ H (complexDom G r s))
    (hFper : IsTwoPiPeriodicC F (complexDom G r s))
    (hHper : IsTwoPiPeriodicC H (complexDom G r s)) :
    IsTwoPiPeriodicC (complexPoisson F H) (complexDom G r s) := by
  intro z hz k
  simp only [complexPoisson]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [isTwoPiPeriodicC_partialTheta hF hFper j z hz k,
    isTwoPiPeriodicC_partialI hH hHper j z hz k,
    isTwoPiPeriodicC_partialI hF hFper j z hz k,
    isTwoPiPeriodicC_partialTheta hH hHper j z hz k]

lemma isRealSymmC_complexPoisson [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {F H : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hH : DifferentiableOn ℂ H (complexDom G r s))
    (hFstar : IsRealSymmC F (complexDom G r s))
    (hHstar : IsRealSymmC H (complexDom G r s)) :
    IsRealSymmC (complexPoisson F H) (complexDom G r s) := by
  intro z hz
  simp only [complexPoisson, star_sum, star_sub, star_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [isRealSymmC_partialTheta hF hFstar j z hz,
    isRealSymmC_partialI hH hHstar j z hz,
    isRealSymmC_partialI hF hFstar j z hz,
    isRealSymmC_partialTheta hH hHstar j z hz]
  ring

lemma isTwoPiPeriodicC_complexHamVF [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hχper : IsTwoPiPeriodicC χ (complexDom G r s)) :
    IsTwoPiPeriodicC (complexHamVF χ) (complexDom G r s) := by
  intro z hz k
  apply Prod.ext <;> funext j
  · exact isTwoPiPeriodicC_partialI hχ hχper j z hz k
  · simp [complexHamVF, isTwoPiPeriodicC_partialTheta hχ hχper j z hz k]

lemma isRealSymmC_complexHamVF [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s : ℝ} {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hχstar : IsRealSymmC χ (complexDom G r s)) :
    IsRealSymmC (complexHamVF χ) (complexDom G r s) := by
  intro z hz
  apply Prod.ext <;> funext j
  · exact isRealSymmC_partialI hχ hχstar j z hz
  · simp [complexHamVF, isRealSymmC_partialTheta hχ hχstar j z hz]

/-- Cauchy estimate for $\partial_{\theta_j} F$ on `complexDom G r (s - δs)`. -/
theorem norm_partialTheta_le [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δs M : ℝ}
    {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖F w‖ ≤ M)
    (hδs : 0 < δs) {z : (ι → ℂ) × (ι → ℂ)}
    (hz : z ∈ complexDom G r (s - δs)) (j : ι) :
    ‖partialTheta F j z‖ ≤ 2 * M / δs := by
  let g : (ι → ℂ) → ℂ := fun θ ↦ F (θ, z.2)
  have hsub : Metric.ball z.1 δs ⊆ {θ | (θ, z.2) ∈ complexDom G r s} :=
    fun θ hθ ↦ ⟨ball_subset_angleStrip hz.1 hθ, hz.2⟩
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z.1 δs) :=
    hF.comp (differentiableOn_id.prodMk (differentiableOn_const z.2)) hsub
  have hg_bd : ∀ θ ∈ Metric.ball z.1 δs, ‖g θ‖ ≤ M := fun θ hθ ↦ hM _ (hsub hθ)
  have hcauchy : ‖fderiv ℂ g z.1‖ ≤ 2 * M / δs :=
    TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hg_diff hδs hg_bd
  have hz_mem : z ∈ complexDom G r s := complexDom_mono Subset.rfl le_rfl (by linarith) hz
  have hF_at : DifferentiableAt ℂ F z :=
    hF.differentiableAt ((isOpen_complexDom G r s).mem_nhds hz_mem)
  have hcomp : HasFDerivAt g
      ((fderiv ℂ F z).comp (ContinuousLinearMap.inl ℂ (ι → ℂ) (ι → ℂ))) z.1 :=
    hF_at.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)
  have hpeq : partialTheta F j z = fderiv ℂ g z.1 (stdBasisC j) := by
    rw [hcomp.fderiv]; rfl
  rw [hpeq]
  calc
    ‖fderiv ℂ g z.1 (stdBasisC j)‖ ≤ ‖fderiv ℂ g z.1‖ * ‖stdBasisC j‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℂ g z.1‖ := by rw [norm_stdBasisC, mul_one]
    _ ≤ 2 * M / δs := hcauchy

/-- Cauchy estimate for $\partial_{I_j} F$ on `complexDom G (r - δr) s`. -/
theorem norm_partialI_le [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr M : ℝ}
    {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖F w‖ ≤ M)
    (hδr : 0 < δr) {z : (ι → ℂ) × (ι → ℂ)}
    (hz : z ∈ complexDom G (r - δr) s) (j : ι) :
    ‖partialI F j z‖ ≤ 2 * M / δr := by
  let g : (ι → ℂ) → ℂ := fun I ↦ F (z.1, I)
  have hsub : Metric.ball z.2 δr ⊆ {I | (z.1, I) ∈ complexDom G r s} :=
    fun I hI ↦ ⟨hz.1, ball_subset_actionThick hz.2 hI⟩
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z.2 δr) :=
    hF.comp ((differentiableOn_const z.1).prodMk differentiableOn_id) hsub
  have hg_bd : ∀ I ∈ Metric.ball z.2 δr, ‖g I‖ ≤ M := fun I hI ↦ hM _ (hsub hI)
  have hcauchy : ‖fderiv ℂ g z.2‖ ≤ 2 * M / δr :=
    TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hg_diff hδr hg_bd
  have hz_mem : z ∈ complexDom G r s := complexDom_mono Subset.rfl (by linarith) le_rfl hz
  have hF_at : DifferentiableAt ℂ F z :=
    hF.differentiableAt ((isOpen_complexDom G r s).mem_nhds hz_mem)
  have hcomp : HasFDerivAt g
      ((fderiv ℂ F z).comp (ContinuousLinearMap.inr ℂ (ι → ℂ) (ι → ℂ))) z.2 :=
    hF_at.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hpeq : partialI F j z = fderiv ℂ g z.2 (stdBasisC j) := by
    rw [hcomp.fderiv]; rfl
  rw [hpeq]
  calc
    ‖fderiv ℂ g z.2 (stdBasisC j)‖ ≤ ‖fderiv ℂ g z.2‖ * ‖stdBasisC j‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℂ g z.2‖ := by rw [norm_stdBasisC, mul_one]
    _ ≤ 2 * M / δr := hcauchy

/-- Cauchy estimate for the complex Poisson bracket $\{F_1, F_2\}$. -/
theorem norm_complexPoisson_le [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M₁ M₂ : ℝ}
    {F₁ F₂ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (complexDom G r s))
    (hF₂ : DifferentiableOn ℂ F₂ (complexDom G r s))
    (hM₁ : ∀ w ∈ complexDom G r s, ‖F₁ w‖ ≤ M₁)
    (hM₂ : ∀ w ∈ complexDom G r s, ‖F₂ w‖ ≤ M₂)
    (hM₁_nn : 0 ≤ M₁)
    (hδr : 0 < δr) (hδs : 0 < δs)
    {z : (ι → ℂ) × (ι → ℂ)}
    (hz : z ∈ complexDom G (r - δr) (s - δs)) :
    ‖complexPoisson F₁ F₂ z‖ ≤ 8 * (Fintype.card ι : ℝ) * M₁ * M₂ / (δr * δs) := by
  have hz_r : z ∈ complexDom G (r - δr) s :=
    complexDom_mono Subset.rfl le_rfl (by linarith) hz
  have hz_s : z ∈ complexDom G r (s - δs) :=
    complexDom_mono Subset.rfl (by linarith) le_rfl hz
  calc
    ‖complexPoisson F₁ F₂ z‖
        ≤ ∑ j : ι, ‖partialTheta F₁ j z * partialI F₂ j z -
            partialI F₁ j z * partialTheta F₂ j z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ι, (8 * M₁ * M₂ / (δr * δs)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := norm_partialTheta_le hF₁ hM₁ hδs hz_s j
      have h2 := norm_partialI_le hF₂ hM₂ hδr hz_r j
      have h3 := norm_partialI_le hF₁ hM₁ hδr hz_r j
      have h4 := norm_partialTheta_le hF₂ hM₂ hδs hz_s j
      have hp1 : ‖partialTheta F₁ j z * partialI F₂ j z‖ ≤ (2 * M₁ / δs) * (2 * M₂ / δr) := by
        rw [norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hp2 : ‖partialI F₁ j z * partialTheta F₂ j z‖ ≤ (2 * M₁ / δr) * (2 * M₂ / δs) := by
        rw [norm_mul]
        exact mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      calc
        ‖partialTheta F₁ j z * partialI F₂ j z - partialI F₁ j z * partialTheta F₂ j z‖
            ≤ ‖partialTheta F₁ j z * partialI F₂ j z‖ +
              ‖partialI F₁ j z * partialTheta F₂ j z‖ := norm_sub_le _ _
        _ ≤ (2 * M₁ / δs) * (2 * M₂ / δr) + (2 * M₁ / δr) * (2 * M₂ / δs) := add_le_add hp1 hp2
        _ = 8 * M₁ * M₂ / (δr * δs) := by field_simp; ring
    _ = 8 * (Fintype.card ι : ℝ) * M₁ * M₂ / (δr * δs) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- At a real point $x_0$, the complex Hamiltonian vector field of a conjugation-symmetric
holomorphic extension agrees with `TauCeti.stdSymplecticForm.hamiltonianVectorField` of its real
restriction. -/
theorem hamiltonianVectorField_eq_toRealPhase_complexHamVF [Fintype ι]
    {W : Set ((ι → ℂ) × (ι → ℂ))} {H : (ι → ℂ) × (ι → ℂ) → ℂ}
    {H_real : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hW : IsOpen W) (hWstar : ∀ z, star z ∈ W ↔ z ∈ W)
    (hH : DifferentiableOn ℂ H W) (hHstar : IsRealSymmC H W)
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : ofRealPhase x₀ ∈ W)
    (heq : ∀ᶠ x in 𝓝 x₀, H (ofRealPhase x) = (H_real x : ℂ)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H_real x₀ =
      toRealPhase (complexHamVF H (ofRealPhase x₀)) ∧
    ofRealPhase
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H_real x₀) =
      complexHamVF H (ofRealPhase x₀) := by
  let a : EuclideanSpace ℝ ι := toRealVec (fun j ↦ partialTheta H j (ofRealPhase x₀))
  let b : EuclideanSpace ℝ ι := toRealVec (fun j ↦ partialI H j (ofRealPhase x₀))
  have ha_im : ∀ j, (partialTheta H j (ofRealPhase x₀)).im = 0 := fun j ↦ by
    have hv : star (stdBasisC j, (0 : ι → ℂ)) = (stdBasisC j, (0 : ι → ℂ)) :=
      Prod.ext (star_stdBasisC j) (star_zero _)
    have hs := isRealSymmC_fderiv_apply hW hWstar hH hHstar hv (ofRealPhase x₀) hx₀
    rw [star_ofRealPhase] at hs
    exact Complex.conj_eq_iff_im.mp hs.symm
  have hb_im : ∀ j, (partialI H j (ofRealPhase x₀)).im = 0 := fun j ↦ by
    have hv : star ((0 : ι → ℂ), stdBasisC j) = ((0 : ι → ℂ), stdBasisC j) :=
      Prod.ext (star_zero _) (star_stdBasisC j)
    have hs := isRealSymmC_fderiv_apply hW hWstar hH hHstar hv (ofRealPhase x₀) hx₀
    rw [star_ofRealPhase] at hs
    exact Complex.conj_eq_iff_im.mp hs.symm
  have ha_eq : ∀ j, ((a.ofLp j : ℝ) : ℂ) = partialTheta H j (ofRealPhase x₀) := fun j ↦
    Complex.ext rfl (by simp [ha_im j])
  have hb_eq : ∀ j, ((b.ofLp j : ℝ) : ℂ) = partialI H j (ofRealPhase x₀) := fun j ↦
    Complex.ext rfl (by simp [hb_im j])
  have hH_at : DifferentiableAt ℂ H (ofRealPhase x₀) :=
    hH.differentiableAt (hW.mem_nhds hx₀)
  have hcomp : HasFDerivAt (fun x ↦ (H (ofRealPhase x)).re)
      (Complex.reCLM.comp ((fderiv ℂ H (ofRealPhase x₀)).restrictScalars ℝ
        |>.comp ofRealPhaseCLM)) x₀ := by
    have h1 : HasFDerivAt (fun x ↦ H (ofRealPhaseCLM x))
        ((fderiv ℂ H (ofRealPhase x₀)).restrictScalars ℝ |>.comp ofRealPhaseCLM) x₀ :=
      (hH_at.hasFDerivAt.restrictScalars ℝ).comp x₀ ofRealPhaseCLM.hasFDerivAt
    exact Complex.reCLM.hasFDerivAt.comp x₀ h1
  have hreal_ev : H_real =ᶠ[𝓝 x₀] (fun x ↦ (H (ofRealPhase x)).re) := by
    filter_upwards [heq] with x hx
    rw [hx, Complex.ofReal_re]
  have hfd_real : HasFDerivAt H_real ((innerSL ℝ a).coprod (innerSL ℝ b)) x₀ := by
    refine (hcomp.congr_of_eventuallyEq hreal_ev).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ofRealPhaseCLM_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coprod_apply, innerSL_apply_apply]
    change (fderiv ℂ H (ofRealPhase x₀) (ofRealVecN u, ofRealVecN v)).re =
      ⟪a, u⟫_ℝ + ⟪b, v⟫_ℝ
    rw [fderiv_apply_eq_sum_partials, Complex.add_re, Complex.re_sum, Complex.re_sum,
      PiLp.inner_apply, PiLp.inner_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ofRealVecN_apply, ← ha_eq j, ← Complex.ofReal_mul, Complex.ofReal_re]; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ofRealVecN_apply, ← hb_eq j, ← Complex.ofReal_mul, Complex.ofReal_re]; simp
  have hvf : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
      H_real x₀ = (b, -a) :=
    TauCeti.stdSymplecticForm_hamiltonianVectorField hfd_real
  have h1 : (b, -a) = toRealPhase (complexHamVF H (ofRealPhase x₀)) := by
    refine Prod.ext rfl ?_; ext j; simp [a, complexHamVF]
  have h2 : ofRealPhase (b, -a) = complexHamVF H (ofRealPhase x₀) := by
    apply Prod.ext <;> funext j
    · exact hb_eq j
    · simp only [ofRealPhase_snd, ofRealVecN_apply, PiLp.neg_apply, Complex.ofReal_neg, ha_eq j,
        complexHamVF]
  exact ⟨hvf.trans h1, (congrArg ofRealPhase hvf).trans h2⟩

/-- For an action-only holomorphic function `H₀ (θ, I) = h_C I` extending `h`, its partial
derivatives satisfy $\partial_{\theta_j} H_0 = 0$ and
$\partial_{I_j} H_0(\mathrm{ofRealPhase}(\theta, I)) = (\nabla h(I))_j$. -/
theorem partialI_actionOnly_eq_gradient [Fintype ι]
    {V : Set (ι → ℂ)} {h_C : (ι → ℂ) → ℂ} {h : EuclideanSpace ℝ ι → ℝ}
    (hV : IsOpen V) (hVstar : ∀ I, star I ∈ V ↔ I ∈ V)
    (hhC : DifferentiableOn ℂ h_C V) (hhCstar : ∀ I ∈ V, h_C (star I) = star (h_C I))
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : ofRealVecN I₀ ∈ V)
    (heq : ∀ᶠ I in 𝓝 I₀, h_C (ofRealVecN I) = (h I : ℂ))
    (θ : EuclideanSpace ℝ ι) (j : ι) :
    partialTheta (fun z ↦ h_C z.2) j (ofRealPhase (θ, I₀)) = 0 ∧
    partialI (fun z ↦ h_C z.2) j (ofRealPhase (θ, I₀)) = ((gradient h I₀).ofLp j : ℂ) := by
  let H₀ : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦ h_C z.2
  have hW : IsOpen ((Set.univ : Set (ι → ℂ)) ×ˢ V) := isOpen_univ.prod hV
  have hH₀ : DifferentiableOn ℂ H₀ (Set.univ ×ˢ V) :=
    hhC.comp differentiableOn_snd (fun _ hz ↦ hz.2)
  have hH₀star : IsRealSymmC H₀ (Set.univ ×ˢ V) := fun z hz ↦ hhCstar z.2 hz.2
  have hres := hamiltonianVectorField_eq_toRealPhase_complexHamVF hW
    (fun z ↦ by simp [hVstar z.2]) hH₀ hH₀star (x₀ := (θ, I₀))
    ⟨Set.mem_univ _, hI₀⟩ (by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds heq] with x hx
      exact hx)
  have hvf_real : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
      (fun x ↦ h x.2) (θ, I₀) = (gradient h I₀, 0) :=
    stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian h (θ, I₀)
  have h2 := hres.2
  rw [hvf_real] at h2
  constructor
  · have hneg : -partialTheta H₀ j (ofRealPhase (θ, I₀)) = 0 := by
      have := congrFun (congrArg Prod.snd h2).symm j
      simpa [complexHamVF] using this
    exact neg_eq_zero.mp hneg
  · have := congrFun (congrArg Prod.fst h2).symm j
    simpa [complexHamVF] using this

end ComplexCalculus

section Complexification

/-- Fundamental-domain angle shift subtracting
$2\pi \lfloor \mathrm{Re}\,\theta_i / (2\pi) \rfloor$ from each angle coordinate. -/
private noncomputable def shiftAngle {ι : Type*} (θ : ι → ℂ) : ι → ℂ :=
  fun i ↦ θ i - ((2 * Real.pi * (⌊(θ i).re / (2 * Real.pi)⌋ : ℝ) : ℝ) : ℂ)

private lemma shiftAngle_add_twoPiLatticeC {ι : Type*} (θ : ι → ℂ) (k : ι → ℤ) :
    shiftAngle (θ + twoPiLatticeC k) = shiftAngle θ := by
  funext i
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hre : ((θ + twoPiLatticeC k) i).re / (2 * Real.pi) =
      (θ i).re / (2 * Real.pi) + (k i : ℝ) := by
    simp only [Pi.add_apply, twoPiLatticeC_apply, Complex.add_re, Complex.ofReal_re]
    field_simp
  dsimp only [shiftAngle]
  rw [hre, Int.floor_add_intCast]
  simp only [Pi.add_apply, twoPiLatticeC_apply, Int.cast_add]
  push_cast
  ring

private lemma shiftAngle_star {ι : Type*} (θ : ι → ℂ) :
    shiftAngle (star θ) = star (shiftAngle θ) := by
  funext i
  simp [shiftAngle]

variable {ι : Type*} [Fintype ι]

/-- Continuous $\mathbb{C}$-linear equivalence identifying $(\iota \to \mathbb{C}) \times
(\iota \to \mathbb{C})$ with $\iota \oplus \iota \to \mathbb{C}$. -/
private noncomputable def phaseSumEquivC :
    ((ι → ℂ) × (ι → ℂ)) ≃L[ℂ] (ι ⊕ ι → ℂ) where
  toFun p := Sum.elim p.1 p.2
  invFun q := (fun i ↦ q (Sum.inl i), fun i ↦ q (Sum.inr i))
  map_add' _ _ := by funext x; cases x <;> rfl
  map_smul' _ _ := by funext x; cases x <;> rfl
  left_inv _ := rfl
  right_inv q := by funext x; cases x <;> rfl
  continuous_toFun := continuous_pi fun x ↦ by
    cases x with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
      (continuous_pi fun i ↦ continuous_apply (Sum.inr i))

/-- Continuous $\mathbb{R}$-linear equivalence identifying $\iota \oplus \iota \to \mathbb{R}$
with $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
private noncomputable def sumPhaseEquivR :
    (ι ⊕ ι → ℝ) ≃L[ℝ] (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  let e : (ι ⊕ ι → ℝ) ≃L[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun q ↦ (fun i ↦ q (Sum.inl i), fun i ↦ q (Sum.inr i))
      invFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun q ↦ by funext x; cases x <;> rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
          (continuous_pi fun i ↦ continuous_apply (Sum.inr i))
      continuous_invFun := continuous_pi fun x ↦ by
        cases x with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr i => exact (continuous_apply i).comp continuous_snd }
  e.trans ((EuclideanSpace.equiv ι ℝ).symm.prodCongr (EuclideanSpace.equiv ι ℝ).symm)

private lemma isCompact_cthickening_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) (r : ℝ) :
    IsCompact (Metric.cthickening r S) := by
  refine Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening ?_
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R + max r 0 + 1)).subset ?_
  intro x hx
  have hmem : x ∈ Metric.thickening (max r 0 + 1) S :=
    Metric.cthickening_subset_thickening' (by positivity) (by linarith [le_max_left r 0]) S hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hmem
  have hy0 : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
  rw [Metric.mem_closedBall]
  linarith [dist_triangle x y 0]

/-- Global complexification of a real-analytic action function `h` on a compact subset
$K_0 \subseteq D$. -/
theorem exists_complexification_action
    {D K₀ : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D) :
    ∃ ρ₀ M₀ : ℝ, ∃ h_C : (ι → ℂ) → ℂ,
      0 < ρ₀ ∧ 0 < M₀ ∧
      Metric.thickening ρ₀ K₀ ⊆ D ∧
      DifferentiableOn ℂ h_C (actionThick K₀ ρ₀) ∧
      (∀ I ∈ actionThick K₀ ρ₀, ‖h_C I‖ ≤ M₀) ∧
      (∀ I ∈ actionThick K₀ ρ₀, h_C (star I) = star (h_C I)) ∧
      (∀ I ∈ Metric.thickening ρ₀ K₀, h_C (ofRealVecN I) = (h I : ℂ)) := by
  let e := EuclideanSpace.equiv ι ℝ
  let U_R : Set (ι → ℝ) := e.symm ⁻¹' D
  have hU_R : IsOpen U_R := hD.preimage e.symm.continuous
  have hh_R : AnalyticOnNhd ℝ (h ∘ e.symm) U_R := fun x hx ↦
    (hh _ hx).comp (e.symm.analyticAt x)
  obtain ⟨W, hW_open, hW_real, _, h_C, hhC_an, hhC_real, hhC_star⟩ :=
    hh_R.exists_complexification hU_R
  have hK₀C_comp : IsCompact (ofRealVecN '' K₀) := hK₀.image continuous_ofRealVec
  have hK₀C_sub : ofRealVecN '' K₀ ⊆ W := by
    rintro _ ⟨I, hI, rfl⟩
    exact (hW_real (e I)).mpr (by simpa [U_R, e] using hK₀D hI)
  obtain ⟨ρ₁, hρ₁, hρ₁W⟩ := hK₀C_comp.exists_thickening_subset_open hW_open hK₀C_sub
  obtain ⟨ρ₂, hρ₂, hρ₂D⟩ := hK₀.exists_thickening_subset_open hD hK₀D
  set ρ₀ : ℝ := min (ρ₁ / 2) ρ₂
  have hρ₀ : 0 < ρ₀ := lt_min (half_pos hρ₁) hρ₂
  have hρ₀_lt : ρ₀ < ρ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁)
  have hcth_sub : Metric.cthickening ρ₀ (ofRealVecN '' K₀) ⊆ W :=
    (Metric.cthickening_subset_thickening' hρ₁ hρ₀_lt (ofRealVecN '' K₀)).trans hρ₁W
  have hcth_comp : IsCompact (Metric.cthickening ρ₀ (ofRealVecN '' K₀)) :=
    isCompact_cthickening_complex hK₀C_comp ρ₀
  obtain ⟨B, hB⟩ := hcth_comp.exists_bound_of_continuousOn
    (hhC_an.continuousOn.mono hcth_sub)
  refine ⟨ρ₀, max B 1, h_C, hρ₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (Metric.thickening_mono (min_le_right _ _) K₀).trans hρ₂D,
    ?_, ?_, fun I _ ↦ hhC_star I, ?_⟩
  · have hsub : actionThick K₀ ρ₀ ⊆ W := by
      rw [actionThick_eq_thickening]
      exact (Metric.thickening_subset_cthickening ρ₀ _).trans hcth_sub
    exact (hhC_an.mono hsub).differentiableOn
  · intro I hI
    have hI' : I ∈ Metric.cthickening ρ₀ (ofRealVecN '' K₀) := by
      rw [actionThick_eq_thickening] at hI
      exact Metric.thickening_subset_cthickening ρ₀ _ hI
    exact (hB I hI').trans (le_max_left _ _)
  · intro I hI
    have hID : I ∈ D := hρ₂D (Metric.thickening_mono (min_le_right _ _) K₀ hI)
    exact hhC_real (e I) (by simpa [U_R, e] using hID)

/-- Global $2\pi$-periodic, conjugation-symmetric complexification of a real-analytic
angle-periodic perturbation `f` on a compact subset $K_0 \subseteq D$. -/
theorem exists_complexification_periodic
    {D K₀ : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D)) :
    ∃ ρ₀ M₀ : ℝ, ∃ F : (ι → ℂ) × (ι → ℂ) → ℂ,
      0 < ρ₀ ∧ 0 < M₀ ∧
      Metric.thickening ρ₀ K₀ ⊆ D ∧
      DifferentiableOn ℂ F (complexDom K₀ ρ₀ ρ₀) ∧
      (∀ z ∈ complexDom K₀ ρ₀ ρ₀, ‖F z‖ ≤ M₀) ∧
      IsTwoPiPeriodicC F Set.univ ∧
      IsRealSymmC F Set.univ ∧
      (∀ θ : EuclideanSpace ℝ ι, ∀ I ∈ D, F (ofRealPhase (θ, I)) = (f (θ, I) : ℂ)) := by
  let U_R : Set (ι ⊕ ι → ℝ) := sumPhaseEquivR ⁻¹' (Set.univ ×ˢ D)
  have hU_R : IsOpen U_R := (isOpen_univ.prod hD).preimage sumPhaseEquivR.continuous
  have hf_R : AnalyticOnNhd ℝ (f ∘ sumPhaseEquivR) U_R := fun x hx ↦
    (hf_an _ hx).comp (sumPhaseEquivR.analyticAt x)
  obtain ⟨W_sum, hW_sum_open, hW_sum_real, hW_sum_star, F_sum, hF_sum_an, hF_sum_real,
      hF_sum_star⟩ := hf_R.exists_complexification hU_R
  let W : Set ((ι → ℂ) × (ι → ℂ)) := phaseSumEquivC ⁻¹' W_sum
  let F_loc : (ι → ℂ) × (ι → ℂ) → ℂ := F_sum ∘ phaseSumEquivC
  have hW_open : IsOpen W := hW_sum_open.preimage phaseSumEquivC.continuous
  have hF_loc_an : AnalyticOnNhd ℂ F_loc W := fun z hz ↦
    (hF_sum_an _ hz).comp (phaseSumEquivC.analyticAt z)
  have hphase_real : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      phaseSumEquivC (ofRealPhase x) =
        fun s : ι ⊕ ι ↦ ((sumPhaseEquivR.symm x s : ℝ) : ℂ) := by
    intro x
    funext s
    cases s with
    | inl i => rfl
    | inr i => rfl
  have hW_real : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ofRealPhase x ∈ W ↔ x.2 ∈ D := fun x ↦ by
    change phaseSumEquivC (ofRealPhase x) ∈ W_sum ↔ x.2 ∈ D
    rw [hphase_real x, hW_sum_real]
    simp [U_R]
  have hF_loc_real : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      x.2 ∈ D → F_loc (ofRealPhase x) = (f x : ℂ) := fun x hx ↦ by
    change F_sum (phaseSumEquivC (ofRealPhase x)) = (f x : ℂ)
    rw [hphase_real x, hF_sum_real _ (by simp [U_R, hx])]
    simp
  have hF_loc_star : ∀ z, F_loc (star z) = star (F_loc z) := fun z ↦ by
    have hps : phaseSumEquivC (star z) = star (phaseSumEquivC z) := by
      funext s; cases s <;> rfl
    change F_sum (phaseSumEquivC (star z)) = star (F_sum (phaseSumEquivC z))
    rw [hps, hF_sum_star]
  let B : Set (EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc (-4 * Real.pi) (6 * Real.pi))
  have hB_comp : IsCompact B :=
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let Q₀ : Set ((ι → ℂ) × (ι → ℂ)) := ofRealPhase '' (B ×ˢ K₀)
  have hQ₀_comp : IsCompact Q₀ := (hB_comp.prod hK₀).image continuous_ofRealPhase
  have hQ₀_sub : Q₀ ⊆ W := by
    rintro _ ⟨⟨θ, I⟩, ⟨_, hI⟩, rfl⟩
    exact (hW_real (θ, I)).mpr (hK₀D hI)
  obtain ⟨ρ₁, hρ₁, hρ₁W⟩ := hQ₀_comp.exists_thickening_subset_open hW_open hQ₀_sub
  obtain ⟨ρ₂, hρ₂, hρ₂D⟩ := hK₀.exists_thickening_subset_open hD hK₀D
  set ρ₀ : ℝ := min (ρ₁ / 2) (min ρ₂ (Real.pi / 2))
  have hρ₀ : 0 < ρ₀ := lt_min (half_pos hρ₁) (lt_min hρ₂ (half_pos Real.pi_pos))
  have hρ₀_lt_ρ₁ : ρ₀ < ρ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁)
  have hρ₀_le_ρ₂ : ρ₀ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcth_sub : Metric.cthickening ρ₀ Q₀ ⊆ W :=
    (Metric.cthickening_subset_thickening' hρ₁ hρ₀_lt_ρ₁ Q₀).trans hρ₁W
  have hcth_comp : IsCompact (Metric.cthickening ρ₀ Q₀) :=
    isCompact_cthickening_complex hQ₀_comp ρ₀
  obtain ⟨B_bd, hB_bd⟩ := hcth_comp.exists_bound_of_continuousOn
    (hF_loc_an.continuousOn.mono hcth_sub)
  let F : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦ F_loc (shiftAngle z.1, z.2)
  have hbox_mem_cth : ∀ w : (ι → ℂ) × (ι → ℂ),
      (∀ i, (w.1 i).re ∈ Set.Icc (-4 * Real.pi) (6 * Real.pi) ∧ |(w.1 i).im| < ρ₀) →
      w.2 ∈ actionThick K₀ ρ₀ →
      w ∈ Metric.cthickening ρ₀ Q₀ := by
    intro w hw1 hw2
    obtain ⟨I₀, hI₀, hball⟩ := mem_actionThick_iff.mp hw2
    let θ_r : EuclideanSpace ℝ ι := toRealVec w.1
    have hθ_r : θ_r ∈ B := fun i _ ↦ (hw1 i).1
    have hdist1 : dist w.1 (ofRealVecN θ_r) < ρ₀ := by
      rw [dist_pi_lt_iff hρ₀]
      intro i
      have hsub : w.1 i - ofRealVecN θ_r i = ((w.1 i).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [θ_r]
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
      exact (hw1 i).2
    have hdist : dist w (ofRealPhase (θ_r, I₀)) < ρ₀ :=
      max_lt hdist1 (Metric.mem_ball.mp hball)
    exact Metric.thickening_subset_cthickening ρ₀ Q₀
      (Metric.mem_thickening_iff.mpr ⟨ofRealPhase (θ_r, I₀), ⟨(θ_r, I₀), ⟨hθ_r, hI₀⟩, rfl⟩, hdist⟩)
  have hshift_re : ∀ θ : ι → ℂ, ∀ i : ι,
      0 ≤ (shiftAngle θ i).re ∧ (shiftAngle θ i).re < 2 * Real.pi ∧
        (shiftAngle θ i).im = (θ i).im := by
    intro θ i
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlo : (⌊(θ i).re / (2 * Real.pi)⌋ : ℝ) ≤ (θ i).re / (2 * Real.pi) := Int.floor_le _
    have hhi : (θ i).re / (2 * Real.pi) < (⌊(θ i).re / (2 * Real.pi)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    refine ⟨?_, ?_, by simp [shiftAngle]⟩
    · simp only [shiftAngle, Complex.sub_re, Complex.ofReal_re]
      have := (le_div_iff₀ h2pi).mp hlo
      linarith
    · simp only [shiftAngle, Complex.sub_re, Complex.ofReal_re]
      have := (div_lt_iff₀ h2pi).mp hhi
      linarith
  refine ⟨ρ₀, max B_bd 1, F, hρ₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (Metric.thickening_mono hρ₀_le_ρ₂ K₀).trans hρ₂D, ?_, ?_, ?_, ?_, ?_⟩
  · -- Holomorphicity on `complexDom K₀ ρ₀ ρ₀`
    intro z₀ hz₀
    obtain ⟨I₀, hI₀, hI₀_ball⟩ := mem_actionThick_iff.mp hz₀.2
    let n : ι → ℤ := fun i ↦ ⌊(z₀.1 i).re / (2 * Real.pi)⌋
    let S_box : Set ((ι → ℂ) × (ι → ℂ)) :=
      {θ : ι → ℂ | ∀ i, (θ i).re ∈ Set.Ioo (-2 * Real.pi) (4 * Real.pi) ∧ |(θ i).im| < ρ₀} ×ˢ
        Metric.ball (ofRealVecN I₀) ρ₀
    have hS_open : IsOpen S_box := by
      refine IsOpen.prod ?_ Metric.isOpen_ball
      have heq : {θ : ι → ℂ | ∀ i,
          (θ i).re ∈ Set.Ioo (-2 * Real.pi) (4 * Real.pi) ∧ |(θ i).im| < ρ₀} =
          ⋂ i : ι, ((fun θ : ι → ℂ ↦ (θ i).re) ⁻¹' Set.Ioo (-2 * Real.pi) (4 * Real.pi) ∩
            (fun θ : ι → ℂ ↦ |(θ i).im|) ⁻¹' Set.Iio ρ₀) := by
        ext θ; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦
        (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply i))).inter
          (isOpen_Iio.preimage (continuous_abs.comp (Complex.continuous_im.comp
            (continuous_apply i))))
    have hS_conv : Convex ℝ S_box := by
      refine Convex.prod ?_ (convex_ball _ _)
      intro θ₁ h₁ θ₂ h₂ a b ha hb hab i
      have hre : ((a • θ₁ + b • θ₂) i).re = a * (θ₁ i).re + b * (θ₂ i).re := by
        simp [Complex.real_smul]
      refine ⟨?_, convex_angleStrip ρ₀ (fun j ↦ (h₁ j).2) (fun j ↦ (h₂ j).2) ha hb hab i⟩
      rw [hre]
      exact convex_Ioo (-2 * Real.pi) (4 * Real.pi) (h₁ i).1 (h₂ i).1 ha hb hab
    have hS_shift_W : ∀ k : ι → ℤ, (∀ i, |k i| ≤ 1) →
        ∀ w ∈ S_box, (w.1 + twoPiLatticeC k, w.2) ∈ W := by
      intro k hk w hw
      refine hcth_sub (hbox_mem_cth _ ?_ (mem_actionThick_iff.mpr ⟨I₀, hI₀, hw.2⟩))
      intro i
      have hki : (-1 : ℝ) ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ 1 := by
        have := abs_le.mp (hk i)
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hre : ((w.1 + twoPiLatticeC k) i).re = (w.1 i).re + 2 * Real.pi * (k i : ℝ) := by
        simp
      have him : ((w.1 + twoPiLatticeC k) i).im = (w.1 i).im := by simp
      refine ⟨⟨?_, ?_⟩, by rw [him]; exact (hw.1 i).2⟩
      · rw [hre]
        have hlo := (hw.1 i).1.1
        nlinarith [Real.pi_pos]
      · rw [hre]
        have hhi := (hw.1 i).1.2
        nlinarith [Real.pi_pos]
    have hS_per : ∀ k : ι → ℤ, (∀ i, |k i| ≤ 1) →
        EqOn (fun w ↦ F_loc (w.1 + twoPiLatticeC k, w.2)) F_loc S_box := by
      intro k hk
      have hshift_an : AnalyticOnNhd ℂ (fun w ↦ F_loc (w.1 + twoPiLatticeC k, w.2)) S_box := by
        intro w hw
        have hT : AnalyticAt ℂ (fun u : (ι → ℂ) × (ι → ℂ) ↦
            (u.1 + twoPiLatticeC k, u.2)) w := by
          have heq : (fun u : (ι → ℂ) × (ι → ℂ) ↦ (u.1 + twoPiLatticeC k, u.2)) =
              fun u ↦ u + (twoPiLatticeC k, 0) := by
            funext u; ext <;> simp
          rw [heq]
          exact analyticAt_id.add analyticAt_const
        have hF_at : AnalyticAt ℂ F_loc (w.1 + twoPiLatticeC k, w.2) :=
          hF_loc_an _ (hS_shift_W k hk w hw)
        exact AnalyticAt.comp (g := F_loc)
          (f := fun u : (ι → ℂ) × (ι → ℂ) ↦ (u.1 + twoPiLatticeC k, u.2)) hF_at hT
      have hloc_an : AnalyticOnNhd ℂ F_loc S_box :=
        hF_loc_an.mono fun w hw ↦ by
          simpa using hS_shift_W 0 (fun _ ↦ by simp) w hw
      have hw₀ : ofRealPhase (0, I₀) ∈ S_box := by
        refine ⟨fun i ↦ ⟨⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩,
          by simpa using hρ₀⟩, Metric.mem_ball_self hρ₀⟩
      refine hshift_an.eqOn_of_preconnected_of_eventuallyEq hloc_an hS_conv.isPreconnected hw₀ ?_
      -- Identity theorem via `phaseSumEquivC` at real point `ofRealPhase (0, I₀)`
      let x₀ : ι ⊕ ι → ℝ := sumPhaseEquivR.symm (0, I₀)
      have hx₀_eq : (fun s : ι ⊕ ι ↦ (x₀ s : ℂ)) = phaseSumEquivC (ofRealPhase (0, I₀)) :=
        (hphase_real (0, I₀)).symm
      let G₁ : (ι ⊕ ι → ℂ) → ℂ := fun q ↦ F_loc ((phaseSumEquivC.symm q).1 + twoPiLatticeC k,
        (phaseSumEquivC.symm q).2)
      let G₂ : (ι ⊕ ι → ℂ) → ℂ := fun q ↦ F_loc (phaseSumEquivC.symm q)
      have hsymm_an : AnalyticAt ℂ (phaseSumEquivC (ι := ι)).symm
          (phaseSumEquivC (ofRealPhase (0, I₀))) :=
        (phaseSumEquivC (ι := ι)).symm.analyticAt _
      have hG₁ : AnalyticAt ℂ G₁ (fun s ↦ (x₀ s : ℂ)) := by
        rw [hx₀_eq]
        exact (hshift_an _ hw₀).comp_of_eq hsymm_an (phaseSumEquivC.symm_apply_apply _)
      have hG₂ : AnalyticAt ℂ G₂ (fun s ↦ (x₀ s : ℂ)) := by
        rw [hx₀_eq]
        exact (hloc_an _ hw₀).comp_of_eq hsymm_an (phaseSumEquivC.symm_apply_apply _)
      have hG_ev : G₁ =ᶠ[𝓝 (fun s ↦ (x₀ s : ℂ))] G₂ := by
        refine hG₁.eventuallyEq_of_eventually_real hG₂ ?_
        have hnhds : U_R ∈ 𝓝 x₀ := hU_R.mem_nhds (by simp [U_R, x₀, hK₀D hI₀])
        filter_upwards [hnhds] with y hy
        have hy_eq : phaseSumEquivC.symm (fun s ↦ (y s : ℂ)) =
            ofRealPhase (sumPhaseEquivR y) := by
          apply phaseSumEquivC.injective
          rw [phaseSumEquivC.apply_symm_apply, hphase_real, sumPhaseEquivR.symm_apply_apply]
        have hyD : (sumPhaseEquivR y).2 ∈ D := hy.2
        change F_loc ((phaseSumEquivC.symm (fun s ↦ (y s : ℂ))).1 + twoPiLatticeC k,
          (phaseSumEquivC.symm (fun s ↦ (y s : ℂ))).2) =
          F_loc (phaseSumEquivC.symm (fun s ↦ (y s : ℂ)))
        rw [hy_eq]
        have hadd : (ofRealVecN (sumPhaseEquivR y).1 + twoPiLatticeC k,
            ofRealVecN (sumPhaseEquivR y).2) =
            ofRealPhase ((sumPhaseEquivR y).1 + twoPiLatticeVec k, (sumPhaseEquivR y).2) := by
          simp [ofRealPhase]
        simp only [ofRealPhase_fst, ofRealPhase_snd]
        rw [hadd,
          hF_loc_real ((sumPhaseEquivR y).1 + twoPiLatticeVec k, (sumPhaseEquivR y).2) hyD,
          hF_loc_real (sumPhaseEquivR y) hyD,
          hf_per (sumPhaseEquivR y).1 (sumPhaseEquivR y).2 hyD k]
      have hcont : ContinuousAt phaseSumEquivC (ofRealPhase (0, I₀)) :=
        phaseSumEquivC.continuous.continuousAt
      have hpull : ∀ᶠ w in 𝓝 (ofRealPhase (0, I₀)),
          G₁ (phaseSumEquivC w) = G₂ (phaseSumEquivC w) :=
        hcont.eventually (by rwa [hx₀_eq] at hG_ev)
      filter_upwards [hpull] with w hw
      simpa [G₁, G₂] using hw
    let V : Set ((ι → ℂ) × (ι → ℂ)) :=
      {z : (ι → ℂ) × (ι → ℂ) |
        (∀ i, |(z.1 i - z₀.1 i).re| < Real.pi ∧ |(z.1 i).im| < ρ₀) ∧
          z.2 ∈ Metric.ball (ofRealVecN I₀) ρ₀}
    have hV_open : IsOpen V := by
      change IsOpen ({z : (ι → ℂ) × (ι → ℂ) |
        ∀ i, |(z.1 i - z₀.1 i).re| < Real.pi ∧ |(z.1 i).im| < ρ₀} ∩
        Prod.snd ⁻¹' Metric.ball (ofRealVecN I₀) ρ₀)
      refine IsOpen.inter ?_ (Metric.isOpen_ball.preimage continuous_snd)
      have heq : {z : (ι → ℂ) × (ι → ℂ) |
          ∀ i, |(z.1 i - z₀.1 i).re| < Real.pi ∧ |(z.1 i).im| < ρ₀} =
          ⋂ i : ι, ((fun z : (ι → ℂ) × (ι → ℂ) ↦ |(z.1 i - z₀.1 i).re|) ⁻¹' Set.Iio Real.pi ∩
            (fun z : (ι → ℂ) × (ι → ℂ) ↦ |(z.1 i).im|) ⁻¹' Set.Iio ρ₀) := by
        ext z; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      refine (isOpen_Iio.preimage ?_).inter (isOpen_Iio.preimage ?_)
      · exact continuous_abs.comp (Complex.continuous_re.comp
          (((continuous_apply i).comp continuous_fst).sub continuous_const))
      · exact continuous_abs.comp (Complex.continuous_im.comp
          ((continuous_apply i).comp continuous_fst))
    have hz₀_V : z₀ ∈ V := ⟨fun i ↦ ⟨by simpa using Real.pi_pos, hz₀.1 i⟩, hI₀_ball⟩
    have hV_eq : ∀ z ∈ V, F z = F_loc (z.1 - twoPiLatticeC n, z.2) := by
      intro z hz
      let m : ι → ℤ := fun i ↦ ⌊(z.1 i).re / (2 * Real.pi)⌋
      let k : ι → ℤ := n - m
      let w : (ι → ℂ) × (ι → ℂ) := (z.1 - twoPiLatticeC n, z.2)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hw_S : w ∈ S_box := by
        refine ⟨fun i ↦ ⟨?_, by simpa [w] using (hz.1 i).2⟩, hz.2⟩
        have hlo0 : (n i : ℝ) ≤ (z₀.1 i).re / (2 * Real.pi) := Int.floor_le _
        have hhi0 : (z₀.1 i).re / (2 * Real.pi) < (n i : ℝ) + 1 := Int.lt_floor_add_one _
        have hdiff : |(z.1 i).re - (z₀.1 i).re| < Real.pi := by
          simpa using (hz.1 i).1
        have hdiff' := abs_lt.mp hdiff
        have hlo0' := (le_div_iff₀ h2pi).mp hlo0
        have hhi0' := (div_lt_iff₀ h2pi).mp hhi0
        have hre : (w.1 i).re = (z.1 i).re - 2 * Real.pi * (n i : ℝ) := by simp [w]
        rw [hre]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hk_le : ∀ i, |k i| ≤ 1 := by
        intro i
        have hlo0 : (n i : ℝ) ≤ (z₀.1 i).re / (2 * Real.pi) := Int.floor_le _
        have hhi0 : (z₀.1 i).re / (2 * Real.pi) < (n i : ℝ) + 1 := Int.lt_floor_add_one _
        have hdiff := abs_lt.mp (by simpa using (hz.1 i).1 : |(z.1 i).re - (z₀.1 i).re| < Real.pi)
        have hdiv : |(z.1 i).re / (2 * Real.pi) - (z₀.1 i).re / (2 * Real.pi)| < 1 / 2 := by
          rw [← sub_div, abs_div, abs_of_pos h2pi, div_lt_iff₀ h2pi]
          rw [abs_lt]
          exact ⟨by linarith, by linarith⟩
        have hdiv' := abs_lt.mp hdiv
        have hmlo : n i - 1 ≤ m i := by
          have : ((n i - 1 : ℤ) : ℝ) ≤ (z.1 i).re / (2 * Real.pi) := by push_cast; linarith
          exact Int.le_floor.mpr this
        have hmhi : m i ≤ n i + 1 := by
          have : (z.1 i).re / (2 * Real.pi) < ((n i + 2 : ℤ) : ℝ) := by push_cast; linarith
          have hlt : m i < n i + 2 := Int.floor_lt.mpr this
          omega
        change |n i - m i| ≤ 1
        rw [abs_le]
        omega
      have hsh_eq : shiftAngle z.1 = w.1 + twoPiLatticeC k := by
        funext i
        simp only [shiftAngle, w, k, Pi.add_apply, Pi.sub_apply, twoPiLatticeC_apply, Int.cast_sub]
        push_cast
        ring
      change F_loc (shiftAngle z.1, z.2) = F_loc w
      rw [hsh_eq]
      exact hS_per k hk_le hw_S
    have hw₀_W : (z₀.1 - twoPiLatticeC n, z₀.2) ∈ W := by
      have hw₀_S : (z₀.1 - twoPiLatticeC n, z₀.2) ∈ S_box := by
        refine ⟨fun i ↦ ⟨?_, by simpa using hz₀.1 i⟩, hI₀_ball⟩
        have hre : (z₀.1 i - twoPiLatticeC n i).re = (shiftAngle z₀.1 i).re := rfl
        change (z₀.1 i - twoPiLatticeC n i).re ∈ Set.Ioo (-2 * Real.pi) (4 * Real.pi)
        rw [hre]
        exact ⟨by linarith [(hshift_re z₀.1 i).1, Real.pi_pos],
          by linarith [(hshift_re z₀.1 i).2.1, Real.pi_pos]⟩
      simpa using hS_shift_W 0 (fun _ ↦ by simp) _ hw₀_S
    have hdiff_loc : DifferentiableAt ℂ (fun z : (ι → ℂ) × (ι → ℂ) ↦
        F_loc (z.1 - twoPiLatticeC n, z.2)) z₀ := by
      have hF_loc_at : DifferentiableAt ℂ F_loc (z₀.1 - twoPiLatticeC n, z₀.2) :=
        (hF_loc_an _ hw₀_W).differentiableAt
      have hT_at : DifferentiableAt ℂ (fun z : (ι → ℂ) × (ι → ℂ) ↦
          (z.1 - twoPiLatticeC n, z.2)) z₀ :=
        (differentiableAt_fst.sub (differentiableAt_const _)).prodMk differentiableAt_snd
      exact DifferentiableAt.comp (g := F_loc)
        (f := fun z : (ι → ℂ) × (ι → ℂ) ↦ (z.1 - twoPiLatticeC n, z.2)) z₀ hF_loc_at hT_at
    have hF_diff : DifferentiableAt ℂ F z₀ :=
      hdiff_loc.congr_of_eventuallyEq (Filter.eventually_of_mem (hV_open.mem_nhds hz₀_V) hV_eq)
    exact hF_diff.differentiableWithinAt
  · -- Uniform bound on `complexDom K₀ ρ₀ ρ₀`
    intro z hz
    have hmem : (shiftAngle z.1, z.2) ∈ Metric.cthickening ρ₀ Q₀ := by
      refine hbox_mem_cth _ (fun i ↦ ⟨⟨?_, ?_⟩, ?_⟩) hz.2
      · linarith [(hshift_re z.1 i).1, Real.pi_pos]
      · linarith [(hshift_re z.1 i).2.1, Real.pi_pos]
      · rw [(hshift_re z.1 i).2.2]; exact hz.1 i
    exact (hB_bd _ hmem).trans (le_max_left _ _)
  · -- Global `2π`-periodicity
    intro z _ k
    change F_loc (shiftAngle (z.1 + twoPiLatticeC k), z.2) = F_loc (shiftAngle z.1, z.2)
    rw [shiftAngle_add_twoPiLatticeC]
  · -- Global conjugation symmetry
    intro z _
    change F_loc (shiftAngle (star z.1), star z.2) = star (F_loc (shiftAngle z.1, z.2))
    rw [shiftAngle_star]
    exact hF_loc_star (shiftAngle z.1, z.2)
  · -- Agreement with `f` at real points
    intro θ I hI
    let n : ι → ℤ := fun i ↦ ⌊θ.ofLp i / (2 * Real.pi)⌋
    have hsh : shiftAngle (ofRealVecN θ) = ofRealVecN (θ + twoPiLatticeVec (-n)) := by
      funext i
      simp only [shiftAngle, ofRealVecN_apply, Complex.ofReal_re, PiLp.add_apply,
        twoPiLatticeVec_ofLp, Pi.neg_apply, Int.cast_neg, n]
      push_cast
      ring
    change F_loc (shiftAngle (ofRealVecN θ), ofRealVecN I) = (f (θ, I) : ℂ)
    rw [hsh]
    change F_loc (ofRealPhase (θ + twoPiLatticeVec (-n), I)) = (f (θ, I) : ℂ)
    rw [hF_loc_real _ hI, hf_per θ I hI (-n)]

end Complexification

end Dynamics
