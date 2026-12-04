module

public import PaperLib.Analysis.Coagulation.Replicator
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.Analysis.Matrix.PosDef

/-!
# Concrete Mercer Spatial Kernels, Spectral Gelation Formulas, and Asymmetric Normalization

Instantiations of the Mercer replicator framework (`PaperLib.Analysis.Coagulation.MercerKernel`,
`PaperLib.Analysis.Coagulation.Replicator`) for five canonical classes of spatial kernels and
general identities for the asymmetric Markov normalization:

1. **Rank-one and constant spatial kernels**: $G(x, y) = w(x)\,w(y)$ (`Coagulation.rankOneKernel`)
   and $G(x, y) \equiv C$ (`Coagulation.constSpatialKernel`).
2. **Finite-dimensional feature maps**: $G(x, y) = \langle \psi(x), \psi(y) \rangle_E$
   (`Coagulation.innerFeatureKernel`).
3. **Radial positive-semidefinite kernels on metric spaces**: $G(x, y) = \kappa(d(x, y))$
   (`Coagulation.radialKernel`), including the Dirac characterization of $\alpha(q) = \kappa(0)$.
4. **Cyclic translation-invariant kernels on $\mathbb{Z}/L\mathbb{Z}$**: $G(x, y) = g(x - y)$
   (`Coagulation.cyclicKernel`, `Coagulation.unitaryDftFun`), exact Plancherel formulas for
   $\alpha(t)$ and $\alpha_{\max}$, and spectral-peak bounds.
5. **Reversible Markov semigroup kernels**: $S_s(x, y) =
   \sqrt{\pi(x)/\pi(y)}\,P_s(x, y)$ (`Coagulation.symmMarkovKernel`), finite-state eigenbasis
   expansion (`Matrix.symmetrizedMarkov`), and the non-symmetric normalization
   $P_s(x, y)/\sqrt{\pi(x)\pi(y)}$ (`Coagulation.asymMarkovKernel`).

## Main declarations

* `Coagulation.rankOneKernel`, `Coagulation.rankOneKernel_isMercerKernel`,
  `Coagulation.kernelQuadForm_rankOneKernel`, `Coagulation.rankOneKernel_gelationTime_bounds`,
  `Coagulation.constSpatialKernel`, `Coagulation.constSpatialKernel_gelationTime_eq`.
* `Coagulation.innerFeatureKernel`, `Coagulation.innerFeatureKernel_isMercerKernel`,
  `Coagulation.innerFeatureKernel_gelationTime_bounds`,
  `Coagulation.euclideanFeatureKernel_gelationTime_bounds`.
* `Coagulation.radialKernel`, `Coagulation.radialKernel_isMercerKernel`,
  `Coagulation.mercerAlphaMax_radialKernel`, `Coagulation.radialKernel_eq_diag_iff_single`,
  `Coagulation.radialKernel_gelationTime_bounds`.
* `Coagulation.cyclicKernel`, `Coagulation.unitaryDftFun`,
  `Coagulation.cyclicKernel_isMercerKernel`, `Coagulation.kernelQuadForm_cyclicKernel`,
  `Coagulation.mercerAlphaMax_cyclicKernel`, `Coagulation.cyclicKernel_gelationTime_bounds`.
* `Coagulation.symmMarkovKernel`, `Coagulation.symmMarkovKernel_isMercerKernel`,
  `Coagulation.mercerAlphaMax_symmMarkovKernel`,
  `Coagulation.kernelQuadForm_symmMarkovKernel_spectral`,
  `Coagulation.symmMarkovKernel_gelationTime_bounds`.
* `Coagulation.asymMarkovKernel`, `Coagulation.asymMarkovKernel_swap_eq`,
  `Coagulation.asymMarkovKernel_ne_swap`.
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology ZMod

namespace Coagulation

/-! ### Section 1: Rank-One and Constant Spatial Kernels -/

section RankOneAndConstant

variable {S : Type*}

/-- Rank-one spatial kernel $G(x, y) = w(x)\,w(y)$. -/
def rankOneKernel (w : S → ℝ) (x y : S) : ℝ := w x * w y

theorem rankOneKernel_def (w : S → ℝ) : rankOneKernel w = fun x y ↦ w x * w y := rfl

@[simp, grind =]
theorem rankOneKernel_apply (w : S → ℝ) (x y : S) : rankOneKernel w x y = w x * w y := rfl

lemma rankOneKernel_isBoundedNonnegKernel {w : S → ℝ} {B : ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ B) : IsBoundedNonnegKernel (rankOneKernel w) (B ^ 2) :=
  ⟨fun x y ↦ mul_nonneg (hw_nn x) (hw_nn y), fun x y ↦ by
    simpa only [rankOneKernel_apply, sq] using
      mul_le_mul (hw_le x) (hw_le y) (hw_nn y) ((hw_nn x).trans (hw_le x))⟩

theorem rankOneKernel_isMercerKernel {w : S → ℝ} {C : ℝ} (hw : ∀ x, |w x| ≤ C) :
    IsMercerKernel (rankOneKernel w) :=
  IsMercerKernel.of_hilbert (H := ℝ) w C (fun x ↦ by simpa [Real.norm_eq_abs] using hw x)
    fun x y ↦ by rw [rankOneKernel_apply]; simp [mul_comm]

lemma rankOneKernel_isMercerKernel_of_nonneg {w : S → ℝ} {B : ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ B) : IsMercerKernel (rankOneKernel w) :=
  rankOneKernel_isMercerKernel fun x ↦ (abs_of_nonneg (hw_nn x)).symm ▸ hw_le x

theorem kernelQuadForm_rankOneKernel {w q : S → ℝ} (hwq : Summable fun x ↦ |w x * q x|) :
    kernelQuadForm (rankOneKernel w) q = (∑' x : S, w x * q x) ^ 2 := by
  have hs : Summable fun x ↦ w x * q x := Summable.of_norm hwq
  rw [kernelQuadForm_def, sq, ← hs.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  rw [← hs.tsum_mul_left (w x * q x)]
  exact tsum_congr fun y ↦ by rw [rankOneKernel_apply]; ring

lemma summable_abs_mul_of_bdd {w q : S → ℝ} {B : ℝ} (hw : ∀ x, |w x| ≤ B)
    (hq : Summable fun x ↦ |q x|) : Summable fun x ↦ |w x * q x| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hw x).trans (le_max_left B 0)) (abs_nonneg _))
    (hq.mul_left (max B 0))

lemma summable_abs_mul_of_nonneg_le {w q : S → ℝ} {B : ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ B) (hq : Summable fun x ↦ |q x|) : Summable fun x ↦ |w x * q x| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ by
    rw [abs_mul, abs_of_nonneg (hw_nn x)]
    exact mul_le_mul_of_nonneg_right (hw_le x) (abs_nonneg _))
    (hq.mul_left B)

theorem mercerAlphaMax_rankOneKernel {w : S → ℝ} {B : ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ B) : mercerAlphaMax (rankOneKernel w) = ⨆ x : S, (w x) ^ 2 := by
  rw [mercerAlphaMax_eq_iSup_diag (rankOneKernel_isMercerKernel_of_nonneg hw_nn hw_le)]
  exact iSup_congr fun x ↦ by rw [rankOneKernel_apply, sq]

theorem mercerAlphaMax_rankOneKernel_eq_sq_iSup {w : S → ℝ} {B : ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ B) : mercerAlphaMax (rankOneKernel w) = (⨆ x : S, w x) ^ 2 := by
  rw [mercerAlphaMax_rankOneKernel hw_nn hw_le]
  by_cases hE : IsEmpty S
  · simp
  · have : Nonempty S := not_isEmpty_iff.1 hE
    have hbdd1 : BddAbove (Set.range w) := ⟨B, forall_mem_range.2 hw_le⟩
    have hbdd2 : BddAbove (Set.range fun x : S ↦ (w x) ^ 2) :=
      ⟨B ^ 2, forall_mem_range.2 fun x ↦ pow_le_pow_left₀ (hw_nn x) (hw_le x) 2⟩
    refine le_antisymm (ciSup_le fun x ↦ pow_le_pow_left₀ (hw_nn x) (le_ciSup hbdd1 x) 2) ?_
    have hsqrt : ⨆ x : S, w x ≤ Real.sqrt (⨆ x : S, (w x) ^ 2) := ciSup_le fun x ↦
      Real.le_sqrt_of_sq_le (le_ciSup hbdd2 x)
    calc (⨆ x : S, w x) ^ 2 ≤ (Real.sqrt (⨆ x : S, (w x) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.iSup_nonneg hw_nn) hsqrt 2
      _ = ⨆ x : S, (w x) ^ 2 := Real.sq_sqrt (Real.iSup_nonneg fun _ ↦ sq_nonneg _)

/-- Exact $\alpha(t)$ formula and sharp gelation bounds for rank-one Mercer kernels
$G(x, y) = w(x)\,w(y)$. -/
theorem rankOneKernel_gelationTime_bounds {w : S → ℝ} {B : ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ B) {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hT_pos : 0 < T_gel) (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (rankOneKernel w) (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (rankOneKernel w) m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (∀ t ∈ preGelInterval T_gel,
      alphaPayoff (rankOneKernel w) m2 M2 t = (∑' x : S, w x * normProfile m2 M2 t x) ^ 2) ∧
    ((ENNReal.ofReal ((⨆ x : S, w x) ^ 2) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel ∧
      T_gel ≤ (ENNReal.ofReal ((∑' x : S, w x * normProfile m2 M2 0 x) ^ 2) *
        ENNReal.ofReal (M2 0))⁻¹) := by
  have hG := rankOneKernel_isBoundedNonnegKernel hw_nn hw_le
  have hGm := rankOneKernel_isMercerKernel_of_nonneg hw_nn hw_le
  have hmono := monotoneOn_of_hasDerivWithinAt_preGel hM2_ode fun t ht ↦ mul_nonneg
    (alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg t ht)) (sq_nonneg _)
  have hpos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t := fun t ht ↦
    hM2_pos.trans_le (hmono (zero_mem_preGelInterval hT_pos) ht ht.1)
  have hα_eq (t : ℝ) (ht : t ∈ preGelInterval T_gel) :
      alphaPayoff (rankOneKernel w) m2 M2 t = (∑' x : S, w x * normProfile m2 M2 t x) ^ 2 := by
    have hp := isProbProfile_normProfile (hm2_nonneg t ht) (hM2_hasSum t ht) (hpos t ht)
    rw [alphaPayoff_def,
      kernelQuadForm_rankOneKernel (summable_abs_mul_of_nonneg_le hw_nn hw_le hp.summable_abs)]
  refine ⟨hα_eq, ?_, ?_⟩
  · have hlb := mercer_gelationTime_lower_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup
    rwa [mercerAlphaMax_rankOneKernel_eq_sq_iSup hw_nn hw_le] at hlb
  · have hub := mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup
    rwa [hα_eq 0 (zero_mem_preGelInterval hT_pos)] at hub

/-- Constant spatial kernel $G(x, y) \equiv C$. -/
def constSpatialKernel (C : ℝ) (_ _ : S) : ℝ := C

theorem constSpatialKernel_def (C : ℝ) : constSpatialKernel (S := S) C = fun _ _ ↦ C := rfl

@[simp, grind =]
theorem constSpatialKernel_apply (C : ℝ) (x y : S) : constSpatialKernel C x y = C := rfl

theorem constSpatialKernel_isMercerKernel {C : ℝ} (hC : 0 ≤ C) :
    IsMercerKernel (constSpatialKernel (S := S) C) := by
  have h := rankOneKernel_isMercerKernel (S := S) (w := fun _ ↦ Real.sqrt C) (C := Real.sqrt C)
    fun _ ↦ by rw [abs_of_nonneg (Real.sqrt_nonneg C)]
  have heq : (rankOneKernel (S := S) fun _ ↦ Real.sqrt C) = constSpatialKernel C :=
    funext₂ fun _ _ ↦ Real.mul_self_sqrt hC
  rwa [← heq]

theorem kernelQuadForm_constSpatialKernel {C : ℝ} {q : S → ℝ} (hq : IsProbProfile q) :
    kernelQuadForm (constSpatialKernel C) q = C := by
  rw [kernelQuadForm_def]
  simp only [constSpatialKernel_apply]
  have hx (x : S) : (∑' y : S, C * q x * q y) = C * q x := by
    rw [hq.summable.tsum_mul_left (C * q x), hq.tsum_eq_one, mul_one]
  simp_rw [hx, hq.summable.tsum_mul_left C, hq.tsum_eq_one, mul_one]

/-- Exact gelation time $T_{\mathrm{gel}} = (C\,M_2(0))^{-1}$ for constant spatial kernels
$G \equiv C$. -/
theorem constSpatialKernel_gelationTime_eq {C : ℝ} (hC : 0 ≤ C) {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ}
    {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (constSpatialKernel C) (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (constSpatialKernel C) m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (∀ t ∈ preGelInterval T_gel, alphaPayoff (constSpatialKernel C) m2 M2 t = C) ∧
      T_gel = (ENNReal.ofReal C * ENNReal.ofReal (M2 0))⁻¹ := by
  have hG : IsBoundedNonnegKernel (constSpatialKernel (S := S) C) C :=
    ⟨fun _ _ ↦ hC, fun _ _ ↦ le_rfl⟩
  have hGm := constSpatialKernel_isMercerKernel (S := S) hC
  have hp0 := isProbProfile_normProfile (hm2_nonneg 0 (zero_mem_preGelInterval hT_pos))
    (hM2_hasSum 0 (zero_mem_preGelInterval hT_pos)) hM2_pos
  have hα0 : alphaPayoff (constSpatialKernel C) m2 M2 0 = C := by
    rw [alphaPayoff_def, kernelQuadForm_constSpatialKernel hp0]
  have hstat : IsStationaryProfile (constSpatialKernel C) (normProfile m2 M2 0) := fun x ↦ by
    have hmul : kernelMulVec (constSpatialKernel C) (normProfile m2 M2 0) x = C := by
      rw [kernelMulVec_apply]; simp only [constSpatialKernel_apply]
      rw [hp0.summable.tsum_mul_left, hp0.tsum_eq_one, mul_one]
    rw [hmul, kernelQuadForm_constSpatialKernel hp0, sub_self, mul_zero]
  obtain ⟨hα, hT⟩ := gelationTime_eq_of_isStationaryProfile hG hGm hT_pos hm2_nonneg hM2_hasSum
    hM2_pos hm2_ode hM2_ode hM2_blowup hstat
  rw [hα0] at hα hT
  exact ⟨hα, hT⟩

end RankOneAndConstant

/-! ### Section 2: Finite-Dimensional Feature-Map Kernels -/

section FiniteDimFeatures

variable {S E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product feature kernel $G(x, y) = \langle \psi(x), \psi(y) \rangle_E$. -/
noncomputable def innerFeatureKernel (ψ : S → E) (x y : S) : ℝ := ⟪ψ x, ψ y⟫_ℝ

theorem innerFeatureKernel_def (ψ : S → E) :
    innerFeatureKernel ψ = fun x y ↦ ⟪ψ x, ψ y⟫_ℝ := rfl

@[simp, grind =]
theorem innerFeatureKernel_apply (ψ : S → E) (x y : S) :
    innerFeatureKernel ψ x y = ⟪ψ x, ψ y⟫_ℝ := rfl

theorem innerFeatureKernel_isMercerKernel {ψ : S → E} {C : ℝ} (hψ : ∀ x, ‖ψ x‖ ≤ C) :
    IsMercerKernel (innerFeatureKernel ψ) :=
  IsMercerKernel.of_preInner ψ C hψ fun _ _ ↦ rfl

theorem innerFeatureKernel_isBoundedNonnegKernel {ψ : S → E} {C : ℝ} (hψ : ∀ x, ‖ψ x‖ ≤ C)
    (hnn : ∀ x y, 0 ≤ ⟪ψ x, ψ y⟫_ℝ) :
    IsBoundedNonnegKernel (innerFeatureKernel ψ) (max C 0 ^ 2) :=
  ⟨hnn, fun x y ↦ by
    rw [innerFeatureKernel_apply]
    calc ⟪ψ x, ψ y⟫_ℝ ≤ |⟪ψ x, ψ y⟫_ℝ| := le_abs_self _
      _ ≤ ‖ψ x‖ * ‖ψ y‖ := abs_real_inner_le_norm (ψ x) (ψ y)
      _ ≤ max C 0 * max C 0 := mul_le_mul ((hψ x).trans (le_max_left C 0))
          ((hψ y).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right C 0)
      _ = max C 0 ^ 2 := (sq _).symm⟩

theorem kernelQuadForm_innerFeatureKernel [CompleteSpace E] {ψ : S → E} {C : ℝ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C) {q : S → ℝ} (hq : Summable fun x ↦ |q x|) :
    kernelQuadForm (innerFeatureKernel ψ) q = ‖barycenter ψ q‖ ^ 2 :=
  kernelQuadForm_eq_norm_barycenter_sq hψ (fun _ _ ↦ rfl) hq

theorem mercerAlphaMax_innerFeatureKernel [CompleteSpace E] {ψ : S → E} {C : ℝ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C) : mercerAlphaMax (innerFeatureKernel ψ) = ⨆ x : S, ‖ψ x‖ ^ 2 :=
  mercerAlphaMax_eq_iSup_norm_sq hψ fun _ _ ↦ rfl

/-- Exact barycenter payoff formula and sharp gelation bounds for Hilbert / finite-dimensional
feature kernels $G(x, y) = \langle \psi(x), \psi(y) \rangle_E$. -/
theorem innerFeatureKernel_gelationTime_bounds [CompleteSpace E] {ψ : S → E} {C : ℝ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C) (hnn : ∀ x y, 0 ≤ ⟪ψ x, ψ y⟫_ℝ)
    {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (innerFeatureKernel ψ) (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (innerFeatureKernel ψ) m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (∀ t ∈ preGelInterval T_gel,
      alphaPayoff (innerFeatureKernel ψ) m2 M2 t = ‖barycenter ψ (normProfile m2 M2 t)‖ ^ 2) ∧
    ((ENNReal.ofReal (⨆ x : S, ‖ψ x‖ ^ 2) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel ∧
      T_gel ≤ (ENNReal.ofReal (‖barycenter ψ (normProfile m2 M2 0)‖ ^ 2) *
        ENNReal.ofReal (M2 0))⁻¹) := by
  have hG := innerFeatureKernel_isBoundedNonnegKernel hψ hnn
  have hGm := innerFeatureKernel_isMercerKernel hψ
  have hmono := monotoneOn_of_hasDerivWithinAt_preGel hM2_ode fun t ht ↦ mul_nonneg
    (alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg t ht)) (sq_nonneg _)
  have hpos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t := fun t ht ↦
    hM2_pos.trans_le (hmono (zero_mem_preGelInterval hT_pos) ht ht.1)
  have hα_eq (t : ℝ) (ht : t ∈ preGelInterval T_gel) :
      alphaPayoff (innerFeatureKernel ψ) m2 M2 t = ‖barycenter ψ (normProfile m2 M2 t)‖ ^ 2 := by
    have hp := isProbProfile_normProfile (hm2_nonneg t ht) (hM2_hasSum t ht) (hpos t ht)
    rw [alphaPayoff_def, kernelQuadForm_innerFeatureKernel hψ hp.summable_abs]
  refine ⟨hα_eq, ?_, ?_⟩
  · have hlb := mercer_gelationTime_lower_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup
    rwa [mercerAlphaMax_innerFeatureKernel hψ] at hlb
  · have hub := mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup
    rwa [hα_eq 0 (zero_mem_preGelInterval hT_pos)] at hub

/-- Specialization of `Coagulation.innerFeatureKernel_gelationTime_bounds` to
$\mathbb{R}^d = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
theorem euclideanFeatureKernel_gelationTime_bounds {d : ℕ}
    {ψ : S → EuclideanSpace ℝ (Fin d)} {C : ℝ} (hψ : ∀ x, ‖ψ x‖ ≤ C)
    (hnn : ∀ x y, 0 ≤ ⟪ψ x, ψ y⟫_ℝ) {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hT_pos : 0 < T_gel) (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (innerFeatureKernel ψ) (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (innerFeatureKernel ψ) m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (∀ t ∈ preGelInterval T_gel,
      alphaPayoff (innerFeatureKernel ψ) m2 M2 t = ‖barycenter ψ (normProfile m2 M2 t)‖ ^ 2) ∧
    ((ENNReal.ofReal (⨆ x : S, ‖ψ x‖ ^ 2) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel ∧
      T_gel ≤ (ENNReal.ofReal (‖barycenter ψ (normProfile m2 M2 0)‖ ^ 2) *
        ENNReal.ofReal (M2 0))⁻¹) :=
  innerFeatureKernel_gelationTime_bounds hψ hnn hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode
    hM2_ode hM2_blowup

end FiniteDimFeatures

/-! ### Section 3: Radial Positive-Semidefinite Kernels on Metric Spaces -/

section RadialKernels

/-- Radial kernel $G(x, y) = \kappa(d(x, y))$ on a pseudometric space. -/
def radialKernel {S : Type*} [PseudoMetricSpace S] (κ : ℝ → ℝ) (x y : S) : ℝ := κ (dist x y)

theorem radialKernel_def {S : Type*} [PseudoMetricSpace S] (κ : ℝ → ℝ) :
    radialKernel (S := S) κ = fun x y ↦ κ (dist x y) := rfl

@[simp, grind =]
theorem radialKernel_apply {S : Type*} [PseudoMetricSpace S] (κ : ℝ → ℝ) (x y : S) :
    radialKernel κ x y = κ (dist x y) := rfl

lemma radialKernel_le_zero {S : Type*} [PseudoMetricSpace S] {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ)) (hκ0 : 0 ≤ κ 0) (x y : S) :
    radialKernel κ x y ≤ κ 0 := by
  have hsq : radialKernel κ x y ^ 2 ≤ κ 0 ^ 2 := by
    simpa [radialKernel_apply, dist_self, sq] using hpsd.sq_le_mul_diag x y
  by_contra! hgt
  have hsq' : κ 0 ^ 2 < radialKernel κ x y ^ 2 :=
    sq_lt_sq' (by linarith) hgt
  linarith

lemma radialKernel_isBoundedNonnegKernel {S : Type*} [PseudoMetricSpace S] {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ))
    (hnn : ∀ x y : S, 0 ≤ radialKernel κ x y) (hκ0 : 0 ≤ κ 0) :
    IsBoundedNonnegKernel (radialKernel (S := S) κ) (κ 0) :=
  ⟨hnn, radialKernel_le_zero hpsd hκ0⟩

theorem radialKernel_isMercerKernel {S : Type*} [PseudoMetricSpace S] {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ)) :
    IsMercerKernel (radialKernel (S := S) κ) :=
  isMercerKernel_of_posSemidef_bdd_diag hpsd (B := κ 0) fun x ↦ by
    simp [radialKernel_apply, dist_self]

theorem mercerAlphaMax_radialKernel {S : Type*} [PseudoMetricSpace S] [Nonempty S] {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ)) :
    mercerAlphaMax (radialKernel (S := S) κ) = κ 0 := by
  rw [mercerAlphaMax_eq_iSup_diag (radialKernel_isMercerKernel hpsd)]
  simp only [radialKernel_apply, dist_self, ciSup_const]

/-- Strict radial decay characterization: if $\kappa(r) < \kappa(0)$ for all $r > 0$, then a
probability profile attains $\langle q, G q \rangle = \kappa(0)$ iff $q$ is a Dirac delta. -/
theorem radialKernel_eq_diag_iff_single {S : Type*} [MetricSpace S] [DecidableEq S] {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ)) (hκ0 : 0 ≤ κ 0)
    (hstrict : ∀ r : ℝ, 0 < r → κ r < κ 0) {q : S → ℝ} (hq : IsProbProfile q) :
    kernelQuadForm (radialKernel κ) q = κ 0 ↔ ∃ x₀ : S, q = Pi.single x₀ 1 := by
  constructor
  · intro hq_eq
    have hM : ∀ a b : S, |radialKernel κ a b| ≤ κ 0 := fun a b ↦ by
      have hsq : radialKernel κ a b ^ 2 ≤ κ 0 ^ 2 := by
        simpa [radialKernel_apply, dist_self, sq] using hpsd.sq_le_mul_diag a b
      rw [abs_le]; constructor <;> nlinarith
    have hq_prod : Summable fun p : S × S ↦ q p.1 * q p.2 :=
      hq.summable.mul_of_nonneg hq.summable hq.nonneg hq.nonneg
    have hsum_one : ∑' p : S × S, q p.1 * q p.2 = 1 := by
      rw [hq_prod.tsum_prod]
      simp_rw [hq.summable.tsum_mul_left, hq.tsum_eq_one, mul_one, hq.tsum_eq_one]
    have hGq_prod : Summable fun p : S × S ↦ radialKernel κ p.1 p.2 * q p.1 * q p.2 :=
      summable_kernelQuadForm_prod hM hq.summable_abs
    have hdiff_zero : ∑' p : S × S, (κ 0 - radialKernel κ p.1 p.2) * (q p.1 * q p.2) = 0 := by
      have h1 : (fun p : S × S ↦ (κ 0 - radialKernel κ p.1 p.2) * (q p.1 * q p.2)) =
          fun p : S × S ↦ κ 0 * (q p.1 * q p.2) - radialKernel κ p.1 p.2 * q p.1 * q p.2 := by
        ext p; ring
      rw [h1, (hq_prod.mul_left (κ 0)).tsum_sub hGq_prod, hq_prod.tsum_mul_left, hsum_one, mul_one,
        ← kernelQuadForm_eq_tsum_prod hM hq.summable_abs, hq_eq, sub_self]
    have hdiff_sum : Summable fun p : S × S ↦ (κ 0 - radialKernel κ p.1 p.2) * (q p.1 * q p.2) :=
      (hq_prod.mul_left (κ 0)).sub hGq_prod |>.congr fun p ↦ by ring
    have hterm_zero (p : S × S) : (κ 0 - radialKernel κ p.1 p.2) * (q p.1 * q p.2) = 0 :=
      le_antisymm ((hdiff_sum.le_tsum p fun p' _ ↦ mul_nonneg (sub_nonneg.2
        (radialKernel_le_zero hpsd hκ0 p'.1 p'.2))
        (mul_nonneg (hq.nonneg p'.1) (hq.nonneg p'.2))).trans_eq hdiff_zero)
        (mul_nonneg (sub_nonneg.2 (radialKernel_le_zero hpsd hκ0 p.1 p.2))
          (mul_nonneg (hq.nonneg p.1) (hq.nonneg p.2)))
    have hx₀ : ∃ x₀ : S, 0 < q x₀ := by
      by_contra hnone; push Not at hnone
      have hq0 : q = 0 := funext fun x ↦ le_antisymm (hnone x) (hq.nonneg x)
      have h10 : (1 : ℝ) = 0 := (hasSum_zero.unique (hq0 ▸ hq.hasSum)).symm
      norm_num at h10
    rcases hx₀ with ⟨x₀, hx₀⟩
    have hy0 (y : S) (hy : y ≠ x₀) : q y = 0 := by
      have h := hterm_zero (x₀, y)
      rw [mul_eq_zero] at h
      rcases h with hk | hqmul
      · have hpos : 0 < dist x₀ y := dist_pos.2 hy.symm
        dsimp only at hk; rw [radialKernel_apply] at hk
        linarith [hstrict (dist x₀ y) hpos]
      · exact (eq_zero_or_eq_zero_of_mul_eq_zero hqmul).resolve_left hx₀.ne'
    have hq_x₀ : q x₀ = 1 := by
      have hs := hq.tsum_eq_one
      rw [tsum_eq_single x₀ fun y hy ↦ hy0 y hy] at hs
      exact hs
    refine ⟨x₀, funext fun y ↦ ?_⟩
    by_cases hy : y = x₀
    · subst hy; simp [hq_x₀]
    · simp [Pi.single_eq_of_ne hy, hy0 y hy]
  · rintro ⟨x₀, rfl⟩
    rw [kernelQuadForm_single, radialKernel_apply, dist_self]

/-- Exact Aronszajn barycenter payoff and sharp gelation bounds for radial positive-semidefinite
kernels $G(x, y) = \kappa(d(x, y))$. -/
theorem radialKernel_gelationTime_bounds {S : Type*} [PseudoMetricSpace S] [Nonempty S] {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ)) (hnn : ∀ x y : S, 0 ≤ radialKernel κ x y)
    {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (radialKernel κ) (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (radialKernel κ) m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (∀ t ∈ preGelInterval T_gel, alphaPayoff (radialKernel κ) m2 M2 t =
      ‖barycenter (aronszajnFeature hpsd) (normProfile m2 M2 t)‖ ^ 2) ∧
    ((ENNReal.ofReal (κ 0) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel ∧
      T_gel ≤ (ENNReal.ofReal
        (‖barycenter (aronszajnFeature hpsd) (normProfile m2 M2 0)‖ ^ 2) *
        ENNReal.ofReal (M2 0))⁻¹) := by
  have hκ0 : 0 ≤ κ 0 := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    simpa [radialKernel_apply, dist_self] using hpsd.nonneg_diag x₀
  have hG := radialKernel_isBoundedNonnegKernel hpsd hnn hκ0
  have hGm := radialKernel_isMercerKernel (S := S) hpsd
  have hmono := monotoneOn_of_hasDerivWithinAt_preGel hM2_ode fun t ht ↦ mul_nonneg
    (alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg t ht)) (sq_nonneg _)
  have hpos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t := fun t ht ↦
    hM2_pos.trans_le (hmono (zero_mem_preGelInterval hT_pos) ht ht.1)
  have hpsd' : Matrix.PosSemidef (radialKernel (S := S) κ) := hpsd
  have hC : ∀ x : S, ‖aronszajnFeature hpsd' x‖ ≤ Real.sqrt (κ 0) := fun x ↦
    Real.le_sqrt_of_sq_le (by rw [norm_sq_aronszajnFeature, radialKernel_apply, dist_self])
  have hrep : ∀ x y : S, radialKernel κ x y =
      ⟪aronszajnFeature hpsd' x, aronszajnFeature hpsd' y⟫_ℝ := fun x y ↦ by
    rw [inner_aronszajnFeature_fun, aronszajnFeature_apply, hpsd.symm y x]
  have hα_eq (t : ℝ) (ht : t ∈ preGelInterval T_gel) :
      alphaPayoff (radialKernel κ) m2 M2 t =
        ‖barycenter (aronszajnFeature hpsd') (normProfile m2 M2 t)‖ ^ 2 := by
    have hp := isProbProfile_normProfile (hm2_nonneg t ht) (hM2_hasSum t ht) (hpos t ht)
    rw [alphaPayoff_def, kernelQuadForm_eq_norm_barycenter_sq hC hrep hp.summable_abs]
  refine ⟨hα_eq, ?_, ?_⟩
  · have hlb := mercer_gelationTime_lower_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup
    rwa [mercerAlphaMax_radialKernel hpsd] at hlb
  · have hub := mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup
    rw [hα_eq 0 (zero_mem_preGelInterval hT_pos)] at hub
    exact le_trans hub (le_of_eq (by congr 2))

end RadialKernels

/-! ### Section 4: Cyclic Translation-Invariant Kernels on `ZMod L` -/

section CyclicKernels

/-- Cyclic translation-invariant spatial kernel $G(x, y) = g(x - y)$ on $\mathbb{Z}/L\mathbb{Z}$. -/
def cyclicKernel {L : ℕ} (g : ZMod L → ℝ) (x y : ZMod L) : ℝ := g (x - y)

theorem cyclicKernel_def {L : ℕ} (g : ZMod L → ℝ) : cyclicKernel g = fun x y ↦ g (x - y) := rfl

@[simp, grind =]
theorem cyclicKernel_apply {L : ℕ} (g : ZMod L → ℝ) (x y : ZMod L) :
    cyclicKernel g x y = g (x - y) := rfl

variable {L : ℕ} [NeZero L]

/-- Unitary discrete Fourier transform $\hat{f}(k) = L^{-1/2} \sum_{x \in \mathbb{Z}/L\mathbb{Z}}
f(x) e^{-2\pi i k x / L}$ for real-valued functions $f : \mathbb{Z}/L\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def unitaryDftFun (f : ZMod L → ℝ) (k : ZMod L) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * 𝓕 (fun x : ZMod L ↦ (f x : ℂ)) k

theorem unitaryDftFun_def (f : ZMod L → ℝ) (k : ZMod L) :
    unitaryDftFun f k = (Real.sqrt L : ℂ)⁻¹ * 𝓕 (fun x : ZMod L ↦ (f x : ℂ)) k := rfl

lemma unitaryDftFun_eq_unitaryDFT (f : ZMod L → ℝ) (k : ZMod L) :
    unitaryDftFun f k = ZMod.unitaryDFT L (WithLp.toLp 2 (fun x ↦ (f x : ℂ))) k := by
  simp only [unitaryDftFun_def, ZMod.unitaryDFT_apply]

lemma unitaryDftFun_apply (f : ZMod L → ℝ) (k : ZMod L) :
    unitaryDftFun f k = (Real.sqrt L : ℂ)⁻¹ *
      ∑ x : ZMod L, ZMod.stdAddChar (-(x * k)) * (f x : ℂ) := by
  simp only [unitaryDftFun_def, ZMod.dft_apply, smul_eq_mul]

private lemma stdAddChar_conj (a : ZMod L) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hmul : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ZMod.stdAddChar_apply, Circle.norm_coe]; norm_num
  have hinv : ZMod.stdAddChar (-a) * ZMod.stdAddChar a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ (by intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul)
    (hmul.trans hinv.symm)

private lemma stdAddChar_sub (a b : ZMod L) :
    ZMod.stdAddChar (a - b) = ZMod.stdAddChar a * ZMod.stdAddChar (-b) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]

lemma unitaryDftFun_im_eq_zero_of_even {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x)
    (k : ZMod L) : (unitaryDftFun g k).im = 0 := by
  have hstar : star (unitaryDftFun g k) = unitaryDftFun g k := by
    rw [unitaryDftFun_apply, star_mul, mul_comm, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    change ((Real.sqrt L : ℂ)⁻¹ *
      (starRingEnd ℂ) (∑ x : ZMod L, ZMod.stdAddChar (-(x * k)) * (g x : ℂ))) = _
    rw [map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun x ↦ ?_
    rw [Equiv.neg_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def,
      stdAddChar_conj, neg_neg, neg_mul, neg_neg, heven x, mul_comm]
  exact Complex.conj_eq_iff_im.1 hstar

lemma unitaryDftFun_ofReal_re_of_even {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x)
    (k : ZMod L) : ((unitaryDftFun g k).re : ℂ) = unitaryDftFun g k :=
  Complex.ext rfl (unitaryDftFun_im_eq_zero_of_even heven k).symm

lemma cyclicKernel_fourier_expansion {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x)
    (x y : ZMod L) :
    (g (x - y) : ℂ) = (Real.sqrt L : ℂ)⁻¹ *
      ∑ k : ZMod L, ((unitaryDftFun g k).re : ℂ) * ZMod.stdAddChar (k * (x - y)) := by
  have hsq : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg L)
  have hinv := congrFun
    ((ZMod.dft (N := L) (E := ℂ)).symm_apply_apply (fun z : ZMod L ↦ (g z : ℂ))) (x - y)
  rw [ZMod.invDFT_apply, smul_eq_mul] at hinv
  calc (g (x - y) : ℂ) = (L : ℂ)⁻¹ * ∑ k : ZMod L,
        ZMod.stdAddChar (k * (x - y)) * 𝓕 (fun z : ZMod L ↦ (g z : ℂ)) k := by
        simpa [smul_eq_mul] using hinv.symm
    _ = (Real.sqrt L : ℂ)⁻¹ * ∑ k : ZMod L,
          unitaryDftFun g k * ZMod.stdAddChar (k * (x - y)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [unitaryDftFun_def, ← hsq]
        ring
    _ = (Real.sqrt L : ℂ)⁻¹ * ∑ k : ZMod L,
          ((unitaryDftFun g k).re : ℂ) * ZMod.stdAddChar (k * (x - y)) := by
        refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [unitaryDftFun_ofReal_re_of_even heven k]

private noncomputable def complexToRealVec (v : ZMod L → ℂ) :
    EuclideanSpace ℝ (ZMod L × Fin 2) :=
  WithLp.toLp 2 fun p : ZMod L × Fin 2 ↦ if p.2 = 0 then (v p.1).re else (v p.1).im

private lemma inner_complexToRealVec (u v : ZMod L → ℂ) :
    ⟪complexToRealVec u, complexToRealVec v⟫_ℝ =
      ∑ k : ZMod L, ((u k).re * (v k).re + (u k).im * (v k).im) := by
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, complexToRealVec, PiLp.toLp_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem cyclicKernel_isMercerKernel {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x)
    (hhat_nn : ∀ k, 0 ≤ (unitaryDftFun g k).re) : IsMercerKernel (cyclicKernel g) := by
  let c : ℝ := (Real.sqrt (Real.sqrt L))⁻¹
  let Φ_ℂ (x k : ZMod L) : ℂ :=
    (c * Real.sqrt (unitaryDftFun g k).re : ℝ) * (ZMod.stdAddChar (-(k * x)) : ℂ)
  let Φ (x : ZMod L) : EuclideanSpace ℝ (ZMod L × Fin 2) := complexToRealVec (Φ_ℂ x)
  have hc2 : c * c = (Real.sqrt L)⁻¹ := by
    dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg L)]
  have hinner (x y : ZMod L) : ⟪Φ x, Φ y⟫_ℝ = g (x - y) := by
    have hC : ((g (x - y) : ℝ) : ℂ) = ∑ k : ZMod L, star (Φ_ℂ x k) * Φ_ℂ y k := by
      rw [cyclicKernel_fourier_expansion heven x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hreR : (c * Real.sqrt (unitaryDftFun g k).re) *
          (c * Real.sqrt (unitaryDftFun g k).re) = (Real.sqrt L)⁻¹ * (unitaryDftFun g k).re := by
        calc (c * Real.sqrt (unitaryDftFun g k).re) * (c * Real.sqrt (unitaryDftFun g k).re)
            = (c * c) * (Real.sqrt (unitaryDftFun g k).re * Real.sqrt (unitaryDftFun g k).re) :=
              by ring
          _ = (Real.sqrt L)⁻¹ * (unitaryDftFun g k).re := by
              rw [hc2, Real.mul_self_sqrt (hhat_nn k)]
      have hre : ((c * Real.sqrt (unitaryDftFun g k).re : ℝ) : ℂ) *
          ((c * Real.sqrt (unitaryDftFun g k).re : ℝ) : ℂ) =
          (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) := by
        exact_mod_cast hreR
      dsimp only [Φ_ℂ]
      rw [star_mul, mul_comm (star _), Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        stdAddChar_conj, neg_neg]
      calc (Real.sqrt L : ℂ)⁻¹ * (((unitaryDftFun g k).re : ℂ) * ZMod.stdAddChar (k * (x - y)))
          = ((c * Real.sqrt (unitaryDftFun g k).re : ℝ) : ℂ) *
              ((c * Real.sqrt (unitaryDftFun g k).re : ℝ) : ℂ) *
              ((ZMod.stdAddChar (k * x) : ℂ) * (ZMod.stdAddChar (-(k * y)) : ℂ)) := by
            rw [← mul_assoc, ← hre, mul_sub, stdAddChar_sub]
        _ = _ := by ring
    have hreC : g (x - y) = ∑ k : ZMod L, (star (Φ_ℂ x k) * Φ_ℂ y k).re := by
      have hre' := congrArg Complex.re hC
      rw [Complex.ofReal_re] at hre'
      simpa [Complex.re_sum] using hre'
    rw [inner_complexToRealVec, hreC]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.mul_re]
  refine IsMercerKernel.of_hilbert Φ (Real.sqrt (∑ k : ZMod L, ‖Φ_ℂ 0 k‖ ^ 2)) (fun x ↦ ?_)
    fun x y ↦ by rw [cyclicKernel_apply, hinner x y]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealVec]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnorm_eq : ‖Φ_ℂ x k‖ = ‖Φ_ℂ 0 k‖ := by
    dsimp [Φ_ℂ]
    rw [norm_mul, norm_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
      Circle.norm_coe, Circle.norm_coe]
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_eq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

theorem kernelQuadForm_cyclicKernel {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x)
    (q : ZMod L → ℝ) :
    kernelQuadForm (cyclicKernel g) q =
      Real.sqrt L * ∑ k : ZMod L, (unitaryDftFun g k).re * ‖unitaryDftFun q k‖ ^ 2 := by
  have hC : ((kernelQuadForm (cyclicKernel g) q : ℝ) : ℂ) =
      ((Real.sqrt L * ∑ k : ZMod L, (unitaryDftFun g k).re * ‖unitaryDftFun q k‖ ^ 2 : ℝ) :
        ℂ) := by
    rw [kernelQuadForm_def, tsum_fintype]
    simp_rw [tsum_fintype, cyclicKernel_apply]
    push_cast
    have hsum : ∑ x : ZMod L, ∑ y : ZMod L, (g (x - y) : ℂ) * (q x : ℂ) * (q y : ℂ) =
        ∑ k : ZMod L, (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
          (∑ x : ZMod L, ZMod.stdAddChar (k * x) * (q x : ℂ)) *
          (∑ y : ZMod L, ZMod.stdAddChar (-(k * y)) * (q y : ℂ)) := by
      calc ∑ x : ZMod L, ∑ y : ZMod L, (g (x - y) : ℂ) * (q x : ℂ) * (q y : ℂ)
          = ∑ x : ZMod L, ∑ y : ZMod L, ∑ k : ZMod L,
              (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
                (ZMod.stdAddChar (k * x) * (q x : ℂ)) *
                (ZMod.stdAddChar (-(k * y)) * (q y : ℂ)) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [cyclicKernel_fourier_expansion heven x y, Finset.mul_sum, Finset.sum_mul,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_sub, stdAddChar_sub]; ring
        _ = ∑ x : ZMod L, ∑ k : ZMod L, ∑ y : ZMod L,
              (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
                (ZMod.stdAddChar (k * x) * (q x : ℂ)) *
                (ZMod.stdAddChar (-(k * y)) * (q y : ℂ)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : ZMod L, ∑ x : ZMod L, ∑ y : ZMod L,
              (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
                (ZMod.stdAddChar (k * x) * (q x : ℂ)) *
                (ZMod.stdAddChar (-(k * y)) * (q y : ℂ)) := Finset.sum_comm
        _ = ∑ k : ZMod L, (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
              (∑ x : ZMod L, ZMod.stdAddChar (k * x) * (q x : ℂ)) *
              (∑ y : ZMod L, ZMod.stdAddChar (-(k * y)) * (q y : ℂ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc ∑ x : ZMod L, ∑ y : ZMod L, (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
                  (ZMod.stdAddChar (k * x) * (q x : ℂ)) *
                  (ZMod.stdAddChar (-(k * y)) * (q y : ℂ))
                = ∑ x : ZMod L, ((Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
                    (ZMod.stdAddChar (k * x) * (q x : ℂ))) *
                    (∑ y : ZMod L, ZMod.stdAddChar (-(k * y)) * (q y : ℂ)) :=
                  Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
              _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum]
    have hL : (Real.sqrt L : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos L))).ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj : ∑ x : ZMod L, ZMod.stdAddChar (k * x) * (q x : ℂ) =
        (Real.sqrt L : ℂ) * star (unitaryDftFun q k) := by
      rw [unitaryDftFun_apply, star_mul, mul_comm (star _), star_inv₀, Complex.star_def,
        Complex.conj_ofReal, mul_inv_cancel_left₀ hL, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RingHom.map_mul, Complex.conj_ofReal, ← Complex.star_def,
        stdAddChar_conj, neg_neg, mul_comm x k]
    have hdft : ∑ y : ZMod L, ZMod.stdAddChar (-(k * y)) * (q y : ℂ) =
        (Real.sqrt L : ℂ) * unitaryDftFun q k := by
      rw [unitaryDftFun_apply, mul_inv_cancel_left₀ hL]
      refine Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm k y]
    rw [hconj, hdft]
    have hmul : (Real.sqrt L : ℂ)⁻¹ * ((unitaryDftFun g k).re : ℂ) *
        ((Real.sqrt L : ℂ) * star (unitaryDftFun q k)) *
        ((Real.sqrt L : ℂ) * unitaryDftFun q k) =
        (Real.sqrt L : ℂ) * ((unitaryDftFun g k).re : ℂ) *
          (star (unitaryDftFun q k) * unitaryDftFun q k) := by
      field_simp [hL]
    rw [hmul, Complex.star_def, Complex.conj_mul']; ring
  exact Complex.ofReal_injective hC

theorem g_zero_eq_sum_unitaryDft {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x) :
    g 0 = (Real.sqrt L)⁻¹ * ∑ k : ZMod L, (unitaryDftFun g k).re := by
  have h := cyclicKernel_fourier_expansion heven 0 0
  simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  have hsqrt : ((Real.sqrt L : ℂ)⁻¹).re = (Real.sqrt L)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [Complex.mul_re, hsqrt, ← Complex.ofReal_inv, Complex.ofReal_im, zero_mul, sub_zero] at hre
  simpa [Complex.re_sum] using hre

theorem mercerAlphaMax_cyclicKernel {g : ZMod L → ℝ} (heven : ∀ x, g (-x) = g x)
    (hhat_nn : ∀ k, 0 ≤ (unitaryDftFun g k).re) :
    mercerAlphaMax (cyclicKernel g) = g 0 := by
  rw [mercerAlphaMax_eq_iSup_diag (cyclicKernel_isMercerKernel heven hhat_nn)]
  simp only [cyclicKernel_apply, sub_self, ciSup_const]

theorem sum_norm_unitaryDftFun_sq (q : ZMod L → ℝ) :
    ∑ k : ZMod L, ‖unitaryDftFun q k‖ ^ 2 = ∑ x : ZMod L, (q x) ^ 2 := by
  have hnorm := (ZMod.unitaryDFT L).norm_map (WithLp.toLp 2 fun x : ZMod L ↦ (q x : ℂ))
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa [unitaryDftFun_eq_unitaryDFT, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsq

lemma sum_norm_unitaryDftFun_sq_le_one {q : ZMod L → ℝ} (hq : IsProbProfile q) :
    ∑ k : ZMod L, ‖unitaryDftFun q k‖ ^ 2 ≤ 1 := by
  rw [sum_norm_unitaryDftFun_sq]
  calc ∑ x : ZMod L, (q x) ^ 2 ≤ ∑ x : ZMod L, q x := Finset.sum_le_sum fun x _ ↦ by
        nlinarith [hq.nonneg x, hq.le_one x]
    _ = 1 := by simpa [tsum_fintype] using hq.tsum_eq_one

/-- Exact Plancherel formulas and Fourier gelation bounds for cyclic positive-semidefinite
kernels $G(x, y) = g(x - y)$ on $\mathbb{Z}/L\mathbb{Z}$. -/
theorem cyclicKernel_gelationTime_bounds {g : ZMod L → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (heven : ∀ x, g (-x) = g x) (hhat_nn : ∀ k, 0 ≤ (unitaryDftFun g k).re)
    {m2 : ℝ → ZMod L → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (cyclicKernel g) (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (cyclicKernel g) m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (∀ t ∈ preGelInterval T_gel, alphaPayoff (cyclicKernel g) m2 M2 t =
      Real.sqrt L *
        ∑ k : ZMod L, (unitaryDftFun g k).re * ‖unitaryDftFun (normProfile m2 M2 t) k‖ ^ 2) ∧
    (g 0 ≤ Real.sqrt L * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re)) ∧
    ((ENNReal.ofReal (Real.sqrt L *
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re)) *
        ENNReal.ofReal (M2 0))⁻¹ ≤
      (ENNReal.ofReal (g 0) * ENNReal.ofReal (M2 0))⁻¹ ∧
      (ENNReal.ofReal (g 0) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel ∧
      T_gel ≤ (ENNReal.ofReal (Real.sqrt L *
        ∑ k : ZMod L, (unitaryDftFun g k).re *
          ‖unitaryDftFun (normProfile m2 M2 0) k‖ ^ 2) * ENNReal.ofReal (M2 0))⁻¹) := by
  have hGm := cyclicKernel_isMercerKernel heven hhat_nn
  have hG : IsBoundedNonnegKernel (cyclicKernel g) (g 0) := ⟨fun x y ↦ hg_nn (x - y), fun x y ↦ by
    have hsq : (cyclicKernel g x y) ^ 2 ≤ g 0 * g 0 := by
      simpa [cyclicKernel_apply, sub_self] using hGm.sq_le_mul_diag x y
    nlinarith [hg_nn (x - y), hg_nn 0]⟩
  have hα_eq (t : ℝ) (_ : t ∈ preGelInterval T_gel) :
      alphaPayoff (cyclicKernel g) m2 M2 t = Real.sqrt L *
        ∑ k : ZMod L, (unitaryDftFun g k).re * ‖unitaryDftFun (normProfile m2 M2 t) k‖ ^ 2 := by
    rw [alphaPayoff_def, kernelQuadForm_cyclicKernel heven]
  have hpeak : g 0 ≤ Real.sqrt L *
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re) := by
    rw [g_zero_eq_sum_unitaryDft heven]
    have hsum_le : ∑ k : ZMod L, (unitaryDftFun g k).re ≤
        (L : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re) := by
      calc ∑ k : ZMod L, (unitaryDftFun g k).re
          ≤ ∑ _k : ZMod L,
              Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re) :=
            Finset.sum_le_sum fun k _ ↦
              Finset.le_sup' (fun k ↦ (unitaryDftFun g k).re) (Finset.mem_univ k)
        _ = (L : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re) := by
            simp [ZMod.card]
    have hsq : (Real.sqrt L)⁻¹ * (L : ℝ) = Real.sqrt L := by
      have hpos : 0 < Real.sqrt L := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos L))
      calc (Real.sqrt L)⁻¹ * (L : ℝ)
          = (Real.sqrt L)⁻¹ * (Real.sqrt L * Real.sqrt L) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg L)]
        _ = Real.sqrt L := by field_simp [hpos.ne']
    calc (Real.sqrt L)⁻¹ * ∑ k : ZMod L, (unitaryDftFun g k).re
        ≤ (Real.sqrt L)⁻¹ * ((L : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Real.sqrt_nonneg L))
      _ = Real.sqrt L * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re) := by
          rw [← mul_assoc, hsq]
  have hlb := mercer_gelationTime_lower_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup
  have hub := mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup
  rw [mercerAlphaMax_cyclicKernel heven hhat_nn] at hlb
  rw [hα_eq 0 (zero_mem_preGelInterval hT_pos)] at hub
  refine ⟨hα_eq, hpeak, ENNReal.inv_le_inv.2 (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpeak) _),
    hlb, hub⟩

end CyclicKernels

/-! ### Section 5: Reversible Markov Semigroup Kernels and Asymmetric Normalization -/

section ReversibleMarkovSemigroup

/-- Symmetrized Markov kernel $S_s(x, y) = \sqrt{\pi(x)/\pi(y)}\,P_s(x, y)$. -/
noncomputable def symmMarkovKernel {S : Type*} (P : S → S → ℝ) (π : S → ℝ) (x y : S) : ℝ :=
  Real.sqrt (π x / π y) * P x y

theorem symmMarkovKernel_def {S : Type*} (P : S → S → ℝ) (π : S → ℝ) :
    symmMarkovKernel P π = fun x y ↦ Real.sqrt (π x / π y) * P x y := rfl

@[simp, grind =]
theorem symmMarkovKernel_apply {S : Type*} (P : S → S → ℝ) (π : S → ℝ) (x y : S) :
    symmMarkovKernel P π x y = Real.sqrt (π x / π y) * P x y := rfl

lemma symmMarkovKernel_diag {S : Type*} (P : S → S → ℝ) {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (x : S) : symmMarkovKernel P π x x = P x x := by
  simp [symmMarkovKernel_apply, div_self (hπ x).ne']

lemma symmMarkovKernel_symm {S : Type*} {P : S → S → ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (x y : S) :
    symmMarkovKernel P π x y = symmMarkovKernel P π y x := by
  have hx : 0 < π x := hπ x
  have hy : 0 < π y := hπ y
  rw [symmMarkovKernel_apply, symmMarkovKernel_apply]
  have hP : P x y = (π y / π x) * P y x := by
    rw [div_mul_eq_mul_div, ← hrev x y]; field_simp [hx.ne']
  rw [hP, ← mul_assoc, show Real.sqrt (π x / π y) * (π y / π x) = Real.sqrt (π y / π x) by
    rw [Real.sqrt_div hx.le, Real.sqrt_div hy.le]
    have hsx : 0 < Real.sqrt (π x) := Real.sqrt_pos.2 hx
    have hsy : 0 < Real.sqrt (π y) := Real.sqrt_pos.2 hy
    calc (Real.sqrt (π x) / Real.sqrt (π y)) * (π y / π x)
        = (Real.sqrt (π x) / Real.sqrt (π y)) *
            ((Real.sqrt (π y) * Real.sqrt (π y)) / (Real.sqrt (π x) * Real.sqrt (π x))) := by
          rw [Real.mul_self_sqrt hx.le, Real.mul_self_sqrt hy.le]
      _ = Real.sqrt (π y) / Real.sqrt (π x) := by field_simp [hsx.ne', hsy.ne']]

lemma symmMarkovKernel_isPosSemidefKernel {S : Type*} {P_half P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hrev_half : ∀ x y, π x * P_half x y = π y * P_half y x)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (hsemi : ∀ x y, HasSum (fun z ↦ P_half x z * P_half z y) (P x y)) :
    IsPosSemidefKernel (symmMarkovKernel P π) := by
  rw [isPosSemidefKernel_iff_finite_sum]
  refine ⟨symmMarkovKernel_symm hπ hrev, fun n x c ↦ ?_⟩
  let Φ (u z : S) : ℝ := symmMarkovKernel P_half π u z
  have hΦ_prod (u v z : S) :
      Real.sqrt (π u / π v) * (P_half u z * P_half z v) = Φ u z * Φ v z := by
    dsimp [Φ, symmMarkovKernel]
    have hzv : P_half z v = (π v / π z) * P_half v z := by
      rw [div_mul_eq_mul_div, ← hrev_half z v]; field_simp [(hπ z).ne']
    rw [hzv]
    have hs : Real.sqrt (π u / π v) * (π v / π z) =
        Real.sqrt (π u / π z) * Real.sqrt (π v / π z) := by
      simp only [Real.sqrt_div (hπ _).le]
      have hsu : 0 < Real.sqrt (π u) := Real.sqrt_pos.2 (hπ u)
      have hsv : 0 < Real.sqrt (π v) := Real.sqrt_pos.2 (hπ v)
      have hsz : 0 < Real.sqrt (π z) := Real.sqrt_pos.2 (hπ z)
      calc (Real.sqrt (π u) / Real.sqrt (π v)) * (π v / π z)
          = (Real.sqrt (π u) / Real.sqrt (π v)) *
              ((Real.sqrt (π v) * Real.sqrt (π v)) / (Real.sqrt (π z) * Real.sqrt (π z))) := by
            rw [Real.mul_self_sqrt (hπ v).le, Real.mul_self_sqrt (hπ z).le]
        _ = (Real.sqrt (π u) / Real.sqrt (π z)) * (Real.sqrt (π v) / Real.sqrt (π z)) := by
            field_simp [hsu.ne', hsv.ne', hsz.ne']
    calc Real.sqrt (π u / π v) * (P_half u z * ((π v / π z) * P_half v z))
        = (Real.sqrt (π u / π v) * (π v / π z)) * (P_half u z * P_half v z) := by ring
      _ = _ := by rw [hs]; ring
  have hsum_eq (u v : S) : Summable (fun z ↦ Φ u z * Φ v z) ∧
      ∑' z : S, Φ u z * Φ v z = symmMarkovKernel P π u v := by
    have hs : HasSum (fun z ↦ Real.sqrt (π u / π v) * (P_half u z * P_half z v))
        (symmMarkovKernel P π u v) := (hsemi u v).mul_left (Real.sqrt (π u / π v))
    have hs' : HasSum (fun z ↦ Φ u z * Φ v z) (symmMarkovKernel P π u v) :=
      hs.congr_fun fun z ↦ (hΦ_prod u v z).symm
    exact ⟨hs'.summable, hs'.tsum_eq⟩
  have hsum_rw : ∑ i : Fin n, ∑ j : Fin n, c i * c j * symmMarkovKernel P π (x i) (x j) =
      ∑' z : S, (∑ i : Fin n, c i * Φ (x i) z) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, c i * c j * symmMarkovKernel P π (x i) (x j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑' z : S, c i * c j * (Φ (x i) z * Φ (x j) z) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← (hsum_eq (x i) (x j)).2, (hsum_eq (x i) (x j)).1.tsum_mul_left]
      _ = ∑ i : Fin n, ∑' z : S, ∑ j : Fin n, c i * c j * (Φ (x i) z * Φ (x j) z) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Summable.tsum_finsetSum fun j _ ↦ (hsum_eq (x i) (x j)).1.mul_left _).symm
      _ = ∑' z : S, ∑ i : Fin n, ∑ j : Fin n, c i * c j * (Φ (x i) z * Φ (x j) z) := by
          exact (Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦
            (hsum_eq (x i) (x j)).1.mul_left _).symm
      _ = ∑' z : S, (∑ i : Fin n, c i * Φ (x i) z) ^ 2 := by
          refine tsum_congr fun z ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_rw]
  exact tsum_nonneg fun z ↦ sq_nonneg _

theorem symmMarkovKernel_isBoundedNonnegKernel {S : Type*} {P_half P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hP_nn : ∀ x y, 0 ≤ P x y) (hP_row : ∀ x, HasSum (P x) 1)
    (hrev_half : ∀ x y, π x * P_half x y = π y * P_half y x)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (hsemi : ∀ x y, HasSum (fun z ↦ P_half x z * P_half z y) (P x y)) :
    IsBoundedNonnegKernel (symmMarkovKernel P π) 1 := by
  have hpsd := symmMarkovKernel_isPosSemidefKernel hπ hrev_half hrev hsemi
  have hnn : ∀ x y, 0 ≤ symmMarkovKernel P π x y := fun x y ↦
    mul_nonneg (Real.sqrt_nonneg _) (hP_nn x y)
  have hdiag (x : S) : symmMarkovKernel P π x x ≤ 1 := by
    rw [symmMarkovKernel_diag P hπ x]
    have hle := (hP_row x).summable.le_tsum x fun y _ ↦ hP_nn x y
    rwa [(hP_row x).tsum_eq] at hle
  refine ⟨hnn, fun x y ↦ ?_⟩
  have hsq : symmMarkovKernel P π x y ^ 2 ≤ 1 := by
    calc symmMarkovKernel P π x y ^ 2
        ≤ symmMarkovKernel P π x x * symmMarkovKernel P π y y := hpsd.sq_le_mul_diag x y
      _ ≤ 1 * 1 := mul_le_mul (hdiag x) (hdiag y)
          (by rw [symmMarkovKernel_diag P hπ y]; exact hP_nn y y) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [hnn x y]

theorem symmMarkovKernel_isMercerKernel {S : Type*} {P_half P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hP_nn : ∀ x y, 0 ≤ P x y) (hP_row : ∀ x, HasSum (P x) 1)
    (hrev_half : ∀ x y, π x * P_half x y = π y * P_half y x)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (hsemi : ∀ x y, HasSum (fun z ↦ P_half x z * P_half z y) (P x y)) :
    IsMercerKernel (symmMarkovKernel P π) := by
  have hpsd := symmMarkovKernel_isPosSemidefKernel hπ hrev_half hrev hsemi
  have hG := symmMarkovKernel_isBoundedNonnegKernel hπ hP_nn hP_row hrev_half hrev hsemi
  exact isMercerKernel_of_posSemidef_bdd_diag hpsd fun x ↦ hG.le x x

theorem mercerAlphaMax_symmMarkovKernel {S : Type*} {P_half P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hP_nn : ∀ x y, 0 ≤ P x y) (hP_row : ∀ x, HasSum (P x) 1)
    (hrev_half : ∀ x y, π x * P_half x y = π y * P_half y x)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (hsemi : ∀ x y, HasSum (fun z ↦ P_half x z * P_half z y) (P x y)) :
    mercerAlphaMax (symmMarkovKernel P π) = ⨆ x : S, P x x := by
  rw [mercerAlphaMax_eq_iSup_diag
    (symmMarkovKernel_isMercerKernel hπ hP_nn hP_row hrev_half hrev hsemi)]
  exact iSup_congr fun x ↦ symmMarkovKernel_diag P hπ x

section FiniteMarkovSpectral

lemma symmMarkovKernel_eq_symmetrizedMarkov {S : Type*} (P : Matrix S S ℝ) {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (x y : S) :
    symmMarkovKernel (fun a b ↦ P a b) π x y = Matrix.symmetrizedMarkov P π x y := by
  rw [symmMarkovKernel_apply, Matrix.symmetrizedMarkov_apply, Real.sqrt_div (hπ x).le]
  ring

lemma symmetrizedMarkov_isPosSemidef_of_sq {S : Type*} [Fintype S]
    {P_half P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hrev_half : ProbabilityTheory.IsReversibleMeasure P_half π) (hsq : P = P_half * P_half) :
    (Matrix.symmetrizedMarkov P π).PosSemidef := by
  classical
  have hsym_half : (Matrix.symmetrizedMarkov P_half π).IsSymm :=
    Matrix.isSymm_symmetrizedMarkov hrev_half hπ
  have hmul : Matrix.symmetrizedMarkov P π =
      Matrix.symmetrizedMarkov P_half π * Matrix.symmetrizedMarkov P_half π := by
    rw [← pow_two, Matrix.symmetrizedMarkov_pow hπ 2, pow_two, hsq]
  refine TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun x ↦ WithLp.toLp 2 (Matrix.symmetrizedMarkov P_half π x)) fun x y ↦ ?_
  rw [hmul, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [star_trivial, PiLp.toLp_apply, PiLp.toLp_apply, hsym_half.apply z y, mul_comm]

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma eigenvalues_symmetrizedMarkov_mem_Icc {P_half P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hπ : ∀ x, 0 < π x)
    (hrev_half : ProbabilityTheory.IsReversibleMeasure P_half π)
    (hrev : ProbabilityTheory.IsReversibleMeasure P π) (hsq : P = P_half * P_half)
    (k : S) :
    0 ≤ (Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)).eigenvalues k ∧
      (Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)).eigenvalues k ≤
        1 := by
  have hpsd := symmetrizedMarkov_isPosSemidef_of_sq hπ hrev_half hsq
  have hS := Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)
  have hnn : 0 ≤ hS.eigenvalues k := hpsd.eigenvalues_nonneg k
  refine ⟨hnn, ?_⟩
  let u : EuclideanSpace ℝ S := hS.eigenvectorBasis k
  let w : S → ℝ := fun x ↦ (Real.sqrt (π x))⁻¹ * u x
  have hu_ne : ∃ x : S, u x ≠ 0 := by
    by_contra h0; push Not at h0
    have hzero : hS.eigenvectorBasis k = 0 := by ext x; exact h0 x
    have h1 := hS.eigenvectorBasis.orthonormal.1 k
    rw [hzero, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨x₁, hx₁⟩ := hu_ne
  have hne : w x₁ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (hπ x₁)).ne') hx₁
  have : Nonempty S := ⟨x₁⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.univ.exists_max_image (fun x ↦ |w x|) Finset.univ_nonempty
  have hmax_pos : 0 < |w x₀| := (abs_pos.2 hne).trans_le (hx₀ x₁ (Finset.mem_univ x₁))
  have hPw (x : S) : (P *ᵥ w) x = hS.eigenvalues k * w x := by
    have hmul := congrFun (hS.mulVec_eigenvectorBasis k) x
    have hrow : (P *ᵥ w) x = (Real.sqrt (π x))⁻¹ *
        ((Matrix.symmetrizedMarkov P π) *ᵥ ⇑u) x := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, w]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.symmetrizedMarkov_apply]
      have hsx : Real.sqrt (π x) ≠ 0 := (Real.sqrt_pos.2 (hπ x)).ne'
      have hsy : Real.sqrt (π y) ≠ 0 := (Real.sqrt_pos.2 (hπ y)).ne'
      field_simp [hsx, hsy]
    rw [hrow, hmul, Pi.smul_apply, smul_eq_mul]
    dsimp [w]; ring
  have hbd : hS.eigenvalues k * |w x₀| ≤ |w x₀| := by
    calc hS.eigenvalues k * |w x₀|
        = |hS.eigenvalues k| * |w x₀| := by rw [abs_of_nonneg hnn]
      _ = |hS.eigenvalues k * w x₀| := (abs_mul _ _).symm
      _ = |(P *ᵥ w) x₀| := by rw [hPw x₀]
      _ = |∑ y : S, P x₀ y * w y| := rfl
      _ ≤ ∑ y : S, |P x₀ y * w y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : S, P x₀ y * |w y| := Finset.sum_congr rfl fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hP.nonneg x₀ y)]
      _ ≤ ∑ y : S, P x₀ y * |w x₀| := Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hx₀ y (Finset.mem_univ y)) (hP.nonneg x₀ y)
      _ = |w x₀| := by rw [← Finset.sum_mul, hP.row_sum x₀, one_mul]
  exact le_of_mul_le_mul_right (hbd.trans_eq (one_mul _).symm) hmax_pos

theorem kernelQuadForm_symmMarkovKernel_spectral {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : ProbabilityTheory.IsReversibleMeasure P π) (q : S → ℝ) :
    let hS := Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)
    kernelQuadForm (symmMarkovKernel (fun a b ↦ P a b) π) q =
      ∑ k : S, hS.eigenvalues k * (∑ x : S, q x * hS.eigenvectorBasis k x) ^ 2 := by
  intro hS
  let S_mat := Matrix.symmetrizedMarkov P π
  let b := hS.eigenvectorBasis
  let σ := hS.eigenvalues
  let v : EuclideanSpace ℝ S := WithLp.toLp 2 q
  have hv : ∑ k : S, (b.repr v k) • b k = v := b.sum_repr v
  have hlin_b (k : S) : Matrix.toEuclideanLin S_mat (b k) = σ k • b k := by
    change Matrix.toLpLin 2 2 S_mat (b k) = σ k • b k
    rw [Matrix.toLpLin_apply]
    ext x
    rw [WithLp.ofLp_toLp, hS.mulVec_eigenvectorBasis k]
    rfl
  have hlin_v : Matrix.toEuclideanLin S_mat v = ∑ k : S, (b.repr v k * σ k) • b k := by
    conv_lhs => rw [← hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hlin_b k, smul_smul]
  have hlhs : kernelQuadForm (symmMarkovKernel (fun a b ↦ P a b) π) q =
      ⟪v, Matrix.toEuclideanLin S_mat v⟫_ℝ := by
    rw [kernelQuadForm_def, tsum_fintype, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_fintype]
    change (∑ y : S, symmMarkovKernel (fun a b ↦ P a b) π x y * q x * q y) =
      (Matrix.toLpLin 2 2 S_mat v).ofLp x * star (v.ofLp x)
    rw [star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [symmMarkovKernel_eq_symmetrizedMarkov P hπ x y]
    change P.symmetrizedMarkov π x y * q x * q y = P.symmetrizedMarkov π x y * q y * q x
    ring
  have hrepr (k : S) : b.repr v k = ∑ x : S, q x * b k x := by
    rw [b.repr_apply_apply v k, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [v]
  have hrhs : ⟪v, ∑ k : S, (b.repr v k * σ k) • b k⟫_ℝ =
      ∑ k : S, σ k * (∑ x : S, q x * b k x) ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply, hrepr k]; ring
  rw [hlhs, hlin_v, hrhs]

theorem sum_eigenbasis_coeff_sq {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hrev : ProbabilityTheory.IsReversibleMeasure P π) (q : S → ℝ) :
    let hS := Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)
    ∑ k : S, (∑ x : S, q x * hS.eigenvectorBasis k x) ^ 2 = ∑ x : S, q x ^ 2 := by
  intro hS
  let b := hS.eigenvectorBasis
  let v : EuclideanSpace ℝ S := WithLp.toLp 2 q
  have hnorm := b.repr.norm_map v
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  have hrepr (k : S) : b.repr v k = ∑ x : S, q x * b k x := by
    rw [b.repr_apply_apply v k, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; simp [v]
  simpa [hrepr, Real.norm_eq_abs, sq_abs] using hsq

/-- Exact spectral payoff expansion and three-tier gelation bounds for finite reversible Markov
semigroup kernels $S_s = S_{s/2}^2$. -/
theorem symmMarkovKernel_gelationTime_bounds [Nonempty S] {P_half P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hπ : ∀ x, 0 < π x)
    (hrev_half : ProbabilityTheory.IsReversibleMeasure P_half π)
    (hrev : ProbabilityTheory.IsReversibleMeasure P π) (hsq : P = P_half * P_half)
    {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec (symmMarkovKernel (fun a b ↦ P a b) π) (m2 t) x)
        (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff (symmMarkovKernel (fun a b ↦ P a b) π) m2 M2 t * M2 t ^ 2)
        (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    let hS := Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)
    (∀ k : S, 0 ≤ hS.eigenvalues k ∧ hS.eigenvalues k ≤ 1) ∧
    (∀ t ∈ preGelInterval T_gel,
      alphaPayoff (symmMarkovKernel (fun a b ↦ P a b) π) m2 M2 t =
        ∑ k : S, hS.eigenvalues k *
          (∑ x : S, normProfile m2 M2 t x * hS.eigenvectorBasis k x) ^ 2) ∧
    (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x) ≤
      Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues) ∧
    ((ENNReal.ofReal (M2 0 * Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues))⁻¹ ≤
      (ENNReal.ofReal (M2 0 * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x)))⁻¹ ∧
      (ENNReal.ofReal (M2 0 * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x)))⁻¹ ≤
        T_gel ∧
      T_gel ≤ (ENNReal.ofReal (M2 0 * ∑ k : S, hS.eigenvalues k *
        (∑ x : S, normProfile m2 M2 0 x * hS.eigenvectorBasis k x) ^ 2))⁻¹) := by
  intro hS
  have heig : ∀ k : S, 0 ≤ hS.eigenvalues k ∧ hS.eigenvalues k ≤ 1 :=
    eigenvalues_symmetrizedMarkov_mem_Icc hP hπ hrev_half hrev hsq
  have hsemi : ∀ x y : S, HasSum (fun z ↦ P_half x z * P_half z y) (P x y) := fun x y ↦ by
    have heq : ∑ z : S, P_half x z * P_half z y = P x y := by
      rw [hsq, Matrix.mul_apply]
    exact heq ▸ hasSum_fintype _
  have hG := symmMarkovKernel_isBoundedNonnegKernel hπ hP.nonneg
    (fun x ↦ hP.row_sum x ▸ hasSum_fintype _) hrev_half hrev hsemi
  have hGm := symmMarkovKernel_isMercerKernel hπ hP.nonneg
    (fun x ↦ hP.row_sum x ▸ hasSum_fintype _) hrev_half hrev hsemi
  have hα_eq (t : ℝ) (_ : t ∈ preGelInterval T_gel) :
      alphaPayoff (symmMarkovKernel (fun a b ↦ P a b) π) m2 M2 t =
        ∑ k : S, hS.eigenvalues k *
          (∑ x : S, normProfile m2 M2 t x * hS.eigenvectorBasis k x) ^ 2 := by
    rw [alphaPayoff_def, kernelQuadForm_symmMarkovKernel_spectral hπ hrev]
  have hdiag_le : Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x) ≤
      Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hs1 :
        ∑ k : S, (∑ y : S, (Pi.single x (1 : ℝ) : S → ℝ) y * hS.eigenvectorBasis k y) ^ 2 = 1 := by
      rw [sum_eigenbasis_coeff_sq hπ hrev]; simp [Pi.single_apply]
    have hPxx :
        P x x = kernelQuadForm (symmMarkovKernel (fun a b ↦ P a b) π) (Pi.single x (1 : ℝ)) := by
      rw [kernelQuadForm_single, symmMarkovKernel_diag _ hπ x]
    rw [hPxx, kernelQuadForm_symmMarkovKernel_spectral hπ hrev]
    calc ∑ k : S, hS.eigenvalues k *
          (∑ y : S, (Pi.single x (1 : ℝ) : S → ℝ) y * hS.eigenvectorBasis k y) ^ 2
        ≤ ∑ k : S, Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues *
            (∑ y : S, (Pi.single x (1 : ℝ) : S → ℝ) y * hS.eigenvectorBasis k y) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' hS.eigenvalues (Finset.mem_univ k)) (sq_nonneg _)
      _ = Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
          rw [← Finset.mul_sum, hs1, mul_one]
  have hα_max : mercerAlphaMax (symmMarkovKernel (fun a b ↦ P a b) π) =
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x) := by
    rw [mercerAlphaMax_symmMarkovKernel hπ hP.nonneg
      (fun x ↦ hP.row_sum x ▸ hasSum_fintype _) hrev_half hrev hsemi]
    exact le_antisymm (ciSup_le fun x ↦ Finset.le_sup' (fun x ↦ P x x) (Finset.mem_univ x))
      (Finset.sup'_le _ _ fun x _ ↦ le_ciSup (Finite.bddAbove_range fun y : S ↦ P y y) x)
  have hlb := mercer_gelationTime_lower_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup
  have hub := mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup
  have hdiag_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x) := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    exact (hP.nonneg x₀ x₀).trans (Finset.le_sup' (fun x ↦ P x x) (Finset.mem_univ x₀))
  have hα0_nn : 0 ≤ ∑ k : S, hS.eigenvalues k *
      (∑ x : S, normProfile m2 M2 0 x * hS.eigenvectorBasis k x) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (heig k).1 (sq_nonneg _)
  rw [hα_max, ← ENNReal.ofReal_mul hdiag_nn, mul_comm _ (M2 0)] at hlb
  rw [hα_eq 0 (zero_mem_preGelInterval hT_pos), ← ENNReal.ofReal_mul hα0_nn, mul_comm _ (M2 0)]
    at hub
  refine ⟨heig, hα_eq, hdiag_le, ENNReal.inv_le_inv.2
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdiag_le hM2_pos.le)), hlb, hub⟩

theorem symmetrizedMarkov_pow_mulVec_eigenvectorBasis {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : ProbabilityTheory.IsReversibleMeasure P π) (n : ℕ) (k : S) :
    let hS := Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)
    Matrix.symmetrizedMarkov (P ^ n) π *ᵥ ⇑(hS.eigenvectorBasis k) =
      (hS.eigenvalues k ^ n) • ⇑(hS.eigenvectorBasis k) := by
  intro hS
  rw [← Matrix.symmetrizedMarkov_pow hπ n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis k,
      smul_smul, ← pow_succ]

end FiniteMarkovSpectral

section AsymmetricPitfall

/-- Asymmetric normalization $K_{\mathrm{asym}}(x, y) = P(x, y) / \sqrt{\pi(x)\,\pi(y)}$. -/
noncomputable def asymMarkovKernel {S : Type*} (P : S → S → ℝ) (π : S → ℝ) (x y : S) : ℝ :=
  P x y / Real.sqrt (π x * π y)

theorem asymMarkovKernel_def {S : Type*} (P : S → S → ℝ) (π : S → ℝ) :
    asymMarkovKernel P π = fun x y ↦ P x y / Real.sqrt (π x * π y) := rfl

@[simp, grind =]
theorem asymMarkovKernel_apply {S : Type*} (P : S → S → ℝ) (π : S → ℝ) (x y : S) :
    asymMarkovKernel P π x y = P x y / Real.sqrt (π x * π y) := rfl

/-- Under detailed balance $\pi(x)\,P(x, y) = \pi(y)\,P(y, x)$, swapping arguments of
`Coagulation.asymMarkovKernel` multiplies by $\pi(x)/\pi(y)$. -/
theorem asymMarkovKernel_swap_eq {S : Type*} {P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : ∀ x y, π x * P x y = π y * P y x) (x y : S) :
    asymMarkovKernel P π y x = (π x / π y) * asymMarkovKernel P π x y := by
  simp only [asymMarkovKernel_apply, mul_comm (π y) (π x)]
  have hP : P y x = (π x / π y) * P x y := by
    rw [div_mul_eq_mul_div, hrev x y]; field_simp [(hπ y).ne']
  rw [hP, mul_div_assoc]

theorem asymMarkovKernel_ne_swap {S : Type*} {P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : ∀ x y, π x * P x y = π y * P y x) {x y : S}
    (hP : P x y ≠ 0) (hne : π x ≠ π y) :
    asymMarkovKernel P π y x ≠ asymMarkovKernel P π x y := by
  rw [asymMarkovKernel_swap_eq hπ hrev x y]
  have hsqrt : Real.sqrt (π x * π y) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (hπ x) (hπ y))).ne'
  have hasym : asymMarkovKernel P π x y ≠ 0 := div_ne_zero hP hsqrt
  intro heq
  have hratio : π x / π y = 1 := mul_right_cancel₀ hasym (by simpa using heq)
  exact hne ((div_eq_one_iff_eq (hπ y).ne').1 hratio)

end AsymmetricPitfall

end ReversibleMarkovSemigroup

end Coagulation
