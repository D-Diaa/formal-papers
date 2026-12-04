module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Stratum Homology Dimension via Poincaré–Hopf and Morse Theory

Under standard Lean axioms, topological and homological proof that a compact connected Riemann
surface `S₀` carrying a
nonzero holomorphic $1$-form `ω` with divisor `∑ i, κ i · [p₀ i]` of degree `2 * g - 2` (`g ≥ 1`)
has first rational singular homology of finite dimension `2 * g`:

1. **Holomorphic $C^1 \Rightarrow C^\infty$ upgrade**: every $C^1$ complex $1$-manifold is
   automatically $C^\infty$ over both `ℂ` and `ℝ`.
2. **Local indices on `ℂ`**: `z ↦ z^k` has local index `k` at `0`, and `z ↦ conj (c * z^k)` acts
   on `H₂(ℂ, ℂ \ {0}; ℤ)` by multiplication by `-(k : ℤ)`.
3. **Compatible orientations on `S₀`**: aligns the tangent-bundle orientation induced by the
   complex atlas with a global homological orientation `surfaceHomologicalOrientation S₀`.
4. **Conformal-dual vector field `V_ω`**: constructed via
   `exists_contMDiffSection_forall_mem_convex_of_local` so that its zeros lie in `Set.range p₀`
   with local index `-(κ i : ℤ)` at `p₀ i`, giving `⟨e(TS₀), [S₀]⟩ = -(∑ i, κ i)`.
5. **Morse pseudo-gradient comparison**: an adapted pseudo-gradient of a Morse function on `S₀`
   has local index `(-1)^{ind(z)}` at each critical point `z`, giving `⟨e(TS₀), [S₀]⟩ = χ(S₀)`.
   Combining with `χ(S₀) = 2 - b₁(S₀)` yields `Module.finrank ℚ H₁(S₀; ℚ) = 2 * g`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics Manifold TauCeti.ComplexManifold

namespace Dynamics

/-! ### 1. Complex `C^1` implies complex and real `C^∞` -/

section SmoothUpgrade

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Every $C^1$ complex $1$-manifold is $C^\infty$ over `ℂ`, since complex differentiability on open
sets of `ℂ` implies analyticity and hence smoothness. -/
theorem isManifold_complex_infty_of_one [IsManifold 𝓘(ℂ) 1 M] :
    IsManifold 𝓘(ℂ) ∞ M := by
  let _ : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℂ)) :=
    { compatible := fun {e₁ e₂} he₁ he₂ ↦ by
        have hmem := HasGroupoid.compatible (G := contDiffGroupoid 1 𝓘(ℂ)) he₁ he₂
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem ⊢
        have hdiff : ∀ (f : ℂ → ℂ) (s : Set ℂ), IsOpen s →
            ContDiffOn ℂ (1 : WithTop ℕ∞) f s → ContDiffOn ℂ ∞ f s := by
          intro f s hs hf
          have hd : DifferentiableOn ℂ f s := hf.differentiableOn (by simp)
          exact (hd.analyticOnNhd hs).contDiffOn hs.uniqueDiffOn
        have h1 : ContDiffOn ℂ ∞ ((e₁.symm.trans e₂) : ℂ → ℂ) (e₁.symm.trans e₂).source :=
          hdiff _ _ (e₁.symm.trans e₂).open_source (by simpa [contDiffPregroupoid] using hmem.1)
        have h2 : ContDiffOn ℂ ∞ ((e₂.symm.trans e₁) : ℂ → ℂ) (e₂.symm.trans e₁).source :=
          hdiff _ _ (e₂.symm.trans e₁).open_source (by simpa [contDiffPregroupoid] using hmem.2)
        exact ⟨by simpa [contDiffPregroupoid] using h1,
          by simpa [contDiffPregroupoid] using h2⟩ }
  exact ⟨⟩

/-- Every $C^1$ complex $1$-manifold is a $C^\infty$ real $2$-manifold modelled on `𝓘(ℝ, ℂ)`. -/
theorem isManifold_real_infty_of_complex_one [IsManifold 𝓘(ℂ) 1 M] :
    IsManifold 𝓘(ℝ, ℂ) ∞ M := by
  let _ : IsManifold 𝓘(ℂ) ∞ M := isManifold_complex_infty_of_one
  exact inferInstance

end SmoothUpgrade

/-! ### 2. Local indices of `z ↦ z^k` and `z ↦ conj (c * z^k)` on `ℂ` -/

section ComplexLocalIndex

private lemma finrank_real_complex_two : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex

/-- The canonical real orientation of `ℂ` indexed by `Fin 2`. -/
private def stdComplexOrientationFin2 : _root_.Orientation ℝ ℂ (Fin 2) :=
  _root_.Orientation.reindex ℝ ℂ (finCongr finrank_real_complex_two)
    (TauCeti.complexOrientationLift ℂ ℂ).modelOrientation

/-- The canonical homological orientation of `ℂ` induced by its complex structure. -/
private def stdComplexHomologicalOrientation : TauCeti.HomologicalOrientation ℂ ℂ 2 :=
  (TauCeti.Manifold.Orientation.mk
    ((TauCeti.complexOrientationLift ℂ ℂ).reindex
      (finCongr finrank_real_complex_two))).toHomologicalOrientation finrank_real_complex_two

private lemma isProperMap_pow_complex {k : ℕ} (hk : 1 ≤ k) :
    IsProperMap (fun z : ℂ ↦ z ^ k) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨by fun_prop, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right R 1
  have hsub : (fun z : ℂ ↦ z ^ k) ⁻¹' K ⊆ Metric.closedBall (0 : ℂ) R' := by
    intro z hz
    have hzk : ‖z ^ k‖ ≤ R' := by
      have hmem := hR hz
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hgt1 : 1 < ‖z‖ := hR'1.trans_lt hlt
    have hpow : ‖z‖ ≤ ‖z‖ ^ k := by
      calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ k := pow_le_pow_right₀ hgt1.le hk
    rw [norm_pow] at hzk
    linarith
  exact (isCompact_closedBall (0 : ℂ) R').of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop)) hsub

private lemma roots_of_unity_equiv {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (Fin k ≃ {z : ℂ | z ^ k = 1}) := by
  have hk0 : k ≠ 0 := by omega
  let ζ : Fin k → {z : ℂ | z ^ k = 1} := fun j ↦
    ⟨Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / k), by
      change (Complex.exp _) ^ k = 1
      rw [← Complex.exp_nat_mul]
      have harg : (k : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / k) =
          (j : ℕ) * (2 * Real.pi * Complex.I) := by
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        field_simp [hkC]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I j⟩
  have hbij : Function.Bijective ζ := by
    constructor
    · intro i j hij
      have hval : Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / k) =
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / k) := congrArg Subtype.val hij
      rw [Complex.exp_eq_exp_iff_exists_int] at hval
      obtain ⟨n, hn⟩ := hval
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have heqR : (i : ℝ) = (j : ℝ) + (n : ℝ) * (k : ℝ) := by
        have h1 : 2 * Real.pi * (i : ℝ) / (k : ℝ) =
            2 * Real.pi * (j : ℝ) / (k : ℝ) + (n : ℝ) * (2 * Real.pi) := by
          have := congrArg (fun z : ℂ ↦ z.im) hn
          have hdiv : ∀ (m : ℕ), (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)).im =
              2 * Real.pi * (m : ℝ) / (k : ℝ) := by
            intro m
            have : (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) =
                ((2 * Real.pi * (m : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.mul_I_im, Complex.ofReal_re]
          rw [hdiv i, Complex.add_im, hdiv j] at this
          have h2 : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
            have : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
                (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.mul_I_im, Complex.ofReal_re]
          rw [h2] at this
          exact this
        have h2 : (i : ℝ) / (k : ℝ) = (j : ℝ) / (k : ℝ) + (n : ℝ) := by
          have := congrArg (· / (2 * Real.pi)) h1
          field_simp [hpi, hkR] at this ⊢
          linarith
        field_simp [hkR] at h2
        linarith
      have hlti : (i : ℝ) < k := Nat.cast_lt.mpr i.2
      have hltj : (j : ℝ) < k := Nat.cast_lt.mpr j.2
      have hni : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hnj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hn0 : n = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hnle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          have : (n : ℝ) * (k : ℝ) ≤ -(k : ℝ) := by nlinarith
          linarith
        · have hnge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
          have : (k : ℝ) ≤ (n : ℝ) * (k : ℝ) := by nlinarith
          linarith
      subst hn0
      have hijR : (i : ℝ) = (j : ℝ) := by simpa using heqR
      exact Fin.ext (Nat.cast_injective hijR)
    · rintro ⟨z, hz⟩
      change z ^ k = 1 at hz
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, zero_pow hk0] at hz
        exact zero_ne_one hz
      have hnorm : ‖z‖ = 1 := by
        have h1 : ‖z‖ ^ k = 1 := by rw [← norm_pow, hz, norm_one]
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ hnn hlt hk0).ne h1
        · exact (one_lt_pow₀ hgt hk0).ne' h1
      have hexp : Complex.exp (Complex.arg z * Complex.I) = z := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rwa [hnorm, Complex.ofReal_one, one_mul] at this
      have hpow1 : Complex.exp ((k : ℂ) * (Complex.arg z * Complex.I)) = 1 := by
        rw [Complex.exp_nat_mul, hexp]
        exact hz
      rw [Complex.exp_eq_one_iff] at hpow1
      obtain ⟨n, hn⟩ := hpow1
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have harg : Complex.arg z = 2 * Real.pi * (n : ℝ) / (k : ℝ) := by
        have him := congrArg Complex.im hn
        have hL : ((k : ℂ) * (↑(Complex.arg z) * Complex.I)).im = (k : ℝ) * Complex.arg z := by
          have : (k : ℂ) * (↑(Complex.arg z) * Complex.I) =
              (((k : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        have hR : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
          have : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
              (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        rw [hL, hR] at him
        field_simp [hkR]
        linarith
      let q : ℤ := n / (k : ℤ)
      let m : ℤ := n % (k : ℤ)
      have hm0 : 0 ≤ m := Int.emod_nonneg n (by exact_mod_cast hk0)
      have hmk : m < (k : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast (by omega : 0 < k))
      refine ⟨⟨m.toNat, by omega⟩, Subtype.ext ?_⟩
      change Complex.exp (2 * Real.pi * Complex.I * ((m.toNat : ℕ) : ℂ) / (k : ℂ)) = z
      rw [← hexp, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-q, ?_⟩
      have hdiv : n = (k : ℤ) * q + m := (Int.mul_ediv_add_emod n (k : ℤ)).symm
      have hm_cast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
        exact_mod_cast this
      rw [hm_cast, harg]
      have hnC : (n : ℂ) = (k : ℂ) * (q : ℂ) + (m : ℂ) := by exact_mod_cast hdiv
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      push_cast
      rw [hnC]
      field_simp [hkC]
      ring
  exact ⟨Equiv.ofBijective ζ hbij⟩

/-- The local index of `z ↦ z ^ k` (`k ≥ 1`) at `0` on `ℂ` is `k`. -/
private theorem localIndex_pow_zero {k : ℕ} (hk : 1 ≤ k) :
    stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation
      ⟨fun z : ℂ ↦ z ^ k, by fun_prop⟩ 0 = k := by
  let f : C(ℂ, ℂ) := ⟨fun z : ℂ ↦ z ^ k, by fun_prop⟩
  have hf : IsProperMap f := isProperMap_pow_complex hk
  have h0pre : f ⁻¹' {0} = {0} := by
    ext z
    simp [f, pow_eq_zero_iff (by omega : k ≠ 0)]
  have h0fin : (f ⁻¹' {0}).Finite := by rw [h0pre]; exact Set.finite_singleton 0
  have hdeg0 := stdComplexHomologicalOrientation.degree_eq_sum_localIndex
    stdComplexHomologicalOrientation finrank_real_complex_two finrank_real_complex_two hf h0fin
  have hsum0 : ∑ x ∈ h0fin.toFinset,
      stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation f x =
      stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation f 0 := by
    have hts : h0fin.toFinset = {0} := by ext z; simp [h0pre]
    rw [hts, Finset.sum_singleton]
  obtain ⟨e1⟩ := roots_of_unity_equiv hk
  have h1eq : f ⁻¹' {1} = {z : ℂ | z ^ k = 1} := rfl
  have h1fin : (f ⁻¹' {1}).Finite := by
    rw [h1eq]
    let _ : Finite {z : ℂ | z ^ k = 1} := Finite.of_equiv (Fin k) e1
    exact Set.toFinite _
  have hdeg1 := stdComplexHomologicalOrientation.degree_eq_sum_localIndex
    stdComplexHomologicalOrientation finrank_real_complex_two finrank_real_complex_two hf h1fin
  have hloc1 : ∀ z ∈ h1fin.toFinset,
      stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation f z = 1 := by
    intro z hz
    have hzk : z ^ k = 1 := by simpa [f] using h1fin.mem_toFinset.mp hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : k ≠ 0)] at hzk
      exact zero_ne_one hzk
    have hderiv : HasDerivAt (fun w : ℂ ↦ w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasDerivAt_pow k z
    have hcne : (k : ℂ) * z ^ (k - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz0)
    have hfderivC : HasFDerivAt (fun w : ℂ ↦ w ^ k)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((k : ℂ) * z ^ (k - 1))) z :=
      hderiv.hasFDerivAt
    have hfderivR := hfderivC.restrictScalars ℝ
    set A : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((k : ℂ) * z ^ (k - 1))).restrictScalars ℝ
    have hdetpos : 0 < A.det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
        LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_pos]
      have hdetC : LinearMap.det
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((k : ℂ) * z ^ (k - 1))).toLinearMap) =
          (k : ℂ) * z ^ (k - 1) := by
        have hsm : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            ((k : ℂ) * z ^ (k - 1))).toLinearMap) =
            ((k : ℂ) * z ^ (k - 1)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
          ext; simp [mul_comm]
        rw [hsm, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
      rwa [hdetC]
    have hUopen : IsOpen ((f ⁻¹' {1} \ {z})ᶜ) :=
      (h1fin.sdiff.isClosed).isOpen_compl
    have hzU : z ∈ (f ⁻¹' {1} \ {z})ᶜ := fun h ↦ h.2 rfl
    have hUiso : ∀ w ∈ (f ⁻¹' {1} \ {z})ᶜ, f w = f z → w = z := by
      intro w hw hfw
      by_contra hne
      exact hw ⟨by simpa [f, hzk] using hfw, hne⟩
    rw [stdComplexHomologicalOrientation.localIndex_eq_iff stdComplexHomologicalOrientation
      finrank_real_complex_two f rfl hUopen hzU hUiso]
    have hchart : ∀ w : ℂ, stdComplexHomologicalOrientation w =
        (OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart (Set.mem_univ w)
          stdComplexOrientationFin2 finrank_real_complex_two := fun w ↦ by
      have hsign : ((TauCeti.complexOrientationLift ℂ ℂ).reindex
          (finCongr finrank_real_complex_two)).sign w ⟨w, mem_chart_source ℂ w⟩ = 1 :=
        (TauCeti.Manifold.OrientationLift.reindex_sign _ _ w _).trans
          (TauCeti.complexOrientationLift_sign (E := ℂ) (M := ℂ) w _)
      simp only [stdComplexHomologicalOrientation,
        TauCeti.Manifold.Orientation.toHomologicalOrientation_apply,
        TauCeti.localOrientationOfManifoldOrientation_mk]
      rw [TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite, hsign]
      simp [stdComplexOrientationFin2]
    rw [hchart z, hchart (f z)]
    have hact :=
      (OpenPartialHomeomorph.refl ℂ).localHomologyMap_restrict_localOrientationOfOrientedChart
        stdComplexOrientationFin2 finrank_real_complex_two (OpenPartialHomeomorph.refl ℂ) f
        (Set.mem_univ z) (Set.mem_univ (f z)) hUopen hzU hUiso hfderivR hdetpos.ne'
    simpa [sign_pos hdetpos] using hact
  have hcard1 : (h1fin.toFinset.card : ℤ) = k := by
    have hnat : h1fin.toFinset.card = k := by
      have h1 := Set.ncard_coe_finset h1fin.toFinset
      rw [Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq] at h1
      rw [← h1, h1eq, ← Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast hnat
  calc stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation f 0
      = ∑ x ∈ h0fin.toFinset,
          stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation f x :=
        hsum0.symm
    _ = stdComplexHomologicalOrientation.degree stdComplexHomologicalOrientation
          finrank_real_complex_two f := hdeg0.symm
    _ = ∑ x ∈ h1fin.toFinset,
          stdComplexHomologicalOrientation.localIndex stdComplexHomologicalOrientation f x := hdeg1
    _ = ∑ _x ∈ h1fin.toFinset, (1 : ℤ) := Finset.sum_congr rfl hloc1
    _ = k := by simpa using hcard1

/-- On `H₂(ℂ, ℂ \ {0}; ℤ)`, the map `z ↦ conj (c * z ^ k)` (`c ≠ 0`, `k ≥ 1`) acts on every class
by multiplication by `-(k : ℤ)`. -/
private theorem localHomologyMap_conj_mul_pow {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (v : TauCeti.localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ℂ) 2) :
    TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun z : ℂ ↦ starRingEnd ℂ (c * z ^ k), by fun_prop⟩ : C(ℂ, ℂ))
        (S := {0}) (T := {0})
        (fun z hz ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk] at hz ⊢
          have h0 : c * z ^ k = 0 := (starRingEnd ℂ).map_eq_zero_iff.mp hz
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hc)) 2 v =
      (-(k : ℤ)) • v := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨m, rfl⟩ := (TauCeti.isLocalOrientation_iff _ _ _).mp
    (stdComplexHomologicalOrientation 0).property v
  rw [map_zsmul, zsmul_comm]
  congr 1
  let fpow : C(ℂ, ℂ) := ⟨fun z : ℂ ↦ z ^ k, by fun_prop⟩
  let Llin : ℂ →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)
  have hfpow_pre : fpow ⁻¹' ({0} : Set ℂ) ⊆ {0} := fun z hz ↦ by
    simp only [fpow, Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk] at hz ⊢
    exact eq_zero_of_pow_eq_zero hz
  have hLmaps : Set.MapsTo Llin ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := by
    intro z hz h0
    apply hz
    have h1 : starRingEnd ℂ (c * z) = 0 := by simpa [Llin, mul_comm] using h0
    exact (mul_eq_zero.mp ((starRingEnd ℂ).map_eq_zero_iff.mp h1)).resolve_left hc
  have hLpre : (Llin : C(ℂ, ℂ)) ⁻¹' ({0} : Set ℂ) ⊆ {0} := fun z hz ↦
    by_contra fun hne ↦ hLmaps hne hz
  have hcomp : (Llin : C(ℂ, ℂ)).comp fpow =
      (⟨fun z : ℂ ↦ starRingEnd ℂ (c * z ^ k), by fun_prop⟩ : C(ℂ, ℂ)) := by
    ext z
    simp [Llin, fpow, mul_comm]
  have hpow_act : TauCeti.localHomologyMap R fpow hfpow_pre 2
      (stdComplexHomologicalOrientation 0).val =
      (k : ℤ) • (stdComplexHomologicalOrientation 0).val := by
    let oC := stdComplexHomologicalOrientation
    let eU := (isOpen_univ (X := ℂ)).isOpenEmbedding_subtypeVal
    have hloc := oC.localHomologyMap_restrict_localOrientationEquiv_symm oC fpow (y := 0)
      (by simp [fpow, zero_pow (by omega : k ≠ 0)]) isOpen_univ (Set.mem_univ 0)
      (fun z _ hz ↦ hfpow_pre hz)
    rw [localIndex_pow_zero hk] at hloc
    let iU : C((Set.univ : Set ℂ), ℂ) := ⟨Subtype.val, eU.continuous⟩
    have hiU : iU ⁻¹' ({0} : Set ℂ) ⊆ {⟨0, Set.mem_univ 0⟩} :=
      fun z hz ↦ Subtype.ext (by simpa [iU] using hz)
    have hj : fpow.restrict Set.univ = fpow.comp iU := ContinuousMap.ext fun _ ↦ rfl
    have hexc := eU.localHomologyMap_localOrientationEquiv_symm ⟨0, Set.mem_univ 0⟩ (oC 0) hiU
    have hcm := ConcreteCategory.congr_hom
      ((TauCeti.localHomologyMap_comp R iU fpow hiU hfpow_pre 2).trans
        (TauCeti.localHomologyMap_congr R hj.symm _ 2))
      ((eU.localOrientationEquiv ⟨0, Set.mem_univ 0⟩ 2).symm (oC 0)).val
    simp only [ConcreteCategory.comp_apply] at hcm
    rw [hexc] at hcm
    exact hcm.trans hloc
  have hdetL : Llin.det < 0 := by
    have hdet_conj : Complex.conjCLE.toContinuousLinearMap.det = -1 := by
      have hmat : (Complex.conjCLE.toLinearMap).det = -1 := by
        rw [← LinearMap.det_toMatrix Complex.basisOneI]
        have hM : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
            Complex.conjCLE.toLinearMap = !![1, 0; 0, -1] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]
        rw [hM, Matrix.det_fin_two_of]
        norm_num
      exact hmat
    have hdet_mul : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det =
        Complex.normSq c := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
        LinearMap.det_restrictScalars_eq_normSq]
      have hsm : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).toLinearMap =
          c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by ext; simp [mul_comm]
      rw [hsm, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
    have hmul : Llin.det = Complex.conjCLE.toContinuousLinearMap.det *
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rw [hmul, hdet_conj, hdet_mul]
    have hpos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
    linarith
  have hLact : TauCeti.localHomologyMap R (Llin : C(ℂ, ℂ)) hLpre 2
      (stdComplexHomologicalOrientation 0).val =
      (-1 : ℤ) • (stdComplexHomologicalOrientation 0).val := by
    have h := TauCeti.singularHomologyMap_continuousLinearMap_compl_zero R Llin hLmaps 2
    rw [TauCeti.localHomologyMap_def]
    have hpair : TopPair.ofSubsetMap (TopCat.ofHom (Llin : C(ℂ, ℂ)))
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.mpr hLpre)) =
        TopPair.ofSubsetMap (TopCat.ofHom (Llin : C(ℂ, ℂ))) hLmaps := rfl
    rw [hpair, h, sign_neg hdetL]
    simp
  have hcomp_map := (TauCeti.localHomologyMap_comp R fpow (Llin : C(ℂ, ℂ)) hfpow_pre hLpre 2).trans
    (TauCeti.localHomologyMap_congr R hcomp _ 2)
  have hcomp_apply := ConcreteCategory.congr_hom hcomp_map (stdComplexHomologicalOrientation 0).val
  simp only [ConcreteCategory.comp_apply, hpow_act, map_zsmul, hLact] at hcomp_apply
  exact hcomp_apply.symm.trans (by simp)

end ComplexLocalIndex

/-! ### 3. Compatible orientations on a Riemann surface -/

section SurfaceOrientation

private def surfaceOrientationLift (S₀ : Type) [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℂ) 1 S₀] :
    @TauCeti.Manifold.OrientationLift ℂ ℂ _ _ _ 𝓘(ℝ, ℂ) S₀ _ _ (Fin 2) _ _ :=
  (TauCeti.complexOrientationLift ℂ S₀).reindex (finCongr finrank_real_complex_two)

private lemma surfaceOrientationLift_modelOrientation (S₀ : Type) [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀] :
    (surfaceOrientationLift S₀).modelOrientation = stdComplexOrientationFin2 := by
  simp [surfaceOrientationLift, stdComplexOrientationFin2]

private lemma surfaceOrientationLift_sign (S₀ : Type) [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀] (α : S₀) (x : (chartAt ℂ α).source) :
    (surfaceOrientationLift S₀).sign α x = 1 := by
  simp [surfaceOrientationLift]

/-- A homological orientation on `(S₀, ℂ)` compatible with `stdComplexOrientationFin2` in every
preferred chart (absorbing any global sign between `Orientation.localOrientation` and
`localOrientationOfOrientedChart`). -/
private def surfaceHomologicalOrientation (S₀ : Type) [TopologicalSpace S₀] [T2Space S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀] :
    TauCeti.HomologicalOrientation S₀ ℂ 2 :=
  let o₀ := (TauCeti.Manifold.Orientation.mk (surfaceOrientationLift S₀)).toHomologicalOrientation
    finrank_real_complex_two
  let w₁ := stdComplexOrientationFin2.localOrientation finrank_real_complex_two
  let w₂ := (OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart (Set.mem_univ (0 : ℂ))
    stdComplexOrientationFin2 finrank_real_complex_two
  @ite _ (w₂.val = w₁.val) (Classical.dec _) o₀ (-o₀)

private lemma mapOrientation_surfaceVectorBundleOrientation {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀] (z : S₀) {x : S₀}
    (hx : x ∈ (chartAt ℂ z).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z).mapOrientation (Fin 2)
        (by rwa [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))])
        ((surfaceOrientationLift S₀).toVectorBundleOrientation x) =
      stdComplexOrientationFin2 := by
  rw [TauCeti.Manifold.OrientationLift.toVectorBundleOrientation_apply,
    (surfaceOrientationLift S₀).mapOrientation_orientationAt hx]
  simp [TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite, surfaceOrientationLift_sign,
    surfaceOrientationLift_modelOrientation]

private lemma localHomologyMap_subtypeVal_comp_chartIso_hom {S₀ : Type} [TopologicalSpace S₀]
    [T2Space S₀] (φ : OpenPartialHomeomorph S₀ ℂ) {z : S₀} (hz : z ∈ φ.source) :
    TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.subtypeVal φ.source)
        (S := ContinuousMap.subtypeVal φ.source ⁻¹' {z}) (T := {z}) subset_rfl 2 ≫
          (TauCeti.singularHomologyComplSingletonIsoOfChart (ModuleCat.of ℤ (ULift.{0} ℤ)) φ
            hz 2).hom =
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩ : C(φ.source, ℂ))
        (S := ContinuousMap.subtypeVal φ.source ⁻¹' {z}) (T := {φ z})
        (fun x hx ↦ φ.injOn x.2 hz hx) 2 := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have h₁ : TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source)
      (S := ContinuousMap.subtypeVal φ.source ⁻¹' {z}) (T := {z}) subset_rfl 2 =
        TopPair.singularHomologyMap
          (TopPair.excisionMap (X := TopCat.of S₀) φ.source {z}ᶜ) R 2 := by
    erw [TauCeti.localHomologyMap_def]
    congr 1
    apply TopPair.hom_ext_of_fst
    ext x
    erw [TopPair.excisionMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    rfl
  have h₂ : TauCeti.localHomologyMap R
      (⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩ : C(φ.source, ℂ))
      (S := ContinuousMap.subtypeVal φ.source ⁻¹' {z}) (T := {φ z})
      (fun x hx ↦ φ.injOn x.2 hz hx) 2 =
        TopPair.singularHomologyMap
          ((TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
              φ.toHomeomorphSourceTarget
              (B := Subtype.val ⁻¹' {z}ᶜ) (B' := Subtype.val ⁻¹' {φ z}ᶜ)
              fun x ↦ (φ.injOn.eq_iff x.2 hz).not.symm).hom ≫
            TopPair.excisionMap (X := TopCat.of ℂ) φ.target {φ z}ᶜ) R 2 := by
    erw [TauCeti.localHomologyMap_def]
    congr 1
    apply TopPair.hom_ext_of_fst
    ext x
    rw [TopPair.Hom.fst_comp]
    erw [ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply,
      TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
      TopPair.ofSubsetMap_fst_apply]
    rfl
  rw [h₁, h₂, TopPair.singularHomologyMap_comp]
  exact TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
    R φ hz 2

private lemma localHomologyMap_chartAt_sub_surfaceHomologicalOrientation {S₀ : Type}
    [TopologicalSpace S₀] [T2Space S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀] (z : S₀) :
    TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : (chartAt ℂ z).source ↦ chartAt ℂ z x - chartAt ℂ z z,
          (chartAt ℂ z).continuousOn.domRestrict.sub continuous_const⟩ :
          C((chartAt ℂ z).source, ℂ))
        (S := {⟨z, mem_chart_source ℂ z⟩}) (T := {0})
        (fun x hx ↦ Subtype.ext ((chartAt ℂ z).injOn x.2 (mem_chart_source ℂ z)
          (by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
            exact sub_eq_zero.mp hx))) 2
        (((chartAt ℂ z).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨z, mem_chart_source ℂ z⟩ 2).symm (surfaceHomologicalOrientation S₀ z)).val =
      (stdComplexOrientationFin2.localOrientation finrank_real_complex_two).val := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let φ := chartAt ℂ z
  have hz : z ∈ φ.source := mem_chart_source ℂ z
  let o₀ := (TauCeti.Manifold.Orientation.mk (surfaceOrientationLift S₀)).toHomologicalOrientation
    finrank_real_complex_two
  let w₁ := stdComplexOrientationFin2.localOrientation finrank_real_complex_two
  let w₂ := (OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart (Set.mem_univ (0 : ℂ))
    stdComplexOrientationFin2 finrank_real_complex_two
  have ho₀ : TauCeti.localHomologyMap R
      (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source, ℂ))
      (S := {⟨z, hz⟩}) (T := {0})
      (fun x hx ↦ Subtype.ext (φ.injOn x.2 hz (by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        exact sub_eq_zero.mp hx))) 2
      ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ 2).symm
        (o₀ z)).val = w₂.val := by
    have ho₀z : o₀ z = φ.localOrientationOfOrientedChart hz stdComplexOrientationFin2
        finrank_real_complex_two := by
      simp only [o₀, φ, TauCeti.Manifold.Orientation.toHomologicalOrientation_apply,
        TauCeti.localOrientationOfManifoldOrientation_mk]
      rw [TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite]
      simp [surfaceOrientationLift_sign, surfaceOrientationLift_modelOrientation]
    rw [ho₀z]
    let g₁ : C(φ.source, ℂ) := ⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩
    let g₂ : C(ℂ, ℂ) := ⟨fun y ↦ 0 + (y - φ z), by fun_prop⟩
    have hg₁ : g₁ ⁻¹' ({φ z} : Set ℂ) ⊆ {⟨z, hz⟩} := fun x hx ↦
      Subtype.ext (φ.injOn x.2 hz hx)
    have hg₂ : g₂ ⁻¹' ({0} : Set ℂ) ⊆ {φ z} := fun y hy ↦ by
      simpa [g₂, sub_eq_zero] using hy
    have hcomp : g₂.comp g₁ =
        ⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :=
      ContinuousMap.ext fun x ↦ by change 0 + (φ x - φ z) = φ x - φ z; ring
    have hφz : φ z ∈ (OpenPartialHomeomorph.refl ℂ).source := Set.mem_univ (φ z)
    have h0r : (0 : ℂ) ∈ (OpenPartialHomeomorph.refl ℂ).source := Set.mem_univ 0
    have htrans := TauCeti.localHomologyMap_translate_localOrientationOfOrientedChart_refl
      (p := φ z) (c := (0 : ℂ)) hφz h0r hg₂ stdComplexOrientationFin2 finrank_real_complex_two
    let emb := φ.open_source.isOpenEmbedding_subtypeVal
    let lφ := φ.localOrientationOfOrientedChart hz stdComplexOrientationFin2
      finrank_real_complex_two
    have hg₁_act : TauCeti.localHomologyMap R g₁ hg₁ 2
        ((emb.localOrientationEquiv ⟨z, hz⟩ 2).symm lφ).val =
        ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart hφz
          stdComplexOrientationFin2 finrank_real_complex_two).val := by
      let e₁ := TauCeti.singularHomologyComplSingletonIsoOfOrientation R φ hz
        stdComplexOrientationFin2 finrank_real_complex_two
      let e₂ := TauCeti.singularHomologyComplSingletonIsoOfOrientation R
        (OpenPartialHomeomorph.refl ℂ) hφz stdComplexOrientationFin2 finrank_real_complex_two
      have hSeq : ContinuousMap.subtypeVal φ.source ⁻¹' ({z} : Set S₀) = {⟨z, hz⟩} := by
        ext x; simp [Subtype.ext_iff]
      have hsub : ContinuousMap.subtypeVal φ.source ⁻¹' ({z} : Set S₀) ⊆ {⟨z, hz⟩} :=
        fun x hx ↦ Subtype.ext (by simpa using hx)
      have hfac0 : TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub 2 ≫
          (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hz 2).hom =
          TauCeti.localHomologyMap R g₁ hg₁ 2 := by
        have hgen : ∀ (S : Set φ.source) (h1 : ContinuousMap.subtypeVal φ.source ⁻¹' {z} ⊆ S)
            (h2 : g₁ ⁻¹' {φ z} ⊆ S), S = {⟨z, hz⟩} →
            (TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source) h1 2 ≫
              (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hz 2).hom =
              TauCeti.localHomologyMap R g₁ h2 2) →
            (TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub 2 ≫
              (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hz 2).hom =
              TauCeti.localHomologyMap R g₁ hg₁ 2) := by
          rintro S h1 h2 rfl heq; exact heq
        exact hgen _ _ _ hSeq (localHomologyMap_subtypeVal_comp_chartIso_hom φ hz)
      have hfac := ConcreteCategory.congr_hom hfac0
        ((emb.localOrientationEquiv ⟨z, hz⟩ 2).symm lφ).val
      have hval_eq : ContinuousMap.subtypeVal φ.source = (⟨Subtype.val, emb.continuous⟩ :
          C(φ.source, S₀)) := rfl
      have hexc := emb.localHomologyMap_localOrientationEquiv_symm ⟨z, hz⟩ lφ hsub
      have hexc' : TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub 2
          ((emb.localOrientationEquiv ⟨z, hz⟩ 2).symm lφ).val = lφ.val :=
        (ConcreteCategory.congr_hom (TauCeti.localHomologyMap_congr R hval_eq _ 2) _).trans hexc
      rw [ConcreteCategory.comp_apply, hexc'] at hfac
      rw [← hfac, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
        OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
      apply (ConcreteCategory.bijective_of_isIso e₂.hom).1
      rw [← ConcreteCategory.comp_apply,
        ← TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_eq R φ hz hφz
          stdComplexOrientationFin2 finrank_real_complex_two]
      exact (e₁.inv_hom_id_apply 1).trans (e₂.inv_hom_id_apply 1).symm
    have hcmp := ConcreteCategory.congr_hom
      ((TauCeti.localHomologyMap_comp R g₁ g₂ hg₁ hg₂ 2).trans
        (TauCeti.localHomologyMap_congr R hcomp _ 2))
      ((emb.localOrientationEquiv ⟨z, hz⟩ 2).symm lφ).val
    simp only [ConcreteCategory.comp_apply, hg₁_act] at hcmp
    rw [htrans] at hcmp
    exact hcmp.symm
  dsimp only [surfaceHomologicalOrientation]
  split_ifs with hsign
  · exact ho₀.trans hsign
  · have hneg : w₂.val = -w₁.val :=
      (TauCeti.IsLocalOrientation.eq_or_eq_neg
        (TauCeti.singularHomologyComplSingletonIsoOfOrientation R
          (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ)) stdComplexOrientationFin2
          finrank_real_complex_two) w₁.property w₂.property).resolve_left hsign
    have hsymm_neg : (φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ 2).symm
        (-o₀ z) = -((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ 2).symm
        (o₀ z)) :=
      (Equiv.symm_apply_eq _).mpr (by
        rw [IsOpenEmbedding.localOrientationEquiv_neg, Equiv.apply_symm_apply])
    rw [TauCeti.HomologicalOrientation.neg_apply, hsymm_neg, TauCeti.LocalOrientation.coe_neg,
      map_neg, ho₀, hneg, neg_neg]

/-- Reading a tangent vector at `y ∈ (chartAt ℂ x₀).source` through the canonical real tangent
trivialization agrees with `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) y`. -/
private lemma trivializationAt_snd_eq_mfderiv {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) 1 S₀] (x₀ : S₀) {y : S₀}
    (hy : y ∈ (chartAt ℂ x₀).source) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ ⟨y, v⟩).2 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) y v := by
  have hyb : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))]
  rw [← (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hyb v,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  rfl

end SurfaceOrientation

/-! ### 4. Conformal-dual vector field of a holomorphic `1`-form and its Euler number -/

section ConformalDual

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀]

/-- Real-linear covector associated to a holomorphic $1$-form `η` on `(S₀, ℂ)`. -/
private def oneFormRealCovector (η : TauCeti.RiemannSurface.OneForm S₀) (x : S₀) :
    TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ :=
  ((η x).restrictScalars ℝ).comp
    (((tangentSpaceCastModel 𝓘(ℂ) x).symm.toContinuousLinearMap.restrictScalars ℝ).comp
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).toContinuousLinearMap)

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] in
/-- In any preferred chart `chartAt ℂ x₀`, evaluating `oneFormRealCovector η y` on the coordinate
frame vector `symmL ℝ y u` multiplies `u` by `η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y)`. -/
private lemma oneFormRealCovector_symmL (η : TauCeti.RiemannSurface.OneForm S₀)
    (x₀ : S₀) {y : S₀} (hy : y ∈ (chartAt ℂ x₀).source) (u : ℂ) :
    oneFormRealCovector η y
        ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ y u) =
      η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y) * u := by
  set e := chartAt ℂ x₀
  have hmdC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀) hy
  have hmdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ x₀) hy
  have hfC : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e) (extChartAt 𝓘(ℂ) y y) :=
    hmdC.2.differentiableAt (by simp)
  have hfR : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) y e) (extChartAt 𝓘(ℝ, ℂ) y y) =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) y e) (extChartAt 𝓘(ℂ) y y)).restrictScalars ℝ :=
    (hfC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hyb : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))]
  set v : TangentSpace 𝓘(ℝ, ℂ) y := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ y u
  have hmvR : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y v = u := by
    rw [← trivializationAt_snd_eq_mfderiv x₀ hy v,
      ← (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hyb v]
    exact (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt_symmL hyb u
  have hcoeff := (η.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x₀) hy).1 rfl
  have hmf : mvfderiv 𝓘(ℂ) e y
      ((tangentSpaceCastModel 𝓘(ℂ) y).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v)) = u := by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v)) hfR
    have h2 : tangentSpaceCastModel 𝓘(ℝ, ℂ) (e y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y v) = u :=
      congrArg (tangentSpaceCastModel 𝓘(ℝ, ℂ) (e y)) hmvR
    rw [hmdR.mfderiv] at h2
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ] at h2
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change tangentSpaceCastModel 𝓘(ℂ) (e y) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e y
      ((tangentSpaceCastModel 𝓘(ℂ) y).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v))) = u
    rw [hmdC.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ]
    exact h1.symm.trans h2
  change η y ((tangentSpaceCastModel 𝓘(ℂ) y).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) y v)) = _
  rw [← hcoeff, smul_apply, smul_eq_mul, hmf]

/-- Local conformal-dual vector field `conj(f(e y)) ∂/∂z` in `chartAt ℂ x₀`. -/
private def localConformalField (η : TauCeti.RiemannSurface.OneForm S₀) (x₀ : S₀) :
    (y : S₀) → TangentSpace 𝓘(ℝ, ℂ) y :=
  fun y ↦ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ y
    (starRingEnd ℂ (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y)))

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] in
private lemma contMDiffOn_localConformalField (η : TauCeti.RiemannSurface.OneForm S₀)
    (hhol : ∀ x, η.HolomorphicAt x) (x₀ : S₀) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun y ↦ (⟨y, localConformalField η x₀ y⟩ : TangentBundle 𝓘(ℝ, ℂ) S₀))
      (chartAt ℂ x₀).source := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  let _ : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S₀ := IsManifold.of_le (n := ∞) (by simp)
  intro y hy
  have hopen : (chartAt ℂ x₀).source ∈ 𝓝 y := (chartAt ℂ x₀).open_source.mem_nhds hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have htriv : ∀ᶠ w in 𝓝 y,
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y ⟨w, localConformalField η x₀ w⟩).2 =
        tangentCoordChange 𝓘(ℝ, ℂ) x₀ y w
          (starRingEnd ℂ (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ w))) := by
    filter_upwards [hopen, (chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with w hw hwy
    have hwb : w ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))]
    rw [← (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hwb]
    exact TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange hw hwy _
  refine ContMDiffAt.congr_of_eventuallyEq ?_ htriv
  have htc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (tangentCoordChange 𝓘(ℝ, ℂ) x₀ y) y := by
    have hcd := TauCeti.Manifold.contDiffOn_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀ y
    have hmem : chartAt ℂ x₀ y ∈ ((extChartAt 𝓘(ℝ, ℂ) x₀).symm ≫ extChartAt 𝓘(ℝ, ℂ) y).source := by
      simp [hy, mem_chart_source ℂ y]
    have hopen_img : IsOpen (((extChartAt 𝓘(ℝ, ℂ) x₀).symm ≫ extChartAt 𝓘(ℝ, ℂ) y).source) := by
      simpa [extChartAt, PartialEquiv.trans_source, OpenPartialHomeomorph.extend_target,
        OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.extend_coe_symm] using
        ((chartAt ℂ x₀).symm.trans (chartAt ℂ y)).open_source
    have hca : ContDiffAt ℝ ∞ (fun z ↦ tangentCoordChange 𝓘(ℝ, ℂ) x₀ y ((chartAt ℂ x₀).symm z))
        (chartAt ℂ x₀ y) :=
      (hcd (chartAt ℂ x₀ y) hmem).contDiffAt (hopen_img.mem_nhds hmem)
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x₀) y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hy
    exact (hca.contMDiffAt.comp y hch).congr_of_eventuallyEq (by
      filter_upwards [hopen] with w hw
      simp [(chartAt ℂ x₀).left_inv hw])
  have hcoeff : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w ↦ starRingEnd ℂ (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ w))) y := by
    have hana : AnalyticAt ℂ (η.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ y) :=
      (η.holomorphicAt_iff_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x₀) hy).mp (hhol y)
    have hcdR : ContDiffAt ℝ ∞ (η.coeff (chartAt ℂ x₀)) (chartAt ℂ x₀ y) :=
      (hana.contDiffAt.of_le le_top).restrict_scalars ℝ
    have hconj : ContDiffAt ℝ ∞ (fun z : ℂ ↦ starRingEnd ℂ z)
        (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y)) :=
      Complex.conjCLE.contDiff.contDiffAt
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x₀) y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hy
    exact (hconj.comp _ hcdR).contMDiffAt.comp y hch
  exact htc.clm_apply hcoeff

omit [ConnectedSpace S₀] [IsManifold 𝓘(ℂ) 1 S₀] in
private lemma exists_pairwise_disjoint_closed_nhds {m : ℕ} (p₀ : Fin m → S₀)
    (hp₀ : Function.Injective p₀) :
    ∃ (W A : Fin m → Set S₀),
      (∀ i, IsOpen (W i) ∧ p₀ i ∈ W i ∧ W i ⊆ (chartAt ℂ (p₀ i)).source) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i, IsClosed (A i) ∧ A i ∈ 𝓝 (p₀ i) ∧ A i ⊆ W i) := by
  have hsep : ∀ i j : Fin m, i ≠ j → ∃ U V : Set S₀,
      IsOpen U ∧ IsOpen V ∧ p₀ i ∈ U ∧ p₀ j ∈ V ∧ Disjoint U V := fun i j hij ↦
    t2_separation (hp₀.ne hij)
  choose U V hUo hVo hiU hjV hUV using fun (p : {p : Fin m × Fin m // p.1 ≠ p.2}) ↦
    hsep p.1.1 p.1.2 p.2
  let W : Fin m → Set S₀ := fun i ↦
    (chartAt ℂ (p₀ i)).source ∩
      (⋂ (j : Fin m) (hj : i ≠ j), U ⟨(i, j), hj⟩) ∩
      (⋂ (j : Fin m) (hj : j ≠ i), V ⟨(j, i), hj⟩)
  have hW : ∀ i, IsOpen (W i) ∧ p₀ i ∈ W i ∧ W i ⊆ (chartAt ℂ (p₀ i)).source := fun i ↦ by
    refine ⟨?_, ?_, fun _ hx ↦ hx.1.1⟩
    · refine ((chartAt ℂ (p₀ i)).open_source.inter ?_).inter ?_
      · exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hj ↦ hUo _
      · exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hj ↦ hVo _
    · refine ⟨⟨mem_chart_source ℂ (p₀ i), ?_⟩, ?_⟩
      · exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ hiU ⟨(i, j), hj⟩
      · exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ hjV ⟨(j, i), hj⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : x ∈ U ⟨(i, j), hij⟩ := (mem_iInter.mp (mem_iInter.mp hxi.1.2 j)) hij
    have h2 : x ∈ V ⟨(i, j), hij⟩ := (mem_iInter.mp (mem_iInter.mp hxj.2 i)) hij
    exact Set.disjoint_left.mp (hUV ⟨(i, j), hij⟩) h1 h2
  have hA : ∀ i, ∃ A : Set S₀, IsClosed A ∧ A ∈ 𝓝 (p₀ i) ∧ A ⊆ W i := fun i ↦ by
    obtain ⟨A, hAmem, hAcl, hAsub⟩ :=
      exists_mem_nhds_isClosed_subset ((hW i).1.mem_nhds (hW i).2.1)
    exact ⟨A, hAcl, hAmem, hAsub⟩
  choose A hAcl hAmem hAsub using hA
  exact ⟨W, A, hW, hdisj, fun i ↦ ⟨hAcl i, hAmem i, hAsub i⟩⟩

omit [ConnectedSpace S₀] in
/-- Existence of a global smooth conformal-dual vector field `V` for `η`: its pairing with `η` has
strictly positive real part wherever `η ≠ 0`, and near each `p₀ i` it agrees identically with
`localConformalField η (p₀ i)`. -/
private lemma exists_conformalDual_vectorField {m : ℕ} (p₀ : Fin m → S₀)
    (hp₀ : Function.Injective p₀) (η : TauCeti.RiemannSurface.OneForm S₀)
    (hhol : ∀ x, η.HolomorphicAt x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
    ∃ (V : ContMDiffSection 𝓘(ℝ, ℂ) ℂ ∞ (TangentSpace 𝓘(ℝ, ℂ))) (A : Fin m → Set S₀),
      (∀ i, IsClosed (A i) ∧ A i ∈ 𝓝 (p₀ i) ∧ A i ⊆ (chartAt ℂ (p₀ i)).source) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ y, η y ≠ 0 → 0 < (oneFormRealCovector η y (V y)).re) ∧
      (∀ i, ∀ y ∈ A i, V y = localConformalField η (p₀ i) y) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  obtain ⟨W, A, hW, hWdisj, hA⟩ := exists_pairwise_disjoint_closed_nhds p₀ hp₀
  let t : ∀ y : S₀, Set (TangentSpace 𝓘(ℝ, ℂ) y) := fun y ↦
    {v | (η y ≠ 0 → 0 < (oneFormRealCovector η y v).re) ∧
      ∀ i : Fin m, y ∈ A i → v = localConformalField η (p₀ i) y}
  have ht_conv : ∀ y, Convex ℝ (t y) := by
    intro y v₁ hv₁ v₂ hv₂ a b ha hb hab
    refine ⟨fun hη ↦ ?_, fun i hi ↦ ?_⟩
    · have h1 := hv₁.1 hη
      have h2 := hv₂.1 hη
      simp only [map_add, map_smul, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    · rw [hv₁.2 i hi, hv₂.2 i hi, ← add_smul, hab, one_smul]
  have hpos_loc : ∀ x₀ y, y ∈ (chartAt ℂ x₀).source → η y ≠ 0 →
      0 < (oneFormRealCovector η y (localConformalField η x₀ y)).re := by
    intro x₀ y hy hη
    dsimp only [localConformalField]
    rw [oneFormRealCovector_symmL η x₀ hy]
    have hcoeff_ne : η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y) ≠ 0 := by
      intro h0
      apply hη
      have := (η.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x₀) hy).1 h0
      simpa using this.symm
    have hmul : η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y) *
        starRingEnd ℂ (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y)) =
        ↑(Complex.normSq (η.coeff (chartAt ℂ x₀) (chartAt ℂ x₀ y))) :=
      Complex.mul_conj _
    rw [hmul, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hcoeff_ne
  have Hloc : ∀ x₀ : S₀, ∃ U ∈ 𝓝 x₀, ∃ s : (y : S₀) → TangentSpace 𝓘(ℝ, ℂ) y,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun y ↦ (⟨y, s y⟩ : TangentBundle 𝓘(ℝ, ℂ) S₀)) U ∧
      ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hmem : ∃ i : Fin m, x₀ ∈ A i
    · obtain ⟨i, hi⟩ := hmem
      refine ⟨W i, (hW i).1.mem_nhds ((hA i).2.2 hi), localConformalField η (p₀ i),
        (contMDiffOn_localConformalField η hhol (p₀ i)).mono (hW i).2.2, fun y hy ↦ ?_⟩
      refine ⟨fun hη ↦ hpos_loc (p₀ i) y ((hW i).2.2 hy) hη, fun j hj ↦ ?_⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hWdisj i j (Ne.symm hne)) hy ((hA j).2.2 hj)
      subst hji
      rfl
    · push Not at hmem
      let U := (chartAt ℂ x₀).source ∩ (⋃ i : Fin m, A i)ᶜ
      have hUopen : IsOpen U := (chartAt ℂ x₀).open_source.inter
        (isClosed_iUnion_of_finite fun i ↦ (hA i).1).isOpen_compl
      have hx₀U : x₀ ∈ U := ⟨mem_chart_source ℂ x₀, by simp [hmem]⟩
      refine ⟨U, hUopen.mem_nhds hx₀U, localConformalField η x₀,
        (contMDiffOn_localConformalField η hhol x₀).mono Set.inter_subset_left, fun y hy ↦ ?_⟩
      refine ⟨fun hη ↦ hpos_loc x₀ y hy.1 hη, fun j hj ↦ False.elim (hy.2 (mem_iUnion.mpr ⟨j, hj⟩))⟩
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℂ)) (n := (⊤ : ℕ∞)) (TangentSpace 𝓘(ℝ, ℂ)) t ht_conv Hloc
  exact ⟨V, A, fun i ↦ ⟨(hA i).1, (hA i).2.1, (hA i).2.2.trans (hW i).2.2⟩,
    fun i j hij ↦ (hWdisj i j hij).mono (hA i).2.2 (hA j).2.2,
    fun y hη ↦ (hV y).1 hη, fun i y hy ↦ (hV y).2 i hy⟩

/-- Evaluation of the Euler class of `TS₀` on `[S₀]` via the conformal-dual vector field equals
`-(∑ i, (κ i : ℤ))`. -/
private theorem evalFundamentalClass_eulerClass_eq_neg_sum_kappa {m : ℕ}
    (p₀ : Fin m → S₀) (hp₀ : Function.Injective p₀) (κ : Fin m → ℕ)
    (η : TauCeti.RiemannSurface.OneForm S₀) (hhol : ∀ x, η.HolomorphicAt x)
    (hne : ∃ x, η x ≠ 0)
    (hdiv : η.divisor =
      ∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) :
    ((surfaceHomologicalOrientation S₀).evalFundamentalClass finrank_real_complex_two
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S₀)
      ((surfaceOrientationLift S₀).toVectorBundleOrientation.eulerClass
        finrank_real_complex_two)).down =
      -(∑ i : Fin m, (κ i : ℤ)) := by
  classical
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  let o := (surfaceOrientationLift S₀).toVectorBundleOrientation
  let oM := surfaceHomologicalOrientation S₀
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hηne : η ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    intro h0; exact hx (by simp [h0])
  have hmer : ∀ x, η.MeromorphicAt x := fun x ↦ (hhol x).meromorphicAt
  have hord_ne_top : ∀ x, η.order x ≠ ⊤ := fun x htop ↦
    hηne ((TauCeti.RiemannSurface.OneForm.order_eq_top_iff_eq_zero hhol x).mp htop)
  have hord_div : ∀ x, (η.order x) =
      (TauCeti.AlgebraicGeometry.WeilDivisor.coeff η.divisor x : WithTop ℤ) := fun x ↦
    (TauCeti.RiemannSurface.OneForm.coe_coeff_divisor hmer (hord_ne_top x)).symm
  have hcoeff_sum : ∀ (s : Finset (Fin m)) (x : S₀),
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (∑ j ∈ s, (κ j : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ j)) x =
        ∑ j ∈ s, (κ j : ℤ) *
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff
            (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ j)) x := by
    intro s x
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, ih, Finset.sum_insert ha]
  have hcoeff_div_p : ∀ i : Fin m,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff η.divisor (p₀ i) = (κ i : ℤ) := by
    intro i
    rw [hdiv, hcoeff_sum, Finset.sum_eq_single i]
    · simp [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]
    · intro j _ hji
      simp [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (hp₀.ne hji.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcoeff_div_out : ∀ x, x ∉ Set.range p₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff η.divisor x = 0 := by
    intro x hx
    rw [hdiv, hcoeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne' : x ≠ p₀ i := fun h ↦ hx ⟨i, h.symm⟩
    simp [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne']
  have hη_ne_of_not_mem : ∀ x, x ∉ Set.range p₀ → η x ≠ 0 := by
    intro x hx
    have hana : AnalyticAt ℂ (η.coeff (chartAt ℂ x)) (chartAt ℂ x x) :=
      (η.holomorphicAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source ℂ x)).mp (hhol x)
    have hord0 : η.order x = 0 := by
      rw [hord_div x, hcoeff_div_out x hx]; rfl
    have ha0 : analyticOrderAt (η.coeff (chartAt ℂ x)) (chartAt ℂ x x) = 0 := by
      rw [TauCeti.RiemannSurface.OneForm.order_def, hana.meromorphicOrderAt_eq] at hord0
      cases ho : analyticOrderAt (η.coeff (chartAt ℂ x)) (chartAt ℂ x x) with
      | top => simp [ho] at hord0
      | coe n =>
        simp only [ho, ENat.map_natCast] at hord0
        exact_mod_cast (by simpa using hord0 : n = 0)
    have hne_c : η.coeff (chartAt ℂ x) (chartAt ℂ x x) ≠ 0 := hana.analyticOrderAt_eq_zero.mp ha0
    intro h0
    apply hne_c
    exact (η.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).mpr
      (by simp [h0])
  obtain ⟨V, A, hA, hAdisj, hVpos, hVeq⟩ := exists_conformalDual_vectorField p₀ hp₀ η hhol
  have hVcont : Continuous (fun x ↦ TotalSpace.mk' ℂ x (V x)) := V.contMDiff.continuous
  have hVzero_sub : {x | V x = 0} ⊆ Set.range p₀ := by
    intro x hx
    by_contra hnot
    have hpos := hVpos x (hη_ne_of_not_mem x hnot)
    rw [show V x = 0 from hx, map_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hZfin : {x | V x = 0}.Finite := (Set.finite_range p₀).subset hVzero_sub
  have hidx_p : ∀ i : Fin m,
      o.sectionIndex finrank_real_complex_two oM hVcont (p₀ i) = -(κ i : ℤ) := by
    intro i
    set z := p₀ i
    set φ := chartAt ℂ z
    have hz : z ∈ φ.source := mem_chart_source ℂ z
    set z₀ := φ z
    set f : ℂ → ℂ := η.coeff φ
    have hfana : AnalyticAt ℂ f z₀ :=
      (η.holomorphicAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) hz).mp (hhol z)
    have hfa_ord : analyticOrderAt f z₀ = (κ i : ℕ∞) := by
      have hord := (hord_div z).trans (by rw [hcoeff_div_p i])
      rw [TauCeti.RiemannSurface.OneForm.order_def, hfana.meromorphicOrderAt_eq] at hord
      cases ho : analyticOrderAt f z₀ with
      | top => simp [ho] at hord
      | coe n =>
        simp only [ho, ENat.map_natCast] at hord
        have hnk : (n : ℤ) = (κ i : ℤ) := WithTop.coe_inj.mp hord
        exact_mod_cast Int.ofNat.inj hnk
    by_cases hκ0 : κ i = 0
    · have hfz0 : f z₀ ≠ 0 := hfana.analyticOrderAt_eq_zero.mp (by simpa [hκ0] using hfa_ord)
      have hηz : η z ≠ 0 := by
        intro h0
        exact hfz0 ((η.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas z) hz).mpr (by simp [h0]))
      have hVz : V z ≠ 0 := by
        intro h0
        have hp := hVpos z hηz
        rw [h0, map_zero, Complex.zero_re] at hp
        exact lt_irrefl 0 hp
      rw [o.sectionIndex_of_ne_zero finrank_real_complex_two oM hVcont hVz, hκ0]
      simp
    · have hκ1 : 1 ≤ κ i := Nat.one_le_iff_ne_zero.mpr hκ0
      obtain ⟨g, hgana, hgz0, hfg⟩ := hfana.analyticOrderAt_eq_natCast.mp hfa_ord
      have hnz0 : 0 < ‖g z₀‖ := norm_pos_iff.mpr hgz0
      have hball_mem : ∀ᶠ w in 𝓝 z₀,
          w ∈ φ.target ∧ φ.symm w ∈ interior (A i) ∧ f w = (w - z₀) ^ (κ i) * g w ∧
          ‖g w - g z₀‖ < ‖g z₀‖ / 2 ∧ ContinuousAt g w := by
        have h1 : φ.target ∈ 𝓝 z₀ := φ.open_target.mem_nhds (φ.map_source hz)
        have h2 : φ.symm ⁻¹' interior (A i) ∈ 𝓝 z₀ := by
          apply (φ.continuousAt_symm (φ.map_source hz)).preimage_mem_nhds
          rw [φ.left_inv hz]
          exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hA i).2.1)
        have h4 : {w | ‖g w - g z₀‖ < ‖g z₀‖ / 2} ∈ 𝓝 z₀ := by
          have hcont := hgana.continuousAt
          have hmem : Metric.ball (g z₀) (‖g z₀‖ / 2) ∈ 𝓝 (g z₀) :=
            Metric.ball_mem_nhds _ (by linarith)
          filter_upwards [hcont.preimage_mem_nhds hmem] with w hw
          simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h5 : ∀ᶠ w in 𝓝 z₀, ContinuousAt g w :=
          hgana.eventually_analyticAt.mono fun _ hw ↦ hw.continuousAt
        filter_upwards [h1, h2, hfg, h4, h5] with w hw1 hw2 hw3 hw4 hw5
        exact ⟨hw1, hw2, by simpa [smul_eq_mul] using hw3, hw4, hw5⟩
      obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hball_mem
      set U : Set S₀ := φ.symm '' Metric.ball z₀ r
      have hUsub_src : U ⊆ φ.source := by
        rintro _ ⟨w, hw, rfl⟩
        exact φ.map_target (hr w hw).1
      have hUsub_A : U ⊆ A i := by
        rintro _ ⟨w, hw, rfl⟩
        exact interior_subset (hr w hw).2.1
      have hUopen : IsOpen U :=
        φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball (fun w hw ↦ (hr w hw).1)
      have hzU : z ∈ U := ⟨z₀, Metric.mem_ball_self hrpos, φ.left_inv hz⟩
      have hUz : ∀ x ∈ U, V x = 0 → x = z := by
        intro x hx hVx
        obtain ⟨j, hj⟩ := hVzero_sub hVx
        have hji : j = i := by
          by_contra hne'
          exact Set.disjoint_left.mp (hAdisj i j (Ne.symm hne')) (hUsub_A hx)
            (hj ▸ mem_of_mem_nhds (hA j).2.1)
        exact hj.symm.trans (by rw [hji])
      set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z
      have hUe : U ⊆ e.baseSet := by
        rw [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))]
        exact hUsub_src
      have hoU : ∀ x (hx : x ∈ U), e.mapOrientation (Fin 2) (hUe hx) (o x) =
          stdComplexOrientationFin2 := fun x hx ↦
        mapOrientation_surfaceVectorBundleOrientation z (hUsub_src hx)
      let σ : C(U, ℂ) := ⟨fun x ↦ (e (TotalSpace.mk' ℂ x.1 (V x.1))).2,
        continuous_snd.comp (e.continuousOn.comp_continuous (hVcont.comp continuous_subtype_val)
          fun x ↦ e.mem_source.2 (hUe x.2))⟩
      have hσ_eq : ∀ x : U, σ x = starRingEnd ℂ (f (φ x.1)) := by
        intro x
        change (e ⟨x.1, V x.1⟩).2 = _
        rw [hVeq i x.1 (hUsub_A x.2)]
        dsimp only [localConformalField]
        rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hUe x.2),
          e.continuousLinearMapAt_symmL (hUe x.2)]
      have hσz : σ ⁻¹' ({0} : Set ℂ) ⊆ {⟨z, hzU⟩} := by
        intro x hx
        have h1 : e.continuousLinearMapAt ℝ x.1 (V x.1) = 0 := by
          rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hUe x.2)]
          exact hx
        have h0 : V x.1 = 0 := by
          have h2 := congrArg (e.symmL ℝ x.1) h1
          rwa [e.symmL_continuousLinearMapAt (hUe x.2), map_zero] at h2
        exact Subtype.ext (hUz x.1 x.2 h0)
      have hsec := o.localHomologyMap_eq_sectionIndex_smul finrank_real_complex_two oM hVcont e
        hUopen hzU hUz hUe hoU σ (fun _ ↦ rfl) hσz
      let σ₁ : C(U, ℂ) := ⟨fun x ↦ starRingEnd ℂ (g z₀ * (φ x.1 - z₀) ^ (κ i)),
        (Complex.conjCLE.continuous).comp (continuous_const.mul
          (((φ.continuousOn.mono hUsub_src).comp_continuous continuous_subtype_val
            (fun x ↦ x.2)).sub continuous_const |>.pow (κ i)))⟩
      have hσ₁z : σ₁ ⁻¹' ({0} : Set ℂ) ⊆ {⟨z, hzU⟩} := by
        intro x hx
        simp only [σ₁, Set.mem_preimage, Set.mem_singleton_iff] at hx
        have h0 : g z₀ * (φ x.1 - z₀) ^ (κ i) = 0 := (starRingEnd ℂ).map_eq_zero_iff.mp hx
        have hsub0 : φ x.1 - z₀ = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hgz0)
        exact Subtype.ext (φ.injOn (hUsub_src x.2) hz (sub_eq_zero.mp hsub0))
      have hφ_mem_ball : ∀ x : U, φ x.1 ∈ Metric.ball z₀ r := fun x ↦ by
        obtain ⟨w, hw, hwx⟩ := x.2
        rw [← hwx, φ.right_inv (hr w hw).1]
        exact hw
      have hg_cont : Continuous (fun x : U ↦ g (φ x.1)) := by
        rw [continuous_iff_continuousAt]
        intro x
        have hφc : ContinuousAt (fun y : U ↦ φ y.1) x :=
          ((φ.continuousOn.mono hUsub_src).comp_continuous continuous_subtype_val
            (fun y ↦ y.2)).continuousAt
        exact (hr (φ x.1) (hφ_mem_ball x)).2.2.2.2.comp (f := fun y : U ↦ φ y.1) hφc
      let F : σ.Homotopy σ₁ :=
        { toFun := fun tx ↦ starRingEnd ℂ
            (((1 - (tx.1 : ℝ) : ℝ) • g (φ tx.2.1) + (tx.1 : ℝ) • g z₀) *
              (φ tx.2.1 - z₀) ^ (κ i))
          continuous_toFun := by
            have hφc : Continuous (fun tx : unitInterval × U ↦ φ tx.2.1) :=
              (φ.continuousOn.mono hUsub_src).comp_continuous
                (continuous_subtype_val.comp continuous_snd) (fun tx ↦ tx.2.2)
            have ht : Continuous (fun tx : unitInterval × U ↦ (tx.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have h1 : Continuous (fun tx : unitInterval × U ↦ (1 - (tx.1 : ℝ)) • g (φ tx.2.1)) :=
              (continuous_const.sub ht).smul (hg_cont.comp continuous_snd)
            have h2 : Continuous (fun tx : unitInterval × U ↦ (tx.1 : ℝ) • g z₀) :=
              ht.smul continuous_const
            exact Complex.conjCLE.continuous.comp
              ((h1.add h2).mul ((hφc.sub continuous_const).pow (κ i)))
          map_zero_left := fun x ↦ by
            simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
            rw [hσ_eq x, (hr (φ x.1) (hφ_mem_ball x)).2.2.1, mul_comm]
          map_one_left := fun x ↦ by
            simp [σ₁] }
      have hFne : ∀ (τ : unitInterval) (x : U), x ∉ ({⟨z, hzU⟩} : Set U) →
          F (τ, x) ∉ ({0} : Set ℂ) := by
        intro τ x hx h0
        change starRingEnd ℂ (((1 - (τ : ℝ)) • g (φ x.1) + (τ : ℝ) • g z₀) *
          (φ x.1 - z₀) ^ (κ i)) = 0 at h0
        have hmul0 : ((1 - (τ : ℝ)) • g (φ x.1) + (τ : ℝ) • g z₀) * (φ x.1 - z₀) ^ (κ i) = 0 :=
          (starRingEnd ℂ).map_eq_zero_iff.mp h0
        have hdiff_ne : φ x.1 - z₀ ≠ 0 := fun h ↦
          hx (Subtype.ext (φ.injOn (hUsub_src x.2) hz (sub_eq_zero.mp h)))
        have hlin0 : (1 - (τ : ℝ)) • g (φ x.1) + (τ : ℝ) • g z₀ = 0 :=
          (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero _ hdiff_ne)
        have hdist : ‖((1 - (τ : ℝ)) • g (φ x.1) + (τ : ℝ) • g z₀) - g z₀‖ < ‖g z₀‖ := by
          have heq : ((1 - (τ : ℝ)) • g (φ x.1) + (τ : ℝ) • g z₀) - g z₀ =
              (1 - (τ : ℝ)) • (g (φ x.1) - g z₀) := by
            rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
          rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr τ.2.2)]
          have hlt := (hr (φ x.1) (hφ_mem_ball x)).2.2.2.1
          have hle : 1 - (τ : ℝ) ≤ 1 := by linarith [τ.2.1]
          nlinarith [norm_nonneg (g (φ x.1) - g z₀)]
        rw [hlin0, zero_sub, norm_neg] at hdist
        exact lt_irrefl _ hdist
      have hhom := TauCeti.localHomologyMap_eq_of_homotopy R F hFne hσz hσ₁z 2
      let pmap : C(ℂ, ℂ) := ⟨fun w ↦ starRingEnd ℂ (g z₀ * w ^ (κ i)), by fun_prop⟩
      have hpmap : pmap ⁻¹' ({0} : Set ℂ) ⊆ {0} := fun w hw ↦ by
        simp only [pmap, Set.mem_preimage, Set.mem_singleton_iff, ContinuousMap.coe_mk] at hw ⊢
        exact eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp ((starRingEnd ℂ).map_eq_zero_iff.mp hw)).resolve_left hgz0)
      let τmap : C(φ.source, ℂ) :=
        ⟨fun x ↦ φ x - z₀, φ.continuousOn.domRestrict.sub continuous_const⟩
      have hτmap : τmap ⁻¹' ({0} : Set ℂ) ⊆ {⟨z, hz⟩} := fun x hx ↦ by
        simp only [τmap, Set.mem_preimage, Set.mem_singleton_iff] at hx
        exact Subtype.ext (φ.injOn x.2 hz (sub_eq_zero.mp hx))
      have hinc : ContinuousMap.inclusion hUsub_src ⁻¹' ({⟨z, hz⟩} : Set φ.source) ⊆ {⟨z, hzU⟩} :=
        fun x hx ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
          exact Subtype.ext (congrArg (Subtype.val : φ.source → S₀) hx)
      have hfac : σ₁ = pmap.comp (τmap.comp (ContinuousMap.inclusion hUsub_src)) :=
        ContinuousMap.ext fun _ ↦ rfl
      let incU := ContinuousMap.inclusion hUsub_src
      let lo0 := stdComplexOrientationFin2.localOrientation finrank_real_complex_two
      have hcalc : TauCeti.localHomologyMap R σ hσz 2
          ((hUopen.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzU⟩ 2).symm
            (oM z)).val = (-(κ i : ℤ)) • lo0.val := by
        rw [hhom]
        have h1 : TauCeti.localHomologyMap R σ₁ hσ₁z 2 =
            TauCeti.localHomologyMap R (pmap.comp (τmap.comp incU))
              (S := {⟨z, hzU⟩}) (T := {0}) (fun x hx ↦ hinc (hτmap (hpmap hx))) 2 := by
          congr 1
        rw [h1, ← TauCeti.localHomologyMap_comp R (τmap.comp incU) pmap
          (fun x hx ↦ hinc (hτmap hx)) hpmap 2,
          ← TauCeti.localHomologyMap_comp R incU τmap hinc hτmap 2]
        simp only [ConcreteCategory.comp_apply]
        rw [φ.open_source.localHomologyMap_inclusion_localOrientationEquiv_symm hUopen hUsub_src
          hzU (oM z) hinc, localHomologyMap_chartAt_sub_surfaceHomologicalOrientation z]
        exact localHomologyMap_conj_mul_pow hgz0 hκ1 _
      have heq_smul : o.sectionIndex finrank_real_complex_two oM hVcont z • lo0.val =
          (-(κ i : ℤ)) • lo0.val := hsec.symm.trans hcalc
      have hkron := congrArg
        (fun v ↦ (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
          (stdComplexOrientationFin2.localCohomologyClass finrank_real_complex_two)).hom v).down)
        heq_smul
      rw [← stdComplexOrientationFin2.kronecker_localCohomologyClass_zsmul finrank_real_complex_two
          (o.sectionIndex finrank_real_complex_two oM hVcont z),
        hkron,
        stdComplexOrientationFin2.kronecker_localCohomologyClass_zsmul finrank_real_complex_two]
  rw [o.evalFundamentalClass_eulerClass_eq_sum_sectionIndex finrank_real_complex_two oM hVcont
    finrank_real_complex_two hZfin]
  have hsub_fin : hZfin.toFinset ⊆ Finset.univ.image p₀ := by
    intro x hx
    obtain ⟨i, rfl⟩ := hVzero_sub (hZfin.mem_toFinset.mp hx)
    exact Finset.mem_image_of_mem p₀ (Finset.mem_univ i)
  rw [Finset.sum_subset hsub_fin (fun x _ hxnot ↦
      o.sectionIndex_of_ne_zero finrank_real_complex_two oM hVcont (by
        simpa [Set.Finite.mem_toFinset] using hxnot)),
    Finset.sum_image (fun i _ j _ h ↦ hp₀ h)]
  simp [hidx_p]

end ConformalDual

/-! ### 5. Morse pseudo-gradient comparison and `finrank ℚ H₁(S₀; ℚ) = 2 * g` -/

section MorseComparison

/-- Product rule for a continuous linear-map family applied to a function vanishing at `x₀`. -/
private lemma hasFDerivAt_clm_apply_of_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : E → (F →L[ℝ] G)} {g : E → F} {B : E →L[ℝ] F} {x₀ : E}
    (hA : ContinuousAt A x₀) (hg0 : g x₀ = 0) (hg : HasFDerivAt g B x₀) :
    HasFDerivAt (fun x ↦ A x (g x)) ((A x₀).comp B) x₀ := by
  have h1 : HasFDerivAt (fun x ↦ A x₀ (g x)) ((A x₀).comp B) x₀ :=
    (A x₀).hasFDerivAt.comp x₀ hg
  have h2 : HasFDerivAt (fun x ↦ (A x - A x₀) (g x)) (0 : E →L[ℝ] G) x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have ht_add : Tendsto (fun h : E ↦ x₀ + h) (𝓝 (0 : E)) (𝓝 x₀) := by
      simpa using (tendsto_const_nhds (x := x₀) (f := 𝓝 (0 : E))).add tendsto_id
    have hgo : (fun h : E ↦ g (x₀ + h)) =O[𝓝 (0 : E)] (fun h ↦ h) := by
      have hcomp := hg.isBigO_sub.comp_tendsto ht_add
      simpa [Function.comp_def, hg0, add_sub_cancel_left] using hcomp
    have hAo : (fun h : E ↦ A (x₀ + h) - A x₀) =o[𝓝 (0 : E)] (fun _ : E ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa [sub_self] using (hA.tendsto.comp ht_add).sub (tendsto_const_nhds (x := A x₀))
    have hprod : (fun h : E ↦ ‖A (x₀ + h) - A x₀‖ * ‖g (x₀ + h)‖) =o[𝓝 (0 : E)]
        (fun h ↦ (1 : ℝ) * ‖h‖) :=
      hAo.norm_left.mul_isBigO hgo.norm_left.norm_right
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [hprod.bound hc] with h hh
    simp only [sub_self, zero_apply, sub_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hh ⊢
    exact ((A (x₀ + h) - A x₀).le_opNorm (g (x₀ + h))).trans hh
  have hsum := h1.add h2
  simp only [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  simp

/-- Evaluation of the Euler class of `TS₀` on `[S₀]` equals the Euler characteristic `χ(S₀)`. -/
private theorem evalFundamentalClass_eulerClass_eq_eulerChar {S₀ : Type}
    [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℂ) 1 S₀] :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
    let _ : TauCeti.FiniteCWType S₀ := TauCeti.FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := S₀)
    ((surfaceHomologicalOrientation S₀).evalFundamentalClass finrank_real_complex_two
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S₀)
      ((surfaceOrientationLift S₀).toVectorBundleOrientation.eulerClass
        finrank_real_complex_two)).down =
      TauCeti.eulerChar S₀ := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  let _ : TauCeti.FiniteCWType S₀ := TauCeti.FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := S₀)
  let o := (surfaceOrientationLift S₀).toVectorBundleOrientation
  let oM := surfaceHomologicalOrientation S₀
  obtain ⟨f, hf⟩ := TauCeti.exists_isMorse (I := 𝓘(ℝ, ℂ)) (M := S₀)
  obtain ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  have hXcont : Continuous (fun x ↦ TotalSpace.mk' ℂ x (X x)) := hX.contMDiff.continuous
  have hZeq : {x | X x = 0} = TauCeti.criticalPoints 𝓘(ℝ, ℂ) f := Set.ext fun x ↦
    hX.eq_zero_iff.trans TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.symm
  have hZfin : {x | X x = 0}.Finite := hZeq ▸ hf.finite_criticalPoints
  have hidx_crit : ∀ z ∈ hZfin.toFinset,
      o.sectionIndex finrank_real_complex_two oM hXcont z =
        (-1 : ℤ) ^ TauCeti.manifoldMorseIndex 𝓘(ℝ, ℂ) f z := by
    intro z hzmem
    have hXz : X z = 0 := hZfin.mem_toFinset.mp hzmem
    have hfz : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) f z = 0 := hX.eq_zero_iff.mp hXz
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart z hfz
    set ψ := chartAt ℂ z
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z
    set U : Set S₀ := (ψ.source ∩ φ.toChart.source) ∩ ({x | X x = 0} \ {z})ᶜ
    have hUopen : IsOpen U :=
      (ψ.open_source.inter φ.toChart.open_source).inter (hZfin.sdiff.isClosed).isOpen_compl
    have hzU : z ∈ U := ⟨⟨mem_chart_source ℂ z, φ.mem_source⟩, fun h ↦ h.2 rfl⟩
    have hUz : ∀ x ∈ U, X x = 0 → x = z := fun x hx hXx ↦
      Classical.byContradiction fun hne ↦ hx.2 ⟨hXx, hne⟩
    have hUψ : U ⊆ ψ.source := fun _ hx ↦ hx.1.1
    have hUφ : U ⊆ φ.toChart.source := fun _ hx ↦ hx.1.2
    have hUe : U ⊆ e.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, ℂ))]
    have hoU : ∀ x (hx : x ∈ U), e.mapOrientation (Fin 2) (hUe hx) (o x) =
        stdComplexOrientationFin2 := fun x hx ↦
      mapOrientation_surfaceVectorBundleOrientation z (hUψ hx)
    let Llin : ℂ →ₗ[ℝ] ℂ :=
      φ.coord.symm.toLinearMap.comp
        ((LinearMap.pi fun i ↦ (-(φ.weight i)) • (LinearMap.proj i).comp φ.coord.toLinearMap))
    let L : ℂ →L[ℝ] ℂ := Llin.toContinuousLinearMap
    have hL_apply : ∀ u : ℂ, L u = φ.coord.symm (fun i ↦ -(φ.weight i * φ.coord u i)) := by
      intro u
      change φ.coord.symm (fun i ↦ (-(φ.weight i)) * φ.coord u i) = _
      congr 1; ext i; ring
    let τ₁ : ℂ → ℂ := ψ ∘ φ.toChart.symm
    let τ₂ : ℂ → ℂ := φ.toChart ∘ ψ.symm
    have hcompat₁ : φ.toChart.symm.trans ψ ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) :=
      StructureGroupoid.compatible_of_mem_maximalAtlas φ.mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas z)
    have hcompat₂ : ψ.symm.trans φ.toChart ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) :=
      StructureGroupoid.compatible_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z)
        φ.mem_maximalAtlas
    have hτ₁_cd : ContDiffOn ℝ ∞ τ₁ (φ.toChart.symm.trans ψ).source := by
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcompat₁
      simpa [contDiffPregroupoid, τ₁] using hcompat₁.1
    have hτ₂_cd : ContDiffOn ℝ ∞ τ₂ (ψ.symm.trans φ.toChart).source := by
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcompat₂
      simpa [contDiffPregroupoid, τ₂] using hcompat₂.1
    have hτ₁_smooth : ContDiffAt ℝ ∞ τ₁ 0 := by
      have h0mem : (0 : ℂ) ∈ (φ.toChart.symm.trans ψ).source :=
        ⟨φ.apply_self ▸ φ.toChart.map_source φ.mem_source, by
          change φ.toChart.symm 0 ∈ ψ.source
          rw [φ.toChart_symm_zero]; exact mem_chart_source ℂ z⟩
      exact (hτ₁_cd 0 h0mem).contDiffAt ((φ.toChart.symm.trans ψ).open_source.mem_nhds h0mem)
    have hτ₂_smooth : ContDiffAt ℝ ∞ τ₂ (ψ z) := by
      have hmem : ψ z ∈ (ψ.symm.trans φ.toChart).source := by
        simp [ψ.left_inv (mem_chart_source ℂ z), φ.mem_source, ψ.map_source (mem_chart_source ℂ z)]
      exact (hτ₂_cd (ψ z) hmem).contDiffAt ((ψ.symm.trans φ.toChart).open_source.mem_nhds hmem)
    have hτ₂_z : τ₂ (ψ z) = 0 := by
      simp [τ₂, ψ.left_inv (mem_chart_source ℂ z), φ.apply_self]
    have hev : (fun y ↦ (e (TotalSpace.mk' ℂ (ψ.symm y) (X (ψ.symm y)))).2) =ᶠ[𝓝 (ψ z)]
        (fun y ↦ fderiv ℝ τ₁ (τ₂ y) (L (τ₂ y))) := by
      have hVo : IsOpen (ψ '' U) := ψ.isOpen_image_of_subset_source hUopen hUψ
      filter_upwards [hVo.mem_nhds (mem_image_of_mem ψ hzU)] with y hy
      obtain ⟨x, hxU, rfl⟩ := hy
      have hxψ : x ∈ ψ.source := hUψ hxU
      have hxφ : x ∈ φ.toChart.source := hUφ hxU
      rw [ψ.left_inv hxψ, trivializationAt_snd_eq_mfderiv z hxψ (X x)]
      have hcomp_ev : (ψ : S₀ → ℂ) =ᶠ[𝓝 x] τ₁ ∘ φ.toChart := by
        filter_upwards [φ.toChart.open_source.mem_nhds hxφ] with w hw
        simp [τ₁, φ.toChart.left_inv hw]
      have hτ₁_at : DifferentiableAt ℝ τ₁ (φ.toChart x) := by
        have hmem : φ.toChart x ∈ (φ.toChart.symm.trans ψ).source := by
          simp [φ.toChart.map_source hxφ, φ.toChart.left_inv hxφ, hxψ]
        exact ((hτ₁_cd _ hmem).contDiffAt
          ((φ.toChart.symm.trans ψ).open_source.mem_nhds hmem)).differentiableAt (by simp)
      have hφmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.toChart x :=
        mdifferentiableAt_of_mem_maximalAtlas φ.mem_maximalAtlas_one hxφ
      have hXφ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.toChart x (X x) = L (φ.toChart x) := by
        apply φ.coord.injective
        rw [hφ x hxφ, hL_apply, LinearEquiv.apply_symm_apply]
      rw [← mvfderiv_apply_eq_mfderiv_apply, hcomp_ev.mvfderiv_eq,
        TauCeti.mvfderiv_comp_apply_of_differentiableAt hτ₁_at hφmd,
        mvfderiv_apply_eq_mfderiv_apply, hXφ]
      simp [τ₂, ψ.left_inv hxψ]
    set D₁ : ℂ →L[ℝ] ℂ := fderiv ℝ τ₁ 0
    set D₂ : ℂ →L[ℝ] ℂ := fderiv ℝ τ₂ (ψ z)
    have hD₁_cont : ContinuousAt (fun y ↦ fderiv ℝ τ₁ (τ₂ y)) (ψ z) := by
      have hfd : ContinuousAt (fderiv ℝ τ₁) 0 := hτ₁_smooth.continuousAt_fderiv (by simp)
      rw [← hτ₂_z] at hfd
      exact hfd.comp hτ₂_smooth.continuousAt
    have hLτ₂_deriv : HasFDerivAt (fun y ↦ L (τ₂ y)) (L.comp D₂) (ψ z) :=
      L.hasFDerivAt.comp (ψ z) (hτ₂_smooth.differentiableAt (by simp)).hasFDerivAt
    have hLτ₂_zero : L (τ₂ (ψ z)) = 0 := by rw [hτ₂_z, map_zero]
    have hA : HasFDerivAt (fun y ↦ (e (TotalSpace.mk' ℂ (ψ.symm y) (X (ψ.symm y)))).2)
        (D₁.comp (L.comp D₂)) (ψ z) := by
      have h := hasFDerivAt_clm_apply_of_zero hD₁_cont hLτ₂_zero hLτ₂_deriv
      rw [hτ₂_z] at h
      exact h.congr_of_eventuallyEq hev
    have hD₁D₂ : D₁.comp D₂ = ContinuousLinearMap.id ℝ ℂ := by
      have hid : τ₁ ∘ τ₂ =ᶠ[𝓝 (ψ z)] id := by
        have hVo : IsOpen (ψ '' U) := ψ.isOpen_image_of_subset_source hUopen hUψ
        filter_upwards [hVo.mem_nhds (mem_image_of_mem ψ hzU)] with y hy
        obtain ⟨x, hxU, rfl⟩ := hy
        simp [τ₁, τ₂, ψ.left_inv (hUψ hxU), φ.toChart.left_inv (hUφ hxU)]
      have h1 := (hτ₁_smooth.differentiableAt (by simp)).hasFDerivAt
      rw [← hτ₂_z] at h1
      have hcomp := h1.comp (ψ z) (hτ₂_smooth.differentiableAt (by simp)).hasFDerivAt
      have hcomp' := hcomp.congr_of_eventuallyEq hid.symm
      rw [hτ₂_z] at hcomp'
      exact hcomp'.unique (hasFDerivAt_id (ψ z))
    have hdetL : L.det = (-1 : ℝ) ^ TauCeti.manifoldMorseIndex 𝓘(ℝ, ℂ) f z := by
      have hdiag : L.toLinearMap =
          φ.coord.symm.toLinearMap.comp
            ((Matrix.toLin' (Matrix.diagonal fun i ↦ -(φ.weight i))).comp
              φ.coord.symm.symm.toLinearMap) := by
        ext u
        change L u =
          φ.coord.symm (Matrix.toLin' (Matrix.diagonal fun i ↦ -(φ.weight i)) (φ.coord u))
        rw [hL_apply]
        apply congrArg φ.coord.symm
        ext i
        simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      rw [ContinuousLinearMap.det, hdiag, LinearMap.det_conj, LinearMap.det_toLin',
        Matrix.det_diagonal]
      have hprod : ∏ i : Fin (Module.finrank ℝ ℂ), -(φ.weight i) =
          ∏ i : Fin (Module.finrank ℝ ℂ), φ.weight i := by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        have hsign : (-1 : ℝ) ^ Module.finrank ℝ ℂ = 1 := by
          rw [finrank_real_complex_two]; norm_num
        rw [hsign, one_mul]
      rw [hprod]
      have hsplit : ∏ i : Fin (Module.finrank ℝ ℂ), φ.weight i =
          ∏ i ∈ Finset.univ.filter (fun i ↦ φ.weight i < 0), (-1 : ℝ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ φ.weight i < 0)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ φ.weight i < 0), φ.weight i =
            ∏ i ∈ Finset.univ.filter (fun i ↦ φ.weight i < 0), (-1 : ℝ) :=
          Finset.prod_congr rfl fun i hi ↦ (φ.weight_eq_neg_one_or_eq_one i).resolve_right
            (by linarith [(Finset.mem_filter.mp hi).2])
        have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ φ.weight i < 0), φ.weight i = 1 :=
          Finset.prod_eq_one fun i hi ↦ (φ.weight_eq_neg_one_or_eq_one i).resolve_left
            (by linarith [(Finset.mem_filter.mp hi).2])
        rw [h1, h2, mul_one]
      rw [hsplit, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun i ↦ φ.weight i < 0)).card =
          TauCeti.manifoldMorseIndex 𝓘(ℝ, ℂ) f z := by
        rw [← φ.ncard_weight_neg]
        have hset : ({i | φ.weight i < 0} : Set (Fin (Module.finrank ℝ ℂ))) =
            ↑(Finset.univ.filter (fun i ↦ φ.weight i < 0)) := by ext i; simp
        rw [hset, Set.ncard_coe_finset]
      rw [hcard]
    have hdetA : (D₁.comp (L.comp D₂)).det = (-1 : ℝ) ^ TauCeti.manifoldMorseIndex 𝓘(ℝ, ℂ) f z := by
      have hmul : (D₁.comp (L.comp D₂)).det = L.det * (D₁.comp D₂).det := by
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp]
        ring
      have hid_det : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
      rw [hmul, hD₁D₂, hid_det, mul_one, hdetL]
    have hdet_ne : (D₁.comp (L.comp D₂)).det ≠ 0 := by
      rw [hdetA]; exact pow_ne_zero _ (by norm_num)
    rw [o.sectionIndex_eq_sign_det_of_hasFDerivAt finrank_real_complex_two oM hXcont e ψ hUopen hzU
      hUz hXz hUe hUψ hoU (localHomologyMap_chartAt_sub_surfaceHomologicalOrientation z) hA hdet_ne,
      hdetA]
    rcases Nat.even_or_odd (TauCeti.manifoldMorseIndex 𝓘(ℝ, ℂ) f z) with heven | hodd
    · rw [heven.neg_one_pow, heven.neg_one_pow, sign_one]; rfl
    · rw [hodd.neg_one_pow, hodd.neg_one_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl
  have hZfin_eq : hZfin.toFinset = hf.finite_criticalPoints.toFinset := by ext; simp [hZeq]
  rw [o.evalFundamentalClass_eulerClass_eq_sum_sectionIndex finrank_real_complex_two oM hXcont
    finrank_real_complex_two hZfin, Finset.sum_congr rfl hidx_crit, hZfin_eq,
    ← TauCeti.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl,
    hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar]

/-- Every compact smooth real $2$-manifold has finite-dimensional first rational homology. -/
theorem finite_singularHomology_one_of_isManifold (S₀ : Type) [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ∞ S₀] :
    Module.Finite ℚ (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).homology 1) := by
  let _ : TauCeti.FiniteCWType S₀ := TauCeti.FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := S₀)
  exact TauCeti.finite_singularHomology_of_finiteCWType S₀ (ModuleCat.of ℚ ℚ) 1

/-- **Genus formula for the first rational homology of a Riemann surface**: if a compact connected
Riemann surface `S₀` carries a nonzero holomorphic $1$-form `η` whose divisor is
`∑ i, κ i · [p₀ i]` with `p₀` injective and `∑ i, κ i = 2 * g - 2` (`1 ≤ g`), then
`Module.finrank ℚ H₁(S₀; ℚ) = 2 * g`. -/
theorem finrank_singularHomology_one_eq_two_mul_genus {S₀ : Type} [TopologicalSpace S₀]
    [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    {g m : ℕ} (hg : 1 ≤ g) (p₀ : Fin m → S₀) (hp₀ : Function.Injective p₀) (κ : Fin m → ℕ)
    (hsum : ∑ i : Fin m, κ i = 2 * g - 2)
    (η : TauCeti.RiemannSurface.OneForm S₀) (hhol : ∀ x, η.HolomorphicAt x)
    (hne : ∃ x, η x ≠ 0)
    (hdiv : η.divisor =
      ∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) :
    Module.finrank ℚ (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).homology 1) = 2 * g := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ S₀ := isManifold_real_infty_of_complex_one
  let _ : TauCeti.FiniteCWType S₀ := TauCeti.FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := S₀)
  have h1 := evalFundamentalClass_eulerClass_eq_neg_sum_kappa p₀ hp₀ κ η hhol hne hdiv
  have h2 := evalFundamentalClass_eulerClass_eq_eulerChar (S₀ := S₀)
  have hχ_eq : TauCeti.eulerChar S₀ = -(∑ i : Fin m, (κ i : ℤ)) := h2.symm.trans h1
  have hχ_b1 := (surfaceHomologicalOrientation S₀).eulerChar_eq_two_sub_finrank_singularHomology_one
    finrank_real_complex_two
  have hsumZ : (∑ i : Fin m, (κ i : ℤ)) = 2 * (g : ℤ) - 2 := by
    have : ((∑ i : Fin m, κ i : ℕ) : ℤ) = ((2 * g - 2 : ℕ) : ℤ) := congrArg Nat.cast hsum
    rw [Nat.cast_sum] at this
    rw [this, Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hb1 : (Module.finrank ℚ (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).homology 1) : ℤ) =
      2 * (g : ℤ) := by
    change (Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S₀)) : ℤ) = 2 * (g : ℤ)
    linarith
  exact_mod_cast hb1

/-- Corollary for a `TranslationStructure S₀ p₀ κ` in an admissible stratum `(g, κ)`: the first
rational homology of `S₀` is finite-dimensional of dimension `2 * g`. -/
theorem finrank_singularHomology_one_of_translationStructure {S₀ : Type} [TopologicalSpace S₀]
    [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {g m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    (hp₀ : Function.Injective p₀) (hadm : IsAdmissibleAbelianStratum g κ)
    (α : TranslationStructure S₀ p₀ κ) :
    Module.finrank ℚ (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).homology 1) = 2 * g ∧
      Module.Finite ℚ (((TauCeti.singularChains ℚ).obj (TopCat.of S₀)).homology 1) :=
  ⟨@finrank_singularHomology_one_eq_two_mul_genus S₀ _ _ _ _ α.complexCharts α.isRiemannSurface
      g m hadm.1 p₀ hp₀ κ hadm.2.2 α.ω α.holomorphic α.ne_zero α.divisor_eq,
    @finite_singularHomology_one_of_isManifold S₀ _ _ _ α.complexCharts
      (@isManifold_real_infty_of_complex_one S₀ _ α.complexCharts α.isRiemannSurface)⟩

end MorseComparison

end Dynamics
