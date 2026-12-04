module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.SmallSectionSequence
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeFunction
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ProjectiveLineWitness
public import PaperLib.AlgebraicGeometry.Positivity.Volume

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval

/-!
# Nef Difference Small-Section Telescoping and Adelic Filtration Bounds

Building on the effective Cartier exact sequence and single-step telescoping bounds in
`PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.SmallSectionSequence`, together with the
graded adelic framework in `PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume`, this module
establishes:

1. **Multi-step Cartier dual-twist chains (`twistDualChain`, `twistDualMetricChain`)**: iterated
   telescoping upper bounds `h0HatBounded_twistDualChain_le` and constant-radius bounds
   `h0HatBounded_twistDualChain_le_of_two_le` for `h0HatBounded` along a regular global section
   `s : Γ(B.obj, ⊤)` with fiber lower bound `c > 0`.
2. **Geometric `LineBundleClass` telescoping (`cohomologyFinrank_zero_sub_iterated_le`)**:
   multi-step global-section dimension lower bound along an effective Cartier divisor.
3. **Adelic graded section-ring telescoping**: finite-degree and iterated quotient-lattice bounds
   (`smallSectionLogCount_le_add_quotient`,
   `arakelovEulerChar_sub_le_smallSectionLogCount_of_quotient`,
   `smallSectionLogCount_le_iterated_of_quotient`,
   `arakelovEulerChar_sub_iterated_le_smallSectionLogCount`) pairing Minkowski lower bounds on
   `AdelicGradedSectionRing` with Cartier divisor restriction quotients.
4. **Non-degenerate witnesses**: exact `Spec ℤ` chain witness and `ℙ¹_ℤ` Fubini–Study difference
   volume verification.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace
open scoped BigOperators

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-! ### 1. Multi-Step Scheme-Level Cartier Dual-Twist Chains -/

section SchemeChains

/-- Under constant metric twist by `c`, `h0HatBounded (m.constTwist c) C` agrees with
`h0HatBounded m (C * Real.exp c)`. -/
@[simp] theorem h0HatBounded_constTwist {R K : Type u} [CommRing R] [NormedField K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] {L : InvertibleSheaf X}
    (m : ArchContinuousMetric K (fiberLineBundle R K L)) (c C : ℝ) :
    h0HatBounded (m.constTwist c) C = h0HatBounded m (C * Real.exp c) := by
  rw [h0HatBounded_def, h0HatBounded_def, arithBoundedSections_constTwist]

/-- Iterated dual-twist chain `M ⊗ B^{⊗(-j)}` starting at `M` (`j = 0`). -/
@[expose] noncomputable def twistDualChain {X : Scheme.{u}} (M B : InvertibleSheaf X) :
    ℕ → InvertibleSheaf X
  | 0 => M
  | j + 1 => (twistDualChain M B j).tensorProduct B.dual

/-- Zero-step unfolding of `twistDualChain`. -/
@[simp] theorem twistDualChain_zero {X : Scheme.{u}} (M B : InvertibleSheaf X) :
    twistDualChain M B 0 = M := rfl

/-- Successor unfolding of `twistDualChain`. -/
@[simp] theorem twistDualChain_succ {X : Scheme.{u}} (M B : InvertibleSheaf X) (j : ℕ) :
    twistDualChain M B (j + 1) = (twistDualChain M B j).tensorProduct B.dual := rfl

/-- Iterated continuous Archimedean metric chain induced by `m_M` and `m_B` on
`fiberLineBundle R K (twistDualChain M B j)`. -/
@[expose] noncomputable def twistDualMetricChain {R K : Type u} [CommRing R] [NormedField K]
    [Algebra R K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B)) :
    ∀ j : ℕ, ArchContinuousMetric K (fiberLineBundle R K (twistDualChain M B j))
  | 0 => m_M
  | j + 1 =>
    ((twistDualMetricChain M B m_M m_B j).tensorProduct m_B.dual).ofIso
      (fiberTensorDualIso R K (twistDualChain M B j) B).symm

/-- Zero-step unfolding of `twistDualMetricChain`. -/
@[simp] theorem twistDualMetricChain_zero {R K : Type u} [CommRing R] [NormedField K]
    [Algebra R K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B)) :
    twistDualMetricChain M B m_M m_B 0 = m_M := rfl

/-- Successor unfolding of `twistDualMetricChain`. -/
@[simp] theorem twistDualMetricChain_succ {R K : Type u} [CommRing R] [NormedField K]
    [Algebra R K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B)) (j : ℕ) :
    twistDualMetricChain M B m_M m_B (j + 1) =
      ((twistDualMetricChain M B m_M m_B j).tensorProduct m_B.dual).ofIso
        (fiberTensorDualIso R K (twistDualChain M B j) B).symm := rfl

/-- Restricted continuous Archimedean metric on the Cartier divisor pullback
`(twistDualChain M B j)|_D` for `D = V(B.zeroLocusIdealSheaf s)`. -/
@[expose] noncomputable def twistDualDivisorMetric {R K : Type u} [CommRing R] [NormedField K]
    [Algebra R K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B)) (I : X.IdealSheafData)
    [Scheme.Over I.subscheme (Spec (.of R))] [Scheme.Hom.IsOver I.subschemeι (Spec (.of R))]
    (j : ℕ) :
    ArchContinuousMetric K (fiberLineBundle R K
      ((InvertibleSheaf.pullback I.subschemeι).obj (twistDualChain M B j))) :=
  ((twistDualMetricChain M B m_M m_B j).pullback (fiberMap R K I.subschemeι)).ofIso
    (fiberLineBundlePullbackIso R K I.subschemeι (twistDualChain M B j))

/-- Pointwise norm unfolding of `twistDualDivisorMetric`. -/
@[simp] theorem twistDualDivisorMetric_norm {R K : Type u} [CommRing R] [NormedField K]
    [Algebra R K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B)) (I : X.IdealSheafData)
    [Scheme.Over I.subscheme (Spec (.of R))] [Scheme.Hom.IsOver I.subschemeι (Spec (.of R))]
    (j : ℕ) (U : (baseChangeScheme I.subscheme R K).Opens)
    (t : Γ((fiberLineBundle R K
      ((InvertibleSheaf.pullback I.subschemeι).obj (twistDualChain M B j))).obj, U))
    (p : (baseChangeScheme I.subscheme R K).Analytification K) :
    (twistDualDivisorMetric M B m_M m_B I j).norm U t p =
      ((twistDualMetricChain M B m_M m_B j).pullback (fiberMap R K I.subschemeι)).norm U
        ((fiberLineBundlePullbackIso R K I.subschemeι (twistDualChain M B j)).inv.hom.app U t)
        p :=
  ArchContinuousMetric.ofIso_norm _ _ _ _ _

section TelescopingChains

variable {R K : Type u} [CommRing R] [NormedField K] [Algebra R K]
  {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- Quantitative `k`-step small-section telescoping bound along `twistDualChain M B` for any
regular section `s : Γ(B.obj, ⊤)` bounded below pointwise by `c > 0` on `X_K^{an}`. -/
theorem h0HatBounded_twistDualChain_le (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    [Scheme.Hom.IsOver (B.zeroLocusIdealSheaf s).subschemeι (Spec (.of R))]
    {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hs_lb : ∀ p, c ≤ m_B.norm ⊤ (fiberSection R K B s) p)
    (hfin_m : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualMetricChain M B m_M m_B j) (max 1 (2 / c) ^ j * C₀)))
    (hfin_D : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j)
      (max 1 (2 / c) ^ j * C₀))) :
    ∀ k : ℕ,
      h0HatBounded m_M C₀ ≤
        h0HatBounded (twistDualMetricChain M B m_M m_B k) (max 1 (2 / c) ^ k * C₀) +
          ∑ j ∈ Finset.range k, h0HatBounded
            (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j)
            (max 1 (2 / c) ^ j * C₀) := by
  have hq1 : (1 : ℝ) ≤ max 1 (2 / c) := le_max_left 1 (2 / c)
  have hq0 : (0 : ℝ) ≤ max 1 (2 / c) := zero_le_one.trans hq1
  have h2cq : 2 / c ≤ max 1 (2 / c) := le_max_right 1 (2 / c)
  have hrad_nonneg : ∀ j : ℕ, 0 ≤ max 1 (2 / c) ^ j * C₀ :=
    fun j ↦ mul_nonneg (pow_nonneg hq0 j) hC₀
  have hiter := h0HatBounded_le_iterated (twistDualChain M B) (fun _ ↦ B)
    (fun j ↦ Iso.refl ((twistDualChain M B j).tensorProduct B.dual))
    (fun _ ↦ s) (fun _ ↦ hs)
    (twistDualMetricChain M B m_M m_B)
    (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s))
    (fun j ↦ max 1 (2 / c) ^ j * C₀) (fun j ↦ max 1 (2 / c) ^ j * C₀)
    hrad_nonneg hrad_nonneg
    (fun j a ha p ↦ by
      have hp := ha p
      rw [fiberMetric_norm_mulBySectionTop (twistDualChain M B j) B
        (twistDualMetricChain M B m_M m_B j) m_B] at hp
      have heq :
          (twistDualMetricChain M B m_M m_B (j + 1)).norm ⊤
            (fiberSection R K (twistDualChain M B (j + 1))
              ((Iso.refl ((twistDualChain M B j).tensorProduct B.dual)).inv.hom.app ⊤ a)) p =
          ((twistDualMetricChain M B m_M m_B j).tensorProduct m_B.dual |>.ofIso
            (fiberTensorDualIso R K (twistDualChain M B j) B).symm).norm ⊤
            (fiberSection R K ((twistDualChain M B j).tensorProduct B.dual) a) p := rfl
      have hdiv_le : ((twistDualMetricChain M B m_M m_B j).tensorProduct m_B.dual |>.ofIso
          (fiberTensorDualIso R K (twistDualChain M B j) B).symm).norm ⊤
            (fiberSection R K ((twistDualChain M B j).tensorProduct B.dual) a) p ≤
          2 * (max 1 (2 / c) ^ j * C₀) / c :=
        (le_div_iff₀ hc).mpr
          ((mul_le_mul_of_nonneg_left (hs_lb p)
            (ArchContinuousMetric.norm_nonneg _ _ _ _)).trans hp)
      have hstep : 2 * (max 1 (2 / c) ^ j * C₀) / c ≤ max 1 (2 / c) ^ (j + 1) * C₀ := by
        calc 2 * (max 1 (2 / c) ^ j * C₀) / c
            = (max 1 (2 / c) ^ j * (2 / c)) * C₀ := by ring
          _ ≤ (max 1 (2 / c) ^ j * max 1 (2 / c)) * C₀ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2cq (pow_nonneg hq0 j)) hC₀
          _ = max 1 (2 / c) ^ (j + 1) * C₀ := by rw [← pow_succ]
      exact le_trans (le_of_eq heq) (hdiv_le.trans hstep))
    (fun j u hu ↦ resToDivisorTop_mem_arithBoundedSections (twistDualChain M B j) _
      (twistDualMetricChain M B m_M m_B j) hu)
    hfin_m hfin_D
  intro k
  have hk := hiter k
  simp only [pow_zero, one_mul, twistDualMetricChain_zero] at hk
  exact hk

/-- Constant-radius telescoping bound along `twistDualChain M B` when `2 ≤ c` on `X_K^{an}`. -/
theorem h0HatBounded_twistDualChain_le_of_two_le (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    [Scheme.Hom.IsOver (B.zeroLocusIdealSheaf s).subschemeι (Spec (.of R))]
    {c C₀ : ℝ} (hc : 2 ≤ c) (hC₀ : 0 ≤ C₀)
    (hs_lb : ∀ p, c ≤ m_B.norm ⊤ (fiberSection R K B s) p)
    (hfin_m : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualMetricChain M B m_M m_B j) C₀))
    (hfin_D : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j) C₀)) (k : ℕ) :
    h0HatBounded m_M C₀ -
        ∑ j ∈ Finset.range k, h0HatBounded
          (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j) C₀ ≤
      h0HatBounded (twistDualMetricChain M B m_M m_B k) C₀ := by
  have hc0 : 0 < c := by linarith
  have hmax : max 1 (2 / c) = 1 := max_eq_left ((div_le_one hc0).mpr hc)
  have h := h0HatBounded_twistDualChain_le M B m_M m_B hs hc0 hC₀ hs_lb
    (fun j ↦ by simpa only [hmax, one_pow, one_mul] using hfin_m j)
    (fun j ↦ by simpa only [hmax, one_pow, one_mul] using hfin_D j) k
  simp only [hmax, one_pow, one_mul] at h
  linarith

/-- Telescoping bound expressed with constant metric twists `(m_k).constTwist (k * log q)`
so every step compares small-section sets of norm `≤ C₀`. -/
theorem h0HatBounded_twistDualChain_constTwist_le (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    [Scheme.Hom.IsOver (B.zeroLocusIdealSheaf s).subschemeι (Spec (.of R))]
    {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hs_lb : ∀ p, c ≤ m_B.norm ⊤ (fiberSection R K B s) p)
    (hfin_m : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualMetricChain M B m_M m_B j) (max 1 (2 / c) ^ j * C₀)))
    (hfin_D : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j)
      (max 1 (2 / c) ^ j * C₀))) (k : ℕ) :
    h0HatBounded m_M C₀ ≤
      h0HatBounded ((twistDualMetricChain M B m_M m_B k).constTwist
          ((k : ℝ) * Real.log (max 1 (2 / c)))) C₀ +
        ∑ j ∈ Finset.range k, h0HatBounded
          ((twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j).constTwist
            ((j : ℝ) * Real.log (max 1 (2 / c)))) C₀ := by
  have hq : 0 < max 1 (2 / c) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp : ∀ j : ℕ, C₀ * Real.exp ((j : ℝ) * Real.log (max 1 (2 / c))) =
      max 1 (2 / c) ^ j * C₀ := fun j ↦ by
    rw [← Real.rpow_natCast (max 1 (2 / c)) j, Real.rpow_def_of_pos hq, mul_comm (Real.log _),
      mul_comm C₀]
  have h := h0HatBounded_twistDualChain_le M B m_M m_B hs hc hC₀ hs_lb hfin_m hfin_D k
  simpa only [h0HatBounded_constTwist, hexp] using h

end TelescopingChains

end SchemeChains

/-! ### 2. Geometric Iterated Cartier Dimension Inequality -/

section GeometricTelescoping

open PaperLib.AlgebraicGeometry.LineBundleClass

/-- Iterated `n`-step global-section cohomology rank bound along an effective Cartier ideal sheaf
`I : X.IdealSheafData`:
`h^0(a) - ∑_{j=0}^{n-1} h^0(a ⊗ I^j |_D) ≤ h^0(a ⊗ I^n)`. -/
theorem cohomologyFinrank_zero_sub_iterated_le {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass X) (n : ℕ)
    (ha : FiniteCohomology k 0 a)
    (hD : ∀ j ∈ Finset.range n,
      FiniteCohomology k 0 (TauCeti.AlgebraicGeometry.LineBundleClass.pullback I.subschemeι
        (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          hI.toInvertibleSheaf) ^ j))) :
    FiniteCohomology k 0
        (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^ n) ∧
      (cohomologyFinrank k 0 a : ℤ) -
          ∑ j ∈ Finset.range n,
            (cohomologyFinrank k 0
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback I.subschemeι
                (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^
                  j)) : ℤ) ≤
        (cohomologyFinrank k 0
          (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^
            n) : ℤ) := by
  induction n with
  | zero =>
    simpa using ha
  | succ n ih =>
    have hD_prev : ∀ j ∈ Finset.range n,
        FiniteCohomology k 0 (TauCeti.AlgebraicGeometry.LineBundleClass.pullback I.subschemeι
          (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^
            j)) :=
      fun j hj ↦ hD j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    obtain ⟨hfin_n, hle_n⟩ := ih hD_prev
    have hstep :=
      cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier
        hI hfin_n (hD n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    have hpow : a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^ (n + 1) =
        (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^ n) *
          TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf := by
      rw [pow_succ, mul_assoc]
    rw [hpow]
    refine ⟨hstep.1, ?_⟩
    rw [Finset.sum_range_succ]
    have hstep_int :
        (cohomologyFinrank k 0
            (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^
              n) : ℤ) ≤
          (cohomologyFinrank k 0
              (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^ n *
                TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) : ℤ) +
            (cohomologyFinrank k 0
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback I.subschemeι
                (a * (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf) ^
                  n)) : ℤ) := by
      exact_mod_cast hstep.2
    linarith

end GeometricTelescoping

/-! ### 3. Adelic Graded Section-Ring Telescoping and Minkowski Difference Bounds -/

namespace AdelicSectionVolume

open PaperLib.AlgebraicGeometry.AdelicSectionVolume

section AdelicTelescoping

/-- Single-step coset-pigeonhole cardinality bound between two `AdelicGradedSectionRing` levels
via an exact sequence `R₁.sections m →+ R₀.sections m →+ Q` whose small-section image lies in
`S_Q` and whose division norm inflation is bounded by `C ≥ 1`. -/
theorem ncard_smallSections_le_mul_of_quotient {A Q : Type*} [CommRing A] [AddCommGroup Q]
    (R₀ R₁ : AdelicGradedSectionRing A) (m : ℕ)
    (ι : R₁.sections m →+ R₀.sections m)
    (res : R₀.sections m →+ Q)
    (h_ker : ∀ u : R₀.sections m, res u = 0 → u ∈ Set.range ι)
    (S_Q : Finset Q)
    (h_img : ∀ (u : R₀.sections m), (u : A) ∈ R₀.smallSections m → res u ∈ S_Q)
    {C : ℝ}
    (hdiv : ∀ y : R₁.sections m, R₀.supNorm m (ι y : A) ≤ 2 → R₁.supNorm m (y : A) ≤ C) :
    (R₀.smallSections m).ncard ≤ S_Q.card * (R₁.scaledSmallSections m C).ncard := by
  classical
  let S₀ := R₀.smallSections m
  let sec₀ : S₀ → R₀.sections m :=
    fun u ↦ ⟨u.1, ((R₀.mem_smallSections_iff m u.1).mp u.2).1⟩
  let sec₁ : R₁.scaledSmallSections m C → R₁.sections m :=
    fun y ↦ ⟨y.1, ((R₁.mem_scaledSmallSections_iff m C y.1).mp y.2).1⟩
  have hrep : ∀ w : Set.range (fun u : S₀ ↦ res (sec₀ u)),
      ∃ u : S₀, res (sec₀ u) = w.1 := by
    rintro ⟨q, u, rfl⟩; exact ⟨u, rfl⟩
  choose u₀ hu₀eq using hrep
  have hy_ex : ∀ u : S₀, ∃ y : R₁.scaledSmallSections m C,
      let w : Set.range (fun u : S₀ ↦ res (sec₀ u)) := ⟨res (sec₀ u), u, rfl⟩
      ι (sec₁ y) = sec₀ u - sec₀ (u₀ w) := by
    intro u
    let w : Set.range (fun u : S₀ ↦ res (sec₀ u)) := ⟨res (sec₀ u), u, rfl⟩
    have hker0 : res (sec₀ u - sec₀ (u₀ w)) = 0 := by
      rw [map_sub, hu₀eq w, sub_self]
    obtain ⟨y, hy⟩ := h_ker (sec₀ u - sec₀ (u₀ w)) hker0
    have hnorm : R₀.supNorm m (ι y : A) ≤ 2 := by
      have hsub : (ι y : A) = u.1 - (u₀ w).1 := congrArg Subtype.val hy
      rw [hsub]
      have hu_le := ((R₀.mem_smallSections_iff m u.1).mp u.2).2
      have hu₀_le := ((R₀.mem_smallSections_iff m (u₀ w).1).mp (u₀ w).2).2
      have htri := R₀.supNorm_sub_le m (sec₀ u).2 (sec₀ (u₀ w)).2
      linarith
    have hy_mem : (y : A) ∈ R₁.scaledSmallSections m C :=
      (R₁.mem_scaledSmallSections_iff m C y.1).mpr ⟨y.2, hdiv y hnorm⟩
    exact ⟨⟨y.1, hy_mem⟩, by simpa [sec₁] using hy⟩
  choose y_of hy_of using hy_ex
  let f : S₀ → S_Q × R₁.scaledSmallSections m C := fun u ↦
    (⟨res (sec₀ u), h_img (sec₀ u) u.2⟩, y_of u)
  have hf : Function.Injective f := by
    intro u₁ u₂ h
    have hw_eq : res (sec₀ u₁) = res (sec₀ u₂) := congrArg (fun p ↦ p.1.1) h
    have hu₀_eq : (u₀ ⟨res (sec₀ u₁), u₁, rfl⟩).1 =
        (u₀ ⟨res (sec₀ u₂), u₂, rfl⟩).1 :=
      congrArg (fun x ↦ (u₀ x).1) (Subtype.ext hw_eq)
    have hy_eq : (y_of u₁).1 = (y_of u₂).1 := congrArg (fun p ↦ p.2.1) h
    have h1 : (ι (sec₁ (y_of u₁)) : A) = u₁.1 - (u₀ ⟨res (sec₀ u₁), u₁, rfl⟩).1 :=
      congrArg Subtype.val (hy_of u₁)
    have h2 : (ι (sec₁ (y_of u₂)) : A) = u₂.1 - (u₀ ⟨res (sec₀ u₂), u₂, rfl⟩).1 :=
      congrArg Subtype.val (hy_of u₂)
    have hι : (ι (sec₁ (y_of u₁)) : A) = (ι (sec₁ (y_of u₂)) : A) := by
      congr 2; exact Subtype.ext hy_eq
    have hdiff : u₁.1 - (u₀ ⟨res (sec₀ u₁), u₁, rfl⟩).1 =
        u₂.1 - (u₀ ⟨res (sec₀ u₂), u₂, rfl⟩).1 := by
      rw [← h1, ← h2, hι]
    rw [hu₀_eq] at hdiff
    exact Subtype.ext (sub_left_inj.mp hdiff)
  have : Finite S₀ := R₀.finite_smallSections m
  have : Finite (R₁.scaledSmallSections m C) := R₁.finite_scaledSmallSections m C
  have hcard_le := Nat.card_le_card_of_injective f hf
  have hcard_sq : Nat.card ↥S_Q = S_Q.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_prod, hcard_sq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard_le
  exact hcard_le

/-- Logarithmic section-count single-step bound via exact quotient sequence (`1 ≤ C`). -/
theorem smallSectionLogCount_le_add_quotient {A Q : Type*} [CommRing A] [AddCommGroup Q]
    (R₀ R₁ : AdelicGradedSectionRing A) (m : ℕ)
    (ι : R₁.sections m →+ R₀.sections m)
    (res : R₀.sections m →+ Q)
    (h_ker : ∀ u : R₀.sections m, res u = 0 → u ∈ Set.range ι)
    (S_Q : Finset Q)
    (h_img : ∀ (u : R₀.sections m), (u : A) ∈ R₀.smallSections m → res u ∈ S_Q)
    {C : ℝ} (hC : 1 ≤ C)
    (hdiv : ∀ y : R₁.sections m, R₀.supNorm m (ι y : A) ≤ 2 → R₁.supNorm m (y : A) ≤ C) :
    R₀.smallSectionLogCount m ≤
      Real.log (S_Q.card : ℝ) + R₁.smallSectionLogCount m +
        (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * C) : ℝ) := by
  have hncard := ncard_smallSections_le_mul_of_quotient R₀ R₁ m ι res h_ker S_Q h_img hdiv
  have hSQ_pos : 0 < S_Q.card :=
    Finset.card_pos.mpr ⟨0, by simpa using h_img 0 (R₀.zero_mem_smallSections m)⟩
  have h0_pos : 0 < (R₀.smallSections m).ncard := R₀.one_le_ncard_smallSections m
  have h1_pos : 0 < (R₁.scaledSmallSections m C).ncard := by
    rw [Set.ncard_pos (R₁.finite_scaledSmallSections m C)]
    exact ⟨0, R₁.zero_mem_scaledSmallSections m (zero_le_one.trans hC)⟩
  have hlog_prod : R₀.smallSectionLogCount m ≤
      Real.log (S_Q.card : ℝ) + Real.log ((R₁.scaledSmallSections m C).ncard : ℝ) := by
    rw [AdelicGradedSectionRing.smallSectionLogCount_def,
      ← Real.log_mul (Nat.cast_ne_zero.mpr hSQ_pos.ne') (Nat.cast_ne_zero.mpr h1_pos.ne')]
    exact Real.log_le_log (by exact_mod_cast h0_pos) (by exact_mod_cast hncard)
  have hscaled := R₁.log_ncard_scaledSmallSections_le m hC
  linarith

/-- Sharp single-step logarithmic section-count bound when the division constant satisfies `C ≤ 1`
(e.g., multiplier norm lower bound `c ≥ 2`). -/
theorem smallSectionLogCount_le_add_quotient_unit {A Q : Type*} [CommRing A] [AddCommGroup Q]
    (R₀ R₁ : AdelicGradedSectionRing A) (m : ℕ)
    (ι : R₁.sections m →+ R₀.sections m)
    (res : R₀.sections m →+ Q)
    (h_ker : ∀ u : R₀.sections m, res u = 0 → u ∈ Set.range ι)
    (S_Q : Finset Q)
    (h_img : ∀ (u : R₀.sections m), (u : A) ∈ R₀.smallSections m → res u ∈ S_Q)
    (hdiv : ∀ y : R₁.sections m, R₀.supNorm m (ι y : A) ≤ 2 → R₁.supNorm m (y : A) ≤ 1) :
    R₀.smallSectionLogCount m ≤ Real.log (S_Q.card : ℝ) + R₁.smallSectionLogCount m := by
  have hncard := ncard_smallSections_le_mul_of_quotient R₀ R₁ m ι res h_ker S_Q h_img hdiv
  have hsub : R₁.scaledSmallSections m 1 = R₁.smallSections m := by
    ext x
    simp [AdelicGradedSectionRing.mem_scaledSmallSections_iff,
      AdelicGradedSectionRing.mem_smallSections_iff]
  rw [hsub] at hncard
  have hSQ_pos : 0 < S_Q.card :=
    Finset.card_pos.mpr ⟨0, by simpa using h_img 0 (R₀.zero_mem_smallSections m)⟩
  have h0_pos : 0 < (R₀.smallSections m).ncard := R₀.one_le_ncard_smallSections m
  have h1_pos : 0 < (R₁.smallSections m).ncard := R₁.one_le_ncard_smallSections m
  rw [AdelicGradedSectionRing.smallSectionLogCount_def,
    AdelicGradedSectionRing.smallSectionLogCount_def,
    ← Real.log_mul (Nat.cast_ne_zero.mpr hSQ_pos.ne') (Nat.cast_ne_zero.mpr h1_pos.ne')]
  exact Real.log_le_log (by exact_mod_cast h0_pos) (by exact_mod_cast hncard)

/-- Single-step Minkowski–Cartier Euler characteristic lower bound on
`R₁.smallSectionLogCount m`. -/
theorem arakelovEulerChar_sub_le_smallSectionLogCount_of_quotient
    {A Q : Type*} [CommRing A] [AddCommGroup Q]
    (R₀ R₁ : AdelicGradedSectionRing A) {m : ℕ} (hr₀ : 1 ≤ R₀.rank m)
    (ι : R₁.sections m →+ R₀.sections m)
    (res : R₀.sections m →+ Q)
    (h_ker : ∀ u : R₀.sections m, res u = 0 → u ∈ Set.range ι)
    (S_Q : Finset Q)
    (h_img : ∀ (u : R₀.sections m), (u : A) ∈ R₀.smallSections m → res u ∈ S_Q)
    {C : ℝ} (hC : 1 ≤ C)
    (hdiv : ∀ y : R₁.sections m, R₀.supNorm m (ι y : A) ≤ 2 → R₁.supNorm m (y : A) ≤ C) :
    R₀.arakelovEulerChar m - ((R₀.rank m : ℝ) / 2) * Real.log (R₀.rank m : ℝ) -
        (R₀.rank m : ℝ) * Real.log (Nat.ceil (2 * R₀.distortion m) : ℝ) -
        Real.log (S_Q.card : ℝ) - (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * C) : ℝ) ≤
      R₁.smallSectionLogCount m := by
  have hmink := R₀.arakelovEulerChar_sub_le_smallSectionLogCount hr₀
  have hq := smallSectionLogCount_le_add_quotient R₀ R₁ m ι res h_ker S_Q h_img hC hdiv
  linarith

/-- Iterated `k`-step logarithmic section-count bound along a chain of `AdelicGradedSectionRing`s
when each step satisfies the unit division bound `supNorm (ι y) ≤ 2 → supNorm y ≤ 1`. -/
theorem smallSectionLogCount_le_iterated_of_quotient
    {A : Type*} [CommRing A] (R : ℕ → AdelicGradedSectionRing A) (m : ℕ)
    (Q : ℕ → Type*) [∀ j, AddCommGroup (Q j)]
    (ι : ∀ j : ℕ, (R (j + 1)).sections m →+ (R j).sections m)
    (res : ∀ j : ℕ, (R j).sections m →+ Q j)
    (h_ker : ∀ j (u : (R j).sections m), res j u = 0 → u ∈ Set.range (ι j))
    (S_Q : ∀ j : ℕ, Finset (Q j))
    (h_img : ∀ j (u : (R j).sections m), (u : A) ∈ (R j).smallSections m → res j u ∈ S_Q j)
    (hdiv : ∀ j (y : (R (j + 1)).sections m),
      (R j).supNorm m (ι j y : A) ≤ 2 → (R (j + 1)).supNorm m (y : A) ≤ 1) :
    ∀ k : ℕ,
      (R 0).smallSectionLogCount m ≤
        (R k).smallSectionLogCount m + ∑ j ∈ Finset.range k, Real.log ((S_Q j).card : ℝ) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := smallSectionLogCount_le_add_quotient_unit (R k) (R (k + 1)) m (ι k) (res k)
      (h_ker k) (S_Q k) (h_img k) (hdiv k)
    rw [Finset.sum_range_succ]
    linarith

/-- Iterated `k`-step Minkowski–Cartier lower bound on `(R k).smallSectionLogCount m` from
`(R 0).arakelovEulerChar m`. -/
theorem arakelovEulerChar_sub_iterated_le_smallSectionLogCount
    {A : Type*} [CommRing A] (R : ℕ → AdelicGradedSectionRing A) {m : ℕ}
    (hr₀ : 1 ≤ (R 0).rank m)
    (Q : ℕ → Type*) [∀ j, AddCommGroup (Q j)]
    (ι : ∀ j : ℕ, (R (j + 1)).sections m →+ (R j).sections m)
    (res : ∀ j : ℕ, (R j).sections m →+ Q j)
    (h_ker : ∀ j (u : (R j).sections m), res j u = 0 → u ∈ Set.range (ι j))
    (S_Q : ∀ j : ℕ, Finset (Q j))
    (h_img : ∀ j (u : (R j).sections m), (u : A) ∈ (R j).smallSections m → res j u ∈ S_Q j)
    (hdiv : ∀ j (y : (R (j + 1)).sections m),
      (R j).supNorm m (ι j y : A) ≤ 2 → (R (j + 1)).supNorm m (y : A) ≤ 1)
    (k : ℕ) :
    (R 0).arakelovEulerChar m - (((R 0).rank m : ℝ) / 2) * Real.log ((R 0).rank m : ℝ) -
        ((R 0).rank m : ℝ) * Real.log (Nat.ceil (2 * (R 0).distortion m) : ℝ) -
        ∑ j ∈ Finset.range k, Real.log ((S_Q j).card : ℝ) ≤
      (R k).smallSectionLogCount m := by
  have hmink := (R 0).arakelovEulerChar_sub_le_smallSectionLogCount hr₀
  have hiter := smallSectionLogCount_le_iterated_of_quotient R m Q ι res h_ker S_Q h_img hdiv k
  linarith

end AdelicTelescoping

end AdelicSectionVolume

/-! ### 4. Concrete Non-Degenerate Difference Witnesses -/

section Witnesses

/-- On `Spec (.of ℤ)`, the global section `2` of `𝒪` is regular, and `h0HatBounded` of `𝒪` with
the trivial Archimedean metric at `C₀ = 10` equals `Real.log 21` and is strictly positive. -/
theorem specInt_twistDualChain_witness :
    let X := Spec (.of ℤ)
    let m : ArchContinuousMetric ℝ (fiberLineBundle ℤ ℝ (InvertibleSheaf.trivial X)) :=
      (ArchContinuousMetric.trivialMetric ℝ (baseChangeScheme X ℤ ℝ)).ofIso
        (ArchContinuousMetric.pullbackTrivialIso (fiberProjection X ℤ ℝ)).symm
    (InvertibleSheaf.trivial X).IsRegularSection (InvertibleSheaf.trivialSpecSection (2 : ℤ)) ∧
      h0HatBounded m 10 = Real.log 21 ∧
      0 < h0HatBounded m 10 := by
  intro X m
  refine ⟨isRegularSection_trivialSpecSection_two_int, ?_, ?_⟩
  · have hspec := natCard_arithBoundedSections_specInt (C := 10) (by norm_num)
    rw [h0HatBounded_def]
    change Real.log (Nat.card (arithBoundedSections m 10)) = Real.log 21
    rw [hspec.2]
    norm_num
  · have hspec := natCard_arithBoundedSections_specInt (C := 10) (by norm_num)
    rw [h0HatBounded_def]
    change 0 < Real.log (Nat.card (arithBoundedSections m 10))
    rw [hspec.2]
    exact Real.log_pos (by norm_num)

open PaperLib.AlgebraicGeometry.AdelicSectionVolume in
/-- On `ℙ¹_ℤ` with the Fubini–Study metric, `projLineFubiniStudyBundle (a₁ - a₂) (lam₁ - lam₂)`
satisfies the arithmetic Siu volume difference bound whenever `a₂ < a₁` and `0 ≤ lam₂ ≤ lam₁`. -/
theorem projLineFubiniStudy_difference_volume_witness {a₁ a₂ : ℕ} (ha : a₂ < a₁)
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) (hlam : lam₂ ≤ lam₁) :
    ((a₁ : ℝ) ^ 2 / 2 + 2 * (a₁ : ℝ) * lam₁) -
        2 * ((a₁ : ℝ) * (a₂ : ℝ) / 2 + (a₁ : ℝ) * lam₂ + (a₂ : ℝ) * lam₁) ≤
      arakelovVol 1 (projLineFubiniStudyBundle (a₁ - a₂) (lam₁ - lam₂)) := by
  rw [arakelovVol_projLineFubiniStudyBundle (by omega) (sub_nonneg.mpr hlam)]
  have hcast : ((a₁ - a₂ : ℕ) : ℝ) = (a₁ : ℝ) - (a₂ : ℝ) := Nat.cast_sub ha.le
  rw [hcast]
  have hnonneg : 0 ≤ (a₂ : ℝ) ^ 2 / 2 + 2 * (a₂ : ℝ) * lam₂ := by positivity
  linarith

end Witnesses

end AlgebraicGeometry
