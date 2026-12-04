module

public import PaperLib.Dynamics.LatticeDensity.BoxFolnerDensity

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Følner-Sequence Furstenberg Correspondence Principle on `ℤ^D`

Følner-sequence Furstenberg correspondence principle for continuous $\mathbb{Z}^D$-actions on
compact second-countable Hausdorff spaces and for arbitrary subsets $E \subseteq \mathbb{Z}^D$ via
the binary shift-space orbit closure `Dynamics.orbitClosure`, extending
`PaperLib.Dynamics.LatticeDensity.FolnerDensity` and
`PaperLib.Dynamics.LatticeDensity.ShiftSpace`.

## Main declarations

- `Dynamics.exists_vaddInvariant_measure_eq_upperFolnerDensity`: given an open set $U \subseteq X$
  with zero invariant boundary mass ($\nu(\overline{U}) = \nu(U)$), a basepoint $x_0 \in X$, and a
  discrete Følner sequence $\Phi$, constructs a $\mathbb{Z}^D$-invariant Borel probability measure
  $\nu$ satisfying $\overline{d}_{(\Phi_N)}(U_{x_0}) = \nu(U)$ and
  $\nu(W) \le \overline{d}_{(\Phi_N)}(W_{x_0})$ for all open $W \subseteq X$.
- `Dynamics.folner_furstenberg_correspondence_ZN`: Følner-sequence Furstenberg correspondence
  principle on `orbitClosure E` for any $E \subseteq \mathbb{Z}^D$.
- `Dynamics.exists_folner_furstenberg_witness_evenCoordSet`: nontrivial witness on $(2\mathbb{Z})^D$
  with intermediate measure $2^{-D} \in (0, 1)$ for $D \ge 1$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology symmDiff

namespace Dynamics

section FolnerFurstenbergCorrespondence

section CompactFolnerCorrespondence

variable {D : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [AddAction (Fin D → ℤ) X] [ContinuousConstVAdd (Fin D → ℤ) X]

omit [AddAction (Fin D → ℤ) X] [ContinuousConstVAdd (Fin D → ℤ) X] in
private lemma regular_of_compact_t2_secondCountable (ν : Measure X) [IsFiniteMeasure ν] :
    ν.Regular := by
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν

private noncomputable def translateContinuousMap (g : Fin D → ℤ) (f : C(X, ℝ)) : C(X, ℝ) where
  toFun x := f (g +ᵥ x)
  continuous_toFun := f.continuous.comp (continuous_const_vadd g)

private def weakDualStateSet : Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ : WeakDual ℝ C(X, ℝ) | ψ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ ψ f}

private def weakDualInvStateSet : Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ ∈ weakDualStateSet (X := X) | ∀ (g : Fin D → ℤ) (f : C(X, ℝ)),
    ψ (translateContinuousMap g f) = ψ f}

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [AddAction (Fin D → ℤ) X] [ContinuousConstVAdd (Fin D → ℤ) X] in
private lemma abs_apply_le_mul_norm_continuousMap (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) (g : C(X, ℝ)) : |L g| ≤ L 1 * ‖g‖ := by
  have h1 : 0 ≤ L (‖g‖ • (1 : C(X, ℝ)) - g) := hpos _ fun x ↦ sub_nonneg.mpr
    (by simpa [Real.norm_eq_abs] using (le_abs_self (g x)).trans (g.norm_coe_le_norm x))
  have h2 : 0 ≤ L (g + ‖g‖ • (1 : C(X, ℝ))) := hpos _ fun x ↦ by
    have := neg_le_of_abs_le (g.norm_coe_le_norm x); dsimp at this ⊢; linarith
  rw [map_sub, map_smul, smul_eq_mul] at h1; rw [map_add, map_smul, smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def posLinearToWeakDual (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual (L.mkContinuous ‖L 1‖ fun g ↦ by
    simpa [Real.norm_eq_abs] using (abs_apply_le_mul_norm_continuousMap L hpos g).trans
      (mul_le_mul_of_nonneg_right (le_abs_self (L 1)) (norm_nonneg g)))

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [AddAction (Fin D → ℤ) X] [ContinuousConstVAdd (Fin D → ℤ) X] in
private lemma isCompact_weakDualStateSet : IsCompact (weakDualStateSet (X := X)) := by
  have hsub : weakDualStateSet (X := X) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    rintro ψ ⟨hψ1, hψpos⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual ψ)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    have habs := abs_apply_le_mul_norm_continuousMap (WeakDual.toStrongDual ψ).toLinearMap hψpos g
    have h1 : (WeakDual.toStrongDual ψ).toLinearMap 1 = 1 := hψ1
    simpa [Real.norm_eq_abs, h1] using habs
  have hclosed : IsClosed (weakDualStateSet (X := X)) := by
    have hc1 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) | ψ 1 = 1} :=
      isClosed_eq (WeakDual.eval_continuous 1) continuous_const
    have hc2 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g} := by
      have h2 : {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g} =
          ⋂ g : C(X, ℝ), ⋂ (_ : 0 ≤ g), {ψ : WeakDual ℝ C(X, ℝ) | 0 ≤ ψ g} := by ext ψ; simp
      rw [h2]; exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.eval_continuous g)
    exact hc1.inter hc2
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset hclosed hsub

omit [AddAction (Fin D → ℤ) X] [ContinuousConstVAdd (Fin D → ℤ) X] in
private lemma measure_eq_of_forall_integral_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have : μ.Regular := regular_of_compact_t2_secondCountable μ
  have : ν.Regular := regular_of_compact_t2_secondCountable ν
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap

private lemma existsUnique_measure_of_weakDualInvState {ψ : WeakDual ℝ C(X, ℝ)}
    (hψ : ψ ∈ weakDualInvStateSet (D := D) (X := X)) :
    ∃! ν : Measure X, VAddInvariantMeasure (Fin D → ℤ) X ν ∧ IsProbabilityMeasure ν ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := by
  rcases hψ with ⟨⟨hψ1, hψpos⟩, hψinv⟩
  let L : C(X, ℝ) →ₗ[ℝ] ℝ := (WeakDual.toStrongDual ψ).toLinearMap
  obtain ⟨ν, hprob, -, hν⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by simpa [L] using hψ1 ▸ zero_lt_one)
      (fun f hf ↦ hψpos f hf)
  have hν_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := fun f ↦ by
    have h1 : L 1 = 1 := hψ1; simpa [L, h1] using hν f
  have hinv : VAddInvariantMeasure (Fin D → ℤ) X ν := by
    refine ⟨fun g s hs ↦ ?_⟩
    have hmap : ν.map (g +ᵥ ·) = ν := by
      have : IsFiniteMeasure (ν.map (g +ᵥ ·)) :=
        ⟨by rw [Measure.map_apply (continuous_const_vadd g).measurable MeasurableSet.univ]
            exact measure_lt_top ν _⟩
      refine measure_eq_of_forall_integral_eq fun f ↦ ?_
      calc ∫ x, f x ∂(ν.map (g +ᵥ ·))
          = ∫ x, f (g +ᵥ x) ∂ν :=
            integral_map (continuous_const_vadd g).aemeasurable f.continuous.aestronglyMeasurable
        _ = ∫ x, translateContinuousMap g f x ∂ν := rfl
        _ = ψ (translateContinuousMap g f) := hν_eq _
        _ = ψ f := hψinv g f
        _ = ∫ x, f x ∂ν := (hν_eq f).symm
    rw [← Measure.map_apply (continuous_const_vadd g).measurable hs, hmap]
  exact ⟨ν, ⟨hinv, hprob, hν_eq⟩, fun μ ⟨_, _, hμ_eq⟩ ↦
    measure_eq_of_forall_integral_eq fun f ↦ (hμ_eq f).trans (hν_eq f).symm⟩

private noncomputable def empiricalFolnerState (x₀ : X) (S : Finset (Fin D → ℤ)) :
    WeakDual ℝ C(X, ℝ) :=
  posLinearToWeakDual
    { toFun := fun f ↦ (∑ b ∈ S, f (b +ᵥ x₀)) / (S.card : ℝ)
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun c f ↦ by simp [← Finset.mul_sum, mul_div_assoc] }
    (fun _ hf ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) (Nat.cast_nonneg _))

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ContinuousConstVAdd (Fin D → ℤ) X] in
private lemma empiricalFolnerState_apply (x₀ : X) (S : Finset (Fin D → ℤ)) (f : C(X, ℝ)) :
    empiricalFolnerState x₀ S f = (∑ b ∈ S, f (b +ᵥ x₀)) / (S.card : ℝ) := rfl

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ContinuousConstVAdd (Fin D → ℤ) X] in
private lemma empiricalFolnerState_mem_weakDualStateSet (x₀ : X) {S : Finset (Fin D → ℤ)}
    (hS : S.Nonempty) : empiricalFolnerState x₀ S ∈ weakDualStateSet (X := X) := by
  refine ⟨?_, fun _ hf ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) (Nat.cast_nonneg _)⟩
  rw [empiricalFolnerState_apply]; simp only [ContinuousMap.one_apply, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_pos.mpr hS.card_pos).ne'

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma abs_empiricalFolnerState_translate_sub_le (x₀ : X) {S : Finset (Fin D → ℤ)}
    (hS : S.Nonempty) (g : Fin D → ℤ) (f : C(X, ℝ)) :
    |empiricalFolnerState x₀ S (translateContinuousMap g f) - empiricalFolnerState x₀ S f| ≤
      ‖f‖ * (((S.image (· + g) ∆ S).card : ℝ) / (S.card : ℝ)) := by
  classical
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let φ : (Fin D → ℤ) → ℝ := fun c ↦ f (c +ᵥ x₀); let A := S.image (· + g)
  have hshift : ∑ b ∈ S, f (g +ᵥ (b +ᵥ x₀)) = ∑ c ∈ A, φ c := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [φ]; rw [vadd_vadd, add_comm]
  have hsplitA : ∑ c ∈ A, φ c = (∑ c ∈ A \ S, φ c) + (∑ c ∈ A ∩ S, φ c) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  have hsplitS : ∑ c ∈ S, φ c = (∑ c ∈ S \ A, φ c) + (∑ c ∈ A ∩ S, φ c) := by
    rw [Finset.inter_comm A S, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
  have habs_diff : |(∑ c ∈ A, φ c) - (∑ c ∈ S, φ c)| ≤ ‖f‖ * ((A ∆ S).card : ℝ) := by
    rw [show (∑ c ∈ A, φ c) - (∑ c ∈ S, φ c) = (∑ c ∈ A \ S, φ c) - (∑ c ∈ S \ A, φ c) by
      rw [hsplitA, hsplitS]; ring]
    have hcard_sd : ((A ∆ S).card : ℝ) = ((A \ S).card : ℝ) + ((S \ A).card : ℝ) := by
      change (((A \ S) ∪ (S \ A)).card : ℝ) = _
      rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]
    calc |(∑ c ∈ A \ S, φ c) - (∑ c ∈ S \ A, φ c)|
        ≤ |∑ c ∈ A \ S, φ c| + |∑ c ∈ S \ A, φ c| := abs_sub _ _
      _ ≤ (∑ c ∈ A \ S, |φ c|) + (∑ c ∈ S \ A, |φ c|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _ ∈ A \ S, ‖f‖) + (∑ _ ∈ S \ A, ‖f‖) :=
          add_le_add (Finset.sum_le_sum fun c _ ↦ by
            simpa [φ, Real.norm_eq_abs] using f.norm_coe_le_norm (c +ᵥ x₀))
            (Finset.sum_le_sum fun c _ ↦ by
              simpa [φ, Real.norm_eq_abs] using f.norm_coe_le_norm (c +ᵥ x₀))
      _ = ‖f‖ * ((A ∆ S).card : ℝ) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_sd]; ring
  rw [empiricalFolnerState_apply, empiricalFolnerState_apply, ← sub_div, abs_div,
    abs_of_pos hS_pos]
  change |(∑ b ∈ S, f (g +ᵥ (b +ᵥ x₀))) - (∑ c ∈ S, φ c)| / (S.card : ℝ) ≤ _
  rw [hshift, ← mul_div_assoc]; exact div_le_div_of_nonneg_right habs_diff hS_pos.le

private lemma eq_of_mapClusterPt_and_tendsto {α : Type*} {f : α → ℝ} {l : Filter α}
    {x y : ℝ} (hcl : MapClusterPt x l f) (ht : Tendsto f l (𝓝 y)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨a, ha1, ha2⟩ := ((mapClusterPt_iff_frequently.mp hcl _
    (Metric.ball_mem_nhds x hpos)).and_eventually (ht (Metric.ball_mem_nhds y hpos))).exists
  rw [Metric.mem_ball, Real.dist_eq] at ha1 ha2
  linarith [abs_sub (f a - y) (f a - x), show |x - y| = |(f a - y) - (f a - x)| by congr 1; ring]

private lemma le_limsup_of_mapClusterPt_le {g₁ g₂ : ℕ → ℝ} {y : ℝ}
    (hcl : MapClusterPt y atTop g₁) (hle : ∀ k, g₁ k ≤ g₂ k)
    (hbu : IsBoundedUnder (· ≤ ·) atTop g₂) : y ≤ Filter.limsup g₂ atTop := by
  by_contra hlt; push Not at hlt; set L : ℝ := Filter.limsup g₂ atTop
  have hpos : 0 < (y - L) / 2 := by linarith
  have hev : ∀ᶠ k in atTop, g₂ k < L + (y - L) / 2 :=
    eventually_lt_of_limsup_lt (by linarith) hbu
  obtain ⟨k, hk1, hk2⟩ := ((mapClusterPt_iff_frequently.mp hcl _
    (Metric.ball_mem_nhds y hpos)).and_eventually hev).exists
  rw [Metric.mem_ball, Real.dist_eq] at hk1; linarith [(abs_lt.mp hk1).1, hle k]

private lemma le_of_tendsto_of_mapClusterPt_le {g₁ g₂ : ℕ → ℝ} {d y : ℝ}
    (ht : Tendsto g₁ atTop (𝓝 d)) (hcl : MapClusterPt y atTop g₂)
    (hle : ∀ k, g₁ k ≤ g₂ k) : d ≤ y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ k in atTop, d - ε / 2 < g₁ k := ht (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk2, hk1⟩ := ((mapClusterPt_iff_frequently.mp hcl _
    (Metric.ball_mem_nhds y (half_pos hε))).and_eventually hev).exists
  rw [Metric.mem_ball, Real.dist_eq] at hk2; linarith [(abs_lt.mp hk2).2, hle k]

private lemma exists_strictMono_tendsto_limsup {u : ℕ → ℝ}
    (hbu : IsBoundedUnder (· ≤ ·) atTop u) (hcu : IsCoboundedUnder (· ≤ ·) atTop u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 (Filter.limsup u atTop)) := by
  set L : ℝ := Filter.limsup u atTop
  have hstep : ∀ k m : ℕ, ∃ n : ℕ, m < n ∧ |u n - L| < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro k m; have hε : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hf : ∃ᶠ n in atTop, L - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < u n :=
      frequently_lt_of_lt_limsup hcu (by linarith)
    have hev : ∀ᶠ n in atTop, u n < L + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      eventually_lt_of_limsup_lt (by linarith) hbu
    obtain ⟨n, hn1, hn2, hn3⟩ := (hf.and_eventually (hev.and (eventually_gt_atTop m))).exists
    exact ⟨n, hn3, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let next (k m : ℕ) : ℕ := Classical.choose (hstep k m)
  let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next (k + 1) prev
  have hlt : ∀ k, φ k < φ (k + 1) := fun k ↦ (Classical.choose_spec (hstep (k + 1) (φ k))).1
  have hclose : ∀ k, |u (φ k) - L| < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    induction k with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ k _ => exact (Classical.choose_spec (hstep (k + 1) (φ k))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hlt, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop K] with k hk
  rw [Function.comp_apply, Real.dist_eq]
  have hK' : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) < ε := by push_cast; exact hK
  exact (hclose k).trans ((div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hK')

/-- **Compact $\mathbb{Z}^D$-action Følner correspondence**: on a compact second-countable
Hausdorff Borel $\mathbb{Z}^D$-space $X$, given an open set $U \subseteq X$ with
$\nu(\overline{U}) = \nu(U)$ for all invariant probability measures $\nu$, a basepoint
$x_0 \in X$, and a discrete Følner sequence $\Phi$, there exists a $\mathbb{Z}^D$-invariant
Borel probability measure $\nu$ on $X$ with $\overline{d}_{(\Phi_N)}(U_{x_0}) = \nu(U)$ and
$\nu(W) \le \overline{d}_{(\Phi_N)}(W_{x_0})$ for every open set $W \subseteq X$. -/
theorem exists_vaddInvariant_measure_eq_upperFolnerDensity
    {U : Set X} (hU : IsOpen U) (x₀ : X)
    {Φ : ℕ → Finset (Fin D → ℤ)} (hΦ : IsFolnerSeq Φ)
    (hbdry : ∀ (ν : Measure X), [VAddInvariantMeasure (Fin D → ℤ) X ν] →
      [IsProbabilityMeasure ν] → ν (closure U) = ν U) :
    ∃ ν : Measure X, VAddInvariantMeasure (Fin D → ℤ) X ν ∧ IsProbabilityMeasure ν ∧
      upperFolnerDensity Φ (hittingSet (N := D) U x₀) = ν.real U ∧
      ∀ W : Set X, IsOpen W →
        ν.real W ≤ upperFolnerDensity Φ (hittingSet (N := D) W x₀) := by
  classical
  let E₀ : Set (Fin D → ℤ) := hittingSet (N := D) U x₀
  set d : ℝ := upperFolnerDensity Φ E₀
  have hd0 : 0 ≤ d := upperFolnerDensity_nonneg Φ E₀
  let u : ℕ → ℝ := fun N ↦ (((Φ N).filter (· ∈ E₀)).card : ℝ) / ((Φ N).card : ℝ)
  have hd_eq : Filter.limsup u atTop = d := (upperFolnerDensity_def Φ E₀).symm
  have hbu_u : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of ⟨1, fun N ↦ by
      by_cases hN : (Φ N).Nonempty
      · rw [div_le_one (Nat.cast_pos.mpr hN.card_pos)]; exact_mod_cast Finset.card_filter_le _ _
      · rw [Finset.not_nonempty_iff_eq_empty] at hN; simp [u, hN]⟩
  have hcu_u : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ by positivity
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_limsup hbu_u hcu_u
  rw [hd_eq] at hφ_lim; have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  let μ : ℕ → WeakDual ℝ C(X, ℝ) := fun k ↦ empiricalFolnerState x₀ (Φ (φ k))
  obtain ⟨ψ, hψ_state, hψ_cl⟩ :=
    isCompact_weakDualStateSet.exists_mapClusterPt (f := atTop) (u := μ)
      (Filter.tendsto_principal.mpr (Eventually.of_forall fun k ↦
        empiricalFolnerState_mem_weakDualStateSet x₀ (hΦ.nonempty (φ k))))
  have hψ_inv : ψ ∈ weakDualInvStateSet (D := D) (X := X) := by
    refine ⟨hψ_state, fun g f ↦ ?_⟩
    let Ψ : WeakDual ℝ C(X, ℝ) → ℝ := fun L ↦ L (translateContinuousMap g f) - L f
    have hcl_val : MapClusterPt (Ψ ψ) atTop (Ψ ∘ μ) := hψ_cl.continuousAt_comp
      ((WeakDual.eval_continuous (translateContinuousMap g f)).sub
        (WeakDual.eval_continuous f)).continuousAt
    have hmul : Tendsto (fun k ↦
        ‖f‖ * ((((Φ (φ k)).image (· + g) ∆ Φ (φ k)).card : ℝ) / ((Φ (φ k)).card : ℝ)))
        atTop (𝓝 0) := by
      have hfol := (hΦ.comp_tendsto hφ_top).tendsto_symmDiff_add g
      simpa [symmDiff_comm] using hfol.const_mul ‖f‖
    have hlim_zero : Tendsto (Ψ ∘ μ) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ by
        simpa [Ψ, μ] using abs_empiricalFolnerState_translate_sub_le x₀ (hΦ.nonempty (φ k)) g f)
        hmul)
    exact sub_eq_zero.mp (eq_of_mapClusterPt_and_tendsto hcl_val hlim_zero)
  obtain ⟨ν, ⟨hinv, hprob, hν_eq⟩, -⟩ := existsUnique_measure_of_weakDualInvState hψ_inv
  have hreg : ν.Regular := regular_of_compact_t2_secondCountable ν
  have hopen_le : ∀ W : Set X, IsOpen W →
      ν.real W ≤ upperFolnerDensity Φ (hittingSet (N := D) W x₀) := fun W hW ↦ by
    have hENN : ν W ≤ ENNReal.ofReal (upperFolnerDensity Φ (hittingSet (N := D) W x₀)) := by
      rw [hW.measure_eq_biSup_integral_continuous ν]
      refine iSup_le fun f ↦ iSup_le fun hf_cont ↦ iSup_le fun hfW ↦ iSup_le fun _ ↦
        iSup_le fun hf1 ↦ ENNReal.ofReal_le_ofReal ?_
      let fC : C(X, ℝ) := ⟨f, hf_cont⟩
      have hcl_f : MapClusterPt (ψ fC) atTop (fun k ↦ μ k fC) :=
        hψ_cl.continuousAt_comp (WeakDual.eval_continuous fC).continuousAt
      have hle_ratio : ∀ k : ℕ, μ k fC ≤
          (((Φ (φ k)).filter (· ∈ hittingSet (N := D) W x₀)).card : ℝ) /
            ((Φ (φ k)).card : ℝ) := fun k ↦ by
        rw [empiricalFolnerState_apply]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc ∑ b ∈ Φ (φ k), fC (b +ᵥ x₀)
            ≤ ∑ b ∈ Φ (φ k), (if b ∈ hittingSet (N := D) W x₀ then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun b _ ↦ by
                split_ifs with hb
                · exact hf1 _
                · rw [mem_hittingSet_iff] at hb; exact (hfW hb).le
          _ = (((Φ (φ k)).filter (· ∈ hittingSet (N := D) W x₀)).card : ℝ) := by
              rw [Finset.sum_boole]
      have h1 : ψ fC ≤ upperFolnerDensity (Φ ∘ φ) (hittingSet (N := D) W x₀) := by
        rw [upperFolnerDensity_def]
        exact le_limsup_of_mapClusterPt_le hcl_f hle_ratio (isBoundedUnder_of ⟨1, fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [div_le_one (Nat.cast_pos.mpr (hΦ.card_pos (φ k)))]
          exact_mod_cast Finset.card_filter_le _ _⟩)
      change ∫ x, fC x ∂ν ≤ _; rw [hν_eq fC]
      exact h1.trans (upperFolnerDensity_comp_le Φ (hittingSet (N := D) W x₀) hφ_top)
    rw [Measure.real, ← ENNReal.toReal_ofReal (upperFolnerDensity_nonneg _ _)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  have hd_le_U : d ≤ ν.real U := by
    have hENN : ENNReal.ofReal d ≤ ν (closure U) := by
      rw [isClosed_closure.isCompact.measure_eq_biInf_integral_hasCompactSupport ν]
      refine le_iInf fun f ↦ le_iInf fun hf_cont ↦ le_iInf fun _ ↦ le_iInf fun hf1 ↦
        le_iInf fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
      let fC : C(X, ℝ) := ⟨f, hf_cont⟩
      have hcl_f : MapClusterPt (ψ fC) atTop (fun k ↦ μ k fC) :=
        hψ_cl.continuousAt_comp (WeakDual.eval_continuous fC).continuousAt
      have hle_f : ∀ k : ℕ, (u ∘ φ) k ≤ μ k fC := fun k ↦ by
        dsimp only [Function.comp_apply, u, μ]; rw [empiricalFolnerState_apply]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc (((Φ (φ k)).filter (· ∈ E₀)).card : ℝ)
            = ∑ b ∈ Φ (φ k), (if b ∈ E₀ then (1 : ℝ) else 0) := by rw [Finset.sum_boole]
          _ ≤ ∑ b ∈ Φ (φ k), fC (b +ᵥ x₀) := Finset.sum_le_sum fun b _ ↦ by
              split_ifs with hb
              · exact (hf1 (subset_closure hb)).ge
              · exact hf0 _
      change d ≤ ∫ x, fC x ∂ν; rw [hν_eq fC]
      exact le_of_tendsto_of_mapClusterPt_le hφ_lim hcl_f hle_f
    have hle_cl : d ≤ ν.real (closure U) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hd0]
      exact ENNReal.toReal_mono (measure_ne_top ν _) hENN
    have hbd : ν.real (closure U) = ν.real U := by simp [Measure.real, hbdry ν]
    linarith
  exact ⟨ν, hinv, hprob, le_antisymm hd_le_U (hopen_le U hU), hopen_le⟩

end CompactFolnerCorrespondence

/-- **Følner-sequence Furstenberg correspondence principle on $\mathbb{Z}^D$**: given any
subset $E \subseteq \mathbb{Z}^D$ and any discrete Følner sequence $\Phi$, on `orbitClosure E`
with `originCylinder E`, there exists a $\mathbb{Z}^D$-invariant Borel probability measure $\nu$
such that $\overline{d}_{(\Phi_N)}(E) = \nu(\mathrm{originCylinder}\, E)$ and for every finite
$F \subset \mathbb{Z}^D$, $\nu(\bigcap_{a \in F} (-a) +ᵥ \mathrm{originCylinder}\, E) \le
\overline{d}_{(\Phi_N)}(\bigcap_{a \in F} (E - \{a\}))$. -/
theorem folner_furstenberg_correspondence_ZN {D : ℕ} (E : Set (Fin D → ℤ))
    {Φ : ℕ → Finset (Fin D → ℤ)} (hΦ : IsFolnerSeq Φ) :
    ∃ ν : Measure (orbitClosure E),
      VAddInvariantMeasure (Fin D → ℤ) (orbitClosure E) ν ∧ IsProbabilityMeasure ν ∧
      upperFolnerDensity Φ E = ν.real (originCylinder E) ∧
      ∀ F : Finset (Fin D → ℤ),
        ν.real (⋂ a ∈ F, (-a) +ᵥ originCylinder E) ≤
          upperFolnerDensity Φ (⋂ a ∈ F, (E - {a})) := by
  have hsc : SecondCountableTopology (orbitClosure E) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hclopen : IsClopen (originCylinder E) := isClopen_originCylinder E
  have hbdry : ∀ (ν : Measure (orbitClosure E)),
      [VAddInvariantMeasure (Fin D → ℤ) (orbitClosure E) ν] → [IsProbabilityMeasure ν] →
      ν (closure (originCylinder E)) = ν (originCylinder E) := fun ν _ _ ↦ by
    rw [hclopen.isClosed.closure_eq]
  obtain ⟨ν, hinv, hprob, hEq, hopen⟩ :=
    exists_vaddInvariant_measure_eq_upperFolnerDensity hclopen.isOpen (originPoint E) hΦ hbdry
  have hhit : hittingSet (N := D) (originCylinder E) (originPoint E) = E :=
    hittingSet_originCylinder_originPoint E
  rw [hhit] at hEq
  refine ⟨ν, hinv, hprob, hEq, fun F ↦ ?_⟩
  have hopenF : IsOpen (⋂ a ∈ F, (-a) +ᵥ originCylinder E) :=
    F.finite_toSet.isOpen_biInter fun a _ ↦ hclopen.isOpen.vadd (-a)
  have hle := hopen _ hopenF
  rwa [← iInter_hittingSet_sub_singleton, hhit] at hle

/-- `[Nontrivial]` Følner-Furstenberg witness on `(2ℤ)^D` ($D \ge 1$): along any discrete Følner
sequence `Φ`, the correspondence measure assigns strictly intermediate mass $2^{-D} \in (0, 1)$
to the origin cylinder inside `orbitClosure (evenCoordSet D)`. -/
theorem exists_folner_furstenberg_witness_evenCoordSet {D : ℕ} (hD : 0 < D)
    {Φ : ℕ → Finset (Fin D → ℤ)} (hΦ : IsFolnerSeq Φ) :
    Nontrivial (orbitClosure (evenCoordSet D)) ∧
      ∃ ν : Measure (orbitClosure (evenCoordSet D)),
        VAddInvariantMeasure (Fin D → ℤ) (orbitClosure (evenCoordSet D)) ν ∧
        IsProbabilityMeasure ν ∧
        ν.real (originCylinder (evenCoordSet D)) = (1 / 2 : ℝ) ^ D ∧
        0 < ν.real (originCylinder (evenCoordSet D)) ∧
        ν.real (originCylinder (evenCoordSet D)) < 1 := by
  let e : Fin D → ℤ := fun _ ↦ 1
  have hne : originPoint (evenCoordSet D) ≠ e +ᵥ originPoint (evenCoordSet D) := by
    intro h
    have h0 := congrArg (fun x : orbitClosure (evenCoordSet D) ↦
      (x : (Fin D → ℤ) → Bool) 0) h
    simp only [coe_originPoint, coe_vadd_subshift, SymbolicDynamics.FullShift.shift_apply,
      add_zero] at h0
    have htrue : indicatorBool (evenCoordSet D) 0 = true :=
      (indicatorBool_apply_eq_true _ _).mpr fun _ ↦ ⟨0, by simp⟩
    have hfalse : indicatorBool (evenCoordSet D) e ≠ true := fun hmem ↦
      Int.not_even_one (((mem_evenCoordSet_iff (N := D) (x := e)).mp
        ((indicatorBool_apply_eq_true _ _).mp hmem)) ⟨0, hD⟩)
    exact hfalse (h0.symm.trans htrue)
  obtain ⟨ν, hinv, hprob, hEq, -⟩ := folner_furstenberg_correspondence_ZN (evenCoordSet D) hΦ
  have hmass : ν.real (originCylinder (evenCoordSet D)) = (1 / 2 : ℝ) ^ D := by
    rw [← hEq, (hasUniformDensity_evenCoordSet D).upperFolnerDensity_eq hΦ]
  refine ⟨⟨⟨originPoint (evenCoordSet D), e +ᵥ originPoint (evenCoordSet D), hne⟩⟩,
    ν, hinv, hprob, hmass, by rw [hmass]; positivity,
    by rw [hmass]; exact pow_lt_one₀ (by norm_num) (by norm_num) hD.ne'⟩

end FolnerFurstenbergCorrespondence

end Dynamics
