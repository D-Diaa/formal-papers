module

public import PaperLib.Analysis.PDE.ChannelStokes.StripSpaces
public import Mathlib.LinearAlgebra.Quotient.Basic

import TauCeti.Analysis.Convex.Exhaustion
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Homogeneous Pressure Spaces on Connected Open Domains and Channel Strips

Glued weak gradients and homogeneous pressure Banach spaces modulo constants on arbitrary open
subsets `Ω : Opens (EuclideanSpace ℝ (Fin d))` equipped with an exhaustion
`U : ℕ → Opens (EuclideanSpace ℝ (Fin d))`, together with the channel-strip specialization and
uniformly local pressure space `DotX1Quotient`:

* `IsOpenExhaustion`, `IsConnectedExhaustion`, `IsConvexExhaustion`, `IsPoincareExhaustion`:
  monotone bounded open exhaustions of `Ω`, connectedness, convexity, and slicewise
  Poincaré–Wirtinger control.
* `IsInLocalWkpOn`, `exhaustionWkp`, `localGrad`, `localGrad_ae_exhaustion`,
  `localGrad_eq_zero_iff_ae_eq_const`: local `W^{m,2}` membership and glued weak gradient on `Ω`,
  vanishing almost everywhere iff the function is almost everywhere constant on connected `Ω`.
* `dotH1Submodule`, `constSubmoduleH1`, `DotH1Quotient`, `DotH1Quotient.gradₗᵢ`,
  `DotH1Quotient.completeSpace`: the homogeneous pressure Banach space
  `{q ∈ H^1_loc(Ω) | ∇q ∈ L^2(Ω)} / ℝ` modulo constants.
* `channelBoxExhaustion`, `StripDotH1Quotient`, `dotX1Submodule`, `constSubmoduleX1`,
  `DotX1Quotient`, `DotX1Quotient.gradₗᵢ`, `DotX1Quotient.instCompleteSpace`,
  `DotH1Quotient.toDotX1L`: specialization to `channelStrip`, the uniformly local homogeneous
  pressure Banach space `{q ∈ H^1_loc(S) | ∇q ∈ 𝕏^0(S)} / ℝ`, and its contractive embedding
  from `StripDotH1Quotient`.
-/

noncomputable section

namespace PaperLib.Analysis.PDE.ChannelStokes

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE.ChannelStokes
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Open, Connected, Convex, and Poincaré Exhaustions -/

section Exhaustions

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {U : ℕ → Opens (EuclideanSpace ℝ (Fin d))}

/-- A monotone bounded open exhaustion `U : ℕ → Opens (EuclideanSpace ℝ (Fin d))` of `Ω`. -/
@[expose]
public def IsOpenExhaustion (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ n, U n ≤ Ω) ∧ Monotone U ∧
    (⋃ n, (U n : Set (EuclideanSpace ℝ (Fin d))) = Ω) ∧
    (∀ n, IsBounded (U n : Set (EuclideanSpace ℝ (Fin d))))

public theorem IsOpenExhaustion.le (hU : IsOpenExhaustion Ω U) (n : ℕ) : U n ≤ Ω := hU.1 n
public theorem IsOpenExhaustion.subset (hU : IsOpenExhaustion Ω U) (n : ℕ) :
    (U n : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω := hU.1 n
public theorem IsOpenExhaustion.mono (hU : IsOpenExhaustion Ω U) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    U n₁ ≤ U n₂ := hU.2.1 h
public theorem IsOpenExhaustion.iUnion_eq (hU : IsOpenExhaustion Ω U) :
    (⋃ n, (U n : Set (EuclideanSpace ℝ (Fin d)))) = Ω := hU.2.2.1
public theorem IsOpenExhaustion.isBounded (hU : IsOpenExhaustion Ω U) (n : ℕ) :
    IsBounded (U n : Set (EuclideanSpace ℝ (Fin d))) := hU.2.2.2 n

public theorem IsOpenExhaustion.isFiniteMeasure (hU : IsOpenExhaustion Ω U) (n : ℕ) :
    IsFiniteMeasure (volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.2 (hU.isBounded n).measure_lt_top.ne

/-- A bounded open exhaustion whose pieces are preconnected with `U 0` nonempty. -/
@[expose]
public def IsConnectedExhaustion (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpenExhaustion Ω U ∧ (U 0 : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
    ∀ n, IsPreconnected (U n : Set (EuclideanSpace ℝ (Fin d)))

public theorem IsConnectedExhaustion.toIsOpenExhaustion (hU : IsConnectedExhaustion Ω U) :
    IsOpenExhaustion Ω U := hU.1
public theorem IsConnectedExhaustion.nonempty_zero (hU : IsConnectedExhaustion Ω U) :
    (U 0 : Set (EuclideanSpace ℝ (Fin d))).Nonempty := hU.2.1
public theorem IsConnectedExhaustion.isPreconnected (hU : IsConnectedExhaustion Ω U) (n : ℕ) :
    IsPreconnected (U n : Set (EuclideanSpace ℝ (Fin d))) := hU.2.2 n

/-- A domain admitting a connected exhaustion is preconnected. -/
public theorem IsConnectedExhaustion.isPreconnected_coe (hU : IsConnectedExhaustion Ω U) :
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← hU.1.iUnion_eq]
  obtain ⟨x₀, hx₀⟩ := hU.nonempty_zero
  exact isPreconnected_iUnion ⟨x₀, mem_iInter.2 fun n ↦ hU.1.mono (Nat.zero_le n) hx₀⟩
    fun n ↦ hU.isPreconnected n

/-- The nonempty open base piece `U 0` has positive Lebesgue measure. -/
public theorem IsConnectedExhaustion.volume_zero_ne_zero (hU : IsConnectedExhaustion Ω U) :
    volume (U 0 : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
  (U 0).isOpen.measure_ne_zero volume hU.nonempty_zero

/-- A bounded open exhaustion whose pieces are convex with `U 0` nonempty. -/
@[expose]
public def IsConvexExhaustion (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpenExhaustion Ω U ∧ (U 0 : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
    ∀ n, Convex ℝ (U n : Set (EuclideanSpace ℝ (Fin d)))

public theorem IsConvexExhaustion.toIsOpenExhaustion (hU : IsConvexExhaustion Ω U) :
    IsOpenExhaustion Ω U := hU.1
public theorem IsConvexExhaustion.convex (hU : IsConvexExhaustion Ω U) (n : ℕ) :
    Convex ℝ (U n : Set (EuclideanSpace ℝ (Fin d))) := hU.2.2 n

/-- Every bounded convex exhaustion is a connected exhaustion. -/
public theorem IsConvexExhaustion.isConnectedExhaustion (hU : IsConvexExhaustion Ω U) :
    IsConnectedExhaustion Ω U :=
  ⟨hU.1, hU.2.1, fun n ↦ (hU.convex n).isPreconnected⟩

/-- A connected bounded exhaustion satisfying a Poincaré–Wirtinger inequality on every piece `U n`
anchored at the average over the base piece `U 0`. -/
@[expose]
public def IsPoincareExhaustion (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsConnectedExhaustion Ω U ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume (U n) 2,
      eLpNorm (fun x ↦ W1p.value u x -
          ⨍ y in (U 0 : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y ∂volume) 2
        (volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C * ‖W1p.gradient u‖ₑ

public theorem IsPoincareExhaustion.toIsConnectedExhaustion (hU : IsPoincareExhaustion Ω U) :
    IsConnectedExhaustion Ω U := hU.1
public theorem IsPoincareExhaustion.toIsOpenExhaustion (hU : IsPoincareExhaustion Ω U) :
    IsOpenExhaustion Ω U := hU.1.1

/-- Every bounded convex exhaustion satisfies `IsPoincareExhaustion`. -/
public theorem IsConvexExhaustion.isPoincareExhaustion (hU : IsConvexExhaustion Ω U) :
    IsPoincareExhaustion Ω U :=
  ⟨hU.isConnectedExhaustion, fun n ↦
    ⟨volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      diam (U n : Set (EuclideanSpace ℝ (Fin d))) ^
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) /
      volume.real (U 0 : Set (EuclideanSpace ℝ (Fin d))), by positivity, fun u ↦
      TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex ENNReal.ofNat_ne_top
        (hU.convex n) (hU.1.isBounded n) (U 0).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 (hU.1.mono (Nat.zero_le n)))
        hU.isConnectedExhaustion.volume_zero_ne_zero u⟩⟩

/-- Every nonempty convex open set in `EuclideanSpace ℝ (Fin d)` admits a bounded convex
exhaustion. -/
public theorem exists_isConvexExhaustion_of_convex
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ U : ℕ → Opens (EuclideanSpace ℝ (Fin d)), IsConvexExhaustion Ω U := by
  obtain ⟨V, hmono, hopen, hVconv, hcpt, -, hsub, hiUnion⟩ :=
    TauCeti.exists_seq_isOpen_convex_isCompact_closure_subset_iUnion_eq Ω.isOpen hconv
  obtain ⟨x, hx⟩ := hne
  rw [← hiUnion, mem_iUnion] at hx
  obtain ⟨n₀, hn₀⟩ := hx
  refine ⟨fun n ↦ ⟨V (n + n₀), hopen (n + n₀)⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨x, by change x ∈ V (0 + n₀); simpa only [zero_add] using hn₀⟩, fun n ↦ hVconv _⟩
  · exact fun n ↦ subset_closure.trans (hsub (n + n₀))
  · exact fun m n h ↦ hmono (Nat.add_le_add_right h n₀)
  · apply Subset.antisymm
    · exact iUnion_subset fun n ↦ subset_closure.trans (hsub (n + n₀))
    · rw [← hiUnion]
      exact iUnion_subset fun k ↦
        (hmono (Nat.le_add_right k n₀)).trans (subset_iUnion (fun n ↦ V (n + n₀)) k)
  · exact fun n ↦ (hcpt (n + n₀)).isBounded.subset subset_closure

end Exhaustions

/-! ### Section 2: Local `W^{m,2}` Membership and Glued Weak Gradients on Open Domains -/

section LocalSobolevAndGrad

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {U : ℕ → Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `W^{m,2}` membership along an exhaustion `U`: on every piece `U n`, `u` agrees almost
everywhere with the value of an element of `Wkp volume (U n) 2 m`. -/
@[expose]
public def IsInLocalWkpOn (U : ℕ → Opens (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ n : ℕ, ∃ w : Wkp volume (U n) 2 m,
    (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U n : Set _)] u

public theorem isInLocalWkpOn_def (U : ℕ → Opens (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInLocalWkpOn U m u ↔
      ∀ n : ℕ, ∃ w : Wkp volume (U n) 2 m,
        (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U n : Set _)] u :=
  Iff.rfl

public theorem IsInLocalWkpOn.congr_ae (hU : IsOpenExhaustion Ω U) {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInLocalWkpOn U m u)
    (huv : u =ᵐ[volume.restrict (Ω : Set _)] v) :
    IsInLocalWkpOn U m v := fun n ↦ by
  obtain ⟨w, hw⟩ := hu n
  exact ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset (hU.subset n) huv)⟩

public theorem exhaustionWkp_unique {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    {w₁ w₂ : Wkp volume (U n) 2 m}
    (h₁ : (Wkp.value m w₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U n : Set _)] u)
    (h₂ : (Wkp.value m w₂ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U n : Set _)] u) :
    w₁ = w₂ :=
  Wkp.ext m (Lp.ext (h₁.trans h₂.symm))

/-- Canonical `W^{m,2}(U n)` representative for `u ∈ W^{m,2}_loc` along `U`. -/
public def exhaustionWkp {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) (n : ℕ) : Wkp volume (U n) 2 m :=
  (hu n).choose

public theorem value_exhaustionWkp_ae {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) (n : ℕ) :
    (Wkp.value m (exhaustionWkp hu n) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U n : Set _)] u :=
  (hu n).choose_spec

public theorem exhaustionWkp_eq_of_value_ae_eq {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) {n : ℕ} {w : Wkp volume (U n) 2 m}
    (hw : (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U n : Set _)] u) :
    exhaustionWkp hu n = w :=
  exhaustionWkp_unique (value_exhaustionWkp_ae hu n) hw

public theorem restrictL_exhaustionWkp (hU : IsOpenExhaustion Ω U) {m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInLocalWkpOn U m u) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Wkp.restrictL (hU.mono h) m (exhaustionWkp hu n₂) = exhaustionWkp hu n₁ :=
  exhaustionWkp_unique
    ((Wkp.value_restrictL_ae (hU.mono h) m _).trans
      (ae_restrict_of_ae_restrict_of_subset (hU.mono h) (value_exhaustionWkp_ae hu n₂)))
    (value_exhaustionWkp_ae hu n₁)

public theorem exhaustionWkp_congr_ae (hU : IsOpenExhaustion Ω U) {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInLocalWkpOn U m u)
    (hv : IsInLocalWkpOn U m v) (huv : u =ᵐ[volume.restrict (Ω : Set _)] v) (n : ℕ) :
    exhaustionWkp hu n = exhaustionWkp hv n :=
  exhaustionWkp_unique
    ((value_exhaustionWkp_ae hu n).trans (ae_restrict_of_ae_restrict_of_subset (hU.subset n) huv))
    (value_exhaustionWkp_ae hv n)

private theorem wkp_value_zero_ae' {V : Opens (EuclideanSpace ℝ (Fin d))} (m : ℕ) :
    (Wkp.value m (0 : Wkp volume V 2 m) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (V : Set _)] 0 := by
  rw [← Wkp.valueL_apply m 0, map_zero]
  exact Lp.coeFn_zero ℝ 2 _

public theorem IsInLocalWkpOn.zero (U : ℕ → Opens (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    IsInLocalWkpOn U m (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  fun _ ↦ ⟨0, wkp_value_zero_ae' m⟩

public theorem IsInLocalWkpOn.add {m : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) (hv : IsInLocalWkpOn U m v) :
    IsInLocalWkpOn U m (u + v) := fun n ↦ by
  refine ⟨exhaustionWkp hu n + exhaustionWkp hv n, ?_⟩
  have hadd : (Wkp.value m (exhaustionWkp hu n + exhaustionWkp hv n) : _ → ℝ)
      =ᵐ[volume.restrict (U n : Set _)]
      (Wkp.value m (exhaustionWkp hu n) : _ → ℝ) + Wkp.value m (exhaustionWkp hv n) := by
    rw [← Wkp.valueL_apply m, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
    exact Lp.coeFn_add _ _
  exact hadd.trans ((value_exhaustionWkp_ae hu n).add (value_exhaustionWkp_ae hv n))

public theorem IsInLocalWkpOn.smul (c : ℝ) {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) : IsInLocalWkpOn U m (c • u) := fun n ↦ by
  refine ⟨c • exhaustionWkp hu n, ?_⟩
  have hsm : (Wkp.value m (c • exhaustionWkp hu n) : _ → ℝ)
      =ᵐ[volume.restrict (U n : Set _)] c • (Wkp.value m (exhaustionWkp hu n) : _ → ℝ) := by
    rw [← Wkp.valueL_apply m, map_smul, Wkp.valueL_apply]
    exact Lp.coeFn_smul c _
  exact hsm.trans ((value_exhaustionWkp_ae hu n).const_smul c)

public theorem IsInLocalWkpOn.const (hU : IsOpenExhaustion Ω U) (c : ℝ) :
    IsInLocalWkpOn U 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun n ↦ by
  have : IsFiniteMeasure (volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))) :=
    hU.isFiniteMeasure n
  let w : Wkp volume (U n) 2 1 := W1p.const c
  refine ⟨w, ?_⟩
  rw [Wkp.value_one]
  change (W1p.value (W1p.const c : W1p volume (U n) 2) : _ → ℝ)
    =ᵐ[volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))] _
  rw [W1p.value_const]
  exact Lp.coeFn_const 2 (volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))) c

public theorem exhaustionWkp_zero (U : ℕ → Opens (EuclideanSpace ℝ (Fin d))) (m n : ℕ) :
    exhaustionWkp (IsInLocalWkpOn.zero U m) n = 0 :=
  exhaustionWkp_eq_of_value_ae_eq _ (wkp_value_zero_ae' m)

public theorem exhaustionWkp_add {m : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) (hv : IsInLocalWkpOn U m v) (n : ℕ) :
    exhaustionWkp (hu.add hv) n = exhaustionWkp hu n + exhaustionWkp hv n := by
  refine exhaustionWkp_eq_of_value_ae_eq _ ?_
  have hadd : (Wkp.value m (exhaustionWkp hu n + exhaustionWkp hv n) : _ → ℝ)
      =ᵐ[volume.restrict (U n : Set _)]
      (Wkp.value m (exhaustionWkp hu n) : _ → ℝ) + Wkp.value m (exhaustionWkp hv n) := by
    rw [← Wkp.valueL_apply m, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
    exact Lp.coeFn_add _ _
  exact hadd.trans ((value_exhaustionWkp_ae hu n).add (value_exhaustionWkp_ae hv n))

public theorem exhaustionWkp_smul (c : ℝ) {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInLocalWkpOn U m u) (n : ℕ) :
    exhaustionWkp (hu.smul c) n = c • exhaustionWkp hu n := by
  refine exhaustionWkp_eq_of_value_ae_eq _ ?_
  have hsm : (Wkp.value m (c • exhaustionWkp hu n) : _ → ℝ)
      =ᵐ[volume.restrict (U n : Set _)] c • (Wkp.value m (exhaustionWkp hu n) : _ → ℝ) := by
    rw [← Wkp.valueL_apply m, map_smul, Wkp.valueL_apply]
    exact Lp.coeFn_smul c _
  exact hsm.trans ((value_exhaustionWkp_ae hu n).const_smul c)

private theorem glueExhaustionWkp (hU : IsOpenExhaustion Ω U) {m : ℕ}
    (w : ∀ n : ℕ, Wkp volume (U n) 2 m)
    (hcompat : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂), Wkp.restrictL (hU.mono h) m (w n₂) = w n₁) :
    ∃ (fAE : EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set _)] ℝ)
      (hloc : IsInLocalWkpOn U m fAE), ∀ n : ℕ, exhaustionWkp hloc n = w n := by
  obtain ⟨f, hf⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (L := fun n : ℕ ↦ (U n : Set (EuclideanSpace ℝ (Fin d))))
    (fun n ↦ (U n).isOpen.measurableSet)
    (a := fun n : ℕ ↦ (Wkp.value m (w n) : EuclideanSpace ℝ (Fin d) → ℝ))
    fun n₁ n₂ ↦ by
      have h1 : (Wkp.value m (w n₁) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
          ((U n₁ : Set _) ∩ (U n₂ : Set _))]
          (Wkp.value m (w (max n₁ n₂)) : EuclideanSpace ℝ (Fin d) → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left
          (hcompat (le_max_left n₁ n₂) ▸ Wkp.value_restrictL_ae _ m (w (max n₁ n₂)))
      have h2 : (Wkp.value m (w n₂) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
          ((U n₁ : Set _) ∩ (U n₂ : Set _))]
          (Wkp.value m (w (max n₁ n₂)) : EuclideanSpace ℝ (Fin d) → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (hcompat (le_max_right n₁ n₂) ▸ Wkp.value_restrictL_ae _ m (w (max n₁ n₂)))
      exact h1.trans h2.symm
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ω : Set _)) := by
    rw [← hU.iUnion_eq, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (Lp.aestronglyMeasurable _).congr (hf n).symm
  let fAE := AEEqFun.mk f hf_meas
  have hloc : IsInLocalWkpOn U m fAE := fun n ↦ ⟨w n, (hf n).symm.trans
    (ae_restrict_of_ae_restrict_of_subset (hU.subset n) (AEEqFun.coeFn_mk f hf_meas).symm)⟩
  refine ⟨fAE, hloc, fun n ↦ exhaustionWkp_eq_of_value_ae_eq hloc ((hf n).symm.trans ?_)⟩
  exact ae_restrict_of_ae_restrict_of_subset (hU.subset n) (AEEqFun.coeFn_mk f hf_meas).symm

private theorem grad_restrictL_ae {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V)
    (w : Wkp volume V 2 1) :
    (W1p.gradient (Wkp.restrictL hUV 1 w) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (U : Set _)]
      (W1p.gradient w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  have h1 := Wkp.iteratedGradient_restrictL hUV 0 w
  rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero] at h1
  rw [h1]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ (W1p.gradient w)

private theorem exists_localGrad (hU : IsOpenExhaustion Ω U)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsInLocalWkpOn U 1 q) :
    ∃ g : EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set _)] EuclideanSpace ℝ (Fin d),
      ∀ n : ℕ, (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (U n : Set _)] W1p.gradient (exhaustionWkp hq n) := by
  obtain ⟨g, hg⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (L := fun n : ℕ ↦ (U n : Set (EuclideanSpace ℝ (Fin d))))
    (fun n ↦ (U n).isOpen.measurableSet)
    (a := fun n : ℕ ↦ (W1p.gradient (exhaustionWkp hq n) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    fun n₁ n₂ ↦ by
      have hm₁ := restrictL_exhaustionWkp hU hq (le_max_left n₁ n₂)
      have hm₂ := restrictL_exhaustionWkp hU hq (le_max_right n₁ n₂)
      have h1 : (W1p.gradient (exhaustionWkp hq n₁) : _ → _)
          =ᵐ[volume.restrict ((U n₁ : Set _) ∩ (U n₂ : Set _))]
          (W1p.gradient (exhaustionWkp hq (max n₁ n₂)) : _ → _) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left
          (hm₁ ▸ grad_restrictL_ae (hU.mono (le_max_left n₁ n₂)) _)
      have h2 : (W1p.gradient (exhaustionWkp hq n₂) : _ → _)
          =ᵐ[volume.restrict ((U n₁ : Set _) ∩ (U n₂ : Set _))]
          (W1p.gradient (exhaustionWkp hq (max n₁ n₂)) : _ → _) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (hm₂ ▸ grad_restrictL_ae (hU.mono (le_max_right n₁ n₂)) _)
      exact h1.trans h2.symm
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set _)) := by
    rw [← hU.iUnion_eq, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (Lp.aestronglyMeasurable _).congr (hg n).symm
  refine ⟨AEEqFun.mk g hg_meas, fun n ↦ ?_⟩
  have h1 : (AEEqFun.mk g hg_meas : _ → _) =ᵐ[volume.restrict (U n : Set _)] g :=
    ae_restrict_of_ae_restrict_of_subset (hU.subset n) (AEEqFun.coeFn_mk g hg_meas)
  exact h1.trans (hg n)

/-- Glued weak gradient `∇q` on `Ω` for `q ∈ H^1_loc(Ω)` along an exhaustion `U`. -/
public def localGrad (hU : IsOpenExhaustion Ω U)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsInLocalWkpOn U 1 q) :
    EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set _)] EuclideanSpace ℝ (Fin d) :=
  (exists_localGrad hU hq).choose

/-- Agreement of `localGrad` with `W1p.gradient` on every exhaustion piece `U n`. -/
public theorem localGrad_ae_exhaustion (hU : IsOpenExhaustion Ω U)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsInLocalWkpOn U 1 q) (n : ℕ) :
    (localGrad hU hq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (U n : Set _)] W1p.gradient (exhaustionWkp hq n) :=
  (exists_localGrad hU hq).choose_spec n

/-- Agreement of `localGrad` with `W1p.gradient w` on any open set `V ≤ U n` where `w` represents
`q`. -/
public theorem localGrad_ae_of_le (hU : IsOpenExhaustion Ω U)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsInLocalWkpOn U 1 q)
    {V : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ} (hVn : V ≤ U n)
    {w : Wkp volume V 2 1} (hw : (Wkp.value 1 w : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] q) :
    (localGrad hU hq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (V : Set _)] W1p.gradient w := by
  have hw_eq : Wkp.restrictL hVn 1 (exhaustionWkp hq n) = w := by
    apply Wkp.ext 1; apply Lp.ext
    exact EventuallyEq.trans (Wkp.value_restrictL_ae hVn 1 _)
      (EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset hVn (value_exhaustionWkp_ae hq n)) hw.symm)
  have h1 := ae_restrict_of_ae_restrict_of_subset hVn (localGrad_ae_exhaustion hU hq n)
  have h2 := grad_restrictL_ae hVn (exhaustionWkp hq n)
  rw [hw_eq] at h2
  exact EventuallyEq.trans h1 h2.symm

private theorem ae_eq_of_exhaustion (hU : IsOpenExhaustion Ω U) {F : Type*}
    {f g : EuclideanSpace ℝ (Fin d) → F}
    (h : ∀ n : ℕ, f =ᵐ[volume.restrict (U n : Set _)] g) :
    f =ᵐ[volume.restrict (Ω : Set _)] g := by
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  have hall (n : ℕ) : ∀ᵐ x ∂volume, x ∈ (U n : Set _) → f x = g x :=
    (ae_restrict_iff' (U n).isOpen.measurableSet).1 (h n)
  filter_upwards [ae_all_iff.2 hall] with x hx hxΩ
  rw [← hU.iUnion_eq] at hxΩ
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxΩ
  exact hx n hn

public theorem localGrad_congr_ae (hU : IsOpenExhaustion Ω U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInLocalWkpOn U 1 u)
    (hv : IsInLocalWkpOn U 1 v) (huv : u =ᵐ[volume.restrict (Ω : Set _)] v) :
    localGrad hU hu = localGrad hU hv :=
  AEEqFun.ext <| ae_eq_of_exhaustion hU fun n ↦
    (localGrad_ae_exhaustion hU hu n).trans <|
      (exhaustionWkp_congr_ae hU hu hv huv n ▸ (localGrad_ae_exhaustion hU hv n).symm)

public theorem localGrad_zero (hU : IsOpenExhaustion Ω U) :
    localGrad hU (IsInLocalWkpOn.zero U 1) = 0 :=
  AEEqFun.ext <| ae_eq_of_exhaustion hU fun n ↦ by
    have hgr : (W1p.gradient (exhaustionWkp (IsInLocalWkpOn.zero U 1) n) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (U n : Set _)] 0 := by
      rw [exhaustionWkp_zero U 1 n]
      change (W1p.gradient (0 : W1p volume (U n) 2) : _ → _) =ᵐ[_] 0
      rw [← W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [localGrad_ae_exhaustion hU (IsInLocalWkpOn.zero U 1) n, hgr,
      ae_restrict_of_ae_restrict_of_subset (hU.subset n)
        (AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d))
          (β := EuclideanSpace ℝ (Fin d))
          (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))]
        with x h1 h2 h3
    rw [h1, h2, h3]

public theorem localGrad_add (hU : IsOpenExhaustion Ω U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInLocalWkpOn U 1 u)
    (hv : IsInLocalWkpOn U 1 v) :
    localGrad hU (hu.add hv) = localGrad hU hu + localGrad hU hv :=
  AEEqFun.ext <| ae_eq_of_exhaustion hU fun n ↦ by
    have hgr : (W1p.gradient (exhaustionWkp (hu.add hv) n) : _ → _)
        =ᵐ[volume.restrict (U n : Set _)]
        (W1p.gradient (exhaustionWkp hu n) : _ → _) + W1p.gradient (exhaustionWkp hv n) := by
      rw [exhaustionWkp_add hu hv n]
      let u1 : W1p volume (U n) 2 := exhaustionWkp hu n
      let v1 : W1p volume (U n) 2 := exhaustionWkp hv n
      change (W1p.gradient (u1 + v1) : _ → _)
          =ᵐ[volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))]
            (W1p.gradient u1 : _ → _) + W1p.gradient v1
      rw [W1p.gradient_add u1 v1]
      exact Lp.coeFn_add _ _
    filter_upwards [localGrad_ae_exhaustion hU (hu.add hv) n,
      localGrad_ae_exhaustion hU hu n,
      localGrad_ae_exhaustion hU hv n, hgr,
      ae_restrict_of_ae_restrict_of_subset (hU.subset n)
        (AEEqFun.coeFn_add (localGrad hU hu) (localGrad hU hv))] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, ← h2, ← h3, ← Pi.add_apply, ← h5]

public theorem localGrad_smul (hU : IsOpenExhaustion Ω U) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInLocalWkpOn U 1 u) :
    localGrad hU (hu.smul c) = c • localGrad hU hu :=
  AEEqFun.ext <| ae_eq_of_exhaustion hU fun n ↦ by
    have hgr : (W1p.gradient (exhaustionWkp (hu.smul c) n) : _ → _)
        =ᵐ[volume.restrict (U n : Set _)]
        c • (W1p.gradient (exhaustionWkp hu n) : _ → _) := by
      rw [exhaustionWkp_smul c hu n]
      let u1 : W1p volume (U n) 2 := exhaustionWkp hu n
      change (W1p.gradient (c • u1) : _ → _)
          =ᵐ[volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))]
            c • (W1p.gradient u1 : _ → _)
      rw [← W1p.gradientL_apply (c • u1), map_smul, W1p.gradientL_apply u1]
      exact Lp.coeFn_smul c _
    filter_upwards [localGrad_ae_exhaustion hU (hu.smul c) n,
      localGrad_ae_exhaustion hU hu n, hgr,
      ae_restrict_of_ae_restrict_of_subset (hU.subset n)
        (AEEqFun.coeFn_smul c (localGrad hU hu))] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, ← h2, ← Pi.smul_apply, ← h4]

/-- **Vanishing gradient characterization on connected open domains.** A function
`q ∈ H^1_loc(Ω)` has `∇q = 0` almost everywhere on `Ω` if and only if `q` is almost everywhere
constant on `Ω`. -/
public theorem localGrad_eq_zero_iff_ae_eq_const (hU : IsConnectedExhaustion Ω U)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsInLocalWkpOn U 1 q) :
    localGrad hU.toIsOpenExhaustion hq = 0 ↔
      ∃ c : ℝ, q =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ c := by
  constructor
  · intro hzero
    have hpiece (n : ℕ) : ∃ c : ℝ,
        q =ᵐ[volume.restrict (U n : Set _)] fun _ ↦ c := by
      have hgn : W1p.gradient (exhaustionWkp hq n) = 0 := by
        apply Lp.ext
        have hloc0 : (localGrad hU.toIsOpenExhaustion hq : _ → _)
            =ᵐ[volume.restrict (Ω : Set _)] 0 := by
          rw [hzero]; exact AEEqFun.coeFn_zero
        filter_upwards [(localGrad_ae_exhaustion hU.toIsOpenExhaustion hq n).symm,
          ae_restrict_of_ae_restrict_of_subset (hU.1.subset n) hloc0,
          Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 _] with x h1 h2 h3
        rw [h1, h2, h3]
      obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
        (hU.isPreconnected n) hgn
      refine ⟨c, ?_⟩
      filter_upwards [value_exhaustionWkp_ae hq n, hc] with x h1 h2
      rw [Wkp.value_one] at h1; exact h1.symm.trans h2
    choose c hc using hpiece
    refine ⟨c 0, ae_eq_of_exhaustion hU.toIsOpenExhaustion fun n ↦ ?_⟩
    have hcn : c n = c 0 := by
      have h0n : (U 0 : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U n : Set _) :=
        SetLike.coe_subset_coe.2 (hU.1.mono (Nat.zero_le n))
      have hae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c n)
          =ᵐ[volume.restrict (U 0 : Set (EuclideanSpace ℝ (Fin d)))]
          fun _ ↦ c 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset h0n (hc n), hc 0] with _ hx1 hx2
        exact hx1.symm.trans hx2
      have hne : volume.restrict (U 0 : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero]; exact hU.volume_zero_ne_zero
      have : NeZero (volume.restrict (U 0 : Set (EuclideanSpace ℝ (Fin d)))) := ⟨hne⟩
      obtain ⟨_, hx⟩ := hae.exists
      exact hx
    simpa only [hcn] using hc n
  · rintro ⟨c, hc⟩
    refine AEEqFun.ext <| ae_eq_of_exhaustion hU.toIsOpenExhaustion fun n ↦ ?_
    have : IsFiniteMeasure (volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))) :=
      hU.1.isFiniteMeasure n
    let wc : Wkp volume (U n) 2 1 := W1p.const c
    have hsw : exhaustionWkp hq n = wc := exhaustionWkp_eq_of_value_ae_eq hq (by
      rw [Wkp.value_one]
      change (W1p.value (W1p.const c : W1p volume (U n) 2) : _ → ℝ)
        =ᵐ[volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))] _
      rw [W1p.value_const]
      exact (Lp.coeFn_const 2 _ c).trans
        (ae_restrict_of_ae_restrict_of_subset (hU.1.subset n) hc.symm))
    have hgr0 : (W1p.gradient (exhaustionWkp hq n) : _ → _)
        =ᵐ[volume.restrict (U n : Set _)] 0 := by
      rw [hsw]
      change (W1p.gradient (W1p.const c : W1p volume (U n) 2) : _ → _) =ᵐ[_] 0
      rw [W1p.gradient_const]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 _
    filter_upwards [localGrad_ae_exhaustion hU.toIsOpenExhaustion hq n, hgr0,
      ae_restrict_of_ae_restrict_of_subset (hU.1.subset n)
        (AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d))
          (β := EuclideanSpace ℝ (Fin d))
          (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))]
        with x h1 h2 h3
    rw [h1, h2, h3]

private theorem exists_localW1_with_grad_of_tendsto (hP : IsPoincareExhaustion Ω U)
    {f : ℕ → EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set _)] ℝ}
    (hf : ∀ k, IsInLocalWkpOn U 1 (f k))
    {g : EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set _)] EuclideanSpace ℝ (Fin d)}
    (hg : ∀ n : ℕ, ∃ gN : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (U n : Set _)),
      (gN : _ → _) =ᵐ[volume.restrict (U n : Set _)] g ∧
      Tendsto (fun k ↦ W1p.gradient (exhaustionWkp (hf k) n)) atTop (𝓝 gN)) :
    ∃ (fLim : EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set _)] ℝ)
      (hLim : IsInLocalWkpOn U 1 fLim), localGrad hP.toIsOpenExhaustion hLim = g := by
  let hU := hP.toIsOpenExhaustion
  let c : ℕ → ℝ := fun k ↦ ⨍ y in (U 0 : Set _), (f k : _ → ℝ) y ∂volume
  have hf_shift (k : ℕ) : IsInLocalWkpOn U 1 (fun x ↦ (f k : _ → ℝ) x - c k) := by
    have hfun : (fun x ↦ (f k : _ → ℝ) x - c k) =
        (f k : _ → ℝ) + (-1 : ℝ) • (fun _ ↦ c k) := by
      ext x; simp [sub_eq_add_neg]
    rw [hfun]; exact (hf k).add ((IsInLocalWkpOn.const hU (c k)).smul (-1))
  let s (k n : ℕ) : Wkp volume (U n) 2 1 := exhaustionWkp (hf_shift k) n
  have hs_grad (k n : ℕ) : W1p.gradient (s k n) = W1p.gradient (exhaustionWkp (hf k) n) := by
    have : IsFiniteMeasure (volume.restrict (U n : Set (EuclideanSpace ℝ (Fin d)))) :=
      hU.isFiniteMeasure n
    let u0 : W1p volume (U n) 2 := exhaustionWkp (hf k) n
    let u1 : Wkp volume (U n) 2 1 := u0 + W1p.const (-c k)
    have heq : s k n = u1 := by
      refine exhaustionWkp_eq_of_value_ae_eq (hf_shift k) ?_
      rw [Wkp.value_one]
      filter_upwards [W1p.value_add_const_ae u0 (-c k),
        value_exhaustionWkp_ae (hf k) n] with x h1 h2
      rw [Wkp.value_one] at h2
      change (W1p.value (u0 + W1p.const (-c k)) : _ → ℝ) x = _
      rw [h1, h2, ← sub_eq_add_neg]
    rw [heq]
    exact W1p.gradient_add_const u0 (-c k)
  have hs_avg (k n : ℕ) :
      ⨍ y in (U 0 : Set _), W1p.value (s k n) y ∂volume = 0 := by
    have h0n : (U 0 : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U n : Set _) :=
      SetLike.coe_subset_coe.2 (hU.mono (Nat.zero_le n))
    have hae : (W1p.value (s k n) : _ → ℝ) =ᵐ[volume.restrict (U 0 : Set _)]
        fun y ↦ (f k : _ → ℝ) y - c k := by
      have h := ae_restrict_of_ae_restrict_of_subset h0n (value_exhaustionWkp_ae (hf_shift k) n)
      rwa [Wkp.value_one] at h
    rw [setAverage_congr_fun (U 0).isOpen.measurableSet
      ((ae_restrict_iff' (U 0).isOpen.measurableSet).1 hae)]
    have : IsFiniteMeasure (volume.restrict (U 0 : Set (EuclideanSpace ℝ (Fin d)))) :=
      hU.isFiniteMeasure 0
    have hint : IntegrableOn (f k : _ → ℝ) (U 0 : Set _) volume :=
      ((Lp.memLp (Wkp.value 1 (exhaustionWkp (hf k) 0))).ae_eq
        (value_exhaustionWkp_ae (hf k) 0)).integrable one_le_two
    rw [setAverage_eq, integral_sub hint (integrableOn_const
      (hU.isBounded 0).measure_lt_top.ne),
      setIntegral_const, smul_sub, ← setAverage_eq, smul_eq_mul,
      Measure.real, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2
        ⟨hP.toIsConnectedExhaustion.volume_zero_ne_zero, (hU.isBounded 0).measure_lt_top.ne⟩),
      one_mul, sub_self]
  have hs_cauchy (n : ℕ) : CauchySeq fun k ↦ s k n := by
    obtain ⟨gN, -, hgN⟩ := hg n
    have hgc : CauchySeq fun k ↦ W1p.gradient (s k n) := by
      simpa only [hs_grad] using hgN.cauchySeq
    have h0n : (U 0 : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U n : Set _) :=
      SetLike.coe_subset_coe.2 (hU.mono (Nat.zero_le n))
    obtain ⟨C, hC_nn, hC_pw⟩ := hP.2 n
    have hval_le (k l : ℕ) :
        ‖W1p.value (s k n - s l n)‖ ≤ C * ‖W1p.gradient (s k n - s l n)‖ := by
      have hpw := hC_pw (s k n - s l n)
      have havg0 :
          ⨍ y in (U 0 : Set _), W1p.value (s k n - s l n) y ∂volume = 0 := by
        have hsub : (W1p.value (s k n - s l n) : _ → ℝ)
            =ᵐ[volume.restrict (U 0 : Set _)]
            fun y ↦ W1p.value (s k n) y - W1p.value (s l n) y :=
          ae_restrict_of_ae_restrict_of_subset h0n (W1p.value_sub_ae (s k n) (s l n))
        have : IsFiniteMeasure (volume.restrict (U 0 : Set (EuclideanSpace ℝ (Fin d)))) :=
          hU.isFiniteMeasure 0
        have hi (m : ℕ) : IntegrableOn (W1p.value (s m n)) (U 0 : Set _) volume :=
          ((Lp.memLp (W1p.value (s m n))).mono_measure
            (Measure.restrict_mono_set volume h0n)).integrable one_le_two
        rw [setAverage_congr_fun (U 0).isOpen.measurableSet
          ((ae_restrict_iff' (U 0).isOpen.measurableSet).1 hsub), setAverage_eq,
          integral_sub (hi k) (hi l), smul_sub, ← setAverage_eq, ← setAverage_eq,
          hs_avg k n, hs_avg l n, sub_self]
      simp only [havg0, sub_zero] at hpw
      have hmono := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)) hpw
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn, toReal_eNorm] at hmono
      rwa [Lp.norm_def]
    rw [Metric.cauchySeq_iff] at hgc ⊢
    intro ε hε
    have hpos : 0 < C + 1 := by positivity
    obtain ⟨N, hN⟩ := hgc (ε / (C + 1)) (div_pos hε hpos)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rw [dist_eq_norm]
    have hgr := hN k hk l hl
    rw [dist_eq_norm] at hgr
    let sk : W1p volume (U n) 2 := s k n
    let sl : W1p volume (U n) 2 := s l n
    have hgr' : ‖W1p.gradient (sk - sl)‖ < ε / (C + 1) := by
      rwa [W1p.gradient_sub sk sl]
    have hv' : ‖W1p.value (sk - sl)‖ ≤ C * ‖W1p.gradient (sk - sl)‖ := hval_le k l
    calc ‖sk - sl‖ ≤ ‖W1p.value (sk - sl)‖ + ‖W1p.gradient (sk - sl)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ ≤ C * ‖W1p.gradient (sk - sl)‖ + ‖W1p.gradient (sk - sl)‖ := add_le_add_left hv' _
      _ = (C + 1) * ‖W1p.gradient (sk - sl)‖ := by ring
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hgr' hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  choose w hw using fun n : ℕ ↦ cauchySeq_tendsto_of_complete (hs_cauchy n)
  have hcompat : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂),
      Wkp.restrictL (hU.mono h) 1 (w n₂) = w n₁ := fun {n₁ n₂} h ↦
    tendsto_nhds_unique
      ((Wkp.restrictL (hU.mono h) 1).continuous.continuousAt.tendsto.comp (hw n₂))
      (by
        have hres (k : ℕ) : Wkp.restrictL (hU.mono h) 1 (s k n₂) = s k n₁ :=
          restrictL_exhaustionWkp hU (hf_shift k) h
        simpa only [Function.comp_def, hres] using hw n₁)
  obtain ⟨fLim, hLim, hbox⟩ := glueExhaustionWkp hU w hcompat
  refine ⟨fLim, hLim, AEEqFun.ext <| ae_eq_of_exhaustion hU fun n ↦ ?_⟩
  obtain ⟨gN, hgN_ae, hgN_lim⟩ := hg n
  have hgw : W1p.gradient (w n) = gN := by
    have ht : Tendsto (fun k ↦ W1p.gradient (s k n)) atTop (𝓝 (W1p.gradient (w n))) := by
      have h1 :=
        (W1p.gradientL (mu := volume) (Omega := U n) (p := 2)
          (E := EuclideanSpace ℝ (Fin d))).continuous.continuousAt.tendsto.comp
          (hw n : Tendsto (fun k ↦ (s k n : W1p volume (U n) 2)) atTop
            (𝓝 (w n : W1p volume (U n) 2)))
      have hfn : (⇑(W1p.gradientL (mu := volume) (Omega := U n) (p := 2)
          (E := EuclideanSpace ℝ (Fin d))) ∘
          fun k ↦ (s k n : W1p volume (U n) 2)) =
          fun k ↦ W1p.gradient (s k n) := funext fun k ↦ W1p.gradientL_apply _
      have hwn : W1p.gradientL (w n : W1p volume (U n) 2) =
          W1p.gradient (w n) := W1p.gradientL_apply _
      rwa [hfn, hwn] at h1
    simp only [hs_grad] at ht
    exact tendsto_nhds_unique ht hgN_lim
  have hl := localGrad_ae_exhaustion hU hLim n
  rw [hbox n, hgw] at hl
  exact hl.trans hgN_ae

end LocalSobolevAndGrad

/-! ### Section 3: General Homogeneous Pressure Space `DotH1Quotient` -/

section DotH1Spaces

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {U : ℕ → Opens (EuclideanSpace ℝ (Fin d))}

/-- Submodule of `AEEqFun` on `Ω` with `q ∈ H^1_loc(Ω)` and `∇q ∈ L^2(Ω)`. -/
public def dotH1Submodule (hU : IsOpenExhaustion Ω U) :
    Submodule ℝ
      (EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ℝ) where
  carrier := {q | ∃ h : IsInLocalWkpOn U 1 q,
    MemLp (localGrad hU h) 2 (volume.restrict (Ω : Set _))}
  zero_mem' := by
    have hloc := (IsInLocalWkpOn.zero U 1).congr_ae hU AEEqFun.coeFn_zero.symm
    refine ⟨hloc, ?_⟩
    rw [localGrad_congr_ae hU hloc (IsInLocalWkpOn.zero U 1) AEEqFun.coeFn_zero, localGrad_zero]
    exact (MemLp.zero (ε := EuclideanSpace ℝ (Fin d)) (p := 2)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).ae_eq
      (AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d))
        (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm
  add_mem' := by
    rintro f g ⟨hf, hgf⟩ ⟨hg, hgg⟩
    have hloc := (hf.add hg).congr_ae hU (AEEqFun.coeFn_add f g).symm
    refine ⟨hloc, ?_⟩
    rw [localGrad_congr_ae hU hloc (hf.add hg) (AEEqFun.coeFn_add f g), localGrad_add hU hf hg]
    exact (hgf.add hgg).ae_eq (AEEqFun.coeFn_add (localGrad hU hf) (localGrad hU hg)).symm
  smul_mem' := by
    rintro c f ⟨hf, hgf⟩
    have hloc := (hf.smul c).congr_ae hU (AEEqFun.coeFn_smul c f).symm
    refine ⟨hloc, ?_⟩
    rw [localGrad_congr_ae hU hloc (hf.smul c) (AEEqFun.coeFn_smul c f), localGrad_smul hU c hf]
    exact (hgf.const_smul c).ae_eq (AEEqFun.coeFn_smul c (localGrad hU hf)).symm

/-- Membership characterization for `dotH1Submodule`. -/
public theorem mem_dotH1Submodule_iff (hU : IsOpenExhaustion Ω U)
    {q : EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ℝ} :
    q ∈ dotH1Submodule hU ↔
      ∃ h : IsInLocalWkpOn U 1 q, MemLp (localGrad hU h) 2 (volume.restrict (Ω : Set _)) :=
  Iff.rfl

/-- Gradient linear map from `dotH1Submodule hU` to `L^2(Ω; ℝ^d)`. -/
public def dotH1GradLinear (hU : IsOpenExhaustion Ω U) :
    dotH1Submodule hU →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun q := q.2.choose_spec.toLp (localGrad hU q.2.choose)
  map_add' q₁ q₂ := by
    apply Lp.ext
    have hcongr :
        localGrad hU (q₁ + q₂).2.choose = localGrad hU q₁.2.choose + localGrad hU q₂.2.choose :=
      (localGrad_congr_ae hU _ (q₁.2.choose.add q₂.2.choose)
        (AEEqFun.coeFn_add q₁.1 q₂.1)).trans (localGrad_add hU _ _)
    have hsum : (localGrad hU (q₁ + q₂).2.choose : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
        (localGrad hU q₁.2.choose : _ → _) + localGrad hU q₂.2.choose := by
      rw [hcongr]; exact AEEqFun.coeFn_add _ _
    filter_upwards [(q₁ + q₂).2.choose_spec.coeFn_toLp,
      Lp.coeFn_add (q₁.2.choose_spec.toLp (localGrad hU q₁.2.choose))
        (q₂.2.choose_spec.toLp (localGrad hU q₂.2.choose)),
      q₁.2.choose_spec.coeFn_toLp, q₂.2.choose_spec.coeFn_toLp, hsum] with x h1 h2 h3 h4 h5
    change ((q₁ + q₂).2.choose_spec.toLp _) x =
      (q₁.2.choose_spec.toLp _ + q₂.2.choose_spec.toLp _) x
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c q := by
    apply Lp.ext
    have hcongr : localGrad hU (c • q).2.choose = c • localGrad hU q.2.choose :=
      (localGrad_congr_ae hU _ (q.2.choose.smul c) (AEEqFun.coeFn_smul c q.1)).trans
        (localGrad_smul hU c _)
    have hsm : (localGrad hU (c • q).2.choose : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
        c • (localGrad hU q.2.choose : _ → _) := by
      rw [hcongr]; exact AEEqFun.coeFn_smul c _
    filter_upwards [(c • q).2.choose_spec.coeFn_toLp,
      Lp.coeFn_smul c (q.2.choose_spec.toLp (localGrad hU q.2.choose)),
      q.2.choose_spec.coeFn_toLp, hsm] with x h1 h2 h3 h4
    change ((c • q).2.choose_spec.toLp _) x = (c • q.2.choose_spec.toLp _) x
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

/-- Almost-everywhere evaluation of `dotH1GradLinear hU q` as `localGrad hU h`. -/
public theorem coeFn_dotH1GradLinear {hU : IsOpenExhaustion Ω U}
    (q : dotH1Submodule hU) (h : IsInLocalWkpOn U 1 q.1) :
    (dotH1GradLinear hU q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] localGrad hU h := by
  have heq : localGrad hU q.2.choose = localGrad hU h := localGrad_congr_ae hU _ _ .rfl
  exact q.2.choose_spec.coeFn_toLp.trans (by rw [heq])

/-- Constant-function submodule inside `dotH1Submodule hU` (equal to `ker (dotH1GradLinear hU)`
when `U` is a connected exhaustion). -/
public def constSubmoduleH1 (hU : IsOpenExhaustion Ω U) :
    Submodule ℝ (dotH1Submodule hU) :=
  LinearMap.ker (dotH1GradLinear hU)

public theorem mem_constSubmoduleH1_iff (hU : IsConnectedExhaustion Ω U)
    (q : dotH1Submodule hU.toIsOpenExhaustion) :
    q ∈ constSubmoduleH1 hU.toIsOpenExhaustion ↔
      ∃ c : ℝ, (q.1 : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ c := by
  rw [constSubmoduleH1, LinearMap.mem_ker, ← localGrad_eq_zero_iff_ae_eq_const hU q.2.choose]
  constructor
  · intro h
    apply AEEqFun.ext
    have h0 : (q.2.choose_spec.toLp (localGrad hU.toIsOpenExhaustion q.2.choose) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      change (dotH1GradLinear hU.toIsOpenExhaustion q : _ → _) =ᵐ[_] 0
      rw [h]; exact Lp.coeFn_zero _ _ _
    filter_upwards [q.2.choose_spec.coeFn_toLp.symm, h0,
      AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d)) (β := EuclideanSpace ℝ (Fin d))
        (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  · intro h
    apply Lp.ext
    have h0 : (localGrad hU.toIsOpenExhaustion q.2.choose :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      rw [h]; exact AEEqFun.coeFn_zero
    filter_upwards [q.2.choose_spec.coeFn_toLp, h0,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 _] with x h1 h2 h3
    change (q.2.choose_spec.toLp (localGrad hU.toIsOpenExhaustion q.2.choose) : _ → _) x = _
    exact h1.trans (h2.trans h3.symm)

/-- Homogeneous pressure space `Ḣ¹(Ω) / ℝ = {q ∈ H^1_loc(Ω) | ∇q ∈ L^2(Ω)} / ℝ`. -/
public def DotH1Quotient (hU : IsOpenExhaustion Ω U) : Type :=
  dotH1Submodule hU ⧸ constSubmoduleH1 hU

namespace DotH1Quotient

section QuotientAPI

variable {hU : IsOpenExhaustion Ω U}

public instance instAddCommGroup : AddCommGroup (DotH1Quotient hU) :=
  inferInstanceAs (AddCommGroup (dotH1Submodule hU ⧸ constSubmoduleH1 hU))
public instance instModule : Module ℝ (DotH1Quotient hU) :=
  inferInstanceAs (Module ℝ (dotH1Submodule hU ⧸ constSubmoduleH1 hU))

/-- Canonical quotient map `dotH1Submodule hU →ₗ[ℝ] DotH1Quotient hU`. -/
public def mk (hU : IsOpenExhaustion Ω U) : dotH1Submodule hU →ₗ[ℝ] DotH1Quotient hU :=
  (constSubmoduleH1 hU).mkQ
/-- The canonical quotient map `DotH1Quotient.mk` is surjective. -/
public theorem mk_surjective (hU : IsOpenExhaustion Ω U) :
    Function.Surjective (mk hU) := Submodule.mkQ_surjective _

/-- Injective gradient linear map `DotH1Quotient hU →ₗ[ℝ] L^2(Ω; ℝ^d)`. -/
public def gradLinear (hU : IsOpenExhaustion Ω U) :
    DotH1Quotient hU →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  Submodule.liftQ (constSubmoduleH1 hU) (dotH1GradLinear hU) le_rfl

public theorem gradLinear_injective (hU : IsOpenExhaustion Ω U) :
    Function.Injective (gradLinear hU) :=
  LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot' (constSubmoduleH1 hU) (dotH1GradLinear hU) rfl)

@[simp] public theorem gradLinear_mk (q : dotH1Submodule hU) :
    gradLinear hU (mk hU q) = dotH1GradLinear hU q := by rfl

public instance instNorm : Norm (DotH1Quotient hU) where norm q := ‖gradLinear hU q‖
public theorem norm_def (q : DotH1Quotient hU) : ‖q‖ = ‖gradLinear hU q‖ := by rfl

public theorem normedSpaceCore (hU : IsOpenExhaustion Ω U) :
    NormedSpace.Core ℝ (DotH1Quotient hU) where
  norm_nonneg q := norm_nonneg (gradLinear hU q)
  norm_smul c q := by change ‖gradLinear hU (c • q)‖ = _; rw [map_smul, norm_smul]; rfl
  norm_triangle q₁ q₂ := by
    change ‖gradLinear hU (q₁ + q₂)‖ ≤ _; rw [map_add]; exact norm_add_le _ _
  norm_eq_zero_iff q := by
    change ‖gradLinear hU q‖ = 0 ↔ q = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ gradLinear_injective hU (h.trans (map_zero (gradLinear hU)).symm),
      fun h ↦ h ▸ map_zero (gradLinear hU)⟩

public instance instNormedAddCommGroup : NormedAddCommGroup (DotH1Quotient hU) :=
  NormedAddCommGroup.ofCore (normedSpaceCore hU)
public instance instNormedSpace : NormedSpace ℝ (DotH1Quotient hU) :=
  NormedSpace.ofCore (normedSpaceCore hU)

/-- Isometric gradient embedding `DotH1Quotient hU →ₗᵢ[ℝ] L^2(Ω; ℝ^d)`. -/
public def gradₗᵢ (hU : IsOpenExhaustion Ω U) :
    DotH1Quotient hU →ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  { gradLinear hU with norm_map' := fun _ ↦ rfl }

public theorem norm_gradₗᵢ (q : DotH1Quotient hU) : ‖gradₗᵢ hU q‖ = ‖q‖ := by rfl

@[simp] public theorem gradₗᵢ_mk (q : dotH1Submodule hU) :
    gradₗᵢ hU (mk hU q) = dotH1GradLinear hU q := by rfl

end QuotientAPI

/-- Completeness of the homogeneous pressure Banach space `DotH1Quotient` on any domain
admitting a Poincaré exhaustion. -/
public theorem completeSpace (hP : IsPoincareExhaustion Ω U) :
    CompleteSpace (DotH1Quotient hP.toIsOpenExhaustion) := by
  let hU := hP.toIsOpenExhaustion
  refine Metric.complete_of_cauchySeq_tendsto fun q hq ↦ ?_
  obtain ⟨g, hg⟩ :=
    cauchySeq_tendsto_of_complete ((gradₗᵢ hU).isometry.uniformContinuous.comp_cauchySeq hq)
  choose rep hrep using fun k ↦ Submodule.Quotient.mk_surjective (constSubmoduleH1 hU) (q k)
  obtain ⟨fLim, hLim, hgradLim⟩ := exists_localW1_with_grad_of_tendsto hP
    (f := fun k ↦ (rep k).1) (fun k ↦ (rep k).2.choose) (g := g.1) fun n ↦ by
      have hle : Measure.restrict volume (U n : Set (EuclideanSpace ℝ (Fin d))) ≤
          (1 : ℝ≥0∞) • volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [one_smul]; exact Measure.restrict_mono_set volume (hU.subset n)
      let R := Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin d)) (p := 2)
        ENNReal.one_ne_top hle
      refine ⟨R g, Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle g, ?_⟩
      have hstep (k : ℕ) :
          W1p.gradient (exhaustionWkp (rep k).2.choose n) = R (gradₗᵢ hU (q k)) := by
        apply Lp.ext
        have hgr : (gradₗᵢ hU (q k) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            =ᵐ[volume.restrict (Ω : Set _)] localGrad hU (rep k).2.choose := by
          rw [← hrep k]; exact (rep k).2.choose_spec.coeFn_toLp
        filter_upwards [(localGrad_ae_exhaustion hU (rep k).2.choose n).symm,
          ae_restrict_of_ae_restrict_of_subset (hU.subset n) hgr.symm,
          Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (gradₗᵢ hU (q k))] with x h1 h2 h3
        rw [h3]; exact h1.trans h2
      simpa only [Function.comp_def, hstep] using R.continuous.continuousAt.tendsto.comp hg
  have hmem : MemLp (localGrad hU hLim) 2 (volume.restrict (Ω : Set _)) :=
    (Lp.memLp g).ae_eq (by rw [hgradLim])
  let qLim : DotH1Quotient hU := mk hU ⟨fLim, hLim, hmem⟩
  have hqLim_grad : gradₗᵢ hU qLim = g := by
    apply Lp.ext
    have h1 := (⟨fLim, hLim, hmem⟩ : dotH1Submodule hU).2.choose_spec.coeFn_toLp
    have h2 : localGrad hU (⟨fLim, hLim, hmem⟩ : dotH1Submodule hU).2.choose = g.1 :=
      (localGrad_congr_ae hU _ hLim EventuallyEq.rfl).trans hgradLim
    exact h1.trans (by rw [h2])
  refine ⟨qLim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, ← norm_gradₗᵢ, map_sub, hqLim_grad] using
    tendsto_iff_norm_sub_tendsto_zero.1 hg

/-- Completeness of `DotH1Quotient` on any open set admitting a bounded convex exhaustion. -/
public theorem completeSpace_of_convex (hC : IsConvexExhaustion Ω U) :
    CompleteSpace (DotH1Quotient hC.toIsOpenExhaustion) :=
  completeSpace hC.isPoincareExhaustion

end DotH1Quotient

end DotH1Spaces

/-! ### Section 4: Channel-Strip Specialization and Uniformly Local Space `DotX1Quotient` -/

section ChannelStripPressure

/-- The standard box exhaustion `n ↦ channelBox (n + 1)` of the 2D channel strip. -/
public abbrev channelBoxExhaustion : ℕ → Opens (EuclideanSpace ℝ (Fin 2)) :=
  fun n ↦ channelBox (n + 1 : ℝ)

private theorem channelBox_mono_nat' {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    channelBoxExhaustion n₁ ≤ channelBoxExhaustion n₂ := by
  have hle : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.2 h
  exact channelSlice_mono (by linarith) (by linarith)

/-- `channelBoxExhaustion` is a bounded convex exhaustion of `channelStrip`. -/
public theorem isConvexExhaustion_channelBox :
    IsConvexExhaustion channelStrip channelBoxExhaustion :=
  ⟨⟨fun _ ↦ channelSlice_le_channelStrip _ _,
    fun _ _ h ↦ channelBox_mono_nat' h,
    iUnion_channelBox_eq_channelStrip,
    fun _ ↦ isBounded_channelSlice _ _⟩,
   nonempty_channelSlice (by norm_num),
   fun _ ↦ convex_channelSlice _ _⟩

public theorem isOpenExhaustion_channelBox :
    IsOpenExhaustion channelStrip channelBoxExhaustion :=
  isConvexExhaustion_channelBox.toIsOpenExhaustion

public theorem isConnectedExhaustion_channelBox :
    IsConnectedExhaustion channelStrip channelBoxExhaustion :=
  isConvexExhaustion_channelBox.isConnectedExhaustion

public theorem isPoincareExhaustion_channelBox :
    IsPoincareExhaustion channelStrip channelBoxExhaustion :=
  isConvexExhaustion_channelBox.isPoincareExhaustion

/-- On `channelStrip`, local `W^{m,2}` membership on all finite slices `IsInLocalWkp m u`
coincides with `IsInLocalWkpOn channelBoxExhaustion m u`. -/
public theorem isInLocalWkp_iff_isInLocalWkpOn_channelBox {m : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsInLocalWkp m u ↔ IsInLocalWkpOn channelBoxExhaustion m u := by
  constructor
  · intro hu n
    exact (isInLocalWkp_def m u).1 hu (-(n + 1 : ℝ)) (n + 1 : ℝ) (by linarith)
  · intro hu
    refine (isInLocalWkp_def m u).2 fun a b _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
    have ha : (-(N + 1 : ℝ)) ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ (N + 1 : ℝ) := by linarith [le_abs_self b, le_max_right |a| |b|]
    obtain ⟨w, hw⟩ := hu N
    refine ⟨Wkp.restrictL (channelSlice_mono ha hb) m w, ?_⟩
    exact (Wkp.value_restrictL_ae (channelSlice_mono ha hb) m w).trans
      (ae_restrict_of_ae_restrict_of_subset (channelSlice_mono ha hb) hw)

/-- Convert `IsInLocalWkp m u` on `channelStrip` to `IsInLocalWkpOn channelBoxExhaustion m u`. -/
public theorem isInLocalWkp_toOn {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) : IsInLocalWkpOn channelBoxExhaustion m u :=
  isInLocalWkp_iff_isInLocalWkpOn_channelBox.1 hu

/-- Glued weak gradient on `channelStrip` for `q ∈ H^1_loc(S)`. -/
public abbrev stripLocalGrad {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : IsInLocalWkp 1 q) :
    EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip : Set _)]
      EuclideanSpace ℝ (Fin 2) :=
  localGrad isOpenExhaustion_channelBox (isInLocalWkp_toOn hq)

/-- Agreement of `stripLocalGrad` with `W1p.gradient (sliceWkp hq a b)` on every finite
slice `channelSlice a b`. -/
public theorem localGrad_ae_slice {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : IsInLocalWkp 1 q) (a b : ℝ) :
    (stripLocalGrad hq : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (channelSlice a b)] W1p.gradient (sliceWkp hq a b) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
  have ha : (-(N + 1 : ℝ)) ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
  have hb : b ≤ (N + 1 : ℝ) := by linarith [le_abs_self b, le_max_right |a| |b|]
  exact localGrad_ae_of_le isOpenExhaustion_channelBox (isInLocalWkp_toOn hq)
    (V := channelSlice a b) (n := N) (channelSlice_mono ha hb) (value_sliceWkp_ae hq a b)

/-- Channel-strip specialization of `DotH1Quotient`. -/
public abbrev StripDotH1Quotient : Type := DotH1Quotient isOpenExhaustion_channelBox

/-- Completeness of `StripDotH1Quotient`. -/
public instance StripDotH1Quotient.instCompleteSpace : CompleteSpace StripDotH1Quotient :=
  DotH1Quotient.completeSpace isPoincareExhaustion_channelBox

/-- Submodule of `AEEqFun` on `channelStrip` with `q ∈ H^1_loc(S)` and `∇q ∈ 𝕏^0(S; ℝ²)`. -/
public def dotX1Submodule :
    Submodule ℝ
      (EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip : Set _)] ℝ) where
  carrier := {q | ∃ (h : IsInLocalWkp 1 q) (g : UniformLocalSobolevVec 0),
    ∀ i : Fin 2, (fun p ↦ (stripLocalGrad h p) i) =ᵐ[volume.restrict channelStrip] (g i).toAEEqFun}
  zero_mem' := by
    have hloc := (IsInLocalWkp.zero 1).congr_ae AEEqFun.coeFn_zero.symm
    refine ⟨hloc, 0, fun i ↦ ?_⟩
    dsimp only [stripLocalGrad]
    rw [localGrad_congr_ae isOpenExhaustion_channelBox (isInLocalWkp_toOn hloc)
      (IsInLocalWkpOn.zero _ 1) AEEqFun.coeFn_zero, localGrad_zero]
    filter_upwards [AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin 2))
      (β := EuclideanSpace ℝ (Fin 2)) (μ := volume.restrict channelStrip),
      AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ)
      (μ := volume.restrict channelStrip)] with p h1 h2
    simp [h1, h2]
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, g₁, hg₁⟩ ⟨h₂, g₂, hg₂⟩
    have hloc := (h₁.add h₂).congr_ae (AEEqFun.coeFn_add f₁ f₂).symm
    refine ⟨hloc, g₁ + g₂, fun i ↦ ?_⟩
    have hcongr : stripLocalGrad hloc = stripLocalGrad h₁ + stripLocalGrad h₂ :=
      (localGrad_congr_ae isOpenExhaustion_channelBox (isInLocalWkp_toOn hloc)
        ((isInLocalWkp_toOn h₁).add (isInLocalWkp_toOn h₂)) (AEEqFun.coeFn_add f₁ f₂)).trans
          (localGrad_add isOpenExhaustion_channelBox _ _)
    filter_upwards [AEEqFun.coeFn_add (stripLocalGrad h₁) (stripLocalGrad h₂), hg₁ i, hg₂ i,
      AEEqFun.coeFn_add (g₁ i).toAEEqFun (g₂ i).toAEEqFun] with p h1 h2 h3 h4
    change ((stripLocalGrad hloc) p) i = ((g₁ i + g₂ i).toAEEqFun) p
    rw [hcongr, h1, Pi.add_apply]
    change (stripLocalGrad h₁ p) i + (stripLocalGrad h₂ p) i = ((g₁ i + g₂ i).toAEEqFun) p
    rw [h2, h3, UniformLocalSobolev.toAEEqFun_add, h4, Pi.add_apply]
  smul_mem' := by
    rintro c f ⟨h, g, hg⟩
    have hloc := (h.smul c).congr_ae (AEEqFun.coeFn_smul c f).symm
    refine ⟨hloc, c • g, fun i ↦ ?_⟩
    have hcongr : stripLocalGrad hloc = c • stripLocalGrad h :=
      (localGrad_congr_ae isOpenExhaustion_channelBox (isInLocalWkp_toOn hloc)
        ((isInLocalWkp_toOn h).smul c) (AEEqFun.coeFn_smul c f)).trans
          (localGrad_smul isOpenExhaustion_channelBox c _)
    filter_upwards [AEEqFun.coeFn_smul c (stripLocalGrad h), hg i,
      AEEqFun.coeFn_smul c (g i).toAEEqFun] with p h1 h2 h3
    change ((stripLocalGrad hloc) p) i = ((c • g i).toAEEqFun) p
    rw [hcongr, h1, Pi.smul_apply]
    change c • (stripLocalGrad h p) i = ((c • g i).toAEEqFun) p
    rw [h2, UniformLocalSobolev.toAEEqFun_smul, h3, Pi.smul_apply]

/-- Membership characterization for `dotX1Submodule`. -/
public theorem mem_dotX1Submodule_iff
    {q : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip : Set _)] ℝ} :
    q ∈ dotX1Submodule ↔
      ∃ (h : IsInLocalWkp 1 q) (g : UniformLocalSobolevVec 0),
        ∀ i : Fin 2,
          (fun p ↦ (stripLocalGrad h p) i) =ᵐ[volume.restrict channelStrip] (g i).toAEEqFun :=
  Iff.rfl

/-- Gradient linear map from `dotX1Submodule` to `UniformLocalSobolevVec 0`. -/
public def dotX1GradLinear : dotX1Submodule →ₗ[ℝ] UniformLocalSobolevVec 0 where
  toFun q := q.2.choose_spec.choose
  map_add' q₁ q₂ := by
    ext i
    have hcongr :
        stripLocalGrad (q₁ + q₂).2.choose =
          stripLocalGrad q₁.2.choose + stripLocalGrad q₂.2.choose :=
      (localGrad_congr_ae isOpenExhaustion_channelBox _
        ((isInLocalWkp_toOn q₁.2.choose).add (isInLocalWkp_toOn q₂.2.choose))
        (AEEqFun.coeFn_add q₁.1 q₂.1)).trans
          (localGrad_add isOpenExhaustion_channelBox _ _)
    filter_upwards [(q₁ + q₂).2.choose_spec.choose_spec i,
      q₁.2.choose_spec.choose_spec i, q₂.2.choose_spec.choose_spec i,
      AEEqFun.coeFn_add (stripLocalGrad q₁.2.choose) (stripLocalGrad q₂.2.choose),
      AEEqFun.coeFn_add (q₁.2.choose_spec.choose i).toAEEqFun
        (q₂.2.choose_spec.choose i).toAEEqFun] with p h1 h2 h3 h4 h5
    change ((q₁ + q₂).2.choose_spec.choose i).toAEEqFun p =
      ((q₁.2.choose_spec.choose i + q₂.2.choose_spec.choose i).toAEEqFun) p
    rw [← h1, hcongr, h4, Pi.add_apply]
    change (stripLocalGrad q₁.2.choose p) i + (stripLocalGrad q₂.2.choose p) i = _
    rw [h2, h3, UniformLocalSobolev.toAEEqFun_add, h5, Pi.add_apply]
  map_smul' c q := by
    ext i
    have hcongr : stripLocalGrad (c • q).2.choose = c • stripLocalGrad q.2.choose :=
      (localGrad_congr_ae isOpenExhaustion_channelBox _ ((isInLocalWkp_toOn q.2.choose).smul c)
        (AEEqFun.coeFn_smul c q.1)).trans (localGrad_smul isOpenExhaustion_channelBox c _)
    filter_upwards [(c • q).2.choose_spec.choose_spec i, q.2.choose_spec.choose_spec i,
      AEEqFun.coeFn_smul c (stripLocalGrad q.2.choose),
      AEEqFun.coeFn_smul c (q.2.choose_spec.choose i).toAEEqFun] with p h1 h2 h3 h4
    change ((c • q).2.choose_spec.choose i).toAEEqFun p =
      ((c • q.2.choose_spec.choose i).toAEEqFun) p
    rw [← h1, hcongr, h3, Pi.smul_apply]
    change c • (stripLocalGrad q.2.choose p) i = _
    rw [h2, UniformLocalSobolev.toAEEqFun_smul, h4, Pi.smul_apply]

/-- Almost-everywhere evaluation of `dotX1GradLinear q` as the components of
`stripLocalGrad h`. -/
public theorem coeFn_dotX1GradLinear (q : dotX1Submodule) (h : IsInLocalWkp 1 q.1) (i : Fin 2) :
    (dotX1GradLinear q i).toAEEqFun =ᵐ[volume.restrict channelStrip]
      fun p ↦ (stripLocalGrad h p) i := by
  have heq : stripLocalGrad q.2.choose = stripLocalGrad h :=
    localGrad_congr_ae isOpenExhaustion_channelBox _ _ .rfl
  filter_upwards [(q.2.choose_spec.choose_spec i).symm] with p hp
  have hpp : (stripLocalGrad q.2.choose : _ → _) p = (stripLocalGrad h : _ → _) p :=
    congrFun (congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict channelStrip]
      EuclideanSpace ℝ (Fin 2) ↦ (f : _ → _)) heq) p
  change (q.2.choose_spec.choose i).toAEEqFun p = (stripLocalGrad h p) i
  rw [hp, hpp]

/-- Constant-function submodule inside `dotX1Submodule` (equal to `ker dotX1GradLinear`). -/
public def constSubmoduleX1 : Submodule ℝ dotX1Submodule := LinearMap.ker dotX1GradLinear

public theorem mem_constSubmoduleX1_iff (q : dotX1Submodule) :
    q ∈ constSubmoduleX1 ↔ ∃ c : ℝ, (q.1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] fun _ ↦ c := by
  have hloc : IsInLocalWkp 1 q.1 := (mem_dotX1Submodule_iff.1 q.2).1
  rw [constSubmoduleX1, LinearMap.mem_ker,
    ← localGrad_eq_zero_iff_ae_eq_const isConnectedExhaustion_channelBox (isInLocalWkp_toOn hloc)]
  constructor
  · intro h
    apply AEEqFun.ext
    have hcongr : stripLocalGrad hloc = stripLocalGrad q.2.choose :=
      localGrad_congr_ae isOpenExhaustion_channelBox _ _ .rfl
    filter_upwards [ae_all_iff.2 fun i : Fin 2 ↦ q.2.choose_spec.choose_spec i,
      AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin 2)) (β := EuclideanSpace ℝ (Fin 2))
        (μ := volume.restrict channelStrip),
      AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ)
        (μ := volume.restrict channelStrip)] with p h1 h2 h3
    change (stripLocalGrad hloc : _ → _) p = _
    rw [hcongr]
    ext i
    have hqi : q.2.choose_spec.choose i = 0 := congrFun h i
    have hi : (q.2.choose_spec.choose i).toAEEqFun p = 0 := by
      rw [hqi, UniformLocalSobolev.toAEEqFun_zero, h3]; rfl
    rw [h1 i, hi, h2]; rfl
  · intro h
    ext i
    have hcongr : stripLocalGrad q.2.choose = stripLocalGrad hloc :=
      localGrad_congr_ae isOpenExhaustion_channelBox _ _ .rfl
    have h0 : (stripLocalGrad q.2.choose : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict channelStrip] 0 := by
      rw [hcongr]; change (localGrad _ (isInLocalWkp_toOn hloc) : _ → _) =ᵐ[_] 0
      rw [h]; exact AEEqFun.coeFn_zero
    filter_upwards [(q.2.choose_spec.choose_spec i).symm, h0,
      AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin 2)) (β := ℝ)
        (μ := volume.restrict channelStrip)] with p h1 h2 h3
    change (q.2.choose_spec.choose i).toAEEqFun p = (0 : UniformLocalSobolev 0).toAEEqFun p
    rw [h1, h2, UniformLocalSobolev.toAEEqFun_zero, h3]; rfl

/-- Uniformly local homogeneous pressure space
`{q ∈ H^1_loc(S) | ∇q ∈ 𝕏^0(S; ℝ²)} / ℝ`. -/
public def DotX1Quotient : Type := dotX1Submodule ⧸ constSubmoduleX1

namespace DotX1Quotient

public instance instAddCommGroup : AddCommGroup DotX1Quotient :=
  inferInstanceAs (AddCommGroup (dotX1Submodule ⧸ constSubmoduleX1))
public instance instModule : Module ℝ DotX1Quotient :=
  inferInstanceAs (Module ℝ (dotX1Submodule ⧸ constSubmoduleX1))

/-- Canonical quotient map `dotX1Submodule →ₗ[ℝ] DotX1Quotient`. -/
public def mk : dotX1Submodule →ₗ[ℝ] DotX1Quotient := constSubmoduleX1.mkQ
/-- The canonical quotient map `DotX1Quotient.mk` is surjective. -/
public theorem mk_surjective : Function.Surjective mk := Submodule.mkQ_surjective _

/-- Injective gradient linear map `DotX1Quotient →ₗ[ℝ] 𝕏^0(S; ℝ²)`. -/
public def gradLinear : DotX1Quotient →ₗ[ℝ] UniformLocalSobolevVec 0 :=
  Submodule.liftQ constSubmoduleX1 dotX1GradLinear le_rfl

public theorem gradLinear_injective : Function.Injective gradLinear :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' constSubmoduleX1 dotX1GradLinear rfl)

@[simp] public theorem gradLinear_mk (q : dotX1Submodule) :
    gradLinear (mk q) = dotX1GradLinear q := by rfl

public instance instNorm : Norm DotX1Quotient where norm q := ‖gradLinear q‖
public theorem norm_def (q : DotX1Quotient) : ‖q‖ = ‖gradLinear q‖ := by rfl

public theorem normedSpaceCore : NormedSpace.Core ℝ DotX1Quotient where
  norm_nonneg q := norm_nonneg (gradLinear q)
  norm_smul c q := by change ‖gradLinear (c • q)‖ = _; rw [map_smul, norm_smul]; rfl
  norm_triangle q₁ q₂ := by
    change ‖gradLinear (q₁ + q₂)‖ ≤ _; rw [map_add]; exact norm_add_le _ _
  norm_eq_zero_iff q := by
    change ‖gradLinear q‖ = 0 ↔ q = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ gradLinear_injective (h.trans (map_zero gradLinear).symm),
      fun h ↦ h ▸ map_zero gradLinear⟩

public instance instNormedAddCommGroup : NormedAddCommGroup DotX1Quotient :=
  NormedAddCommGroup.ofCore normedSpaceCore
public instance instNormedSpace : NormedSpace ℝ DotX1Quotient :=
  NormedSpace.ofCore normedSpaceCore

/-- Isometric gradient embedding `DotX1Quotient →ₗᵢ[ℝ] 𝕏^0(S; ℝ²)`. -/
public def gradₗᵢ : DotX1Quotient →ₗᵢ[ℝ] UniformLocalSobolevVec 0 :=
  { gradLinear with norm_map' := fun _ ↦ rfl }

@[simp] public theorem gradₗᵢ_mk (q : dotX1Submodule) :
    gradₗᵢ (mk q) = dotX1GradLinear q := by rfl
public theorem norm_gradₗᵢ (q : DotX1Quotient) : ‖gradₗᵢ q‖ = ‖q‖ := by rfl

private theorem aestronglyMeasurable_equiv_symm_fin2
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₀ : AEStronglyMeasurable f₀ μ) (h₁ : AEStronglyMeasurable f₁ μ) :
    AEStronglyMeasurable
      (fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f₀ p, f₁ p]) μ := by
  have hpair : AEStronglyMeasurable (fun p ↦ (f₀ p, f₁ p)) μ := h₀.prodMk h₁
  have hcont : Continuous
      fun v : ℝ × ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v.1, v.2] :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  exact hcont.comp_aestronglyMeasurable hpair

private theorem vecOfUniformLocalL2 (g : UniformLocalSobolevVec 0) (a b : ℝ) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)) 2
      (volume.restrict (channelSlice a b : Set _)) := by
  have hfin2 : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)) =
      fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(g 0).toAEEqFun p, (g 1).toAEEqFun p] := by
    ext p i; fin_cases i <;> rfl
  have hm : AEStronglyMeasurable
      (fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p))
      (volume.restrict (channelSlice a b : Set _)) := by
    rw [hfin2]
    exact aestronglyMeasurable_equiv_symm_fin2
      ((g 0).toAEEqFun.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set volume (channelSlice_subset_channelStrip a b)))
      ((g 1).toAEEqFun.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set volume (channelSlice_subset_channelStrip a b)))
  have hcomp (i : Fin 2) : MemLp ((g i).toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ) 2
      (volume.restrict (channelSlice a b : Set _)) :=
    (Lp.memLp (Wkp.value 0 ((g i).slice a b))).ae_eq ((g i).value_slice_ae a b)
  refine ((hcomp 0).norm.add (hcomp 1).norm).mono hm (Eventually.of_forall fun p ↦ ?_)
  have hle : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)‖ ≤
      ‖(g 0).toAEEqFun p‖ + ‖(g 1).toAEEqFun p‖ := by
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)‖ ^ 2 =
        ‖(g 0).toAEEqFun p‖ ^ 2 + ‖(g 1).toAEEqFun p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)),
      norm_nonneg ((g 0).toAEEqFun p), norm_nonneg ((g 1).toAEEqFun p)]
  change _ ≤ ‖‖(g 0).toAEEqFun p‖ + ‖(g 1).toAEEqFun p‖‖
  rwa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Completeness of the uniformly local homogeneous pressure Banach space `DotX1Quotient`. -/
public instance instCompleteSpace : CompleteSpace DotX1Quotient := by
  refine Metric.complete_of_cauchySeq_tendsto fun q hq ↦ ?_
  obtain ⟨g, hg⟩ :=
    cauchySeq_tendsto_of_complete (gradₗᵢ.isometry.uniformContinuous.comp_cauchySeq hq)
  choose rep hrep using fun k ↦ mk_surjective (q k)
  have hrep_loc (k : ℕ) : IsInLocalWkp 1 (rep k).1 := (mem_dotX1Submodule_iff.1 (rep k).2).1
  let gFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)
  have hg_meas : AEStronglyMeasurable gFun (volume.restrict channelStrip) := by
    have hfin2 : gFun = fun p ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(g 0).toAEEqFun p, (g 1).toAEEqFun p] := by
      ext p i; fin_cases i <;> rfl
    rw [hfin2]
    exact aestronglyMeasurable_equiv_symm_fin2
      (g 0).toAEEqFun.aestronglyMeasurable (g 1).toAEEqFun.aestronglyMeasurable
  let gAE := AEEqFun.mk gFun hg_meas
  obtain ⟨fLim, hLimOn, hgradLim⟩ := exists_localW1_with_grad_of_tendsto
    isPoincareExhaustion_channelBox
    (f := fun k ↦ (rep k).1) (fun k ↦ isInLocalWkp_toOn (hrep_loc k)) (g := gAE) fun n ↦ by
      let gN := (vecOfUniformLocalL2 g (-(n + 1 : ℝ)) (n + 1 : ℝ)).toLp _
      refine ⟨gN, (vecOfUniformLocalL2 g _ _).coeFn_toLp.trans
        (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _)
          (AEEqFun.coeFn_mk gFun hg_meas).symm), ?_⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd (k : ℕ) :
          ‖W1p.gradient (exhaustionWkp (isInLocalWkp_toOn (hrep_loc k)) n) - gN‖ ≤
          ‖((gradₗᵢ (q k) 0 - g 0).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖ +
          ‖((gradₗᵢ (q k) 1 - g 1).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖ := by
        let s0 : Lp ℝ 2 (volume.restrict
            (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))) :=
          Wkp.value 0 ((gradₗᵢ (q k) 0 - g 0).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))
        let s1 : Lp ℝ 2 (volume.restrict
            (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))) :=
          Wkp.value 0 ((gradₗᵢ (q k) 1 - g 1).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))
        have hs0n :
            ‖s0‖ = ‖((gradₗᵢ (q k) 0 - g 0).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖ := by
          dsimp only [s0]; rw [Wkp.value_zero]
        have hs1n :
            ‖s1‖ = ‖((gradₗᵢ (q k) 1 - g 1).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖ := by
          dsimp only [s1]; rw [Wkp.value_zero]
        rw [← hs0n, ← hs1n, Lp.norm_def, Lp.norm_def, Lp.norm_def]
        have hsum_add : eLpNorm (fun p ↦ ‖(s0 : _ → ℝ) p‖ + ‖(s1 : _ → ℝ) p‖) 2
            (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) ≤
            eLpNorm s0 2 (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) +
            eLpNorm s1 2 (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) := by
          have h1 := eLpNorm_add_le
            (f := fun p ↦ ‖(s0 : EuclideanSpace ℝ (Fin 2) → ℝ) p‖)
            (g := fun p ↦ ‖(s1 : EuclideanSpace ℝ (Fin 2) → ℝ) p‖)
            (μ := volume.restrict (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2))))
            one_le_two
          rwa [eLpNorm_norm _ (Lp.aestronglyMeasurable s0),
            eLpNorm_norm _ (Lp.aestronglyMeasurable s1)] at h1
        have hle_e :
            eLpNorm (W1p.gradient (exhaustionWkp (isInLocalWkp_toOn (hrep_loc k)) n) - gN) 2
              (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) ≤
            eLpNorm s0 2 (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) +
            eLpNorm s1 2 (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) := by
          refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_).trans hsum_add
          have hgr0 : (gradₗᵢ (q k) 0).toAEEqFun =ᵐ[volume.restrict channelStrip]
              fun p ↦ (stripLocalGrad (hrep_loc k) p) 0 := by
            rw [← hrep k, gradₗᵢ_mk]
            exact coeFn_dotX1GradLinear (rep k) (hrep_loc k) 0
          have hgr1 : (gradₗᵢ (q k) 1).toAEEqFun =ᵐ[volume.restrict channelStrip]
              fun p ↦ (stripLocalGrad (hrep_loc k) p) 1 := by
            rw [← hrep k, gradₗᵢ_mk]
            exact coeFn_dotX1GradLinear (rep k) (hrep_loc k) 1
          let dN : Lp (EuclideanSpace ℝ (Fin 2)) 2
              (volume.restrict (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))) :=
            W1p.gradient (exhaustionWkp (isInLocalWkp_toOn (hrep_loc k)) n) - gN
          filter_upwards [Lp.coeFn_sub
              (W1p.gradient (exhaustionWkp (isInLocalWkp_toOn (hrep_loc k)) n)) gN,
            (localGrad_ae_exhaustion isOpenExhaustion_channelBox
              (isInLocalWkp_toOn (hrep_loc k)) n).symm,
            (vecOfUniformLocalL2 g (-(n + 1 : ℝ)) (n + 1 : ℝ)).coeFn_toLp,
            ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _) hgr0,
            ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _) hgr1,
            (gradₗᵢ (q k) 0 - g 0).value_slice_ae (-(n + 1 : ℝ)) (n + 1 : ℝ),
            (gradₗᵢ (q k) 1 - g 1).value_slice_ae (-(n + 1 : ℝ)) (n + 1 : ℝ),
            ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _)
              (AEEqFun.coeFn_sub (gradₗᵢ (q k) 0).toAEEqFun (g 0).toAEEqFun),
            ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _)
              (AEEqFun.coeFn_sub (gradₗᵢ (q k) 1).toAEEqFun (g 1).toAEEqFun)]
            with p hs hl hgN hq0 hq1 hv0 hv1 hsub0 hsub1
          change ‖(dN : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p‖ ≤
            ‖‖(s0 : _ → ℝ) p‖ + ‖(s1 : _ → ℝ) p‖‖
          have hs0p : (s0 : _ → ℝ) p = (gradₗᵢ (q k) 0 - g 0).toAEEqFun p := hv0
          have hs1p : (s1 : _ → ℝ) p = (gradₗᵢ (q k) 1 - g 1).toAEEqFun p := hv1
          rw [hs, Pi.sub_apply, hl, hgN,
            Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            hs0p, hs1p, UniformLocalSobolev.toAEEqFun_sub, UniformLocalSobolev.toAEEqFun_sub,
            hsub0, hsub1, Pi.sub_apply, Pi.sub_apply, hq0, hq1]
          have hsq : ‖stripLocalGrad (hrep_loc k) p -
              (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)‖ ^ 2 =
              ‖(stripLocalGrad (hrep_loc k) p) 0 - (g 0).toAEEqFun p‖ ^ 2 +
              ‖(stripLocalGrad (hrep_loc k) p) 1 - (g 1).toAEEqFun p‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
          nlinarith [norm_nonneg (stripLocalGrad (hrep_loc k) p -
            (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (g i).toAEEqFun p)),
            norm_nonneg ((stripLocalGrad (hrep_loc k) p) 0 - (g 0).toAEEqFun p),
            norm_nonneg ((stripLocalGrad (hrep_loc k) p) 1 - (g 1).toAEEqFun p)]
        rw [← ENNReal.toReal_add (Lp.eLpNorm_lt_top s0).ne (Lp.eLpNorm_lt_top s1).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨(Lp.eLpNorm_lt_top s0).ne, (Lp.eLpNorm_lt_top s1).ne⟩) hle_e
      have hzero : Tendsto (fun k ↦
          ‖((gradₗᵢ (q k) 0 - g 0).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖ +
          ‖((gradₗᵢ (q k) 1 - g 1).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖)
          atTop (𝓝 0) := by
        have ht (i : Fin 2) : Tendsto (fun k ↦
            ‖((gradₗᵢ (q k) i - g i).slice (-(n + 1 : ℝ)) (n + 1 : ℝ))‖)
            atTop (𝓝 0) := by
          have hgi : Tendsto (fun k ↦ gradₗᵢ (q k) i - g i) atTop (𝓝 0) :=
            tendsto_sub_nhds_zero_iff.2 ((tendsto_pi_nhds.1 hg) i)
          have ht0 := ((UniformLocalSobolev.sliceL 0 (-(n + 1 : ℝ)) (n + 1 : ℝ)).continuous.norm
            |>.tendsto 0).comp hgi
          simp only [Function.comp_def, map_zero, norm_zero] at ht0
          have hfn : (fun x ↦ ‖UniformLocalSobolev.sliceL 0 (-(n + 1 : ℝ)) (n + 1 : ℝ)
              (gradₗᵢ (q x) i - g i)‖) =
              fun k ↦ ‖(gradₗᵢ (q k) i - g i).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)‖ :=
            funext fun k ↦ congrArg norm (UniformLocalSobolev.sliceL_apply 0 _ _ _)
          rwa [hfn] at ht0
        simpa only [add_zero] using (ht 0).add (ht 1)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hzero
  have hLim : IsInLocalWkp 1 fLim := isInLocalWkp_iff_isInLocalWkpOn_channelBox.2 hLimOn
  have hgradLim' : stripLocalGrad hLim = gAE :=
    (localGrad_congr_ae isOpenExhaustion_channelBox (isInLocalWkp_toOn hLim) hLimOn .rfl).trans
      hgradLim
  have hg_ae (i : Fin 2) :
      (fun p ↦ (stripLocalGrad hLim p) i) =ᵐ[volume.restrict channelStrip] (g i).toAEEqFun := by
    rw [hgradLim']
    filter_upwards [AEEqFun.coeFn_mk gFun hg_meas] with p hp; rw [hp]; rfl
  let rLim : dotX1Submodule := ⟨fLim, hLim, g, hg_ae⟩
  let qLim : DotX1Quotient := mk rLim
  have hqLim_grad : gradₗᵢ qLim = g := by
    ext i
    filter_upwards [coeFn_dotX1GradLinear rLim hLim i, hg_ae i] with p h1 h2
    exact h1.trans h2
  refine ⟨qLim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, ← norm_gradₗᵢ, map_sub, hqLim_grad] using
    tendsto_iff_norm_sub_tendsto_zero.1 hg

end DotX1Quotient

/-- Contractive continuous linear embedding `StripDotH1Quotient →L[ℝ] DotX1Quotient`. -/
public def DotH1Quotient.toDotX1L : StripDotH1Quotient →L[ℝ] DotX1Quotient :=
  have hcomp_mem (q : dotH1Submodule isOpenExhaustion_channelBox) (i : Fin 2) :
      MemLp (fun p ↦ (localGrad isOpenExhaustion_channelBox q.2.choose p) i) 2
        (volume.restrict (channelStrip : Set _)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' q.2.choose_spec
  let toSub : dotH1Submodule isOpenExhaustion_channelBox →ₗ[ℝ] dotX1Submodule :=
    { toFun := fun q ↦
        ⟨q.1, isInLocalWkp_iff_isInLocalWkpOn_channelBox.2 q.2.choose,
          fun i ↦ UniformLocalSobolev.ofWkpL 0 ((hcomp_mem q i).toLp _),
          fun i ↦ by
            rw [UniformLocalSobolev.toAEEqFun_ofWkpL]
            have hv : (Wkp.value 0 ((hcomp_mem q i).toLp _) : _ → ℝ) =
                ((hcomp_mem q i).toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
              rw [Wkp.value_zero]
            have hcongr :
                stripLocalGrad (isInLocalWkp_iff_isInLocalWkpOn_channelBox.2 q.2.choose) =
                  localGrad isOpenExhaustion_channelBox q.2.choose :=
              localGrad_congr_ae isOpenExhaustion_channelBox _ _ .rfl
            have hcomp' : (fun p ↦ (stripLocalGrad
                (isInLocalWkp_iff_isInLocalWkpOn_channelBox.2 q.2.choose) p) i) =ᵐ[
                volume.restrict (channelStrip : Set _)]
                ((hcomp_mem q i).toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
              filter_upwards [(hcomp_mem q i).coeFn_toLp.symm] with p hp
              have hpp : (stripLocalGrad
                    (isInLocalWkp_iff_isInLocalWkpOn_channelBox.2 q.2.choose) : _ → _) p =
                  (localGrad isOpenExhaustion_channelBox q.2.choose : _ → _) p :=
                congrFun (congrArg
                  (fun f : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict channelStrip]
                    EuclideanSpace ℝ (Fin 2) ↦ (f : _ → _)) hcongr) p
              change (stripLocalGrad _ p) i = _; rw [hpp]; exact hp
            exact hcomp'.trans (by rw [hv])⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : constSubmoduleH1 isOpenExhaustion_channelBox ≤
      LinearMap.ker (DotX1Quotient.mk.comp toSub) := fun q hq ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change Submodule.Quotient.mk (toSub q) = (0 : dotX1Submodule ⧸ constSubmoduleX1)
    rw [Submodule.Quotient.mk_eq_zero, mem_constSubmoduleX1_iff]
    exact (mem_constSubmoduleH1_iff isConnectedExhaustion_channelBox q).1 hq
  let liftMap : StripDotH1Quotient →ₗ[ℝ] DotX1Quotient :=
    Submodule.liftQ (constSubmoduleH1 isOpenExhaustion_channelBox) (DotX1Quotient.mk.comp toSub)
      hker
  LinearMap.mkContinuous liftMap 1 fun q ↦ by
    rw [one_mul]
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hleft : DotX1Quotient.gradₗᵢ (liftMap (DotH1Quotient.mk isOpenExhaustion_channelBox r)) =
        dotX1GradLinear (toSub r) := rfl
    have hright : ‖DotH1Quotient.mk isOpenExhaustion_channelBox r‖ =
        ‖dotH1GradLinear isOpenExhaustion_channelBox r‖ := rfl
    have hnormL : ‖liftMap (DotH1Quotient.mk isOpenExhaustion_channelBox r)‖ =
        ‖dotX1GradLinear (toSub r)‖ := by rw [← DotX1Quotient.norm_gradₗᵢ, hleft]
    change ‖liftMap (DotH1Quotient.mk isOpenExhaustion_channelBox r)‖ ≤
      ‖DotH1Quotient.mk isOpenExhaustion_channelBox r‖
    rw [hnormL, hright, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hr_loc : IsInLocalWkp 1 (toSub r).1 := (mem_dotX1Submodule_iff.1 (toSub r).2).1
    have heq : dotX1GradLinear (toSub r) i =
        UniformLocalSobolev.ofWkpL 0 ((hcomp_mem r i).toLp _) := by
      apply UniformLocalSobolev.ext; apply AEEqFun.ext
      have hcongr : stripLocalGrad hr_loc = localGrad isOpenExhaustion_channelBox r.2.choose :=
        localGrad_congr_ae isOpenExhaustion_channelBox _ r.2.choose EventuallyEq.rfl
      have h1' : (fun p ↦ (localGrad isOpenExhaustion_channelBox r.2.choose p) i) =ᵐ[
          volume.restrict channelStrip] (dotX1GradLinear (toSub r) i).toAEEqFun := by
        filter_upwards [(coeFn_dotX1GradLinear (toSub r) hr_loc i).symm] with p hp
        have hpp : (stripLocalGrad hr_loc : _ → _) p =
            (localGrad isOpenExhaustion_channelBox r.2.choose : _ → _) p :=
          congrFun (congrArg
            (fun f : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict channelStrip]
              EuclideanSpace ℝ (Fin 2) ↦ (f : _ → _)) hcongr) p
        rw [← hpp]; exact hp
      have hv : ((UniformLocalSobolev.ofWkpL 0 ((hcomp_mem r i).toLp _)).toAEEqFun : _ → ℝ) =
          ((hcomp_mem r i).toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        rw [UniformLocalSobolev.toAEEqFun_ofWkpL, Wkp.value_zero]
      exact h1'.symm.trans ((hcomp_mem r i).coeFn_toLp.symm.trans (by rw [hv]))
    rw [heq]
    refine (UniformLocalSobolev.norm_ofWkpL_le 0 ((hcomp_mem r i).toLp _)).trans ?_
    change ‖(hcomp_mem r i).toLp _‖ ≤ ‖r.2.choose_spec.toLp _‖
    rw [Lp.norm_toLp, Lp.norm_toLp]
    refine ENNReal.toReal_mono (r.2.choose_spec.eLpNorm_lt_top).ne
      (eLpNorm_mono_ae (hcomp_mem r i).aestronglyMeasurable
        (Eventually.of_forall fun p ↦
          PiLp.norm_apply_le (localGrad isOpenExhaustion_channelBox r.2.choose p) i))

/-- Operator norm of `DotH1Quotient.toDotX1L` is at most `1`. -/
public theorem DotH1Quotient.opNorm_toDotX1L_le : ‖DotH1Quotient.toDotX1L‖ ≤ 1 := by
  simpa only [toDotX1L] using LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `DotH1Quotient.toDotX1L` is norm-nonincreasing. -/
public theorem DotH1Quotient.norm_toDotX1L_le (q : StripDotH1Quotient) :
    ‖DotH1Quotient.toDotX1L q‖ ≤ ‖q‖ :=
  (ContinuousLinearMap.le_opNorm DotH1Quotient.toDotX1L q).trans
    (mul_le_of_le_one_left (norm_nonneg q) DotH1Quotient.opNorm_toDotX1L_le)

end ChannelStripPressure
end PaperLib.Analysis.PDE.ChannelStokes
