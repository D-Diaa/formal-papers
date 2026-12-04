/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.LpStripBounds
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.StripCauchy

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Schwartz-Bergman space on a vertical strip

This module defines the Schwartz-Bergman space `Complex.SchwartzBergmanSpace S` on a vertical
strip `verticalStripSet S = {s : ℂ | s.re ∈ S}` for any subset `S : Set ℝ`: the `ℂ`-vector space
of holomorphic functions `ϕ` on `verticalStripSet S` (extended canonically by `0` outside
`verticalStripSet S`) such that `s ↦ s^N * ϕ s` is bounded on `verticalStripSet (Icc c d)` for
every `N : ℕ` and every compact subinterval `[c, d] ⊆ S`.

## Main declarations

* `Complex.CompactSubinterval S`: compact subintervals `[c, d] ⊆ S`.
* `Complex.SchwartzBergmanSpace S`: the canonical `ℂ`-vector space of holomorphic rapidly decaying
  functions on `verticalStripSet S`.
* `Complex.SchwartzBergmanSpace.stripSupSeminorm`: the defining weighted supremum seminorm family
  `q_{c, d, N}(ϕ) = sup_{s ∈ ℂ_{[c, d]}} ‖s^N * ϕ s‖`, equipping `SchwartzBergmanSpace S` with its
  canonical Hausdorff locally convex topological vector space and uniform space structures.
* `Complex.SchwartzBergmanSpace.stripSupDerivSeminorm` and
  `Complex.SchwartzBergmanSpace.withSeminorms_stripSupDerivSeminorm`: for open `S`, including all
  complex derivatives `‖s^N * ∂_s^k ϕ s‖` generates the exact same locally convex topology.
* `Complex.SchwartzBergmanSpace.mulIdCLM`, `Complex.SchwartzBergmanSpace.derivCLM`,
  `Complex.SchwartzBergmanSpace.iteratedDerivCLM`, and
  `Complex.SchwartzBergmanSpace.verticalSliceCLM`: continuous linear maps of multiplication by `s`,
  complex differentiation, and restriction to a vertical line into `𝓢(ℝ, ℂ)`.
* `Complex.SchwartzBergmanSpace.gaussian` and `Complex.SchwartzBergmanSpace.nontrivial`: explicit
  nonzero Gaussian witness `s ↦ exp(s^2)` on every nonempty strip, plus a negative witness showing
  the constant function `1` fails decay at degree `1`.

All declarations in this module are proved under standard Lean axioms.
-/

@[expose] public section

open Set Topology Filter
open scoped NNReal Real SchwartzMap

namespace Complex

/-! ### Compact subintervals of `S : Set ℝ` -/

/-- A nonempty compact subinterval `[lower, upper]` contained in `S : Set ℝ`. -/
@[ext]
structure CompactSubinterval (S : Set ℝ) where
  /-- Left endpoint of the subinterval. -/
  lower : ℝ
  /-- Right endpoint of the subinterval. -/
  upper : ℝ
  /-- Nonemptiness condition `lower ≤ upper`. -/
  le : lower ≤ upper
  /-- Containment `[lower, upper] ⊆ S`. -/
  subset : Icc lower upper ⊆ S

namespace CompactSubinterval

/-- The degenerate compact subinterval `[a, a] ⊆ S` for `a ∈ S`. -/
def point {S : Set ℝ} {a : ℝ} (ha : a ∈ S) : CompactSubinterval S where
  lower := a
  upper := a
  le := le_rfl
  subset := by
    intro x hx
    have hxa : x = a := le_antisymm hx.2 hx.1
    simpa [hxa] using ha

@[simp, grind =]
theorem point_lower {S : Set ℝ} {a : ℝ} (ha : a ∈ S) : (point ha).lower = a := rfl

@[simp, grind =]
theorem point_upper {S : Set ℝ} {a : ℝ} (ha : a ∈ S) : (point ha).upper = a := rfl

/-- The vertical strip `verticalStripSet (Icc J.lower J.upper)` is nonempty. -/
theorem verticalStrip_nonempty {S : Set ℝ} (J : CompactSubinterval S) :
    (verticalStripSet (Icc J.lower J.upper)).Nonempty :=
  verticalStripSet_nonempty ⟨J.lower, left_mem_Icc.mpr J.le⟩

end CompactSubinterval

/-! ### The Schwartz-Bergman space `SchwartzBergmanSpace S` -/

/-- The **Schwartz-Bergman space** on `verticalStripSet S = {s : ℂ | s.re ∈ S}`: holomorphic
functions on `verticalStripSet S` (extended canonically by `0` outside `verticalStripSet S`) such
that `s ↦ s^N * ϕ s` is bounded on every closed bounded substrip `verticalStripSet (Icc c d)` with
`Icc c d ⊆ S`. -/
structure SchwartzBergmanSpace (S : Set ℝ) where
  /-- Underlying complex-valued function on `ℂ` (zero outside `verticalStripSet S`). -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `verticalStripSet S`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (verticalStripSet S)
  /-- Uniform polynomial decay on every closed bounded substrip `verticalStripSet (Icc c d)`. -/
  decay' : ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * toFun s‖ ≤ M
  /-- Zero extension outside `verticalStripSet S`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z.re ∉ S → toFun z = 0

namespace SchwartzBergmanSpace

variable {S : Set ℝ}

/-- Coercion of `SchwartzBergmanSpace S` to functions `ℂ → ℂ`. -/
instance instFunLike : FunLike (SchwartzBergmanSpace S) ℂ ℂ where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {ϕ ψ : SchwartzBergmanSpace S} (h : ∀ z : ℂ, ϕ z = ψ z) : ϕ = ψ :=
  DFunLike.ext ϕ ψ h

/-- Two elements of `SchwartzBergmanSpace S` agree if they agree on `verticalStripSet S`. -/
theorem ext_on_strip {ϕ ψ : SchwartzBergmanSpace S}
    (h : ∀ z ∈ verticalStripSet S, ϕ z = ψ z) : ϕ = ψ := by
  ext z
  by_cases hz : z.re ∈ S
  · exact h z hz
  · exact (ϕ.eq_zero_of_notMem' hz).trans (ψ.eq_zero_of_notMem' hz).symm

/-- Every `ϕ ∈ SchwartzBergmanSpace S` is holomorphic on `verticalStripSet S`. -/
theorem differentiableOn (ϕ : SchwartzBergmanSpace S) :
    DifferentiableOn ℂ ϕ (verticalStripSet S) :=
  ϕ.differentiableOn'

/-- Every `ϕ ∈ SchwartzBergmanSpace S` satisfies uniform polynomial decay on every compact
substrip `verticalStripSet (Icc c d)` with `Icc c d ⊆ S`. -/
theorem decay (ϕ : SchwartzBergmanSpace S) {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ S) (N : ℕ) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M :=
  ϕ.decay' hcd hsub N

/-- Elements of `SchwartzBergmanSpace S` vanish outside `verticalStripSet S`. -/
theorem map_zero_of_notMem (ϕ : SchwartzBergmanSpace S) {z : ℂ} (hz : z.re ∉ S) : ϕ z = 0 :=
  ϕ.eq_zero_of_notMem' hz

/-- Construct an element of `SchwartzBergmanSpace S` from a holomorphic rapidly decaying function
on `verticalStripSet S`, extending canonically by `0` outside `verticalStripSet S`. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ f (verticalStripSet S))
    (hdecay : ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * f s‖ ≤ M) :
    SchwartzBergmanSpace S where
  toFun := Set.indicator (verticalStripSet S) f
  differentiableOn' := hdiff.congr (fun _ hz ↦ Set.indicator_of_mem hz f)
  decay' c d hcd hsub N := by
    obtain ⟨M, hM⟩ := hdecay hcd hsub N
    refine ⟨M, fun s hs ↦ ?_⟩
    have hsS : s ∈ verticalStripSet S := verticalStripSet_mono hsub hs
    rw [Set.indicator_of_mem hsS]
    exact hM s hs
  eq_zero_of_notMem' z hz := Set.indicator_of_notMem (s := verticalStripSet S) hz f

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ f (verticalStripSet S))
    (hdecay : ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * f s‖ ≤ M)
    {z : ℂ} (hz : z ∈ verticalStripSet S) :
    mkOfDifferentiableOn f hdiff hdecay z = f z :=
  Set.indicator_of_mem (s := verticalStripSet S) hz f

@[simp]
theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ f (verticalStripSet S))
    (hdecay : ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * f s‖ ≤ M)
    {z : ℂ} (hz : z.re ∉ S) :
    mkOfDifferentiableOn f hdiff hdecay z = 0 :=
  Set.indicator_of_notMem (s := verticalStripSet S) hz f

/-! ### Vector space structure -/

/-- Zero element of `SchwartzBergmanSpace S`. -/
instance instZero : Zero (SchwartzBergmanSpace S) where
  zero :=
    { toFun := 0
      differentiableOn' := differentiableOn_const 0
      decay' := fun _ _ _ _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩
      eq_zero_of_notMem' := fun _ _ ↦ rfl }

/-- Default inhabited instance on `SchwartzBergmanSpace S`. -/
instance instInhabited : Inhabited (SchwartzBergmanSpace S) := ⟨0⟩

@[simp]
theorem coe_zero : ((0 : SchwartzBergmanSpace S) : ℂ → ℂ) = 0 := rfl

@[simp]
theorem zero_apply (z : ℂ) : (0 : SchwartzBergmanSpace S) z = 0 := rfl

/-- Pointwise addition on `SchwartzBergmanSpace S`. -/
instance instAdd : Add (SchwartzBergmanSpace S) where
  add ϕ ψ :=
    { toFun := fun z ↦ ϕ z + ψ z
      differentiableOn' := ϕ.differentiableOn.add ψ.differentiableOn
      decay' := fun c d hcd hsub N ↦ by
        obtain ⟨M₁, hM₁⟩ := ϕ.decay hcd hsub N
        obtain ⟨M₂, hM₂⟩ := ψ.decay hcd hsub N
        refine ⟨M₁ + M₂, fun s hs ↦ ?_⟩
        rw [mul_add]
        exact (norm_add_le _ _).trans (add_le_add (hM₁ s hs) (hM₂ s hs))
      eq_zero_of_notMem' := fun z hz ↦ by
        rw [ϕ.map_zero_of_notMem hz, ψ.map_zero_of_notMem hz, add_zero] }

@[simp]
theorem coe_add (ϕ ψ : SchwartzBergmanSpace S) :
    ((ϕ + ψ : SchwartzBergmanSpace S) : ℂ → ℂ) = (ϕ : ℂ → ℂ) + ψ := rfl

@[simp]
theorem add_apply (ϕ ψ : SchwartzBergmanSpace S) (z : ℂ) : (ϕ + ψ) z = ϕ z + ψ z := rfl

/-- Pointwise negation on `SchwartzBergmanSpace S`. -/
instance instNeg : Neg (SchwartzBergmanSpace S) where
  neg ϕ :=
    { toFun := fun z ↦ -ϕ z
      differentiableOn' := ϕ.differentiableOn.neg
      decay' := fun c d hcd hsub N ↦ by
        obtain ⟨M, hM⟩ := ϕ.decay hcd hsub N
        refine ⟨M, fun s hs ↦ ?_⟩
        rw [mul_neg, norm_neg]
        exact hM s hs
      eq_zero_of_notMem' := fun z hz ↦ by rw [ϕ.map_zero_of_notMem hz, neg_zero] }

@[simp]
theorem coe_neg (ϕ : SchwartzBergmanSpace S) :
    ((-ϕ : SchwartzBergmanSpace S) : ℂ → ℂ) = -(ϕ : ℂ → ℂ) := rfl

@[simp]
theorem neg_apply (ϕ : SchwartzBergmanSpace S) (z : ℂ) : (-ϕ) z = -ϕ z := rfl

/-- Pointwise subtraction on `SchwartzBergmanSpace S`. -/
instance instSub : Sub (SchwartzBergmanSpace S) where
  sub ϕ ψ :=
    { toFun := fun z ↦ ϕ z - ψ z
      differentiableOn' := ϕ.differentiableOn.sub ψ.differentiableOn
      decay' := fun c d hcd hsub N ↦ by
        obtain ⟨M₁, hM₁⟩ := ϕ.decay hcd hsub N
        obtain ⟨M₂, hM₂⟩ := ψ.decay hcd hsub N
        refine ⟨M₁ + M₂, fun s hs ↦ ?_⟩
        rw [mul_sub]
        exact (norm_sub_le _ _).trans (add_le_add (hM₁ s hs) (hM₂ s hs))
      eq_zero_of_notMem' := fun z hz ↦ by
        rw [ϕ.map_zero_of_notMem hz, ψ.map_zero_of_notMem hz, sub_zero] }

@[simp]
theorem coe_sub (ϕ ψ : SchwartzBergmanSpace S) :
    ((ϕ - ψ : SchwartzBergmanSpace S) : ℂ → ℂ) = (ϕ : ℂ → ℂ) - ψ := rfl

@[simp]
theorem sub_apply (ϕ ψ : SchwartzBergmanSpace S) (z : ℂ) : (ϕ - ψ) z = ϕ z - ψ z := rfl

/-- Pointwise `ℂ`-scalar multiplication on `SchwartzBergmanSpace S`. -/
instance instSMulComplex : SMul ℂ (SchwartzBergmanSpace S) where
  smul c ϕ :=
    { toFun := fun z ↦ c * ϕ z
      differentiableOn' := DifferentiableOn.const_mul ϕ.differentiableOn c
      decay' := fun a b hab hsub N ↦ by
        obtain ⟨M, hM⟩ := ϕ.decay hab hsub N
        refine ⟨‖c‖ * M, fun s hs ↦ ?_⟩
        calc ‖s ^ N * (c * ϕ s)‖ = ‖c * (s ^ N * ϕ s)‖ := by ring_nf
          _ = ‖c‖ * ‖s ^ N * ϕ s‖ := norm_mul _ _
          _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg c)
      eq_zero_of_notMem' := fun z hz ↦ by rw [ϕ.map_zero_of_notMem hz, mul_zero] }

@[simp]
theorem coe_smul (c : ℂ) (ϕ : SchwartzBergmanSpace S) :
    ((c • ϕ : SchwartzBergmanSpace S) : ℂ → ℂ) = c • (ϕ : ℂ → ℂ) := rfl

@[simp]
theorem smul_apply (c : ℂ) (ϕ : SchwartzBergmanSpace S) (z : ℂ) : (c • ϕ) z = c * ϕ z := rfl

/-- Pointwise `ℝ`-scalar multiplication on `SchwartzBergmanSpace S`. -/
instance instSMulReal : SMul ℝ (SchwartzBergmanSpace S) where
  smul r ϕ := (r : ℂ) • ϕ

@[simp]
theorem smul_real_apply (r : ℝ) (ϕ : SchwartzBergmanSpace S) (z : ℂ) :
    (r • ϕ) z = (r : ℂ) * ϕ z := rfl

/-- Additive commutative group structure on `SchwartzBergmanSpace S`. -/
instance instAddCommGroup : AddCommGroup (SchwartzBergmanSpace S) where
  add_assoc ϕ ψ χ := by ext z; exact add_assoc _ _ _
  zero_add ϕ := by ext z; exact zero_add _
  add_zero ϕ := by ext z; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel ϕ := by ext z; exact neg_add_cancel _
  add_comm ϕ ψ := by ext z; exact add_comm _ _
  sub_eq_add_neg ϕ ψ := by ext z; exact sub_eq_add_neg _ _

/-- `ℂ`-module structure on `SchwartzBergmanSpace S`. -/
instance instModuleComplex : Module ℂ (SchwartzBergmanSpace S) where
  one_smul ϕ := by ext z; simp
  mul_smul a b ϕ := by ext z; simp [mul_assoc]
  smul_zero a := by ext z; simp
  smul_add a ϕ ψ := by ext z; simp [mul_add]
  add_smul a b ϕ := by ext z; simp [add_mul]
  zero_smul ϕ := by ext z; simp

/-- `ℝ`-module structure on `SchwartzBergmanSpace S`. -/
instance instModuleReal : Module ℝ (SchwartzBergmanSpace S) where
  one_smul ϕ := by ext z; simp
  mul_smul a b ϕ := by ext z; simp [mul_assoc]
  smul_zero a := by ext z; simp
  smul_add a ϕ ψ := by ext z; simp
  add_smul a b ϕ := by ext z; simp [add_mul]
  zero_smul ϕ := by ext z; simp

/-- Compatibility of `ℝ`- and `ℂ`-scalar multiplication on `SchwartzBergmanSpace S`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (SchwartzBergmanSpace S) where
  smul_assoc r c ϕ := by ext z; simp [mul_assoc]

/-- Commutativity of `ℝ`- and `ℂ`-scalar multiplication on `SchwartzBergmanSpace S`. -/
instance instSMulCommClass : SMulCommClass ℝ ℂ (SchwartzBergmanSpace S) where
  smul_comm r c ϕ := by ext z; simp [mul_left_comm]

/-! ### Stability of polynomial decay under complex differentiation -/

/-- If `S` is open and `ϕ ∈ SchwartzBergmanSpace S`, then every complex derivative
`iteratedDeriv k ϕ` also satisfies uniform polynomial decay on every compact substrip of `S`. -/
theorem decay_iteratedDeriv (hS : IsOpen S) (ϕ : SchwartzBergmanSpace S) (k N : ℕ)
    {c d : ℝ} (hsub : Icc c d ⊆ S) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M :=
  bdd_pow_mul_iteratedDeriv_of_bdd_pow_mul hS N ϕ.differentiableOn
    (fun a b hsub' ↦ by
      by_cases hab : a ≤ b
      · exact ϕ.decay hab hsub' N
      · exact ⟨0, fun s hs ↦ absurd (hs.1.trans hs.2) hab⟩)
    k hsub

/-! ### Defining strip-supremum seminorms and canonical locally convex topology -/

private theorem bddAbove_strip_pow_norm (ϕ : SchwartzBergmanSpace S) (J : CompactSubinterval S)
    (N : ℕ) : BddAbove ((fun s : ℂ ↦ ‖s ^ N * ϕ s‖) '' verticalStripSet (Icc J.lower J.upper)) := by
  obtain ⟨M, hM⟩ := ϕ.decay J.le J.subset N
  exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩

/-- The weighted strip-supremum seminorm `sup_{s ∈ ℂ_{[J.lower, J.upper]}} ‖s^N * ϕ s‖`. -/
noncomputable def stripSupSeminormAux (S : Set ℝ) (J : CompactSubinterval S) (N : ℕ) :
    Seminorm ℂ (SchwartzBergmanSpace S) where
  toFun ϕ := sSup ((fun s : ℂ ↦ ‖s ^ N * ϕ s‖) '' verticalStripSet (Icc J.lower J.upper))
  map_zero' := by
    have hne : ((fun s : ℂ ↦ ‖s ^ N * (0 : SchwartzBergmanSpace S) s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    refine le_antisymm ?_ ?_
    · exact csSup_le hne (by rintro _ ⟨s, _, rfl⟩; simp)
    · obtain ⟨s, hs⟩ := J.verticalStrip_nonempty
      exact le_csSup_of_le (bddAbove_strip_pow_norm 0 J N) ⟨s, hs, rfl⟩ (by simp)
  add_le' ϕ ψ := by
    have hne : ((fun s : ℂ ↦ ‖s ^ N * (ϕ + ψ) s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [add_apply, mul_add]
    have h1 : ‖s ^ N * ϕ s‖ ≤
        sSup ((fun w : ℂ ↦ ‖w ^ N * ϕ w‖) '' verticalStripSet (Icc J.lower J.upper)) :=
      le_csSup (bddAbove_strip_pow_norm ϕ J N) ⟨s, hs, rfl⟩
    have h2 : ‖s ^ N * ψ s‖ ≤
        sSup ((fun w : ℂ ↦ ‖w ^ N * ψ w‖) '' verticalStripSet (Icc J.lower J.upper)) :=
      le_csSup (bddAbove_strip_pow_norm ψ J N) ⟨s, hs, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  neg' ϕ := by
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by simp⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by simp⟩
  smul' c ϕ := by
    have hne : ((fun s : ℂ ↦ ‖s ^ N * (c • ϕ) s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    have hne' : ((fun s : ℂ ↦ ‖s ^ N * ϕ s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      have heq : ‖s ^ N * (c • ϕ) s‖ = ‖c‖ * ‖s ^ N * ϕ s‖ := by
        rw [smul_apply, ← mul_assoc, mul_comm (s ^ N) c, mul_assoc, norm_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_strip_pow_norm ϕ J N) ⟨s, hs, rfl⟩)
        (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul]
        obtain ⟨s, hs⟩ := J.verticalStrip_nonempty
        exact le_csSup_of_le (bddAbove_strip_pow_norm (0 • ϕ) J N) ⟨s, hs, rfl⟩ (norm_nonneg _)
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hpos]
        refine csSup_le hne' ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        rw [le_div_iff₀' hpos]
        have heq : ‖c‖ * ‖s ^ N * ϕ s‖ = ‖s ^ N * (c • ϕ) s‖ := by
          rw [smul_apply, ← mul_assoc, mul_comm (s ^ N) c, mul_assoc]
          exact (norm_mul c (s ^ N * ϕ s)).symm
        rw [heq]
        exact le_csSup (bddAbove_strip_pow_norm (c • ϕ) J N) ⟨s, hs, rfl⟩

/-- The defining strip-supremum seminorm family on `SchwartzBergmanSpace S`. -/
noncomputable def stripSupSeminorm (S : Set ℝ) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (CompactSubinterval S × ℕ) :=
  fun i ↦ stripSupSeminormAux S i.1 i.2

/-- Definitional unfolding of `stripSupSeminorm`. -/
theorem stripSupSeminorm_def (S : Set ℝ) (i : CompactSubinterval S × ℕ)
    (ϕ : SchwartzBergmanSpace S) :
    stripSupSeminorm S i ϕ =
      sSup ((fun s : ℂ ↦ ‖s ^ i.2 * ϕ s‖) '' verticalStripSet (Icc i.1.lower i.1.upper)) :=
  rfl

/-- The `ℝ`-restriction of `stripSupSeminorm S`. -/
noncomputable def stripSupSeminormReal (S : Set ℝ) :
    SeminormFamily ℝ (SchwartzBergmanSpace S) (CompactSubinterval S × ℕ) :=
  fun i ↦ (stripSupSeminorm S i).restrictScalars ℝ

@[simp, grind =]
theorem stripSupSeminormReal_apply (S : Set ℝ) (i : CompactSubinterval S × ℕ)
    (ϕ : SchwartzBergmanSpace S) :
    stripSupSeminormReal S i ϕ = stripSupSeminorm S i ϕ := rfl

/-- Pointwise evaluation bound by `stripSupSeminorm`. -/
theorem norm_pow_mul_le_stripSupSeminorm (ϕ : SchwartzBergmanSpace S) (J : CompactSubinterval S)
    (N : ℕ) {s : ℂ} (hs : s ∈ verticalStripSet (Icc J.lower J.upper)) :
    ‖s ^ N * ϕ s‖ ≤ stripSupSeminorm S (J, N) ϕ :=
  le_csSup (bddAbove_strip_pow_norm ϕ J N) ⟨s, hs, rfl⟩

/-- Upper bound criterion for `stripSupSeminorm`. -/
theorem stripSupSeminorm_le (ϕ : SchwartzBergmanSpace S) (J : CompactSubinterval S) (N : ℕ)
    {M : ℝ} (hM : ∀ s ∈ verticalStripSet (Icc J.lower J.upper), ‖s ^ N * ϕ s‖ ≤ M) :
    stripSupSeminorm S (J, N) ϕ ≤ M :=
  csSup_le (J.verticalStrip_nonempty.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hM s hs)

/-- The canonical locally convex topology on `SchwartzBergmanSpace S`, generated by
`stripSupSeminorm S`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (SchwartzBergmanSpace S) :=
  (stripSupSeminorm S).moduleFilterBasis.topology'

/-- The topology on `SchwartzBergmanSpace S` is generated by `stripSupSeminorm S`. -/
theorem withSeminorms_stripSupSeminorm (S : Set ℝ) :
    WithSeminorms (stripSupSeminorm S) :=
  ⟨rfl⟩

/-- The topology on `SchwartzBergmanSpace S` is generated by the `ℝ`-restriction of
`stripSupSeminorm S`. -/
theorem withSeminorms_stripSupSeminorm_real (S : Set ℝ) :
    WithSeminorms (stripSupSeminormReal S) := by
  have hC : WithSeminorms (stripSupSeminorm S) := withSeminorms_stripSupSeminorm S
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hC ⊢
  rw [hC]
  rfl

/-- Continuous `ℂ`-scalar multiplication on `SchwartzBergmanSpace S`. -/
instance instContinuousSMul : ContinuousSMul ℂ (SchwartzBergmanSpace S) :=
  (stripSupSeminorm S).moduleFilterBasis.continuousSMul

/-- Continuous `ℝ`-scalar multiplication on `SchwartzBergmanSpace S`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SchwartzBergmanSpace S) := by
  rw [(withSeminorms_stripSupSeminorm_real S).withSeminorms_eq]
  exact (stripSupSeminormReal S).moduleFilterBasis.continuousSMul

/-- Topological additive group structure on `SchwartzBergmanSpace S`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzBergmanSpace S) :=
  (stripSupSeminorm S).addGroupFilterBasis.isTopologicalAddGroup

/-- Canonical uniform space structure induced by `stripSupSeminorm S`. -/
noncomputable instance instUniformSpace : UniformSpace (SchwartzBergmanSpace S) :=
  fast_instance% (stripSupSeminorm S).addGroupFilterBasis.uniformSpace

/-- Uniform additive group structure on `SchwartzBergmanSpace S`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SchwartzBergmanSpace S) :=
  (stripSupSeminorm S).addGroupFilterBasis.isUniformAddGroup

/-- Locally convex space structure on `SchwartzBergmanSpace S`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SchwartzBergmanSpace S) :=
  (withSeminorms_stripSupSeminorm_real S).toLocallyConvexSpace

/-- Pointwise evaluation at `z ∈ verticalStripSet S` is a continuous `ℂ`-linear functional on
`SchwartzBergmanSpace S`. -/
noncomputable def evalCLM (S : Set ℝ) {z : ℂ} (hz : z ∈ verticalStripSet S) :
    SchwartzBergmanSpace S →L[ℂ] ℂ :=
  let L : SchwartzBergmanSpace S →ₗ[ℂ] ℂ :=
    { toFun := fun ϕ ↦ ϕ z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms_stripSupSeminorm S)
        L ⟨{(CompactSubinterval.point hz, 0)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, one_smul, Finset.sup_singleton, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hz_mem : z ∈ verticalStripSet (Icc z.re z.re) := ⟨le_rfl, le_rfl⟩
      simpa [CompactSubinterval.point] using
        norm_pow_mul_le_stripSupSeminorm ϕ (CompactSubinterval.point hz) 0 hz_mem }

@[simp]
theorem evalCLM_apply (S : Set ℝ) {z : ℂ} (hz : z ∈ verticalStripSet S)
    (ϕ : SchwartzBergmanSpace S) : evalCLM S hz ϕ = ϕ z := rfl

/-- Pointwise evaluation at `z ∈ verticalStripSet S` is continuous on `SchwartzBergmanSpace S`. -/
theorem continuous_eval (S : Set ℝ) {z : ℂ} (hz : z ∈ verticalStripSet S) :
    Continuous (fun ϕ : SchwartzBergmanSpace S ↦ ϕ z) :=
  (evalCLM S hz).continuous

/-- `SchwartzBergmanSpace S` is Hausdorff. -/
instance instT2Space : T2Space (SchwartzBergmanSpace S) := by
  refine ⟨fun ϕ ψ hne ↦ ?_⟩
  have hex : ∃ z ∈ verticalStripSet S, ϕ z ≠ ψ z := by
    by_contra! hall
    exact hne (ext_on_strip hall)
  obtain ⟨z, hz, hne_z⟩ := hex
  obtain ⟨u, v, hu, hv, hzu, hzv, huv⟩ := t2_separation hne_z
  have hcont := continuous_eval S hz
  exact ⟨(fun f ↦ f z) ⁻¹' u, (fun f ↦ f z) ⁻¹' v, hu.preimage hcont, hv.preimage hcont,
    hzu, hzv, huv.preimage _⟩

/-! ### Derivative strip-supremum seminorms (open `S`) -/

private theorem bddAbove_strip_pow_iteratedDeriv_norm (hS : IsOpen S) (ϕ : SchwartzBergmanSpace S)
    (J : CompactSubinterval S) (N k : ℕ) :
    BddAbove ((fun s : ℂ ↦ ‖s ^ N * iteratedDeriv k ϕ s‖) ''
      verticalStripSet (Icc J.lower J.upper)) := by
  obtain ⟨M, hM⟩ := decay_iteratedDeriv hS ϕ k N J.subset
  exact ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩

/-- Iterated complex derivatives of an element of `SchwartzBergmanSpace S` are holomorphic on
`verticalStripSet S` when `S` is open. -/
theorem differentiableOn_iteratedDeriv (hS : IsOpen S) (ϕ : SchwartzBergmanSpace S)
    (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k ϕ) (verticalStripSet S) := by
  induction k with
  | zero => simpa using ϕ.differentiableOn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv (isOpen_verticalStripSet hS)

private theorem iteratedDeriv_add_on_strip (hS : IsOpen S) (ϕ ψ : SchwartzBergmanSpace S) (k : ℕ)
    {z : ℂ} (hz : z ∈ verticalStripSet S) :
    iteratedDeriv k (ϕ + ψ : SchwartzBergmanSpace S) z =
      iteratedDeriv k ϕ z + iteratedDeriv k ψ z := by
  have hU : IsOpen (verticalStripSet S) := isOpen_verticalStripSet hS
  have hϕ_ana : AnalyticAt ℂ ϕ z :=
    ϕ.differentiableOn.analyticAt (hU.mem_nhds hz)
  have hψ_ana : AnalyticAt ℂ ψ z :=
    ψ.differentiableOn.analyticAt (hU.mem_nhds hz)
  have hcdϕ : ContDiffAt ℂ k ϕ z := hϕ_ana.contDiffAt.of_le le_top
  have hcdψ : ContDiffAt ℂ k ψ z := hψ_ana.contDiffAt.of_le le_top
  change iteratedDeriv k ((ϕ : ℂ → ℂ) + (ψ : ℂ → ℂ)) z = _
  exact iteratedDeriv_add hcdϕ hcdψ

private theorem iteratedDeriv_neg_on_strip (ϕ : SchwartzBergmanSpace S) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (-ϕ : SchwartzBergmanSpace S) z = -iteratedDeriv k ϕ z := by
  change iteratedDeriv k (fun w ↦ -ϕ w) z = -iteratedDeriv k ϕ z
  exact iteratedDeriv_neg k ϕ z

private theorem iteratedDeriv_smul_on_strip (c : ℂ) (ϕ : SchwartzBergmanSpace S) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (c • ϕ : SchwartzBergmanSpace S) z = c * iteratedDeriv k ϕ z := by
  change iteratedDeriv k (fun w ↦ c • (ϕ : ℂ → ℂ) w) z = c • iteratedDeriv k (ϕ : ℂ → ℂ) z
  exact iteratedDeriv_const_smul_field (f := (ϕ : ℂ → ℂ)) c

/-- The derivative-weighted strip-supremum seminorm
`sup_{s ∈ ℂ_{[J.lower, J.upper]}} ‖s^N * ∂_s^k ϕ s‖` for open `S`. -/
noncomputable def stripSupDerivSeminormAux (hS : IsOpen S) (J : CompactSubinterval S) (N k : ℕ) :
    Seminorm ℂ (SchwartzBergmanSpace S) where
  toFun ϕ :=
    sSup ((fun s : ℂ ↦ ‖s ^ N * iteratedDeriv k ϕ s‖) '' verticalStripSet (Icc J.lower J.upper))
  map_zero' := by
    have hne : ((fun s : ℂ ↦ ‖s ^ N * iteratedDeriv k (0 : SchwartzBergmanSpace S) s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    refine le_antisymm ?_ ?_
    · exact csSup_le hne (by rintro _ ⟨s, _, rfl⟩; simp)
    · obtain ⟨s, hs⟩ := J.verticalStrip_nonempty
      exact le_csSup_of_le (bddAbove_strip_pow_iteratedDeriv_norm hS 0 J N k) ⟨s, hs, rfl⟩
        (norm_nonneg _)
  add_le' ϕ ψ := by
    have hne : ((fun s : ℂ ↦ ‖s ^ N * iteratedDeriv k (ϕ + ψ) s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    have hsS : s ∈ verticalStripSet S := verticalStripSet_mono J.subset hs
    rw [iteratedDeriv_add_on_strip hS ϕ ψ k hsS, mul_add]
    have h1 := le_csSup (bddAbove_strip_pow_iteratedDeriv_norm hS ϕ J N k) ⟨s, hs, rfl⟩
    have h2 := le_csSup (bddAbove_strip_pow_iteratedDeriv_norm hS ψ J N k) ⟨s, hs, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  neg' ϕ := by
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [iteratedDeriv_neg_on_strip, mul_neg, norm_neg]⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [iteratedDeriv_neg_on_strip, mul_neg, norm_neg]⟩
  smul' c ϕ := by
    have hne : ((fun s : ℂ ↦ ‖s ^ N * iteratedDeriv k (c • ϕ) s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    have hne' : ((fun s : ℂ ↦ ‖s ^ N * iteratedDeriv k ϕ s‖) ''
        verticalStripSet (Icc J.lower J.upper)).Nonempty :=
      J.verticalStrip_nonempty.image _
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      have heq : ‖s ^ N * iteratedDeriv k (c • ϕ) s‖ = ‖c‖ * ‖s ^ N * iteratedDeriv k ϕ s‖ := by
        rw [iteratedDeriv_smul_on_strip, ← mul_assoc, mul_comm (s ^ N) c, mul_assoc, norm_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_strip_pow_iteratedDeriv_norm hS ϕ J N k) ⟨s, hs, rfl⟩) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul]
        obtain ⟨s, hs⟩ := J.verticalStrip_nonempty
        exact le_csSup_of_le (bddAbove_strip_pow_iteratedDeriv_norm hS (0 • ϕ) J N k)
          ⟨s, hs, rfl⟩ (norm_nonneg _)
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hpos]
        refine csSup_le hne' ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        rw [le_div_iff₀' hpos]
        have heq : ‖c‖ * ‖s ^ N * iteratedDeriv k ϕ s‖ = ‖s ^ N * iteratedDeriv k (c • ϕ) s‖ := by
          rw [iteratedDeriv_smul_on_strip, ← mul_assoc, mul_comm (s ^ N) c, mul_assoc]
          exact (norm_mul c (s ^ N * iteratedDeriv k ϕ s)).symm
        rw [heq]
        exact le_csSup (bddAbove_strip_pow_iteratedDeriv_norm hS (c • ϕ) J N k) ⟨s, hs, rfl⟩

/-- The derivative-weighted strip-supremum seminorm family on `SchwartzBergmanSpace S`
for open `S`. -/
noncomputable def stripSupDerivSeminorm (hS : IsOpen S) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (CompactSubinterval S × ℕ × ℕ) :=
  fun i ↦ stripSupDerivSeminormAux hS i.1 i.2.1 i.2.2

/-- Pointwise evaluation bound by `stripSupDerivSeminorm`. -/
theorem norm_pow_mul_iteratedDeriv_le_stripSupDerivSeminorm (hS : IsOpen S)
    (ϕ : SchwartzBergmanSpace S) (J : CompactSubinterval S) (N k : ℕ)
    {s : ℂ} (hs : s ∈ verticalStripSet (Icc J.lower J.upper)) :
    ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ stripSupDerivSeminorm hS (J, N, k) ϕ :=
  le_csSup (bddAbove_strip_pow_iteratedDeriv_norm hS ϕ J N k) ⟨s, hs, rfl⟩

/-- Upper bound criterion for `stripSupDerivSeminorm`. -/
theorem stripSupDerivSeminorm_le (hS : IsOpen S) (ϕ : SchwartzBergmanSpace S)
    (J : CompactSubinterval S) (N k : ℕ) {M : ℝ}
    (hM : ∀ s ∈ verticalStripSet (Icc J.lower J.upper), ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M) :
    stripSupDerivSeminorm hS (J, N, k) ϕ ≤ M :=
  csSup_le (J.verticalStrip_nonempty.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hM s hs)

/-- At derivative order `0`, `stripSupDerivSeminorm` agrees with `stripSupSeminorm`. -/
theorem stripSupDerivSeminorm_zero_eq (hS : IsOpen S) (J : CompactSubinterval S) (N : ℕ) :
    stripSupDerivSeminorm hS (J, N, 0) = stripSupSeminorm S (J, N) := by
  ext ϕ
  simp [stripSupDerivSeminorm, stripSupDerivSeminormAux, stripSupSeminorm, stripSupSeminormAux]

/-- Every derivative-weighted strip-supremum seminorm `q_{J, N, k}` is bounded by a finite
supremum of zero-derivative seminorms `q_{J', j}` (`0 ≤ j ≤ N`) on a slightly wider compact
subinterval `J' ⊆ S`. -/
theorem exists_stripSupDerivSeminorm_le (hS : IsOpen S) (J : CompactSubinterval S) (N k : ℕ) :
    ∃ (s : Finset (CompactSubinterval S × ℕ)) (C : ℝ≥0),
      stripSupDerivSeminorm hS (J, N, k) ≤ C • s.sup (stripSupSeminorm S) := by
  classical
  have hcomp : IsCompact (Icc J.lower J.upper) := isCompact_Icc
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hcomp.exists_thickening_subset_open hS J.subset
  set r : ℝ := δ / 4 with hr_eq
  have hr_pos : 0 < r := by positivity
  have hJ'_sub : Icc (J.lower - 2 * r) (J.upper + 2 * r) ⊆ S := by
    intro x hx
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    by_cases hx1 : x < J.lower
    · refine ⟨J.lower, left_mem_Icc.mpr J.le, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1)]
      linarith [hx.1, hr_eq]
    · by_cases hx2 : J.upper < x
      · refine ⟨J.upper, right_mem_Icc.mpr J.le, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx2)]
        linarith [hx.2, hr_eq]
      · exact ⟨x, ⟨not_lt.mp hx1, not_lt.mp hx2⟩, by simp [hδ_pos]⟩
  let J' : CompactSubinterval S :=
    ⟨J.lower - 2 * r, J.upper + 2 * r, by linarith [J.le], hJ'_sub⟩
  let idx : Finset (CompactSubinterval S × ℕ) := (Finset.range (N + 1)).image (fun j ↦ (J', j))
  set Cval : ℝ :=
    ((k.factorial : ℝ) / r ^ k) * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j)
  have hCval_nn : 0 ≤ Cval := by positivity
  let Cnn : ℝ≥0 := ⟨Cval, hCval_nn⟩
  refine ⟨idx, Cnn, fun ϕ ↦ ?_⟩
  set Ssup : ℝ := idx.sup (stripSupSeminorm S) ϕ
  refine stripSupDerivSeminorm_le hS ϕ J N k fun s hs ↦ ?_
  have hIoo_sub : Ioo (J.lower - 2 * r) (J.upper + 2 * r) ⊆ Icc J'.lower J'.upper :=
    Ioo_subset_Icc_self
  have hϕ_diff : DifferentiableOn ℂ ϕ
      (verticalStripSet (Ioo (J.lower - 2 * r) (J.upper + 2 * r))) :=
    ϕ.differentiableOn.mono (verticalStripSet_mono (hIoo_sub.trans J'.subset))
  have hM : ∀ j ≤ N, ∀ w ∈ verticalStripSet (Ioo (J.lower - 2 * r) (J.upper + 2 * r)),
      ‖w ^ j * ϕ w‖ ≤ Ssup := by
    intro j hj w hw
    have hw' : w ∈ verticalStripSet (Icc J'.lower J'.upper) := verticalStripSet_mono hIoo_sub hw
    have h1 : ‖w ^ j * ϕ w‖ ≤ stripSupSeminorm S (J', j) ϕ :=
      norm_pow_mul_le_stripSupSeminorm ϕ J' j hw'
    have hmem : (J', j) ∈ idx :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    have h2 : stripSupSeminorm S (J', j) ϕ ≤ Ssup :=
      Seminorm.le_def.mp (Finset.le_sup (f := stripSupSeminorm S) hmem) ϕ
    exact h1.trans h2
  have hbound := norm_pow_mul_iteratedDeriv_le_of_bdd_verticalStrip
    (a := J.lower - 2 * r) (c := J.lower) (d := J.upper) (b := J.upper + 2 * r) (r := r) (k := k)
    (M := fun _ ↦ Ssup) hϕ_diff hM hr_pos (by linarith) (by linarith) hs
  have hsum : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * Ssup) =
      (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j)) * Ssup :=
    (Finset.sum_mul _ _ _).symm
  calc ‖s ^ N * iteratedDeriv k ϕ s‖
      ≤ ((k.factorial : ℝ) / r ^ k) *
          ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * Ssup := hbound
    _ = Cval * Ssup := by rw [hsum, mul_assoc]
    _ = (Cnn • idx.sup (stripSupSeminorm S)) ϕ := rfl

/-- For open `S`, the derivative-weighted seminorm family `stripSupDerivSeminorm hS` generates the
canonical topology on `SchwartzBergmanSpace S`. -/
theorem withSeminorms_stripSupDerivSeminorm (hS : IsOpen S) :
    WithSeminorms (stripSupDerivSeminorm hS) := by
  refine (withSeminorms_stripSupSeminorm S).congr ?_ ?_
  · rintro ⟨J, N, k⟩
    exact exists_stripSupDerivSeminorm_le hS J N k
  · rintro ⟨J, N⟩
    refine ⟨{(J, N, 0)}, 1, ?_⟩
    simp [stripSupDerivSeminorm_zero_eq]

/-! ### Continuous linear operators on `SchwartzBergmanSpace S` -/

/-- Multiplication by the coordinate function `s ↦ s` as a continuous `ℂ`-linear endomorphism of
`SchwartzBergmanSpace S`. -/
noncomputable def mulIdCLM (S : Set ℝ) :
    SchwartzBergmanSpace S →L[ℂ] SchwartzBergmanSpace S :=
  let L : SchwartzBergmanSpace S →ₗ[ℂ] SchwartzBergmanSpace S :=
    { toFun := fun ϕ ↦
        { toFun := fun s ↦ s * ϕ s
          differentiableOn' := DifferentiableOn.mul differentiableOn_id ϕ.differentiableOn
          decay' := fun c d hcd hsub N ↦ by
            obtain ⟨M, hM⟩ := ϕ.decay hcd hsub (N + 1)
            refine ⟨M, fun s hs ↦ ?_⟩
            have heq : s ^ N * (s * ϕ s) = s ^ (N + 1) * ϕ s := by rw [pow_succ]; ring
            rw [heq]
            exact hM s hs
          eq_zero_of_notMem' := fun z hz ↦ by rw [ϕ.map_zero_of_notMem hz, mul_zero] }
      map_add' := fun ϕ ψ ↦ by ext z; exact mul_add z (ϕ z) (ψ z)
      map_smul' := fun c ϕ ↦ by ext z; exact mul_left_comm z c (ϕ z) }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_stripSupSeminorm S)
        (withSeminorms_stripSupSeminorm S) L ?_
      rintro ⟨J, N⟩
      refine ⟨{(J, N + 1)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton]
      refine stripSupSeminorm_le (L ϕ) J N fun s hs ↦ ?_
      have heq : s ^ N * (s * ϕ s) = s ^ (N + 1) * ϕ s := by rw [pow_succ]; ring
      change ‖s ^ N * (s * ϕ s)‖ ≤ _
      rw [heq]
      exact norm_pow_mul_le_stripSupSeminorm ϕ J (N + 1) hs }

@[simp]
theorem mulIdCLM_apply (S : Set ℝ) (ϕ : SchwartzBergmanSpace S) (z : ℂ) :
    mulIdCLM S ϕ z = z * ϕ z := rfl

/-- Complex differentiation `ϕ ↦ ∂_s^k ϕ` (extended by `0` outside `verticalStripSet S`) as a
continuous `ℂ`-linear endomorphism of `SchwartzBergmanSpace S` for open `S`. -/
noncomputable def iteratedDerivCLM (hS : IsOpen S) (k : ℕ) :
    SchwartzBergmanSpace S →L[ℂ] SchwartzBergmanSpace S :=
  let L : SchwartzBergmanSpace S →ₗ[ℂ] SchwartzBergmanSpace S :=
    { toFun := fun ϕ ↦
        mkOfDifferentiableOn (iteratedDeriv k ϕ)
          (differentiableOn_iteratedDeriv hS ϕ k)
          (fun c d _ hsub N ↦ decay_iteratedDeriv hS ϕ k N hsub)
      map_add' := fun ϕ ψ ↦ by
        refine ext_on_strip fun z hz ↦ ?_
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ hz, add_apply]
        exact iteratedDeriv_add_on_strip hS ϕ ψ k hz
      map_smul' := fun c ϕ ↦ by
        refine ext_on_strip fun z hz ↦ ?_
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ hz, RingHom.id_apply, smul_apply]
        exact iteratedDeriv_smul_on_strip c ϕ k z }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_stripSupDerivSeminorm hS)
        (withSeminorms_stripSupSeminorm S) L ?_
      rintro ⟨J, N⟩
      refine ⟨{(J, N, k)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton]
      refine stripSupSeminorm_le (L ϕ) J N fun s hs ↦ ?_
      have hsS : s ∈ verticalStripSet S := verticalStripSet_mono J.subset hs
      change ‖s ^ N * mkOfDifferentiableOn (iteratedDeriv k ϕ)
        (differentiableOn_iteratedDeriv hS ϕ k)
        (fun c d _ hsub N ↦ decay_iteratedDeriv hS ϕ k N hsub) s‖ ≤ _
      rw [mkOfDifferentiableOn_apply_of_mem _ _ hsS]
      exact norm_pow_mul_iteratedDeriv_le_stripSupDerivSeminorm hS ϕ J N k hs }

@[simp]
theorem iteratedDerivCLM_apply_of_mem (hS : IsOpen S) (k : ℕ) (ϕ : SchwartzBergmanSpace S)
    {z : ℂ} (hz : z ∈ verticalStripSet S) :
    iteratedDerivCLM hS k ϕ z = iteratedDeriv k ϕ z :=
  mkOfDifferentiableOn_apply_of_mem (differentiableOn_iteratedDeriv hS ϕ k)
    (fun _ _ _ hsub N ↦ decay_iteratedDeriv hS ϕ k N hsub) hz

@[simp]
theorem iteratedDerivCLM_apply_of_notMem (hS : IsOpen S) (k : ℕ) (ϕ : SchwartzBergmanSpace S)
    {z : ℂ} (hz : z.re ∉ S) :
    iteratedDerivCLM hS k ϕ z = 0 :=
  (iteratedDerivCLM hS k ϕ).map_zero_of_notMem hz

/-- First complex derivative `ϕ ↦ deriv ϕ` as a continuous `ℂ`-linear endomorphism of
`SchwartzBergmanSpace S` for open `S`. -/
noncomputable def derivCLM (hS : IsOpen S) :
    SchwartzBergmanSpace S →L[ℂ] SchwartzBergmanSpace S :=
  iteratedDerivCLM hS 1

@[simp]
theorem derivCLM_apply_of_mem (hS : IsOpen S) (ϕ : SchwartzBergmanSpace S)
    {z : ℂ} (hz : z ∈ verticalStripSet S) :
    derivCLM hS ϕ z = deriv ϕ z := by
  simp [derivCLM, iteratedDerivCLM_apply_of_mem hS 1 ϕ hz]

@[simp]
theorem derivCLM_apply_of_notMem (hS : IsOpen S) (ϕ : SchwartzBergmanSpace S)
    {z : ℂ} (hz : z.re ∉ S) :
    derivCLM hS ϕ z = 0 :=
  (derivCLM hS ϕ).map_zero_of_notMem hz

/-! ### Restriction to a vertical line into `𝓢(ℝ, ℂ)` -/

/-- Restriction of `ϕ ∈ SchwartzBergmanSpace S` to the vertical line `t ↦ ϕ (σ + i t)` as a
Schwartz function in `𝓢(ℝ, ℂ)`, for open `S` and `σ ∈ S`. -/
noncomputable def verticalSlice (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S)
    (ϕ : SchwartzBergmanSpace S) : 𝓢(ℝ, ℂ) where
  toFun := fun t : ℝ ↦ ϕ ((σ : ℂ) + (t : ℂ) * Complex.I)
  smooth' := contDiff_verticalSlice hS ϕ.differentiableOn hσ
  decay' k n := by
    refine ⟨stripSupDerivSeminorm hS (CompactSubinterval.point hσ, k, n) ϕ, fun t ↦ ?_⟩
    rw [norm_iteratedFDeriv_verticalSlice hS ϕ.differentiableOn hσ n t]
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs : s ∈ verticalStripSet (Icc σ σ) := by simp [s]
    have ht_le : ‖t‖ ≤ ‖s‖ := by
      have him : s.im = t := by simp [s]
      rw [Real.norm_eq_abs, ← him]
      exact Complex.abs_im_le_norm s
    calc ‖t‖ ^ k * ‖iteratedDeriv n ϕ s‖
        ≤ ‖s‖ ^ k * ‖iteratedDeriv n ϕ s‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) ht_le k) (norm_nonneg _)
      _ = ‖s ^ k * iteratedDeriv n ϕ s‖ := by rw [norm_mul, norm_pow]
      _ ≤ stripSupDerivSeminorm hS (CompactSubinterval.point hσ, k, n) ϕ :=
          norm_pow_mul_iteratedDeriv_le_stripSupDerivSeminorm hS ϕ
            (CompactSubinterval.point hσ) k n hs

@[simp]
theorem verticalSlice_apply (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S)
    (ϕ : SchwartzBergmanSpace S) (t : ℝ) :
    verticalSlice hS hσ ϕ t = ϕ ((σ : ℂ) + (t : ℂ) * Complex.I) := rfl

/-- Each Schwartz seminorm of `verticalSlice hS hσ ϕ` is bounded with constant `1` by the
corresponding derivative-weighted strip seminorm on the line `Re(s) = σ`. -/
theorem schwartz_seminorm_verticalSlice_le (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S)
    (k n : ℕ) (ϕ : SchwartzBergmanSpace S) :
    SchwartzMap.seminorm ℂ k n (verticalSlice hS hσ ϕ) ≤
      stripSupDerivSeminorm hS (CompactSubinterval.point hσ, k, n) ϕ := by
  refine SchwartzMap.seminorm_le_bound ℂ k n (verticalSlice hS hσ ϕ) (apply_nonneg _ ϕ) fun t ↦ ?_
  change ‖t‖ ^ k * ‖iteratedFDeriv ℝ n (fun u : ℝ ↦ ϕ ((σ : ℂ) + (u : ℂ) * Complex.I)) t‖ ≤ _
  rw [norm_iteratedFDeriv_verticalSlice hS ϕ.differentiableOn hσ n t]
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : s ∈ verticalStripSet (Icc σ σ) := by simp [s]
  have ht_le : ‖t‖ ≤ ‖s‖ := by
    have him : s.im = t := by simp [s]
    rw [Real.norm_eq_abs, ← him]
    exact Complex.abs_im_le_norm s
  calc ‖t‖ ^ k * ‖iteratedDeriv n ϕ s‖
      ≤ ‖s‖ ^ k * ‖iteratedDeriv n ϕ s‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) ht_le k) (norm_nonneg _)
    _ = ‖s ^ k * iteratedDeriv n ϕ s‖ := by rw [norm_mul, norm_pow]
    _ ≤ stripSupDerivSeminorm hS (CompactSubinterval.point hσ, k, n) ϕ :=
        norm_pow_mul_iteratedDeriv_le_stripSupDerivSeminorm hS ϕ
          (CompactSubinterval.point hσ) k n hs

/-- Vertical-line restriction `ϕ ↦ (t ↦ ϕ (σ + i t))` as a continuous `ℂ`-linear map from
`SchwartzBergmanSpace S` into `𝓢(ℝ, ℂ)`. -/
noncomputable def verticalSliceCLM (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S) :
    SchwartzBergmanSpace S →L[ℂ] 𝓢(ℝ, ℂ) :=
  let L : SchwartzBergmanSpace S →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := verticalSlice hS hσ
      map_add' := fun ϕ ψ ↦ by ext t; exact add_apply ϕ ψ _
      map_smul' := fun c ϕ ↦ by ext t; exact smul_apply c ϕ _ }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_stripSupDerivSeminorm hS)
        (schwartz_withSeminorms ℂ ℝ ℂ) L ?_
      rintro ⟨k, n⟩
      refine ⟨{(CompactSubinterval.point hσ, k, n)}, 1, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton]
      exact schwartz_seminorm_verticalSlice_le hS hσ k n ϕ }

@[simp]
theorem verticalSliceCLM_apply (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S)
    (ϕ : SchwartzBergmanSpace S) (t : ℝ) :
    verticalSliceCLM hS hσ ϕ t = ϕ ((σ : ℂ) + (t : ℂ) * Complex.I) := rfl

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- The Gaussian `s ↦ exp(s^2)` (extended by `0` outside `verticalStripSet S`) as an explicit
element of `SchwartzBergmanSpace S`. -/
noncomputable def gaussian (S : Set ℝ) : SchwartzBergmanSpace S :=
  mkOfDifferentiableOn (fun s : ℂ ↦ Complex.exp (s ^ 2))
    (by fun_prop : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (s ^ 2))).differentiableOn
    (fun c d _ _ N ↦ exists_bound_pow_mul_norm_exp_sq c d N)

@[simp]
theorem gaussian_apply_of_mem (S : Set ℝ) {z : ℂ} (hz : z ∈ verticalStripSet S) :
    gaussian S z = Complex.exp (z ^ 2) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem gaussian_apply_of_notMem (S : Set ℝ) {z : ℂ} (hz : z.re ∉ S) :
    gaussian S z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- On every nonempty `S ⊆ ℝ`, `gaussian S` is nonzero. -/
theorem gaussian_ne_zero {S : Set ℝ} (hS : S.Nonempty) : gaussian S ≠ 0 := by
  obtain ⟨σ, hσ⟩ := hS
  intro hzero
  have hmem : (σ : ℂ) ∈ verticalStripSet S := by simpa using hσ
  have heval := congrArg (fun ϕ : SchwartzBergmanSpace S ↦ ϕ (σ : ℂ)) hzero
  simp only [gaussian_apply_of_mem S hmem, zero_apply] at heval
  exact Complex.exp_ne_zero _ heval

/-- For every nonempty `S ⊆ ℝ`, `SchwartzBergmanSpace S` is nontrivial. -/
theorem nontrivial {S : Set ℝ} (hS : S.Nonempty) : Nontrivial (SchwartzBergmanSpace S) :=
  ⟨⟨gaussian S, 0, gaussian_ne_zero hS⟩⟩

/-- Sharpness witness: on any nonempty `S ⊆ ℝ`, the constant holomorphic function `1` fails the
weighted polynomial decay condition already at degree `N = 1`. -/
theorem not_exists_bound_pow_mul_one {S : Set ℝ} (hS : S.Nonempty) :
    ¬ (∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * (1 : ℂ)‖ ≤ M) := by
  intro hall
  obtain ⟨σ, hσ⟩ := hS
  have hsub : Icc σ σ ⊆ S := by
    intro x hx
    have hEq : x = σ := le_antisymm hx.2 hx.1
    simpa [hEq] using hσ
  obtain ⟨M, hM⟩ := hall le_rfl hsub 1
  set y : ℝ := max 0 M + 1
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hs : s ∈ verticalStripSet (Icc σ σ) := by simp [s]
  have hle := hM s hs
  have hy_le : y ≤ ‖s‖ := by
    have him : s.im = y := by simp [s]
    have hnn : 0 ≤ y := by positivity
    rw [← abs_of_nonneg hnn, ← him]
    exact Complex.abs_im_le_norm s
  simp only [pow_one, mul_one] at hle
  have : M < y := by
    have := le_max_right (0 : ℝ) M
    linarith
  linarith

end SchwartzBergmanSpace

end Complex
