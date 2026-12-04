module

public import PaperLib.Order.Filter.HardyField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Logarithmico-Exponential Germs and Iterated-Logarithm Monomials

This module develops Hardy's class `𝕃` of logarithmico-exponential function germs at `+∞` and the
multiplicative group `𝔏` of iterated-logarithm monomials inside `Filter.Germ (atTop : Filter ℝ) ℝ`,
built on the eventually smooth germ subring `𝒞^{<∞}` and germ derivation `germDeriv` from
`PaperLib.Order.Filter.HardyField`.

## Main declarations

* `Filter.Germ.IsEventuallyPos`, `Filter.Germ.IsEventuallyNeZero`: eventual positivity and
  nonvanishing predicates on germs at `+∞`.
* `Filter.Germ.germExp`, `Filter.Germ.germLog`, `Filter.Germ.germId`: exponential, logarithmic,
  and identity operations on real germs at `+∞`, with smoothness and germ-derivation formulas.
* `Filter.Germ.IsLogExpGerm`, `Filter.Germ.logExpSubring`, `Filter.Germ.logExpGerm`,
  `Filter.Germ.logExpPosGerm`: Hardy's class `𝕃` of logarithmico-exponential germs and its positive
  cone `𝕃_{>0}`, together with closure under `eventuallySmoothSubring`, `germDeriv`, real powers,
  composition with germs tending to `+∞`, and iterated logarithms and exponentials.
* `Filter.Germ.iterLogMonomialGerm`, `Filter.Germ.IsIterLogMonomial`, `Filter.Germ.iterLogGroup`:
  the multiplicative group `𝔏 ⊆ 𝕃_{>0}` of monic iterated-logarithm monomials
  `∏ i : Fin n, (log^[i] x) ^ a_i`, closed under `1`, multiplication, inversion, division, and
  real powers, together with non-vacuity, non-constant sharpness (`2 ∉ 𝔏`), and strict-inclusion
  witnesses.

## Axioms

This module uses only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology

namespace Filter.Germ

/-! ### Eventual Positivity, Nonvanishing, and Germ-Level Operations -/

/-- Eventual positivity of a real germ at `+∞`: its representatives are strictly positive
eventually along `atTop`. -/
def IsEventuallyPos (g : Germ (α := ℝ) atTop ℝ) : Prop :=
  g.liftOn (fun f ↦ ∀ᶠ x in atTop, 0 < f x) fun _ _ hfg ↦
    propext (eventually_congr (hfg.mono fun _ h ↦ by rw [h]))

/-- Definitional unfolding of `IsEventuallyPos` via `Germ.liftOn`. -/
theorem isEventuallyPos_def (g : Germ (α := ℝ) atTop ℝ) :
    IsEventuallyPos g =
      g.liftOn (fun f ↦ ∀ᶠ x in atTop, 0 < f x) fun _ _ hfg ↦
        propext (eventually_congr (hfg.mono fun _ h ↦ by rw [h])) := by
  rfl

/-- A coerced function `↑f` satisfies `IsEventuallyPos` if and only if `∀ᶠ x in atTop, 0 < f x`. -/
@[simp, grind =]
theorem isEventuallyPos_coe {f : ℝ → ℝ} :
    IsEventuallyPos (f : Germ (α := ℝ) atTop ℝ) ↔ ∀ᶠ x in atTop, 0 < f x :=
  Iff.rfl

/-- A germ `g` satisfies `IsEventuallyPos` if and only if it has an eventually positive
representative. -/
theorem isEventuallyPos_iff {g : Germ (α := ℝ) atTop ℝ} :
    IsEventuallyPos g ↔ ∃ f : ℝ → ℝ, g = ↑f ∧ ∀ᶠ x in atTop, 0 < f x := by
  induction g using Germ.inductionOn with
  | h f =>
    exact ⟨fun hf ↦ ⟨f, rfl, hf⟩, fun ⟨h, hfh, hh⟩ ↦
      hh.congr ((Germ.coe_eq.mp hfh.symm).mono fun _ hx ↦ by rw [hx])⟩

/-- A constant germ `↑c` is eventually positive if and only if `0 < c`. -/
@[simp]
theorem isEventuallyPos_const_iff {c : ℝ} :
    IsEventuallyPos (↑c : Germ (α := ℝ) atTop ℝ) ↔ 0 < c := by
  have h : (↑c : Germ (α := ℝ) atTop ℝ) = ↑(fun _ : ℝ ↦ c) := rfl
  rw [h, isEventuallyPos_coe]
  exact eventually_const

/-- The unit germ `1` is eventually positive. -/
@[simp]
theorem isEventuallyPos_one : IsEventuallyPos (1 : Germ (α := ℝ) atTop ℝ) :=
  isEventuallyPos_const_iff.mpr zero_lt_one

/-- Eventual nonvanishing of a real germ at `+∞`: its representatives are nonzero eventually along
`atTop`. -/
def IsEventuallyNeZero (g : Germ (α := ℝ) atTop ℝ) : Prop :=
  g.liftOn (fun f ↦ ∀ᶠ x in atTop, f x ≠ 0) fun _ _ hfg ↦
    propext (eventually_congr (hfg.mono fun _ h ↦ by rw [h]))

/-- Definitional unfolding of `IsEventuallyNeZero` via `Germ.liftOn`. -/
theorem isEventuallyNeZero_def (g : Germ (α := ℝ) atTop ℝ) :
    IsEventuallyNeZero g =
      g.liftOn (fun f ↦ ∀ᶠ x in atTop, f x ≠ 0) fun _ _ hfg ↦
        propext (eventually_congr (hfg.mono fun _ h ↦ by rw [h])) := by
  rfl

/-- A coerced function `↑f` satisfies `IsEventuallyNeZero` if and only if
`∀ᶠ x in atTop, f x ≠ 0`. -/
@[simp, grind =]
theorem isEventuallyNeZero_coe {f : ℝ → ℝ} :
    IsEventuallyNeZero (f : Germ (α := ℝ) atTop ℝ) ↔ ∀ᶠ x in atTop, f x ≠ 0 :=
  Iff.rfl

/-- A germ `g` satisfies `IsEventuallyNeZero` if and only if it has an eventually nonzero
representative. -/
theorem isEventuallyNeZero_iff {g : Germ (α := ℝ) atTop ℝ} :
    IsEventuallyNeZero g ↔ ∃ f : ℝ → ℝ, g = ↑f ∧ ∀ᶠ x in atTop, f x ≠ 0 := by
  induction g using Germ.inductionOn with
  | h f =>
    exact ⟨fun hf ↦ ⟨f, rfl, hf⟩, fun ⟨h, hfh, hh⟩ ↦
      hh.congr ((Germ.coe_eq.mp hfh.symm).mono fun _ hx ↦ by rw [hx])⟩

/-- A constant germ `↑c` is eventually nonzero if and only if `c ≠ 0`. -/
@[simp]
theorem isEventuallyNeZero_const_iff {c : ℝ} :
    IsEventuallyNeZero (↑c : Germ (α := ℝ) atTop ℝ) ↔ c ≠ 0 := by
  have h : (↑c : Germ (α := ℝ) atTop ℝ) = ↑(fun _ : ℝ ↦ c) := rfl
  rw [h, isEventuallyNeZero_coe]
  exact eventually_const

/-- Eventual positivity implies eventual nonvanishing. -/
theorem IsEventuallyPos.isEventuallyNeZero {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) : IsEventuallyNeZero f := by
  induction f using Germ.inductionOn with
  | h f => exact hf.mono fun _ hx ↦ hx.ne'

/-- Products of eventually positive germs are eventually positive. -/
theorem IsEventuallyPos.mul {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (hg : IsEventuallyPos g) : IsEventuallyPos (f * g) := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_mul]
    exact (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ mul_pos h1 h2

/-- Sums of eventually positive germs are eventually positive. -/
theorem IsEventuallyPos.add {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (hg : IsEventuallyPos g) : IsEventuallyPos (f + g) := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add]
    exact (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ add_pos h1 h2

/-- The multiplicative inverse of an eventually positive germ is eventually positive. -/
theorem IsEventuallyPos.inv {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) : IsEventuallyPos f⁻¹ := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_inv]
    exact hf.mono fun _ hx ↦ inv_pos.mpr hx

/-- Quotients of eventually positive germs are eventually positive. -/
theorem IsEventuallyPos.div {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (hg : IsEventuallyPos g) : IsEventuallyPos (f / g) := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_div]
    exact (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ div_pos h1 h2

/-- Any germ tending to `+∞` is eventually positive. -/
theorem IsEventuallyPos.of_tendsto_atTop {f : Germ (α := ℝ) atTop ℝ}
    (hf : f.Tendsto atTop) : IsEventuallyPos f := by
  induction f using Germ.inductionOn with
  | h f => exact (Germ.coe_tendsto.mp hf).eventually (eventually_gt_atTop 0)

/-- An eventually nonzero germ cancels its inverse on the right. -/
theorem IsEventuallyNeZero.mul_inv_cancel {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyNeZero f) : f * f⁻¹ = 1 := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_inv, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (hf.mono fun _ hx ↦ mul_inv_cancel₀ hx)

/-- An eventually nonzero germ cancels its inverse on the left. -/
theorem IsEventuallyNeZero.inv_mul_cancel {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyNeZero f) : f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact hf.mul_inv_cancel

/-- The inverse of an eventually nonzero germ is eventually nonzero. -/
theorem IsEventuallyNeZero.inv {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyNeZero f) : IsEventuallyNeZero f⁻¹ := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_inv]
    exact hf.mono fun _ hx ↦ inv_ne_zero hx

/-- Products of eventually nonzero germs are eventually nonzero. -/
theorem IsEventuallyNeZero.mul {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyNeZero f) (hg : IsEventuallyNeZero g) : IsEventuallyNeZero (f * g) := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_mul]
    exact (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ mul_ne_zero h1 h2

/-- Negation preserves eventual nonvanishing. -/
theorem IsEventuallyNeZero.neg {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyNeZero f) : IsEventuallyNeZero (-f) := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_neg]
    exact hf.mono fun _ hx ↦ neg_ne_zero.mpr hx

/-- Germ-level exponential `germExp ([f]) = [exp ∘ f]`. -/
noncomputable def germExp (g : Germ (α := ℝ) atTop ℝ) : Germ (α := ℝ) atTop ℝ :=
  g.map Real.exp

/-- Definitional unfolding of `germExp`. -/
theorem germExp_def (g : Germ (α := ℝ) atTop ℝ) : germExp g = g.map Real.exp := by
  rfl

/-- Evaluating `germExp` on a coerced function `↑f` yields `↑(fun x ↦ Real.exp (f x))`. -/
@[simp, grind =]
theorem germExp_coe (f : ℝ → ℝ) :
    germExp (f : Germ (α := ℝ) atTop ℝ) = ↑(fun x ↦ Real.exp (f x)) := by
  rfl

/-- Evaluating `germExp` on a constant germ `↑c` yields `↑(Real.exp c)`. -/
@[simp]
theorem germExp_const (c : ℝ) :
    germExp (↑c : Germ (α := ℝ) atTop ℝ) = ↑(Real.exp c) := by
  rfl

/-- `germExp 0 = 1`. -/
@[simp]
theorem germExp_zero : germExp 0 = 1 := by
  have h : (0 : Germ (α := ℝ) atTop ℝ) = ↑(0 : ℝ) := rfl
  rw [h, germExp_const, Real.exp_zero]
  rfl

/-- Germ-level natural logarithm `germLog ([f]) = [log ∘ f]`. -/
noncomputable def germLog (g : Germ (α := ℝ) atTop ℝ) : Germ (α := ℝ) atTop ℝ :=
  g.map Real.log

/-- Definitional unfolding of `germLog`. -/
theorem germLog_def (g : Germ (α := ℝ) atTop ℝ) : germLog g = g.map Real.log := by
  rfl

/-- Evaluating `germLog` on a coerced function `↑f` yields `↑(fun x ↦ Real.log (f x))`. -/
@[simp, grind =]
theorem germLog_coe (f : ℝ → ℝ) :
    germLog (f : Germ (α := ℝ) atTop ℝ) = ↑(fun x ↦ Real.log (f x)) := by
  rfl

/-- Evaluating `germLog` on a constant germ `↑c` yields `↑(Real.log c)`. -/
@[simp]
theorem germLog_const (c : ℝ) :
    germLog (↑c : Germ (α := ℝ) atTop ℝ) = ↑(Real.log c) := by
  rfl

/-- `germLog 1 = 0`. -/
@[simp]
theorem germLog_one : germLog 1 = 0 := by
  have h : (1 : Germ (α := ℝ) atTop ℝ) = ↑(1 : ℝ) := rfl
  rw [h, germLog_const, Real.log_one]
  rfl

/-- The identity germ `[id]` in `Germ (atTop : Filter ℝ) ℝ`. -/
def germId : Germ (α := ℝ) atTop ℝ :=
  (id : ℝ → ℝ)

/-- Definitional unfolding of `germId`. -/
theorem germId_def : germId = ((id : ℝ → ℝ) : Germ (α := ℝ) atTop ℝ) := by
  rfl

/-- The identity germ tends to `+∞`. -/
theorem germId_tendsto_atTop : germId.Tendsto atTop :=
  Germ.coe_tendsto.mpr tendsto_id

/-- The identity germ is eventually positive. -/
@[simp]
theorem isEventuallyPos_germId : IsEventuallyPos germId :=
  IsEventuallyPos.of_tendsto_atTop germId_tendsto_atTop

/-- `germExp g` is eventually positive for every germ `g`. -/
@[simp]
theorem isEventuallyPos_germExp (g : Germ (α := ℝ) atTop ℝ) : IsEventuallyPos (germExp g) := by
  induction g using Germ.inductionOn with
  | h f => exact Eventually.of_forall fun x ↦ Real.exp_pos (f x)

/-- `germExp` turns sums into products. -/
theorem germExp_add (f g : Germ (α := ℝ) atTop ℝ) :
    germExp (f + g) = germExp f * germExp g := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add, germExp_coe, germExp_coe, germExp_coe, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Real.exp_add (f x) (g x))

/-- `germExp (-f) = (germExp f)⁻¹`. -/
theorem germExp_neg (f : Germ (α := ℝ) atTop ℝ) : germExp (-f) = (germExp f)⁻¹ := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_neg, germExp_coe, germExp_coe, ← Germ.coe_inv]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Real.exp_neg (f x))

/-- `germExp` turns differences into quotients. -/
theorem germExp_sub (f g : Germ (α := ℝ) atTop ℝ) :
    germExp (f - g) = germExp f / germExp g := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_sub, germExp_coe, germExp_coe, germExp_coe, ← Germ.coe_div]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Real.exp_sub (f x) (g x))

/-- `germLog (germExp f) = f` for every germ `f`. -/
@[simp]
theorem germLog_germExp (f : Germ (α := ℝ) atTop ℝ) : germLog (germExp f) = f := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germExp_coe, germLog_coe]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Real.log_exp (f x))

/-- `germExp (germLog f) = f` whenever `f` is eventually positive. -/
theorem germExp_germLog {f : Germ (α := ℝ) atTop ℝ} (hf : IsEventuallyPos f) :
    germExp (germLog f) = f := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germLog_coe, germExp_coe]
    exact Germ.coe_eq.mpr (hf.mono fun x hx ↦ Real.exp_log hx)

/-- `germLog` turns products of eventually positive germs into sums. -/
theorem germLog_mul {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (hg : IsEventuallyPos g) :
    germLog (f * g) = germLog f + germLog g := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_mul, germLog_coe, germLog_coe, germLog_coe, ← Germ.coe_add]
    exact Germ.coe_eq.mpr ((hf.and hg).mono fun x ⟨h1, h2⟩ ↦ Real.log_mul h1.ne' h2.ne')

/-- `germLog f⁻¹ = -germLog f`. -/
theorem germLog_inv (f : Germ (α := ℝ) atTop ℝ) : germLog f⁻¹ = -germLog f := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_inv, germLog_coe, germLog_coe, ← Germ.coe_neg]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Real.log_inv (f x))

/-- `germLog` turns quotients of eventually positive germs into differences. -/
theorem germLog_div {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (hg : IsEventuallyPos g) :
    germLog (f / g) = germLog f - germLog g := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_div, germLog_coe, germLog_coe, germLog_coe, ← Germ.coe_sub]
    exact Germ.coe_eq.mpr ((hf.and hg).mono fun x ⟨h1, h2⟩ ↦ Real.log_div h1.ne' h2.ne')

/-- For an eventually positive germ `f` and any real exponent `a`, the pointwise real power
`f.map (· ^ a)` agrees with `germExp (↑a * germLog f)`. -/
theorem map_rpow_eq_germExp_mul_germLog {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (a : ℝ) :
    f.map (· ^ a) = germExp ((↑a : Germ (α := ℝ) atTop ℝ) * germLog f) := by
  induction f using Germ.inductionOn with
  | h f =>
    have hc : (↑a : Germ (α := ℝ) atTop ℝ) = ↑(fun _ : ℝ ↦ a) := rfl
    rw [germLog_coe, hc, ← Germ.coe_mul, germExp_coe]
    exact Germ.coe_eq.mpr (hf.mono fun x hx ↦ by
      change (f x) ^ a = Real.exp (a * Real.log (f x))
      rw [Real.rpow_def_of_pos hx, mul_comm])

/-- The identity germ is eventually smooth. -/
theorem germId_mem_eventuallySmoothSubring : germId ∈ eventuallySmoothSubring := by
  rw [germId_def, coe_mem_eventuallySmoothSubring_iff]
  exact fun _ ↦ Eventually.of_forall fun _ ↦ contDiffAt_id

/-- The germ derivative of the identity germ is `1`. -/
@[simp]
theorem germDeriv_germId : germDeriv germId = 1 := by
  rw [germId_def, germDeriv_coe]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ deriv_id x)

/-- If `f ∈ 𝒞^{<∞}` is eventually nonzero, then `f⁻¹ ∈ 𝒞^{<∞}`. -/
theorem inv_mem_eventuallySmoothSubring_of_neZero {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) (hne : IsEventuallyNeZero f) :
    f⁻¹ ∈ eventuallySmoothSubring := by
  induction f using Germ.inductionOn with
  | h f => exact inv_mem_eventuallySmoothSubring hf hne

/-- Derivative of an inverse germ in `𝒞^{<∞}`: for eventually nonzero `f ∈ 𝒞^{<∞}`,
`germDeriv f⁻¹ = -(germDeriv f * f⁻¹ * f⁻¹)`. -/
theorem germDeriv_inv {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) (hne : IsEventuallyNeZero f) :
    germDeriv f⁻¹ = -(germDeriv f * f⁻¹ * f⁻¹) := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_inv, germDeriv_coe, germDeriv_coe, ← Germ.coe_mul, ← Germ.coe_mul,
      ← Germ.coe_neg]
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf, hne] with
      t hdiff hne_t
    have hd : deriv (fun x ↦ (f x)⁻¹) t = -deriv f t / (f t) ^ 2 :=
      (hdiff.hasDerivAt.inv hne_t).deriv
    change deriv (fun x ↦ (f x)⁻¹) t = -(deriv f t * (f t)⁻¹ * (f t)⁻¹)
    rw [hd, sq, div_eq_mul_inv, mul_inv]
    ring

/-- The subring `𝒞^{<∞}` is closed under `germExp`. -/
theorem germExp_mem_eventuallySmoothSubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) : germExp f ∈ eventuallySmoothSubring := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germExp_coe, coe_mem_eventuallySmoothSubring_iff]
    intro k
    exact (hf k).mono fun t ht ↦ Real.contDiff_exp.contDiffAt.comp t ht

/-- The subring `𝒞^{<∞}` is closed under `germLog` on eventually positive germs. -/
theorem germLog_mem_eventuallySmoothSubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) (hpos : IsEventuallyPos f) :
    germLog f ∈ eventuallySmoothSubring := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germLog_coe, coe_mem_eventuallySmoothSubring_iff]
    intro k
    exact ((hf k).and hpos).mono fun t ⟨ht, hpt⟩ ↦
      (Real.contDiffAt_log.mpr hpt.ne').comp t ht

/-- Chain rule for `germExp` on `𝒞^{<∞}`: `germDeriv (germExp f) = germExp f * germDeriv f`. -/
theorem germDeriv_germExp {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) :
    germDeriv (germExp f) = germExp f * germDeriv f := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germExp_coe, germDeriv_coe, germDeriv_coe, ← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf] with t hdiff
    exact deriv_exp hdiff

/-- Chain rule for `germLog` on `𝒞^{<∞}`: for eventually positive `f ∈ 𝒞^{<∞}`,
`germDeriv (germLog f) = germDeriv f * f⁻¹`. -/
theorem germDeriv_germLog {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) (hpos : IsEventuallyPos f) :
    germDeriv (germLog f) = germDeriv f * f⁻¹ := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germLog_coe, germDeriv_coe, germDeriv_coe, ← Germ.coe_inv, ← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf, hpos] with
      t hdiff hpt
    exact ((hdiff.hasDerivAt.log hpt.ne').deriv).trans (div_eq_mul_inv _ _)

/-! ### Hardy's Class `𝕃` of Logarithmico-Exponential Germs -/

/-- Hardy's class `𝕃` of logarithmico-exponential germs at `+∞`, inductively generated from real
constants and the identity germ by ring operations, inversion of eventually nonzero germs,
exponentiation, and logarithms of eventually positive germs. -/
inductive IsLogExpGerm : Germ (α := ℝ) atTop ℝ → Prop where
  | const (c : ℝ) : IsLogExpGerm (↑c : Germ (α := ℝ) atTop ℝ)
  | id : IsLogExpGerm germId
  | add {f g : Germ (α := ℝ) atTop ℝ} :
      IsLogExpGerm f → IsLogExpGerm g → IsLogExpGerm (f + g)
  | neg {f : Germ (α := ℝ) atTop ℝ} :
      IsLogExpGerm f → IsLogExpGerm (-f)
  | mul {f g : Germ (α := ℝ) atTop ℝ} :
      IsLogExpGerm f → IsLogExpGerm g → IsLogExpGerm (f * g)
  | inv {f : Germ (α := ℝ) atTop ℝ} :
      IsLogExpGerm f → IsEventuallyNeZero f → IsLogExpGerm f⁻¹
  | exp {f : Germ (α := ℝ) atTop ℝ} :
      IsLogExpGerm f → IsLogExpGerm (germExp f)
  | log {f : Germ (α := ℝ) atTop ℝ} :
      IsLogExpGerm f → IsEventuallyPos f → IsLogExpGerm (germLog f)

/-- The subring of logarithmico-exponential germs `𝕃 ⊆ Germ (atTop : Filter ℝ) ℝ`. -/
def logExpSubring : Subring (Germ (α := ℝ) atTop ℝ) where
  carrier := {g | IsLogExpGerm g}
  mul_mem' := IsLogExpGerm.mul
  one_mem' := IsLogExpGerm.const 1
  add_mem' := IsLogExpGerm.add
  zero_mem' := IsLogExpGerm.const 0
  neg_mem' := IsLogExpGerm.neg

/-- Membership in `logExpSubring` is equivalent to `IsLogExpGerm`. -/
@[simp, grind =]
theorem mem_logExpSubring_iff {g : Germ (α := ℝ) atTop ℝ} :
    g ∈ logExpSubring ↔ IsLogExpGerm g :=
  Iff.rfl

/-- The set `𝕃` of logarithmico-exponential germs at `+∞`. -/
def logExpGerm : Set (Germ (α := ℝ) atTop ℝ) :=
  {g | IsLogExpGerm g}

/-- Definitional unfolding of `logExpGerm`. -/
theorem logExpGerm_def : logExpGerm = {g | IsLogExpGerm g} := by
  rfl

/-- Membership in `logExpGerm` is equivalent to `IsLogExpGerm`. -/
@[simp, grind =]
theorem mem_logExpGerm_iff {g : Germ (α := ℝ) atTop ℝ} :
    g ∈ logExpGerm ↔ IsLogExpGerm g :=
  Iff.rfl

/-- The positive cone `𝕃_{>0}` of eventually positive logarithmico-exponential germs at `+∞`. -/
def logExpPosGerm : Set (Germ (α := ℝ) atTop ℝ) :=
  {g | IsLogExpGerm g ∧ IsEventuallyPos g}

/-- Definitional unfolding of `logExpPosGerm`. -/
theorem logExpPosGerm_def : logExpPosGerm = {g | IsLogExpGerm g ∧ IsEventuallyPos g} := by
  rfl

/-- Membership in `logExpPosGerm` is equivalent to `IsLogExpGerm g ∧ IsEventuallyPos g`. -/
@[simp, grind =]
theorem mem_logExpPosGerm_iff {g : Germ (α := ℝ) atTop ℝ} :
    g ∈ logExpPosGerm ↔ IsLogExpGerm g ∧ IsEventuallyPos g :=
  Iff.rfl

/-- The zero germ belongs to `𝕃`. -/
theorem IsLogExpGerm.zero : IsLogExpGerm 0 :=
  IsLogExpGerm.const 0

/-- The unit germ belongs to `𝕃`. -/
theorem IsLogExpGerm.one : IsLogExpGerm 1 :=
  IsLogExpGerm.const 1

/-- `𝕃` is closed under subtraction. -/
theorem IsLogExpGerm.sub {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) (hg : IsLogExpGerm g) : IsLogExpGerm (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- `𝕃` is closed under division by eventually nonzero germs. -/
theorem IsLogExpGerm.div {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) (hg : IsLogExpGerm g) (hne : IsEventuallyNeZero g) :
    IsLogExpGerm (f / g) := by
  have hdiv : f / g = f * g⁻¹ := by
    induction f, g using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_div, ← Germ.coe_inv, ← Germ.coe_mul]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ div_eq_mul_inv (f x) (g x))
  rw [hdiv]
  exact hf.mul (hg.inv hne)

/-- `𝕃` is closed under natural-number powers. -/
theorem IsLogExpGerm.npow {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) (n : ℕ) : IsLogExpGerm (f ^ n) :=
  logExpSubring.pow_mem hf n

/-- `𝕃` is closed under finite products. -/
theorem IsLogExpGerm.finset_prod {ι : Type*} (s : Finset ι) {f : ι → Germ (α := ℝ) atTop ℝ}
    (hf : ∀ i ∈ s, IsLogExpGerm (f i)) : IsLogExpGerm (∏ i ∈ s, f i) :=
  logExpSubring.prod_mem hf

/-- `𝕃` is closed under arbitrary real powers of eventually positive germs. -/
theorem IsLogExpGerm.rpow {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) (hpos : IsEventuallyPos f) (a : ℝ) :
    IsLogExpGerm (f.map (· ^ a)) := by
  rw [map_rpow_eq_germExp_mul_germLog hpos a]
  exact ((IsLogExpGerm.const a).mul (hf.log hpos)).exp

private theorem isEventuallyPos_compTendsto' {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyPos f) (hgt : g.Tendsto atTop) :
    IsEventuallyPos (f.compTendsto' g hgt) := by
  induction f, g using Germ.inductionOn₂ with
  | h f g => exact (Germ.coe_tendsto.mp hgt).eventually hf

private theorem isEventuallyNeZero_compTendsto' {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsEventuallyNeZero f) (hgt : g.Tendsto atTop) :
    IsEventuallyNeZero (f.compTendsto' g hgt) := by
  induction f, g using Germ.inductionOn₂ with
  | h f g => exact (Germ.coe_tendsto.mp hgt).eventually hf

/-- `𝕃` is closed under right-composition with any logarithmico-exponential germ tending to `+∞`.
-/
theorem IsLogExpGerm.compTendsto' {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) (hg : IsLogExpGerm g) (hgt : g.Tendsto atTop) :
    IsLogExpGerm (f.compTendsto' g hgt) := by
  induction hf with
  | const c =>
    have h : (↑c : Germ (α := ℝ) atTop ℝ).compTendsto' g hgt = ↑c := by
      induction g using Germ.inductionOn with
      | h g => rfl
    rw [h]
    exact IsLogExpGerm.const c
  | id =>
    have h : germId.compTendsto' g hgt = g := by
      induction g using Germ.inductionOn with
      | h g => rfl
    rw [h]
    exact hg
  | add _ _ ih1 ih2 =>
    have h : ∀ u v : Germ (α := ℝ) atTop ℝ,
        (u + v).compTendsto' g hgt = u.compTendsto' g hgt + v.compTendsto' g hgt := by
      intro u v
      induction u, v, g using Germ.inductionOn₃ with
      | H u v g => rfl
    rw [h]
    exact ih1.add ih2
  | neg _ ih =>
    have h : ∀ u : Germ (α := ℝ) atTop ℝ, (-u).compTendsto' g hgt = -(u.compTendsto' g hgt) := by
      intro u
      induction u, g using Germ.inductionOn₂ with
      | h u g => rfl
    rw [h]
    exact ih.neg
  | mul _ _ ih1 ih2 =>
    have h : ∀ u v : Germ (α := ℝ) atTop ℝ,
        (u * v).compTendsto' g hgt = u.compTendsto' g hgt * v.compTendsto' g hgt := by
      intro u v
      induction u, v, g using Germ.inductionOn₃ with
      | H u v g => rfl
    rw [h]
    exact ih1.mul ih2
  | inv _ hne ih =>
    have h : ∀ u : Germ (α := ℝ) atTop ℝ, u⁻¹.compTendsto' g hgt = (u.compTendsto' g hgt)⁻¹ := by
      intro u
      induction u, g using Germ.inductionOn₂ with
      | h u g => rfl
    rw [h]
    exact ih.inv (isEventuallyNeZero_compTendsto' hne hgt)
  | exp _ ih =>
    have h : ∀ u : Germ (α := ℝ) atTop ℝ,
        (germExp u).compTendsto' g hgt = germExp (u.compTendsto' g hgt) := by
      intro u
      induction u, g using Germ.inductionOn₂ with
      | h u g => rfl
    rw [h]
    exact ih.exp
  | log _ hpos ih =>
    have h : ∀ u : Germ (α := ℝ) atTop ℝ,
        (germLog u).compTendsto' g hgt = germLog (u.compTendsto' g hgt) := by
      intro u
      induction u, g using Germ.inductionOn₂ with
      | h u g => rfl
    rw [h]
    exact ih.log (isEventuallyPos_compTendsto' hpos hgt)

/-- Every logarithmico-exponential germ is eventually `C^∞` (`𝕃 ⊆ 𝒞^{<∞}`). -/
theorem IsLogExpGerm.mem_eventuallySmoothSubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) : f ∈ eventuallySmoothSubring := by
  induction hf with
  | const c => exact const_mem_eventuallySmoothSubring c
  | id => exact germId_mem_eventuallySmoothSubring
  | add _ _ ih1 ih2 => exact eventuallySmoothSubring.add_mem ih1 ih2
  | neg _ ih => exact eventuallySmoothSubring.neg_mem ih
  | mul _ _ ih1 ih2 => exact eventuallySmoothSubring.mul_mem ih1 ih2
  | inv _ hne ih => exact inv_mem_eventuallySmoothSubring_of_neZero ih hne
  | exp _ ih => exact germExp_mem_eventuallySmoothSubring ih
  | log _ hpos ih => exact germLog_mem_eventuallySmoothSubring ih hpos

/-- Inclusion of subrings `logExpSubring ≤ eventuallySmoothSubring`. -/
theorem logExpSubring_le_eventuallySmoothSubring :
    logExpSubring ≤ eventuallySmoothSubring :=
  fun _ hf ↦ hf.mem_eventuallySmoothSubring

/-- `𝕃` is closed under germ differentiation `germDeriv`. -/
theorem IsLogExpGerm.germDeriv_mem {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsLogExpGerm f) : germDeriv f ∈ logExpGerm := by
  induction hf with
  | const c =>
    rw [germDeriv_const]
    exact IsLogExpGerm.zero
  | id =>
    rw [germDeriv_germId]
    exact IsLogExpGerm.one
  | add h1 h2 ih1 ih2 =>
    rw [germDeriv_add h1.mem_eventuallySmoothSubring h2.mem_eventuallySmoothSubring]
    exact ih1.add ih2
  | neg _ ih =>
    rw [germDeriv_neg]
    exact ih.neg
  | mul h1 h2 ih1 ih2 =>
    rw [germDeriv_mul h1.mem_eventuallySmoothSubring h2.mem_eventuallySmoothSubring]
    exact (h1.mul ih2).add (h2.mul ih1)
  | inv h1 hne ih =>
    rw [germDeriv_inv h1.mem_eventuallySmoothSubring hne]
    exact ((ih.mul (h1.inv hne)).mul (h1.inv hne)).neg
  | exp h1 ih =>
    rw [germDeriv_germExp h1.mem_eventuallySmoothSubring]
    exact h1.exp.mul ih
  | log h1 hpos ih =>
    rw [germDeriv_germLog h1.mem_eventuallySmoothSubring hpos]
    exact ih.mul (h1.inv hpos.isEventuallyNeZero)

/-- Every iterated logarithm `log^[n]` tends to `+∞` as `x → +∞`. -/
theorem tendsto_iterLog_atTop (n : ℕ) :
    Tendsto (Nat.iterate Real.log n) atTop atTop := by
  induction n with
  | zero => exact tendsto_id
  | succ n ih =>
    simpa only [Function.iterate_succ'] using Real.tendsto_log_atTop.comp ih

/-- Every iterated logarithm `log^[n]` defines an eventually positive germ at `+∞`. -/
theorem isEventuallyPos_iterLog (n : ℕ) :
    IsEventuallyPos (↑(Nat.iterate Real.log n) : Germ (α := ℝ) atTop ℝ) :=
  IsEventuallyPos.of_tendsto_atTop (Germ.coe_tendsto.mpr (tendsto_iterLog_atTop n))

/-- Every iterated logarithm `log^[n]` belongs to `𝕃`. -/
theorem IsLogExpGerm.iterLog (n : ℕ) :
    IsLogExpGerm (↑(Nat.iterate Real.log n) : Germ (α := ℝ) atTop ℝ) := by
  induction n with
  | zero => exact IsLogExpGerm.id
  | succ n ih =>
    have h : (↑(Nat.iterate Real.log (n + 1)) : Germ (α := ℝ) atTop ℝ) =
        germLog (↑(Nat.iterate Real.log n) : Germ (α := ℝ) atTop ℝ) := by
      rw [germLog_coe]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Function.iterate_succ_apply' Real.log n x)
    rw [h]
    exact ih.log (isEventuallyPos_iterLog n)

/-- Every iterated exponential `exp^[n]` tends to `+∞` as `x → +∞`. -/
theorem tendsto_iterExp_atTop (n : ℕ) :
    Tendsto (Nat.iterate Real.exp n) atTop atTop := by
  induction n with
  | zero => exact tendsto_id
  | succ n ih =>
    simpa only [Function.iterate_succ'] using Real.tendsto_exp_atTop.comp ih

/-- Every iterated exponential `exp^[n]` defines an eventually positive germ at `+∞`. -/
theorem isEventuallyPos_iterExp (n : ℕ) :
    IsEventuallyPos (↑(Nat.iterate Real.exp n) : Germ (α := ℝ) atTop ℝ) :=
  IsEventuallyPos.of_tendsto_atTop (Germ.coe_tendsto.mpr (tendsto_iterExp_atTop n))

/-- Every iterated exponential `exp^[n]` belongs to `𝕃`. -/
theorem IsLogExpGerm.iterExp (n : ℕ) :
    IsLogExpGerm (↑(Nat.iterate Real.exp n) : Germ (α := ℝ) atTop ℝ) := by
  induction n with
  | zero => exact IsLogExpGerm.id
  | succ n ih =>
    have h : (↑(Nat.iterate Real.exp (n + 1)) : Germ (α := ℝ) atTop ℝ) =
        germExp (↑(Nat.iterate Real.exp n) : Germ (α := ℝ) atTop ℝ) := by
      rw [germExp_coe]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ Function.iterate_succ_apply' Real.exp n x)
    rw [h]
    exact ih.exp

/-! ### Multiplicative Group `𝔏` of Iterated-Logarithm Monomials -/

/-- The germ at `+∞` of the monic iterated-logarithm monomial
`x ↦ ∏ i : Fin n, (log^[i] x) ^ (a i)`. -/
noncomputable def iterLogMonomialGerm (n : ℕ) (a : Fin n → ℝ) :
    Germ (α := ℝ) atTop ℝ :=
  (fun x : ℝ ↦ ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) : ℝ → ℝ)

/-- Definitional unfolding of `iterLogMonomialGerm`. -/
theorem iterLogMonomialGerm_def (n : ℕ) (a : Fin n → ℝ) :
    iterLogMonomialGerm n a =
      ((fun x : ℝ ↦ ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i)) :
        Germ (α := ℝ) atTop ℝ) := by
  rfl

/-- Predicate characterizing germs in the multiplicative group `𝔏` of monic
iterated-logarithm monomials. -/
def IsIterLogMonomial (g : Germ (α := ℝ) atTop ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ), g = iterLogMonomialGerm n a

/-- Definitional unfolding of `IsIterLogMonomial`. -/
theorem isIterLogMonomial_def (g : Germ (α := ℝ) atTop ℝ) :
    IsIterLogMonomial g =
      (∃ (n : ℕ) (a : Fin n → ℝ), g = iterLogMonomialGerm n a) := by
  rfl

/-- Equivalence characterizing `IsIterLogMonomial`. -/
theorem isIterLogMonomial_iff {g : Germ (α := ℝ) atTop ℝ} :
    IsIterLogMonomial g ↔
      ∃ (n : ℕ) (a : Fin n → ℝ), g = iterLogMonomialGerm n a :=
  Iff.rfl

/-- The set `𝔏` of monic iterated-logarithm monomial germs at `+∞`. -/
def iterLogGroup : Set (Germ (α := ℝ) atTop ℝ) :=
  {g | IsIterLogMonomial g}

/-- Definitional unfolding of `iterLogGroup`. -/
theorem iterLogGroup_def : iterLogGroup = {g | IsIterLogMonomial g} := by
  rfl

/-- Membership in `iterLogGroup` is equivalent to `IsIterLogMonomial`. -/
@[simp, grind =]
theorem mem_iterLogGroup_iff {g : Germ (α := ℝ) atTop ℝ} :
    g ∈ iterLogGroup ↔ IsIterLogMonomial g :=
  Iff.rfl

private theorem eventually_all_iterLog_pos (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin n, 0 < Nat.iterate Real.log i.1 x :=
  eventually_all.mpr fun i ↦ isEventuallyPos_iterLog i.1

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha0 hs0, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem iterLogMonomialGerm_pad {n m : ℕ} (hnm : n ≤ m) (a : Fin n → ℝ) :
    iterLogMonomialGerm n a =
      iterLogMonomialGerm m (fun i ↦ if h : i.1 < n then a ⟨i.1, h⟩ else 0) := by
  rw [iterLogMonomialGerm_def, iterLogMonomialGerm_def]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  symm
  let e : Fin n ↪ Fin m := ⟨Fin.castLE hnm, Fin.castLE_injective hnm⟩
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [e, i.2]
  · intro i _ hi
    have hge : ¬ i.1 < n := by
      intro hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

private theorem iterLogMonomialGerm_eq_prod (n : ℕ) (a : Fin n → ℝ) :
    iterLogMonomialGerm n a =
      ∏ i : Fin n, (↑(Nat.iterate Real.log i.1) : Germ (α := ℝ) atTop ℝ).map (· ^ (a i)) := by
  rw [iterLogMonomialGerm_def]
  symm
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih]
    have hfactor :
        (↑(Nat.iterate Real.log j.1) : Germ (α := ℝ) atTop ℝ).map (· ^ (a j)) =
          ((fun x : ℝ ↦ (Nat.iterate Real.log j.1 x) ^ (a j)) : Germ (α := ℝ) atTop ℝ) := rfl
    rw [hfactor, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ by
      change (Nat.iterate Real.log j.1 x) ^ (a j) *
          ∏ i ∈ s, (Nat.iterate Real.log i.1 x) ^ (a i) =
        ∏ i ∈ insert j s, (Nat.iterate Real.log i.1 x) ^ (a i)
      rw [Finset.prod_insert hj])

/-- Every iterated-logarithm monomial germ is eventually positive. -/
theorem IsIterLogMonomial.isEventuallyPos {g : Germ (α := ℝ) atTop ℝ}
    (hg : IsIterLogMonomial g) : IsEventuallyPos g := by
  rcases isIterLogMonomial_iff.mp hg with ⟨n, a, rfl⟩
  rw [iterLogMonomialGerm_def, isEventuallyPos_coe]
  exact (eventually_all_iterLog_pos n).mono fun x hx ↦
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (a i)

/-- Every iterated-logarithm monomial germ belongs to `𝕃`. -/
theorem IsIterLogMonomial.isLogExpGerm {g : Germ (α := ℝ) atTop ℝ}
    (hg : IsIterLogMonomial g) : IsLogExpGerm g := by
  rcases isIterLogMonomial_iff.mp hg with ⟨n, a, rfl⟩
  rw [iterLogMonomialGerm_eq_prod]
  exact IsLogExpGerm.finset_prod Finset.univ fun i _ ↦
    (IsLogExpGerm.iterLog i.1).rpow (isEventuallyPos_iterLog i.1) (a i)

/-- The multiplicative group `𝔏` is contained in `𝕃_{>0}`. -/
theorem iterLogGroup_subset_logExpPosGerm : iterLogGroup ⊆ logExpPosGerm :=
  fun _ hg ↦ ⟨hg.isLogExpGerm, hg.isEventuallyPos⟩

/-- The unit germ `1` belongs to `𝔏`. -/
theorem IsIterLogMonomial.one : IsIterLogMonomial 1 := by
  refine isIterLogMonomial_iff.mpr ⟨0, Fin.elim0, ?_⟩
  rw [iterLogMonomialGerm_def]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)

/-- `𝔏` is closed under multiplication. -/
theorem IsIterLogMonomial.mul {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsIterLogMonomial f) (hg : IsIterLogMonomial g) :
    IsIterLogMonomial (f * g) := by
  rcases isIterLogMonomial_iff.mp hf with ⟨n₁, a₁, rfl⟩
  rcases isIterLogMonomial_iff.mp hg with ⟨n₂, a₂, rfl⟩
  let m : ℕ := max n₁ n₂
  let b₁ : Fin m → ℝ := fun i ↦ if h : i.1 < n₁ then a₁ ⟨i.1, h⟩ else 0
  let b₂ : Fin m → ℝ := fun i ↦ if h : i.1 < n₂ then a₂ ⟨i.1, h⟩ else 0
  rw [iterLogMonomialGerm_pad (le_max_left n₁ n₂) a₁,
    iterLogMonomialGerm_pad (le_max_right n₁ n₂) a₂]
  refine isIterLogMonomial_iff.mpr ⟨m, fun i ↦ b₁ i + b₂ i, ?_⟩
  rw [iterLogMonomialGerm_def, iterLogMonomialGerm_def, iterLogMonomialGerm_def, ← Germ.coe_mul]
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_all_iterLog_pos m] with x hx
  change (∏ i : Fin m, (Nat.iterate Real.log i.1 x) ^ b₁ i) *
      (∏ i : Fin m, (Nat.iterate Real.log i.1 x) ^ b₂ i) =
    ∏ i : Fin m, (Nat.iterate Real.log i.1 x) ^ (b₁ i + b₂ i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.rpow_add (hx i) (b₁ i) (b₂ i)).symm

/-- `𝔏` is closed under multiplicative inversion. -/
theorem IsIterLogMonomial.inv {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsIterLogMonomial f) : IsIterLogMonomial f⁻¹ := by
  rcases isIterLogMonomial_iff.mp hf with ⟨n, a, rfl⟩
  refine isIterLogMonomial_iff.mpr ⟨n, fun i ↦ -a i, ?_⟩
  rw [iterLogMonomialGerm_def, iterLogMonomialGerm_def, ← Germ.coe_inv]
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_all_iterLog_pos n] with x hx
  change (∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ a i)⁻¹ =
    ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (-a i)
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.rpow_neg (hx i).le (a i)).symm

/-- `𝔏` is closed under division. -/
theorem IsIterLogMonomial.div {f g : Germ (α := ℝ) atTop ℝ}
    (hf : IsIterLogMonomial f) (hg : IsIterLogMonomial g) : IsIterLogMonomial (f / g) := by
  have hdiv : f / g = f * g⁻¹ := by
    induction f, g using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_div, ← Germ.coe_inv, ← Germ.coe_mul]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ div_eq_mul_inv (f x) (g x))
  rw [hdiv]
  exact hf.mul hg.inv

/-- `𝔏` is closed under arbitrary real powers. -/
theorem IsIterLogMonomial.rpow {f : Germ (α := ℝ) atTop ℝ}
    (hf : IsIterLogMonomial f) (r : ℝ) : IsIterLogMonomial (f.map (· ^ r)) := by
  rcases isIterLogMonomial_iff.mp hf with ⟨n, a, rfl⟩
  refine isIterLogMonomial_iff.mpr ⟨n, fun i ↦ a i * r, ?_⟩
  rw [iterLogMonomialGerm_def, iterLogMonomialGerm_def]
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_all_iterLog_pos n] with x hx
  change (∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ a i) ^ r =
    ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i * r)
  rw [finset_prod_rpow Finset.univ _ r fun i _ ↦ (Real.rpow_pos_of_pos (hx i) (a i)).le]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.rpow_mul (hx i).le (a i) r).symm

/-- For every real exponent `a`, the power germ `x ↦ x ^ a` belongs to `𝔏`. -/
theorem iterLogMonomialGerm_rpow (a : ℝ) :
    IsIterLogMonomial (germId.map (· ^ a)) := by
  refine isIterLogMonomial_iff.mpr ⟨1, fun _ ↦ a, ?_⟩
  rw [germId_def, iterLogMonomialGerm_def]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun x ↦ by simp)

/-- For every `k : ℕ` and `a : ℝ`, the germ `x ↦ (log^[k] x) ^ a` belongs to `𝔏`. -/
theorem iterLogMonomialGerm_iterLog_rpow (k : ℕ) (a : ℝ) :
    IsIterLogMonomial
      ((↑(Nat.iterate Real.log k) : Germ (α := ℝ) atTop ℝ).map (· ^ a)) := by
  refine isIterLogMonomial_iff.mpr
    ⟨k + 1, fun i ↦ if i.1 = k then a else 0, ?_⟩
  rw [iterLogMonomialGerm_def]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun x ↦ ?_
  change (Nat.iterate Real.log k x) ^ a =
    ∏ i : Fin (k + 1), (Nat.iterate Real.log i.1 x) ^ (if i.1 = k then a else 0)
  rw [Finset.prod_eq_single ⟨k, Nat.lt_succ_self k⟩]
  · simp
  · intro i _ hi
    have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Non-vacuity witness for `iterLogGroup`: `1 ∈ 𝔏`. -/
theorem exists_mem_iterLogGroup : ∃ g : Germ (α := ℝ) atTop ℝ, g ∈ iterLogGroup :=
  ⟨1, IsIterLogMonomial.one⟩

private theorem eventually_iterLog_le_self (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Nat.iterate Real.log k x ∧ Nat.iterate Real.log k x ≤ x := by
  induction k with
  | zero =>
    exact (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ⟨hx, le_rfl⟩
  | succ k ih =>
    have h1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Nat.iterate Real.log (k + 1) x :=
      (tendsto_iterLog_atTop (k + 1)).eventually (eventually_ge_atTop 1)
    filter_upwards [ih, h1] with x ⟨hpos, hle⟩ h1x
    refine ⟨h1x, ?_⟩
    rw [Function.iterate_succ_apply']
    have hlog : Real.log (Nat.iterate Real.log k x) ≤ Nat.iterate Real.log k x :=
      (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hpos)).trans (by linarith)
    exact hlog.trans hle

private theorem eventually_iterLog_rpow_le_and_ge {d : ℕ} (hd : 1 ≤ d) (r : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      y ^ (-ε) ≤ (Nat.iterate Real.log d y) ^ r ∧
        (Nat.iterate Real.log d y) ^ r ≤ y ^ ε := by
  have upper : ∀ s : ℝ, ∀ᶠ y : ℝ in atTop, (Nat.iterate Real.log d y) ^ s ≤ y ^ ε := by
    intro s
    have hge1 : ∀ᶠ y : ℝ in atTop, 1 ≤ Nat.iterate Real.log d y :=
      (tendsto_iterLog_atTop d).eventually (eventually_ge_atTop 1)
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    have hle_m : ∀ᶠ y : ℝ in atTop, 1 ≤ Nat.iterate Real.log m y ∧ Nat.iterate Real.log m y ≤ y :=
      eventually_iterLog_le_self m
    by_cases hs : 0 ≤ s
    · have hlog : ∀ᶠ y : ℝ in atTop, Real.log y ≤ y ^ (ε / (s + 1)) := by
        have hsmall : Real.log =o[atTop] fun y : ℝ ↦ y ^ (ε / (s + 1)) :=
          isLittleO_log_rpow_atTop (by positivity)
        have hlt := hsmall.bound zero_lt_one
        filter_upwards [hlt, eventually_ge_atTop (1 : ℝ)] with y hy hy1
        rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hy1),
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hy
        exact hy
      filter_upwards [hge1, hle_m, hlog, eventually_ge_atTop (1 : ℝ)] with
          y hy1 ⟨hm1, hmy⟩ hly hy_ge1
      have hlog_le : Nat.iterate Real.log d y ≤ Real.log y := by
        rw [hm_eq, Function.iterate_succ_apply']
        exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hm1) hmy
      have hrpow_le : (Nat.iterate Real.log d y) ^ s ≤ (Real.log y) ^ s :=
        Real.rpow_le_rpow (lt_of_lt_of_le zero_lt_one hy1).le hlog_le hs
      have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy_ge1
      have hrpow_y : (Real.log y) ^ s ≤ (y ^ (ε / (s + 1))) ^ s :=
        Real.rpow_le_rpow hlog_nonneg hly hs
      have hexp_le : (ε / (s + 1)) * s ≤ ε := by
        have hmul : s ≤ s + 1 := by linarith
        calc
          (ε / (s + 1)) * s ≤ (ε / (s + 1)) * (s + 1) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
      have hy_rpow : (y ^ (ε / (s + 1))) ^ s ≤ y ^ ε := by
        rw [← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hy_ge1 hexp_le
      exact hrpow_le.trans (hrpow_y.trans hy_rpow)
    · have hs_neg : s < 0 := not_le.mp hs
      filter_upwards [hge1, eventually_ge_atTop (1 : ℝ)] with y hy1 hy_ge1
      have h1 : (Nat.iterate Real.log d y) ^ s ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 hs_neg.le
      have h2 : 1 ≤ y ^ ε := Real.one_le_rpow hy_ge1 hε.le
      exact h1.trans h2
  filter_upwards [upper r, upper (-r), isEventuallyPos_iterLog d,
    eventually_ge_atTop (1 : ℝ)] with y hyu hyl hyd hy1
  refine ⟨?_, hyu⟩
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlog_pos : 0 < (Nat.iterate Real.log d y) ^ (-r) := Real.rpow_pos_of_pos hyd (-r)
  have hinv := inv_anti₀ hlog_pos hyl
  rwa [← Real.rpow_neg hyd.le, neg_neg, ← Real.rpow_neg hy_pos.le] at hinv

/-- Sharpness witness: non-unit constant germs such as `2` do not belong to the monic
monomial group `𝔏`. -/
theorem two_not_mem_iterLogGroup : (2 : Germ (α := ℝ) atTop ℝ) ∉ iterLogGroup := by
  intro hmem
  rcases isIterLogMonomial_iff.mp hmem with ⟨n, a, heq⟩
  rw [iterLogMonomialGerm_def] at heq
  have hcoe : (2 : Germ (α := ℝ) atTop ℝ) = ((fun _ : ℝ ↦ (2 : ℝ)) : Germ (α := ℝ) atTop ℝ) :=
    rfl
  rw [hcoe] at heq
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) = ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) :=
    Germ.coe_eq.mp heq
  by_cases hsupp : ∃ k : ℕ, ∃ hk : k < n, a ⟨k, hk⟩ ≠ 0
  · classical
    let k : ℕ := Nat.find hsupp
    have hk_spec : ∃ hk : k < n, a ⟨k, hk⟩ ≠ 0 := Nat.find_spec hsupp
    have hk_lt : k < n := hk_spec.1
    have hak : a ⟨k, hk_lt⟩ ≠ 0 := hk_spec.2
    have hzero : ∀ i : Fin n, i.1 < k → a i = 0 := by
      intro i hi
      by_contra hne
      exact Nat.find_min hsupp hi ⟨i.2, hne⟩
    let kIdx : Fin n := ⟨k, hk_lt⟩
    let δ : ℝ := |a kIdx| / (2 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hrest : ∀ i : Fin n, i ≠ kIdx → ∀ᶠ x : ℝ in atTop,
        (Nat.iterate Real.log k x) ^ (-δ) ≤ (Nat.iterate Real.log i.1 x) ^ (a i) ∧
          (Nat.iterate Real.log i.1 x) ^ (a i) ≤ (Nat.iterate Real.log k x) ^ δ := by
      intro i hi
      rcases lt_trichotomy i.1 k with hik | hik | hki
      · have hai : a i = 0 := hzero i hik
        have h1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Nat.iterate Real.log k x :=
          (tendsto_iterLog_atTop k).eventually (eventually_ge_atTop 1)
        filter_upwards [h1] with x hx
        rw [hai, Real.rpow_zero]
        exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith),
          Real.one_le_rpow hx hδ.le⟩
      · exact absurd (Fin.ext hik) hi
      · have hd : 1 ≤ i.1 - k := by omega
        have hcomp : ∀ᶠ x : ℝ in atTop,
            (Nat.iterate Real.log k x) ^ (-δ) ≤
                (Nat.iterate Real.log (i.1 - k) (Nat.iterate Real.log k x)) ^ (a i) ∧
              (Nat.iterate Real.log (i.1 - k) (Nat.iterate Real.log k x)) ^ (a i) ≤
                (Nat.iterate Real.log k x) ^ δ :=
          (tendsto_iterLog_atTop k).eventually (eventually_iterLog_rpow_le_and_ge hd (a i) hδ)
        refine hcomp.mono fun x ⟨h1, h2⟩ ↦ ?_
        have hid : Nat.iterate Real.log i.1 x =
            Nat.iterate Real.log (i.1 - k) (Nat.iterate Real.log k x) := by
          have hadd : (i.1 - k) + k = i.1 := by omega
          conv_lhs => rw [← hadd, Function.iterate_add_apply]
        simpa [hid] using And.intro h1 h2
    have hrest_all : ∀ᶠ x : ℝ in atTop, ∀ i ∈ Finset.univ.erase kIdx,
        (Nat.iterate Real.log k x) ^ (-δ) ≤ (Nat.iterate Real.log i.1 x) ^ (a i) ∧
          (Nat.iterate Real.log i.1 x) ^ (a i) ≤ (Nat.iterate Real.log k x) ^ δ := by
      rw [eventually_all_finset]
      intro i hi
      exact hrest i (Finset.ne_of_mem_erase hi)
    have hge1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Nat.iterate Real.log k x :=
      (tendsto_iterLog_atTop k).eventually (eventually_ge_atTop 1)
    let m : ℕ := (Finset.univ.erase kIdx).card
    have hm_le : (m : ℝ) * δ ≤ |a kIdx| / 2 := by
      have hm_lt : m ≤ n := by
        calc
          m ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have hmn : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm_lt.trans (Nat.le_succ n)
      calc
        (m : ℝ) * δ ≤ ((n : ℝ) + 1) * (|a kIdx| / (2 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hmn hδ.le
        _ = |a kIdx| / 2 := by field_simp
    rcases lt_or_gt_of_ne hak with hneg | hpos
    · have ht0 : Tendsto (fun x : ℝ ↦ (Nat.iterate Real.log k x) ^ (a kIdx / 2)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a kIdx / 2))).comp
          (tendsto_iterLog_atTop k)).congr fun x ↦ by simp only [Function.comp_apply, neg_neg]
      have hlt2 : ∀ᶠ x : ℝ in atTop, (Nat.iterate Real.log k x) ^ (a kIdx / 2) < 2 :=
        ht0.eventually (gt_mem_nhds (by norm_num))
      obtain ⟨x, hxeq, hxrest, hx1, hxlt2⟩ :=
        (hev.and (hrest_all.and (hge1.and hlt2))).exists
      have hxpos : 0 < Nat.iterate Real.log k x := lt_of_lt_of_le zero_lt_one hx1
      have hprod_le :
          ∏ i ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log i.1 x) ^ (a i) ≤
            (Nat.iterate Real.log k x) ^ ((m : ℝ) * δ) := by
        calc
          ∏ i ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log i.1 x) ^ (a i)
              ≤ ∏ _ ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log k x) ^ δ := by
                refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ (hxrest i hi).2)
                exact (Real.rpow_nonneg hxpos.le _).trans (hxrest i hi).1
          _ = ((Nat.iterate Real.log k x) ^ δ) ^ m := by
                rw [Finset.prod_const]
          _ = (Nat.iterate Real.log k x) ^ ((m : ℝ) * δ) := by
                rw [← Real.rpow_natCast ((Nat.iterate Real.log k x) ^ δ) m,
                  ← Real.rpow_mul hxpos.le]
                ring_nf
      have hbound_le :
          ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) ≤
            (Nat.iterate Real.log k x) ^ (a kIdx / 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kIdx)]
        have hle_half : (Nat.iterate Real.log k x) ^ ((m : ℝ) * δ) ≤
            (Nat.iterate Real.log k x) ^ (|a kIdx| / 2) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hm_le
        have hmul_le :
            (Nat.iterate Real.log k x) ^ (a kIdx) *
                ∏ i ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log i.1 x) ^ (a i) ≤
              (Nat.iterate Real.log k x) ^ (a kIdx) *
                (Nat.iterate Real.log k x) ^ (|a kIdx| / 2) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans hle_half) (Real.rpow_nonneg hxpos.le _)
        refine hmul_le.trans_eq ?_
        rw [← Real.rpow_add hxpos]
        congr 1
        dsimp only [kIdx]
        rw [abs_of_neg hneg]
        ring
      rw [← hxeq] at hbound_le
      linarith
    · have ht_top : Tendsto (fun x : ℝ ↦ (Nat.iterate Real.log k x) ^ (a kIdx / 2)) atTop atTop :=
        (tendsto_rpow_atTop (by positivity : 0 < a kIdx / 2)).comp (tendsto_iterLog_atTop k)
      have hgt2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) < (Nat.iterate Real.log k x) ^ (a kIdx / 2) :=
        ht_top.eventually (eventually_gt_atTop (2 : ℝ))
      obtain ⟨x, hxeq, hxrest, hx1, hxgt2⟩ :=
        (hev.and (hrest_all.and (hge1.and hgt2))).exists
      have hxpos : 0 < Nat.iterate Real.log k x := lt_of_lt_of_le zero_lt_one hx1
      have hprod_ge :
          (Nat.iterate Real.log k x) ^ (-((m : ℝ) * δ)) ≤
            ∏ i ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log i.1 x) ^ (a i) := by
        calc
          (Nat.iterate Real.log k x) ^ (-((m : ℝ) * δ))
              = ((Nat.iterate Real.log k x) ^ (-δ)) ^ m := by
                rw [← Real.rpow_natCast ((Nat.iterate Real.log k x) ^ (-δ)) m,
                  ← Real.rpow_mul hxpos.le]
                ring_nf
          _ = ∏ _ ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log k x) ^ (-δ) := by
                rw [Finset.prod_const]
          _ ≤ ∏ i ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log i.1 x) ^ (a i) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hxpos.le _)
                  (fun i hi ↦ (hxrest i hi).1)
      have hbound_ge :
          (Nat.iterate Real.log k x) ^ (a kIdx / 2) ≤
            ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kIdx)]
        have hge_half : (Nat.iterate Real.log k x) ^ (-(|a kIdx| / 2)) ≤
            (Nat.iterate Real.log k x) ^ (-((m : ℝ) * δ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hm_le)
        have hmul_ge :
            (Nat.iterate Real.log k x) ^ (a kIdx) *
                (Nat.iterate Real.log k x) ^ (-(|a kIdx| / 2)) ≤
              (Nat.iterate Real.log k x) ^ (a kIdx) *
                ∏ i ∈ Finset.univ.erase kIdx, (Nat.iterate Real.log i.1 x) ^ (a i) :=
          mul_le_mul_of_nonneg_left (hge_half.trans hprod_ge) (Real.rpow_nonneg hxpos.le _)
        refine (Eq.trans_le ?_ hmul_ge)
        rw [← Real.rpow_add hxpos]
        congr 1
        dsimp only [kIdx]
        rw [abs_of_pos hpos]
        ring
      rw [← hxeq] at hbound_ge
      linarith
  · push Not at hsupp
    obtain ⟨x, hxeq⟩ := hev.exists
    have hprod1 : ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [hsupp i.1 i.2, Real.rpow_zero]
    rw [hprod1] at hxeq
    norm_num at hxeq

/-- The exponential germ `exp(x)` does not belong to `𝔏`, because every iterated-logarithm monomial
is polynomially bounded at `+∞`. -/
theorem germExp_germId_not_mem_iterLogGroup : germExp germId ∉ iterLogGroup := by
  intro hmem
  rcases isIterLogMonomial_iff.mp hmem with ⟨n, a, heq⟩
  rw [germId_def, germExp_coe, iterLogMonomialGerm_def] at heq
  have hge1 : ∀ᶠ x : ℝ in atTop,
      ∀ i : Fin n, 1 ≤ Nat.iterate Real.log i.1 x ∧ Nat.iterate Real.log i.1 x ≤ x :=
    eventually_all.mpr fun i ↦ eventually_iterLog_le_self i.1
  let s : ℝ := ∑ i : Fin n, max (a i) 0
  let M : ℕ := Nat.ceil s
  have hM_ge : s ≤ M := Nat.le_ceil s
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ M < Real.exp x := by
    have ht : Tendsto (fun x : ℝ ↦ x ^ M * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M
    have hlt : ∀ᶠ x : ℝ in atTop, x ^ M * Real.exp (-x) < 1 :=
      ht.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hlt] with x hx
    have hexp := Real.exp_pos x
    calc
      x ^ M = (x ^ M * Real.exp (-x)) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ < 1 * Real.exp x := mul_lt_mul_of_pos_right hx hexp
      _ = Real.exp x := one_mul _
  have hbound : ∀ᶠ x : ℝ in atTop,
      ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) ≤ x ^ M := by
    filter_upwards [hge1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hprod_le :
        ∏ i : Fin n, (Nat.iterate Real.log i.1 x) ^ (a i) ≤
          ∏ i : Fin n, x ^ (max (a i) 0) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      · exact (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hx i).1) (a i)).le
      · have hi1 : 1 ≤ Nat.iterate Real.log i.1 x := (hx i).1
        have hix : Nat.iterate Real.log i.1 x ≤ x := (hx i).2
        calc
          (Nat.iterate Real.log i.1 x) ^ (a i)
              ≤ (Nat.iterate Real.log i.1 x) ^ (max (a i) 0) :=
                Real.rpow_le_rpow_of_exponent_le hi1 (le_max_left _ _)
          _ ≤ x ^ (max (a i) 0) :=
                Real.rpow_le_rpow (lt_of_lt_of_le zero_lt_one hi1).le hix (le_max_right _ _)
    have hprod_eq : ∏ i : Fin n, x ^ (max (a i) 0) = x ^ s := by
      rw [← Real.rpow_sum_of_pos (lt_of_lt_of_le zero_lt_one hx1)]
    have hs_le : x ^ s ≤ x ^ M := by
      rw [← Real.rpow_natCast x M]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hM_ge
    exact hprod_le.trans (hprod_eq.le.trans hs_le)
  obtain ⟨x, hxeq, hxb, hxs⟩ := ((Germ.coe_eq.mp heq).and (hbound.and hsmall)).exists
  dsimp only [id_eq] at hxeq
  rw [← hxeq] at hxb
  exact hxs.not_ge hxb

/-- Strict inclusion witness: `exp(x) ∈ 𝕃_{>0} \ 𝔏`. -/
theorem exists_mem_logExpPosGerm_not_mem_iterLogGroup :
    ∃ g : Germ (α := ℝ) atTop ℝ, g ∈ logExpPosGerm ∧ g ∉ iterLogGroup :=
  ⟨germExp germId, ⟨IsLogExpGerm.id.exp, isEventuallyPos_germExp germId⟩,
    germExp_germId_not_mem_iterLogGroup⟩

/-- Strict inclusion witness: `exp(x) ∈ 𝕃 \ 𝔏`. -/
theorem exists_mem_logExpGerm_not_mem_iterLogGroup :
    ∃ g : Germ (α := ℝ) atTop ℝ, g ∈ logExpGerm ∧ g ∉ iterLogGroup :=
  ⟨germExp germId, IsLogExpGerm.id.exp, germExp_germId_not_mem_iterLogGroup⟩

end Filter.Germ
