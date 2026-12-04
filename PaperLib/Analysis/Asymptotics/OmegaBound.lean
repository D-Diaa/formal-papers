module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Basic.ENNReal.Real

/-!
# Hardy–Littlewood Omega Bounds

This module defines the Hardy–Littlewood asymptotic omega relation `Asymptotics.IsOmega l f g`
(with scoped notation `f =Ω[l] g`) as `¬ (f =o[l] g)` for functions into arbitrary normed types
along any filter `l`, together with its frequent-inequality characterization, filter and norm
API, transitivity against `IsBigO` and `IsTheta`, limit-superior characterizations in both
`ℝ≥0∞` and `ℝ`, and non-vacuity witnesses.

Defining `IsOmega l f g` as `¬ (f =o[l] g)` is equivalent to
`∃ c > 0, ∃ᶠ x in l, c * ‖g x‖ < ‖f x‖` in full generality (for `[Norm E] [Norm F]`) and avoids
the vacuity pathology where `∃ c > 0, ∃ᶠ x in l, c * ‖g x‖ ≤ ‖f x‖` would hold trivially when
`f = 0` and `g = 0`.

## Main declarations

- `Asymptotics.IsOmega`, scoped notation `f =Ω[l] g`: Hardy–Littlewood omega relation
  `¬ (f =o[l] g)`.
- `Asymptotics.isOmega_def`, `Asymptotics.isOmega_iff_not_isLittleO`, `Asymptotics.isOmega_iff`:
  definitional and frequent-strict-inequality characterizations.
- `Asymptotics.IsOmega.of_eventually_pos_le`, `Asymptotics.isOmega_iff_frequently_le`:
  weak-inequality characterization when `∀ᶠ x in l, 0 < ‖g x‖`.
- `Asymptotics.IsOmega.trans_isBigO`, `Asymptotics.IsBigO.trans_isOmega`,
  `Asymptotics.IsTheta.isOmega`, `Asymptotics.IsOmega.of_isTheta`: compatibility with `IsBigO` and
  `IsTheta`.
- `Asymptotics.isOmega_iff_zero_lt_limsup_ennreal`, `Asymptotics.isOmega_iff_zero_lt_limsup_real`,
  `Asymptotics.IsOmega.of_zero_lt_limsup_real`: limit-superior characterizations in `ℝ≥0∞` and
  `ℝ`.
- `Asymptotics.isOmega_id_id_atTop`, `Asymptotics.not_isOmega_const_id_atTop`,
  `Asymptotics.exists_isOmega_not_isBigO_atTop`,
  `Asymptotics.exists_isBigO_isOmega_not_isTheta_atTop`: non-vacuity and separation witnesses.
-/

open Filter
open scoped ENNReal Topology

namespace Asymptotics

public section

section Defs

variable {α E F : Type*} [Norm E] [Norm F] {f : α → E} {g : α → F} {l : Filter α}

/-- The Hardy–Littlewood omega relation `IsOmega l f g` (written `f =Ω[l] g` in scope
`Asymptotics`), defined as `¬ (f =o[l] g)`. Equivalently, there exists `c > 0` such that
`c * ‖g x‖ < ‖f x‖` holds frequently along `l`. -/
def IsOmega (l : Filter α) (f : α → E) (g : α → F) : Prop :=
  ¬ (f =o[l] g)

@[inherit_doc]
scoped notation:100 f " =Ω[" l "] " g:100 => Asymptotics.IsOmega l f g

/-- Unapplied definitional equality for `Asymptotics.IsOmega`. -/
theorem isOmega_def :
    (IsOmega (α := α) (E := E) (F := F)) = fun l f g ↦ ¬ (f =o[l] g) := by
  rfl

/-- `f =Ω[l] g` holds if and only if `f` is not `o(g)` along `l`. -/
theorem isOmega_iff_not_isLittleO : f =Ω[l] g ↔ ¬ (f =o[l] g) :=
  Iff.rfl

/-- Filter characterization of `IsOmega`: `f =Ω[l] g` if and only if there exists `c > 0` such
that `c * ‖g x‖ < ‖f x‖` holds frequently along `l`. -/
theorem isOmega_iff : f =Ω[l] g ↔ ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ < ‖f x‖ := by
  simp only [isOmega_iff_not_isLittleO, isLittleO_iff]
  push Not
  rfl

/-- Extracts a positive constant `c` and a frequent strict lower bound `c * ‖g x‖ < ‖f x‖` from
`f =Ω[l] g`. -/
theorem IsOmega.frequently (h : f =Ω[l] g) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ < ‖f x‖ :=
  isOmega_iff.mp h

/-- Constructs `f =Ω[l] g` from a positive constant `c` and a frequent strict inequality
`c * ‖g x‖ < ‖f x‖`. -/
theorem IsOmega.of_frequently (h : ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ < ‖f x‖) :
    f =Ω[l] g :=
  isOmega_iff.mpr h

/-- Weakens `f =Ω[l] g` to a frequent non-strict lower bound `c * ‖g x‖ ≤ ‖f x‖` with `c > 0`. -/
theorem IsOmega.frequently_le (h : f =Ω[l] g) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ ≤ ‖f x‖ := by
  obtain ⟨c, hc, hfreq⟩ := h.frequently
  exact ⟨c, hc, hfreq.mono fun _ hx ↦ hx.le⟩

/-- When `0 < ‖g x‖` holds eventually along `l`, a frequent non-strict inequality
`c * ‖g x‖ ≤ ‖f x‖` with `c > 0` suffices for `f =Ω[l] g`. -/
theorem IsOmega.of_eventually_pos_le (hg : ∀ᶠ x in l, 0 < ‖g x‖)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ ≤ ‖f x‖) : f =Ω[l] g := by
  obtain ⟨c, hc, hfreq⟩ := h
  refine IsOmega.of_frequently ⟨c / 2, half_pos hc, ?_⟩
  refine (hfreq.and_eventually hg).mono fun x ⟨hle, hpos⟩ ↦ ?_
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self hc) hpos) hle

/-- Under `∀ᶠ x in l, 0 < ‖g x‖`, `f =Ω[l] g` is equivalent to the existence of `c > 0` with
`c * ‖g x‖ ≤ ‖f x‖` frequently along `l`. -/
theorem isOmega_iff_frequently_le (hg : ∀ᶠ x in l, 0 < ‖g x‖) :
    f =Ω[l] g ↔ ∃ c : ℝ, 0 < c ∧ ∃ᶠ x in l, c * ‖g x‖ ≤ ‖f x‖ :=
  ⟨IsOmega.frequently_le, IsOmega.of_eventually_pos_le hg⟩

/-- If `f` is not `O(g)` along `l`, then `f =Ω[l] g`. -/
theorem IsOmega.of_not_isBigO (h : ¬ (f =O[l] g)) : f =Ω[l] g :=
  fun ho ↦ h ho.isBigO

end Defs

section Basic

variable {α β E F G E' F' E'' F'' E''' : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F']
variable [NormedAddCommGroup E''] [NormedAddCommGroup F'']
variable [SeminormedAddGroup E''']
variable {f f₁ f₂ : α → E} {g g₁ g₂ : α → F}
variable {f' : α → E'} {g' : α → F'} {f'' : α → E''} {g'' : α → F''}
variable {l l' : Filter α}

/-- No two functions stand in the omega relation along the bottom filter `⊥`. -/
@[simp]
theorem isOmega_bot : ¬ (f =Ω[⊥] g) := by
  simp [isOmega_iff_not_isLittleO]

/-- An omega relation `f =Ω[l] g` forces the filter `l` to be nontrivial. -/
theorem IsOmega.neBot (h : f =Ω[l] g) : l.NeBot :=
  ⟨fun hl ↦ isOmega_bot (hl ▸ h)⟩

/-- Monotonicity of `IsOmega` along filter inclusion: if `f =Ω[l] g` and `l ≤ l'`, then
`f =Ω[l'] g`. -/
theorem IsOmega.mono (h : f =Ω[l] g) (hl : l ≤ l') : f =Ω[l'] g :=
  fun ho ↦ h (ho.mono hl)

/-- `f =Ω[l ⊔ l'] g` if and only if `f =Ω[l] g` or `f =Ω[l'] g`. -/
@[simp]
theorem isOmega_sup : f =Ω[l ⊔ l'] g ↔ f =Ω[l] g ∨ f =Ω[l'] g := by
  simp only [isOmega_iff_not_isLittleO, isLittleO_sup, not_and_or]

/-- Eventual equality on both sides preserves `IsOmega`. -/
theorem isOmega_congr (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) :
    f₁ =Ω[l] g₁ ↔ f₂ =Ω[l] g₂ :=
  not_congr (isLittleO_congr hf hg)

/-- Transfers `f₁ =Ω[l] g₁` along eventual equalities `f₁ =ᶠ[l] f₂` and `g₁ =ᶠ[l] g₂`. -/
theorem IsOmega.congr' (h : f₁ =Ω[l] g₁) (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) :
    f₂ =Ω[l] g₂ :=
  (isOmega_congr hf hg).mp h

/-- Transfers `f₁ =Ω[l] g₁` along pointwise equalities. -/
theorem IsOmega.congr (h : f₁ =Ω[l] g₁) (hf : ∀ x, f₁ x = f₂ x) (hg : ∀ x, g₁ x = g₂ x) :
    f₂ =Ω[l] g₂ :=
  h.congr' (Eventually.of_forall hf) (Eventually.of_forall hg)

/-- Transfers `f₁ =Ω[l] g` along a pointwise equality on the left argument. -/
theorem IsOmega.congr_left (h : f₁ =Ω[l] g) (hf : ∀ x, f₁ x = f₂ x) : f₂ =Ω[l] g :=
  h.congr hf fun _ ↦ rfl

/-- Transfers `f =Ω[l] g₁` along a pointwise equality on the right argument. -/
theorem IsOmega.congr_right (h : f =Ω[l] g₁) (hg : ∀ x, g₁ x = g₂ x) : f =Ω[l] g₂ :=
  h.congr (fun _ ↦ rfl) hg

/-- Characterization of `IsOmega` along a mapped filter. -/
@[simp]
theorem isOmega_map {k : β → α} {l' : Filter β} :
    f =Ω[map k l'] g ↔ (f ∘ k) =Ω[l'] (g ∘ k) :=
  not_congr isLittleO_map

/-- If `(f ∘ k) =Ω[l'] (g ∘ k)` and `Tendsto k l' l`, then `f =Ω[l] g`. -/
theorem IsOmega.of_comp_tendsto {k : β → α} {l' : Filter β} (h : (f ∘ k) =Ω[l'] (g ∘ k))
    (hk : Tendsto k l' l) : f =Ω[l] g :=
  fun ho ↦ h (ho.comp_tendsto hk)

@[simp]
theorem isOmega_norm_left : (fun x ↦ ‖f' x‖) =Ω[l] g ↔ f' =Ω[l] g :=
  not_congr isLittleO_norm_left

@[simp]
theorem isOmega_norm_right : (f =Ω[l] fun x ↦ ‖g' x‖) ↔ f =Ω[l] g' :=
  not_congr isLittleO_norm_right

theorem isOmega_norm_norm : ((fun x ↦ ‖f' x‖) =Ω[l] fun x ↦ ‖g' x‖) ↔ f' =Ω[l] g' :=
  isOmega_norm_left.trans isOmega_norm_right

@[simp]
theorem isOmega_abs_left {u : α → ℝ} : (fun x ↦ |u x|) =Ω[l] g ↔ u =Ω[l] g :=
  not_congr isLittleO_abs_left

@[simp]
theorem isOmega_abs_right {v : α → ℝ} : (f =Ω[l] fun x ↦ |v x|) ↔ f =Ω[l] v :=
  not_congr isLittleO_abs_right

@[simp]
theorem isOmega_neg_left : (fun x ↦ -f' x) =Ω[l] g ↔ f' =Ω[l] g :=
  not_congr isLittleO_neg_left

@[simp]
theorem isOmega_neg_right : (f =Ω[l] fun x ↦ -g' x) ↔ f =Ω[l] g' :=
  not_congr isLittleO_neg_right

/-- The zero function is never `Ω(g)` along any filter. -/
@[simp]
theorem not_isOmega_zero_left : ¬ ((fun _ : α ↦ (0 : E')) =Ω[l] g') :=
  not_not.mpr (isLittleO_zero g' l)

@[simp]
theorem isOmega_zero_right_iff : (f'' =Ω[l] fun _ : α ↦ (0 : F')) ↔ ¬ (f'' =ᶠ[l] 0) :=
  not_congr isLittleO_zero_right_iff

@[simp]
theorem isOmega_pure {x : α} : f'' =Ω[pure x] g'' ↔ f'' x ≠ 0 :=
  not_congr isLittleO_pure

/-- `f' =Ω[l] f'` holds if and only if `‖f' x‖ ≠ 0` frequently along `l`. -/
theorem isOmega_self_iff : f' =Ω[l] f' ↔ ∃ᶠ x in l, ‖f' x‖ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isLittleO_irrefl' h⟩
  by_contra hzero
  rw [Filter.not_frequently] at hzero
  refine h (IsLittleO.of_bound fun c _ ↦ hzero.mono fun x hx ↦ ?_)
  simp [not_not.mp hx]

/-- `f'' =Ω[l] f''` holds if and only if `f'' x ≠ 0` frequently along `l`. -/
theorem isOmega_self_iff' : f'' =Ω[l] f'' ↔ ∃ᶠ x in l, f'' x ≠ 0 := by
  simpa only [norm_ne_zero_iff] using isOmega_self_iff (f' := f'')

@[simp]
theorem isOmega_const_const_iff [NeBot l] {d : E''} {c : F''} :
    ((fun _ : α ↦ d) =Ω[l] fun _ ↦ c) ↔ d ≠ 0 :=
  not_congr isLittleO_const_const_iff

end Basic

section One

/-- `f =Ω[l] 1` holds if and only if `f` does not tend to `0` along `l`. -/
theorem isOmega_one_iff {α E''' : Type*} (F : Type*) [SeminormedAddGroup E''']
    [Norm F] [One F] [NormOneClass F] {f : α → E'''} {l : Filter α} :
    f =Ω[l] (fun _ : α ↦ (1 : F)) ↔ ¬ Tendsto f l (𝓝 0) :=
  not_congr (isLittleO_one_iff F)

end One

section TransAndAlgebra

variable {α E F G E' F' G' F'' 𝕜 : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
variable [NormedAddCommGroup F'']
variable [NormedDivisionRing 𝕜]
variable {f : α → E} {g : α → F} {k : α → G}
variable {f' f₁ f₂ : α → E'} {g' g₁ g₂ : α → F'} {h' : α → G'}
variable {l : Filter α}

/-- Right transitivity with `IsBigO`: if `f =Ω[l] h'` and `g =O[l] h'`, then `f =Ω[l] g`. -/
theorem IsOmega.trans_isBigO (hf : f =Ω[l] h') (hg : g =O[l] h') : f =Ω[l] g :=
  fun ho ↦ hf (ho.trans_isBigO hg)

/-- Left transitivity with `IsBigO`: if `f =O[l] g'` and `f =Ω[l] k`, then `g' =Ω[l] k`. -/
theorem IsBigO.trans_isOmega (hfg : f =O[l] g') (hfk : f =Ω[l] k) : g' =Ω[l] k :=
  fun ho ↦ hfk (hfg.trans_isLittleO ho)

/-- Congruences on the left of `IsOmega` under `IsTheta`. -/
theorem IsTheta.isOmega_congr_left (h : f' =Θ[l] g') : f' =Ω[l] k ↔ g' =Ω[l] k :=
  not_congr h.isLittleO_congr_left

/-- Congruences on the right of `IsOmega` under `IsTheta`. -/
theorem IsTheta.isOmega_congr_right (h : g' =Θ[l] h') : f =Ω[l] g' ↔ f =Ω[l] h' :=
  not_congr h.isLittleO_congr_right

/-- If `f' =Θ[l] g''` and `g''` is frequently nonzero along `l`, then `f' =Ω[l] g''`. -/
theorem IsTheta.isOmega {g'' : α → F''} (h : f' =Θ[l] g'') (hg : ∃ᶠ x in l, g'' x ≠ 0) :
    f' =Ω[l] g'' :=
  h.isBigO_symm.not_isLittleO hg

/-- If `f' =Θ[l] g'` and `‖g' x‖ ≠ 0` frequently along `l`, then `f' =Ω[l] g'`. -/
theorem IsTheta.isOmega' (h : f' =Θ[l] g') (hg : ∃ᶠ x in l, ‖g' x‖ ≠ 0) : f' =Ω[l] g' :=
  fun ho ↦ isLittleO_irrefl' hg (h.isBigO_symm.trans_isLittleO ho)

/-- If `f' =Θ[l] g` along a nontrivial filter `l` where `0 < ‖g x‖` eventually, then
`f' =Ω[l] g`. -/
theorem IsOmega.of_isTheta [l.NeBot] (h : f' =Θ[l] g) (hg : ∀ᶠ x in l, 0 < ‖g x‖) :
    f' =Ω[l] g := by
  obtain ⟨c, hc, hbound⟩ := h.isBigO_symm.exists_pos
  refine IsOmega.of_eventually_pos_le hg ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  refine hbound.bound.frequently.mono fun x hx ↦ ?_
  rwa [inv_mul_le_iff₀ hc]

theorem isOmega_const_smul_left [Module 𝕜 E'] [NormSMulClass 𝕜 E'] {c : 𝕜} (hc : c ≠ 0) :
    (fun x ↦ c • f' x) =Ω[l] g ↔ f' =Ω[l] g :=
  not_congr (isLittleO_const_smul_left hc)

theorem isOmega_const_smul_right [Module 𝕜 F'] [NormSMulClass 𝕜 F'] {c : 𝕜} (hc : c ≠ 0) :
    (f =Ω[l] fun x ↦ c • g' x) ↔ f =Ω[l] g' :=
  not_congr (isLittleO_const_smul_right hc)

/-- Adding a `o(g)` perturbation preserves `=Ω[l] g`. -/
theorem IsLittleO.isOmega_add_iff_left (h₂ : f₂ =o[l] g') :
    (fun x ↦ f₁ x + f₂ x) =Ω[l] g' ↔ f₁ =Ω[l] g' :=
  not_congr (h₂.add_iff_left)

/-- If `f₁ =Ω[l] g'` and `f₂ =o[l] g'`, then `f₁ + f₂ =Ω[l] g'`. -/
theorem IsOmega.add_isLittleO (h₁ : f₁ =Ω[l] g') (h₂ : f₂ =o[l] g') :
    (fun x ↦ f₁ x + f₂ x) =Ω[l] g' :=
  (h₂.isOmega_add_iff_left).mpr h₁

/-- If `f₁ =Ω[l] g'` and `f₂ =o[l] g'`, then `f₁ - f₂ =Ω[l] g'`. -/
theorem IsOmega.sub_isLittleO (h₁ : f₁ =Ω[l] g') (h₂ : f₂ =o[l] g') :
    (fun x ↦ f₁ x - f₂ x) =Ω[l] g' :=
  not_congr (h₂.sub_iff_left) |>.mpr h₁

end TransAndAlgebra

section Limsup

variable {α E F E' F'' : Type*}
variable [Norm E] [Norm F] [SeminormedAddCommGroup E'] [NormedAddCommGroup F'']
variable {f : α → E} {g : α → F} {l : Filter α}

/-- When `0 < ‖g x‖` eventually along `l`, `f =Ω[l] g` holds if and only if the `ℝ≥0∞`-valued
limit superior of `‖f x‖ / ‖g x‖` is strictly positive. -/
theorem isOmega_iff_zero_lt_limsup_ennreal (hg : ∀ᶠ x in l, 0 < ‖g x‖) :
    f =Ω[l] g ↔ 0 < Filter.limsup (fun x ↦ ENNReal.ofReal (‖f x‖ / ‖g x‖)) l := by
  constructor
  · intro h
    obtain ⟨c, hc, hfreq⟩ := h.frequently
    have hfreq' : ∃ᶠ x in l, ENNReal.ofReal c ≤ ENNReal.ofReal (‖f x‖ / ‖g x‖) := by
      refine (hfreq.and_eventually hg).mono fun x ⟨hlt, hpos⟩ ↦ ?_
      exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hpos).mpr hlt).le
    have hle : ENNReal.ofReal c ≤ Filter.limsup (fun x ↦ ENNReal.ofReal (‖f x‖ / ‖g x‖)) l :=
      le_limsup_of_frequently_le hfreq'
    exact (ENNReal.ofReal_pos.mpr hc).trans_le hle
  · intro hpos
    obtain ⟨b, hb0, hb⟩ := exists_between hpos
    have hb_top : b ≠ ⊤ := hb.ne_top
    have hc : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hb_top
    have hbc :
        ENNReal.ofReal b.toReal < Filter.limsup (fun x ↦ ENNReal.ofReal (‖f x‖ / ‖g x‖)) l := by
      rwa [ENNReal.ofReal_toReal hb_top]
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hbc
    refine IsOmega.of_frequently ⟨b.toReal, hc, ?_⟩
    refine (hfreq.and_eventually hg).mono fun x ⟨hlt, hpos_g⟩ ↦ ?_
    exact (lt_div_iff₀ hpos_g).mp ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).mp hlt)

/-- Specialization of `isOmega_iff_zero_lt_limsup_ennreal` assuming `∀ᶠ x in l, g x ≠ 0` in a
`NormedAddCommGroup`. -/
theorem isOmega_iff_zero_lt_limsup_ennreal_of_ne_zero {g : α → F''} (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =Ω[l] g ↔ 0 < Filter.limsup (fun x ↦ ENNReal.ofReal (‖f x‖ / ‖g x‖)) l :=
  isOmega_iff_zero_lt_limsup_ennreal (hg.mono fun _ h ↦ norm_pos_iff.mpr h)

/-- When `0 < ‖g x‖` eventually along `l`, a strictly positive real `Filter.limsup` of
`‖f x‖ / ‖g x‖` implies `f =Ω[l] g` without requiring boundedness above. -/
theorem IsOmega.of_zero_lt_limsup_real (hg : ∀ᶠ x in l, 0 < ‖g x‖)
    (h : 0 < Filter.limsup (fun x ↦ ‖f x‖ / ‖g x‖) l) : f =Ω[l] g := by
  let L : ℝ := Filter.limsup (fun x ↦ ‖f x‖ / ‖g x‖) l
  let c : ℝ := L / 2
  have hc : 0 < c := half_pos h
  have hc_lt : c < L := half_lt_self h
  have hfreq : ∃ᶠ x in l, c < ‖f x‖ / ‖g x‖ := by
    by_contra hev
    rw [Filter.not_frequently] at hev
    have hev' : ∀ᶠ x in l, ‖f x‖ / ‖g x‖ ≤ c := hev.mono fun _ hx ↦ not_lt.mp hx
    let S : Set ℝ := { a | ∀ᶠ x in l, ‖f x‖ / ‖g x‖ ≤ a }
    have hLe : L ≤ c := by
      by_cases hbdd : BddBelow S
      · exact csInf_le hbdd hev'
      · exact (Real.sInf_of_not_bddBelow hbdd).le.trans hc.le
    exact hc_lt.not_ge hLe
  refine IsOmega.of_frequently ⟨c, hc, ?_⟩
  exact (hfreq.and_eventually hg).mono fun x ⟨hdiv, hpos_g⟩ ↦ (lt_div_iff₀ hpos_g).mp hdiv

/-- When `0 < ‖g x‖` eventually along `l` and `‖f x‖ / ‖g x‖` is eventually bounded above,
`f =Ω[l] g` holds if and only if the real-valued `Filter.limsup` of `‖f x‖ / ‖g x‖` is strictly
positive. -/
theorem isOmega_iff_zero_lt_limsup_real (hg : ∀ᶠ x in l, 0 < ‖g x‖)
    (hbdd : IsBoundedUnder (· ≤ ·) l (fun x ↦ ‖f x‖ / ‖g x‖)) :
    f =Ω[l] g ↔ 0 < Filter.limsup (fun x ↦ ‖f x‖ / ‖g x‖) l := by
  refine ⟨fun h ↦ ?_, IsOmega.of_zero_lt_limsup_real hg⟩
  obtain ⟨c, hc, hfreq⟩ := h.frequently
  have hfreq' : ∃ᶠ x in l, c ≤ ‖f x‖ / ‖g x‖ := by
    refine (hfreq.and_eventually hg).mono fun x ⟨hlt, hpos⟩ ↦ ?_
    exact ((lt_div_iff₀ hpos).mpr hlt).le
  exact hc.trans_le (le_limsup_of_frequently_le hfreq' hbdd)

/-- Specialization of `isOmega_iff_zero_lt_limsup_real` assuming `∀ᶠ x in l, g x ≠ 0` in a
`NormedAddCommGroup`. -/
theorem isOmega_iff_zero_lt_limsup_real_of_ne_zero {g : α → F''} (hg : ∀ᶠ x in l, g x ≠ 0)
    (hbdd : IsBoundedUnder (· ≤ ·) l (fun x ↦ ‖f x‖ / ‖g x‖)) :
    f =Ω[l] g ↔ 0 < Filter.limsup (fun x ↦ ‖f x‖ / ‖g x‖) l :=
  isOmega_iff_zero_lt_limsup_real (hg.mono fun _ h ↦ norm_pos_iff.mpr h) hbdd

/-- If `0 < ‖g x‖` eventually along `l` and the ratio `‖f x‖ / ‖g x‖` is not bounded above, then
`f =Ω[l] g`. -/
theorem IsOmega.of_not_isBoundedUnder_div (hg : ∀ᶠ x in l, 0 < ‖g x‖)
    (hunbdd : ¬ IsBoundedUnder (· ≤ ·) l (fun x ↦ ‖f x‖ / ‖g x‖)) : f =Ω[l] g := by
  refine IsOmega.of_frequently ⟨1, one_pos, ?_⟩
  have hfreq : ∃ᶠ x in l, 1 < ‖f x‖ / ‖g x‖ := by
    by_contra hev
    rw [Filter.not_frequently] at hev
    exact hunbdd ⟨1, hev.mono fun _ hx ↦ not_lt.mp hx⟩
  exact (hfreq.and_eventually hg).mono fun x ⟨hdiv, hpos⟩ ↦ (lt_div_iff₀ hpos).mp hdiv

end Limsup

section Witnesses

/-- Every function unbounded away from zero is `Ω` of itself; in particular `id =Ω[atTop] id`
on `ℝ`. -/
theorem isOmega_id_id_atTop : (id : ℝ → ℝ) =Ω[atTop] id := by
  rw [isOmega_self_iff']
  exact (eventually_gt_atTop (0 : ℝ)).frequently.mono fun _ hx ↦ hx.ne'

/-- Constant functions are not `Ω(id)` as `x → +∞`. -/
theorem not_isOmega_const_id_atTop (c : ℝ) : ¬ ((fun _ : ℝ ↦ c) =Ω[atTop] id) :=
  not_not.mpr (isLittleO_const_id_atTop c)

/-- Separation witness between `IsOmega` and `IsBigO`: `x^2 =Ω[atTop] x` while
`¬ (x^2 =O[atTop] x)`. -/
theorem exists_isOmega_not_isBigO_atTop :
    ∃ f g : ℝ → ℝ, f =Ω[atTop] g ∧ ¬ (f =O[atTop] g) := by
  have hnot : ¬ ((fun x : ℝ ↦ x * x) =O[atTop] id) := by
    intro h
    obtain ⟨C, _, hC⟩ := h.exists_pos
    obtain ⟨y, hy1, hy2, hy3⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        ((eventually_gt_atTop C).and hC.bound)).exists
    have hsq : |y * y| ≤ C * |y| := by simpa [Real.norm_eq_abs] using hy3
    rw [abs_of_pos (mul_pos hy1 hy1), abs_of_pos hy1] at hsq
    exact (mul_lt_mul_of_pos_right hy2 hy1).not_ge hsq
  exact ⟨fun x ↦ x * x, id, IsOmega.of_not_isBigO hnot, hnot⟩

/-- Separation witness between `IsBigO ∧ IsOmega` and `IsTheta`: oscillating between `n` and `0`
along even and odd indices satisfies `f =O[atTop] g` and `f =Ω[atTop] g` without `f =Θ[atTop] g`. -/
theorem exists_isBigO_isOmega_not_isTheta_atTop :
    ∃ f g : ℕ → ℝ, f =O[atTop] g ∧ f =Ω[atTop] g ∧ ¬ (f =Θ[atTop] g) := by
  classical
  let f : ℕ → ℝ := fun n ↦ if Even n then (n : ℝ) else 0
  let g : ℕ → ℝ := fun n ↦ (n : ℝ)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · refine IsBigO.of_bound' (Eventually.of_forall fun n ↦ ?_)
    dsimp [f, g]
    split_ifs <;> simp
  · refine IsOmega.of_frequently ⟨(2 : ℝ)⁻¹, by positivity, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * (N + 1), by omega, ?_⟩
    have hn : (0 : ℝ) < (2 * (N + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    have hev : Even (2 * (N + 1)) := ⟨N + 1, by ring⟩
    dsimp [f, g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp only [abs_of_pos hn]
    nlinarith
  · intro hΘ
    obtain ⟨C, _, hC⟩ := hΘ.isBigO_symm.exists_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC.bound
    have hodd : ¬ Even (2 * N + 1) := by simp
    have hbad := hN (2 * N + 1) (by omega)
    dsimp [f, g] at hbad
    have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd] at hbad
    simp only [abs_zero, mul_zero, abs_of_pos hpos] at hbad
    linarith

end Witnesses

end

end Asymptotics
