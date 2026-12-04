module

public import PaperLib.Dynamics.Topological.Transfinite.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Principal

import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Basic Transfinite Iterations and Composition Laws

This module constructs basic transfinite iterations `[f]^β(x)` for finitely convergent sequences
of self-maps $(f_n)_{n \in \mathbb{N}} \to f$ on a type $X$, together with basic prefix orbits and
the splitting and additive composition laws.

1. **Basic transfinite iterations** (`Dynamics.basicIterate`): inductively defined up to
   $\omega_1$ via least elements of $\mathcal{O}_\infty(x) \setminus \mathcal{O}_{[\beta]}(x)$
   under the asymptotic hitting order $<_\infty$, with prefix orbit `Dynamics.basicOrbitPrefix` and
   full basic orbit `Dynamics.basicOrbit`.
2. **Basic orbit inclusion, successor, and composition laws**: containment
   $\mathcal{O}_\infty(y) \subseteq \mathcal{O}_\infty(x)$ and
   $\mathcal{O}_\infty(x) \setminus \mathcal{O}_\infty(y) \subseteq \mathcal{O}_{[\beta+1]}(x)$
   for $y = [f]^\beta(x)$, the successor characterization for $[f]^{\alpha+1}(x)$, and the
   ordinal addition composition law $[f]^{\beta+\eta}(x) = [f]^\eta([f]^\beta(x))$.

## Main declarations

- `Dynamics.IsNextBasicIterate`, `Dynamics.basicIterate`, `Dynamics.basicOrbitPrefix`,
  `Dynamics.basicOrbit`: basic transfinite iterations $[f]^\beta(x)$ and basic orbits.
- `Dynamics.asymptoticOrbit_subset_of_basicIterate`,
  `Dynamics.asymptoticOrbit_diff_subset_basicOrbitPrefix`, `Dynamics.basicIterate_succ_eq_some`,
  `Dynamics.basicIterate_split`, `Dynamics.basicIterate_add_isSome_iff`,
  `Dynamics.basicIterate_add_eq`: inclusion, successor, splitting, and additive composition laws.
-/

public section

open Filter Function Order Set
open scoped Ordinal

namespace Dynamics

section BasicIteration

variable {X : Type*}

/-- `z` is the next basic transfinite iterate above `O` starting at `x`: `z` lies in
`asymptoticOrbit seq x \ O`, exceeds every element of `O` in `asymptoticLt seq x`, and precedes
every other element of `asymptoticOrbit seq x \ O`. -/
def IsNextBasicIterate (seq : ℕ → X → X) (x : X) (O : Set X) (z : X) : Prop :=
  z ∈ asymptoticOrbit seq x ∧ z ∉ O ∧
    (∀ y ∈ O, asymptoticLt seq x y z) ∧
    (∀ w ∈ asymptoticOrbit seq x, w ∉ O → w ≠ z → asymptoticLt seq x z w)

/-- Definitional unfolding of `Dynamics.IsNextBasicIterate`. -/
lemma isNextBasicIterate_def (seq : ℕ → X → X) (x : X) (O : Set X) (z : X) :
    IsNextBasicIterate seq x O z =
      (z ∈ asymptoticOrbit seq x ∧ z ∉ O ∧
        (∀ y ∈ O, asymptoticLt seq x y z) ∧
        (∀ w ∈ asymptoticOrbit seq x, w ∉ O → w ≠ z → asymptoticLt seq x z w)) := by
  rfl

/-- Characterization of `Dynamics.IsNextBasicIterate`. -/
lemma isNextBasicIterate_iff {seq : ℕ → X → X} {x : X} {O : Set X} {z : X} :
    IsNextBasicIterate seq x O z ↔
      z ∈ asymptoticOrbit seq x ∧ z ∉ O ∧
        (∀ y ∈ O, asymptoticLt seq x y z) ∧
        (∀ w ∈ asymptoticOrbit seq x, w ∉ O → w ≠ z → asymptoticLt seq x z w) := by
  rfl

/-- Uniqueness of the next basic transfinite iterate above a set `O`. -/
theorem IsNextBasicIterate.unique {seq : ℕ → X → X} {x : X} {O : Set X} {z₁ z₂ : X}
    (h₁ : IsNextBasicIterate seq x O z₁) (h₂ : IsNextBasicIterate seq x O z₂) : z₁ = z₂ := by
  by_contra hne
  exact asymptoticLt_irrefl seq x z₁
    (asymptoticLt_trans (h₁.2.2.2 z₂ h₂.1 h₂.2.1 (Ne.symm hne))
      (h₂.2.2.2 z₁ h₁.1 h₁.2.1 hne))

private noncomputable def basicIterateStep (seq : ℕ → X → X) (f : X → X) (x : X)
    (β : Ordinal.{0}) (F : ∀ γ : Ordinal.{0}, γ < β → Option X) : Option X := by
  classical
  exact
    if β = 0 then none
    else if β = 1 then some (f x)
    else if ω₁ ≤ β then none
    else
      let O : Set X := {y : X | ∃ γ : Ordinal.{0}, ∃ hlt : γ < β, 1 ≤ γ ∧ F γ hlt = some y}
      if h : (∀ γ : Ordinal.{0}, ∀ hlt : γ < β, 1 ≤ γ → (F γ hlt).isSome) ∧
          ∃ z : X, IsNextBasicIterate seq x O z then
        some (Classical.choose h.2)
      else none

private noncomputable def basicIterateAux (seq : ℕ → X → X) (f : X → X) (x : X) :
    Ordinal.{0} → Option X :=
  Ordinal.lt_wf.fix (basicIterateStep seq f x)

private lemma basicIterateAux_eq (seq : ℕ → X → X) (f : X → X) (x : X) (β : Ordinal.{0}) :
    basicIterateAux seq f x β =
      basicIterateStep seq f x β (fun γ _ ↦ basicIterateAux seq f x γ) :=
  Ordinal.lt_wf.fix_eq _ β

/-- The basic transfinite iterate `[f]^β(x)` (defined as `some y` when `1 ≤ β < ω₁` and the
inductive order-least condition holds, and `none` otherwise). -/
noncomputable def basicIterate (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) :
    Option X :=
  basicIterateAux seq f x β

/-- At ordinal `0`, `Dynamics.basicIterate` is `none`. -/
@[simp]
lemma basicIterate_zero (seq : ℕ → X → X) (f : X → X) (x : X) :
    basicIterate seq f 0 x = none := by
  rw [basicIterate, basicIterateAux_eq, basicIterateStep]
  simp

/-- At ordinal `1`, `Dynamics.basicIterate` equals `some (f x)`. -/
@[simp]
lemma basicIterate_one (seq : ℕ → X → X) (f : X → X) (x : X) :
    basicIterate seq f 1 x = some (f x) := by
  rw [basicIterate, basicIterateAux_eq, basicIterateStep]
  simp

/-- For `ω₁ ≤ β`, `Dynamics.basicIterate` is `none`. -/
lemma basicIterate_of_omega_one_le {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}}
    (h : ω₁ ≤ β) (x : X) : basicIterate seq f β x = none := by
  rw [basicIterate, basicIterateAux_eq, basicIterateStep]
  have h0 : β ≠ 0 := (Ordinal.omega_pos 1 |>.trans_le h).ne'
  have h1 : β ≠ 1 :=
    (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one |>.trans_le h).ne'
  simp [h0, h1, h]

/-- The basic prefix orbit `O_[β](x) = {[f]^α(x) | 1 ≤ α < β}`. -/
def basicOrbitPrefix (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) : Set X :=
  {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < β ∧ basicIterate seq f α x = some y}

/-- Definitional unfolding of `Dynamics.basicOrbitPrefix`. -/
lemma basicOrbitPrefix_def (seq : ℕ → X → X) (f : X → X) (β : Ordinal.{0}) (x : X) :
    basicOrbitPrefix seq f β x =
      {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < β ∧ basicIterate seq f α x = some y} := by
  rfl

/-- Membership criterion for `Dynamics.basicOrbitPrefix`. -/
lemma mem_basicOrbitPrefix_iff {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}} {x y : X} :
    y ∈ basicOrbitPrefix seq f β x ↔
      ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < β ∧ basicIterate seq f α x = some y := by
  rfl

/-- The full basic transfinite orbit `[O](x) = {[f]^α(x) | 1 ≤ α < ω₁}`. -/
def basicOrbit (seq : ℕ → X → X) (f : X → X) (x : X) : Set X :=
  {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ basicIterate seq f α x = some y}

/-- Definitional unfolding of `Dynamics.basicOrbit`. -/
lemma basicOrbit_def (seq : ℕ → X → X) (f : X → X) (x : X) :
    basicOrbit seq f x =
      {y : X | ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ basicIterate seq f α x = some y} := by
  rfl

/-- Membership criterion for `Dynamics.basicOrbit`. -/
lemma mem_basicOrbit_iff {seq : ℕ → X → X} {f : X → X} {x y : X} :
    y ∈ basicOrbit seq f x ↔
      ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ basicIterate seq f α x = some y := by
  rfl

/-- Characterization of `Dynamics.basicIterate` for `1 < β < ω₁`. -/
lemma basicIterate_eq_some_iff_of_one_lt {seq : ℕ → X → X} {f : X → X}
    {β : Ordinal.{0}} (h1 : 1 < β) (hw : β < ω₁) (x z : X) :
    basicIterate seq f β x = some z ↔
      (∀ γ : Ordinal.{0}, 1 ≤ γ → γ < β → (basicIterate seq f γ x).isSome) ∧
        IsNextBasicIterate seq x (basicOrbitPrefix seq f β x) z := by
  classical
  rw [basicIterate, basicIterateAux_eq, basicIterateStep]
  have h0 : β ≠ 0 := (zero_lt_one.trans h1).ne'
  have h1' : β ≠ 1 := h1.ne'
  have hnw : ¬ ω₁ ≤ β := not_le_of_gt hw
  simp only [h0, h1', hnw, ↓reduceIte]
  have hO : {y : X | ∃ γ : Ordinal.{0}, ∃ _ : γ < β, 1 ≤ γ ∧
      basicIterateAux seq f x γ = some y} = basicOrbitPrefix seq f β x := by
    ext y
    simp only [mem_ofPred_eq, mem_basicOrbitPrefix_iff, basicIterate]
    constructor
    · rintro ⟨γ, hlt, h1γ, hy⟩; exact ⟨γ, h1γ, hlt, hy⟩
    · rintro ⟨γ, h1γ, hlt, hy⟩; exact ⟨γ, hlt, h1γ, hy⟩
  constructor
  · intro heq
    split_ifs at heq with hcond
    · injection heq with hzeq
      rw [← hzeq]
      refine ⟨fun γ h1γ hlt ↦ hcond.1 γ hlt h1γ, ?_⟩
      rw [← hO]
      exact Classical.choose_spec hcond.2
  · rintro ⟨hdom, hnext⟩
    have hcond : (∀ γ : Ordinal.{0}, γ < β → 1 ≤ γ → (basicIterateAux seq f x γ).isSome) ∧
        ∃ w : X, IsNextBasicIterate seq x
          {y : X | ∃ γ : Ordinal.{0}, ∃ _ : γ < β, 1 ≤ γ ∧
            basicIterateAux seq f x γ = some y} w :=
      ⟨fun γ hlt h1γ ↦ hdom γ h1γ hlt, z, by rwa [hO]⟩
    have hspec : IsNextBasicIterate seq x (basicOrbitPrefix seq f β x)
        (Classical.choose hcond.2) := hO ▸ Classical.choose_spec hcond.2
    split_ifs
    exact congrArg some (IsNextBasicIterate.unique hspec hnext)

/-- Every defined basic transfinite iterate has ordinal index `1 ≤ β < ω₁`. -/
lemma basicIterate_lt_omega_one {seq : ℕ → X → X} {f : X → X} {β : Ordinal.{0}} {x y : X}
    (h : basicIterate seq f β x = some y) : 1 ≤ β ∧ β < ω₁ := by
  by_cases h0 : β = 0
  · subst h0; simp at h
  have h1 : 1 ≤ β := Order.one_le_iff_ne_zero.mpr h0
  refine ⟨h1, ?_⟩
  by_contra! hle
  rw [basicIterate_of_omega_one_le hle] at h
  cases h

/-- Basic transfinite iteration domains are downward closed on `[1, β]`. -/
lemma basicIterate_isSome_of_le {seq : ℕ → X → X} {f : X → X} {α β : Ordinal.{0}} {x : X}
    (h1 : 1 ≤ α) (hle : α ≤ β) (h : (basicIterate seq f β x).isSome) :
    (basicIterate seq f α x).isSome := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  have hbounds := basicIterate_lt_omega_one hy
  have h1β : 1 < β := h1.trans_lt hlt
  exact ((basicIterate_eq_some_iff_of_one_lt h1β hbounds.2 x y).mp hy).1 α h1 hlt

/-- Under finite convergence, every defined basic transfinite iterate lies in
`Dynamics.asymptoticOrbit seq x`. -/
theorem basicIterate_mem_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X}
    (hy : basicIterate seq f β x = some y) : y ∈ asymptoticOrbit seq x := by
  have ⟨h1, hw⟩ := basicIterate_lt_omega_one hy
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [basicIterate_one] at hy
    injection hy with hfx
    subst hfx
    exact mapOrbit_subset_asymptoticOrbit h x (map_mem_mapOrbit f x)
  · exact ((basicIterate_eq_some_iff_of_one_lt hlt hw x y).mp hy).2.1

/-- Earlier basic transfinite iterates strictly precede later ones in
`Dynamics.asymptoticLt seq x`. -/
theorem asymptoticLt_of_basicIterate_lt {seq : ℕ → X → X} {f : X → X}
    {α β : Ordinal.{0}} {x y z : X}
    (h1 : 1 ≤ α) (hlt : α < β) (hy : basicIterate seq f α x = some y)
    (hz : basicIterate seq f β x = some z) : asymptoticLt seq x y z := by
  have h1β : 1 < β := h1.trans_lt hlt
  have hw := (basicIterate_lt_omega_one hz).2
  have hnext := ((basicIterate_eq_some_iff_of_one_lt h1β hw x z).mp hz).2
  exact hnext.2.2.1 y ⟨α, h1, hlt, hy⟩

/-- Every basic transfinite iterate `[f]^β(x)` lies outside
`Dynamics.basicOrbitPrefix seq f β x`. -/
theorem basicIterate_not_mem_prefix {seq : ℕ → X → X} {f : X → X}
    {β : Ordinal.{0}} {x y : X}
    (hy : basicIterate seq f β x = some y) : y ∉ basicOrbitPrefix seq f β x := by
  rintro ⟨α, h1, hlt, hα⟩
  exact asymptoticLt_irrefl seq x y (asymptoticLt_of_basicIterate_lt h1 hlt hα hy)

/-- Basic transfinite iterates at distinct indices starting from the same `x` are distinct. -/
theorem basicIterate_injective {seq : ℕ → X → X} {f : X → X}
    {α β : Ordinal.{0}} {x y : X}
    (hα : basicIterate seq f α x = some y) (hβ : basicIterate seq f β x = some y) :
    α = β := by
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exfalso
    exact asymptoticLt_irrefl seq x y
      (asymptoticLt_of_basicIterate_lt (basicIterate_lt_omega_one hα).1 hlt hα hβ)
  · rfl
  · exfalso
    exact asymptoticLt_irrefl seq x y
      (asymptoticLt_of_basicIterate_lt (basicIterate_lt_omega_one hβ).1 hgt hβ hα)

/-- Any point of `asymptoticOrbit seq x` strictly preceding `[f]^β(x)` lies in `O_[β](x)`. -/
lemma basicIterate_mem_prefix_of_lt {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y z : X}
    (hz : basicIterate seq f β x = some z) (hy : y ∈ asymptoticOrbit seq x)
    (hlt : asymptoticLt seq x y z) : y ∈ basicOrbitPrefix seq f β x := by
  have ⟨h1, hw⟩ := basicIterate_lt_omega_one hz
  rcases eq_or_lt_of_le h1 with rfl | h1β
  · rw [basicIterate_one] at hz
    injection hz with hfz
    subst hfz
    by_cases heq : y = f x
    · subst heq; exact absurd hlt (asymptoticLt_irrefl seq x _)
    · exfalso
      exact asymptoticLt_irrefl seq x y
        (asymptoticLt_trans hlt (asymptoticLt_of_isFinitelyConvergent h hy heq))
  · by_contra hnot
    have hne : y ≠ z := asymptoticLt_ne hlt
    have hnext := ((basicIterate_eq_some_iff_of_one_lt h1β hw x z).mp hz).2
    exact asymptoticLt_irrefl seq x y
      (asymptoticLt_trans hlt (hnext.2.2.2 y hy hnot hne))

/-- Every prefix orbit `O_[β](x)` is contained in `asymptoticOrbit seq x`. -/
lemma basicOrbitPrefix_subset_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) (β : Ordinal.{0}) (x : X) :
    basicOrbitPrefix seq f β x ⊆ asymptoticOrbit seq x := by
  rintro y ⟨α, _, _, hy⟩
  exact basicIterate_mem_asymptoticOrbit h hy

/-- If `[f]^β(x) = some y`, then `asymptoticOrbit seq y ⊆ asymptoticOrbit seq x`. -/
theorem asymptoticOrbit_subset_of_basicIterate {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X}
    (hy : basicIterate seq f β x = some y) :
    asymptoticOrbit seq y ⊆ asymptoticOrbit seq x := by
  intro z hz
  have hy_mem : y ∈ asymptoticOrbit seq x := basicIterate_mem_asymptoticOrbit h hy
  rw [mem_asymptoticOrbit_iff] at hy_mem hz ⊢
  filter_upwards [hy_mem, hz] with n hyn hzn
  exact mapOrbit_subset_of_mem hyn hzn

/-- If `[f]^β(x) = some y`, then every element of `asymptoticOrbit seq x \ asymptoticOrbit seq y`
belongs to `O_[β+1](x)`. -/
theorem asymptoticOrbit_diff_subset_basicOrbitPrefix {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y : X}
    (hy : basicIterate seq f β x = some y) :
    asymptoticOrbit seq x \ asymptoticOrbit seq y ⊆ basicOrbitPrefix seq f (β + 1) x := by
  rintro z ⟨hz_mem, hz_not⟩
  by_contra hnot
  have h1β := basicIterate_lt_omega_one hy
  have hne : z ≠ y := by
    rintro rfl
    exact hnot ⟨β, h1β.1, Order.lt_succ β, hy⟩
  have hyz : asymptoticLt seq x y z := by
    rcases eq_or_lt_of_le h1β.1 with rfl | h1lt
    · rw [basicIterate_one] at hy
      injection hy with hfx
      subst hfx
      exact asymptoticLt_of_isFinitelyConvergent h hz_mem hne
    · have hnot' : z ∉ basicOrbitPrefix seq f β x :=
        fun ⟨α, h1α, hlt, hα⟩ ↦ hnot ⟨α, h1α, hlt.trans (Order.lt_succ β), hα⟩
      exact ((basicIterate_eq_some_iff_of_one_lt h1lt h1β.2 x y).mp hy).2.2.2.2 z hz_mem hnot' hne
  apply hz_not
  rw [mem_asymptoticOrbit_iff]
  have hyz_ev := (asymptoticLt_iff_eventually.mp hyz).2.2
  filter_upwards [hyz_ev] with n hn
  rcases orbitLt_iff.mp hn with ⟨_, hz_on, k, hk1, hky, hno⟩
  rcases mem_mapOrbit_iff.mp hz_on with ⟨m, hm1, hmz⟩
  have hkm : k < m := by
    by_contra! hle
    exact hno m hm1 hle hmz
  exact mem_mapOrbit_iff.mpr ⟨m - k, by omega, by
    rw [← hky, ← Function.iterate_add_apply (seq n) (m - k) k x,
      Nat.sub_add_cancel hkm.le, hmz]⟩

private lemma orbitLt_of_not_mem_prefix {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y z : X}
    (hy : basicIterate seq f β x = some y) (hz : z ∈ asymptoticOrbit seq x)
    (hnot : z ∉ basicOrbitPrefix seq f (β + 1) x) : asymptoticLt seq x y z := by
  have h1β := basicIterate_lt_omega_one hy
  have hne : z ≠ y := fun hzy ↦ hnot ⟨β, h1β.1, Order.lt_succ β, hzy ▸ hy⟩
  rcases eq_or_lt_of_le h1β.1 with rfl | h1lt
  · rw [basicIterate_one] at hy
    injection hy with hfx
    subst hfx
    exact asymptoticLt_of_isFinitelyConvergent h hz hne
  · have hnot' : z ∉ basicOrbitPrefix seq f β x :=
      fun ⟨α, h1α, hlt, hα⟩ ↦ hnot ⟨α, h1α, hlt.trans (Order.lt_succ β), hα⟩
    exact ((basicIterate_eq_some_iff_of_one_lt h1lt h1β.2 x y).mp hy).2.2.2.2 z hz hnot' hne

/-- Successor existence criterion for `Dynamics.basicIterate`: given `[f]^α(x) = some y`,
`[f]^(α+1)(x)` exists if and only if `f y ∉ O_[α+1](x)`. -/
theorem basicIterate_succ_isSome_iff {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {α : Ordinal.{0}} {x y : X}
    (hy : basicIterate seq f α x = some y) :
    (basicIterate seq f (α + 1) x).isSome ↔ f y ∉ basicOrbitPrefix seq f (α + 1) x := by
  classical
  have ⟨h1α, hwα⟩ := basicIterate_lt_omega_one hy
  have hwsucc : α + 1 < ω₁ :=
    (Ordinal.isPrincipal_add_omega 1) hwα (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
  have hy_mem : y ∈ asymptoticOrbit seq x := basicIterate_mem_asymptoticOrbit h hy
  have hfy_mem : f y ∈ asymptoticOrbit seq x := by
    have hfy_y : f y ∈ asymptoticOrbit seq y :=
      mapOrbit_subset_asymptoticOrbit h y (map_mem_mapOrbit f y)
    exact asymptoticOrbit_subset_of_basicIterate h hy hfy_y
  constructor
  · intro hs hfymem
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
    rcases hfymem with ⟨γ, h1γ, hltγ, hγ⟩
    have hleγ : γ ≤ α := Order.lt_succ_iff.mp hltγ
    have hy_ev := mem_asymptoticOrbit_iff.mp hy_mem
    have hf_ev := isFinitelyConvergent_iff_eventually.mp h y
    have hγy : asymptoticLe seq x (f y) y := by
      rcases eq_or_lt_of_le hleγ with rfl | hlt_y
      · rw [hy] at hγ; injection hγ with heq; exact asymptoticLe_iff.mpr (Or.inr heq.symm)
      · exact asymptoticLe_iff.mpr (Or.inl (asymptoticLt_of_basicIterate_lt h1γ hlt_y hγ hy))
    have hlt_ev : ∀ᶠ n : ℕ in atTop,
        y ∈ mapOrbit (seq n) x ∧ f y ∈ mapOrbit (seq n) x ∧
          (f y = y ∨ orbitLt (seq n) x (f y) y) := by
      rcases asymptoticLe_iff.mp hγy with hlt_fy | heq
      · filter_upwards [hy_ev, (asymptoticLt_iff_eventually.mp hlt_fy).2.2] with n hyn hlt_n
        exact ⟨hyn, (orbitLt_iff.mp hlt_n).1, Or.inr hlt_n⟩
      · filter_upwards [hy_ev] with n hyn
        exact ⟨hyn, by rw [heq]; exact hyn, Or.inl heq⟩
    have hyz : asymptoticLt seq x y z :=
      asymptoticLt_of_basicIterate_lt h1α (Order.lt_succ α) hy hz
    have hyz_ev := (asymptoticLt_iff_eventually.mp hyz).2.2
    obtain ⟨n, _, ⟨hyn, hfyn, hord⟩, hn_eq, hyz_n⟩ :=
      (hy_ev.and (hlt_ev.and (hf_ev.and hyz_ev))).exists
    have hy_ex : ∃ k : ℕ, 1 ≤ k ∧ (seq n)^[k] x = y := mem_mapOrbit_iff.mp hyn
    let ky := Nat.find hy_ex
    have hky : 1 ≤ ky ∧ (seq n)^[ky] x = y := Nat.find_spec hy_ex
    have hjm : ∃ j : ℕ, 1 ≤ j ∧ j ≤ ky ∧ (seq n)^[j] x = f y := by
      rcases hord with heq | hlt_n
      · exact ⟨ky, hky.1, le_rfl, hky.2.trans heq.symm⟩
      · rcases orbitLt_iff.mp hlt_n with ⟨_, _, j, hj1, hjy, hno⟩
        by_cases hjk : j ≤ ky
        · exact ⟨j, hj1, hjk, hjy⟩
        · exfalso
          exact hno ky hky.1 (Nat.le_of_not_le hjk) hky.2
    rcases hjm with ⟨j0, hj01, hj0le, hj0eq⟩
    have hnext_eq : (seq n)^[ky + 1] x = (seq n)^[j0] x := by
      rw [Function.iterate_succ_apply', hky.2, hn_eq, hj0eq]
    have hcycle : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, 1 ≤ t ∧ t ≤ ky ∧ (seq n)^[m] x = (seq n)^[t] x := by
      intro m hm1
      by_cases hmle : m ≤ ky
      · exact ⟨m, hm1, hmle, rfl⟩
      · have hper : ∀ d : ℕ, ∃ t : ℕ, 1 ≤ t ∧ t ≤ ky ∧
            (seq n)^[ky + 1 + d] x = (seq n)^[t] x := by
          intro d
          induction d with
          | zero => exact ⟨j0, hj01, hj0le, hnext_eq⟩
          | succ d ih =>
            rcases ih with ⟨t, ht1, htle, hteq⟩
            rw [← Nat.add_assoc, Function.iterate_succ_apply', hteq]
            by_cases htl : t < ky
            · exact ⟨t + 1, by omega, by omega, (Function.iterate_succ_apply' (seq n) t x).symm⟩
            · have hteqk : t = ky := by omega
              subst hteqk
              exact ⟨j0, hj01, hj0le,
                by rw [← Function.iterate_succ_apply' (seq n) ky x]; exact hnext_eq⟩
        obtain ⟨t, ht1, htle, hteq⟩ := hper (m - (ky + 1))
        refine ⟨t, ht1, htle, ?_⟩
        rw [← show ky + 1 + (m - (ky + 1)) = m by omega]
        exact hteq
    rcases orbitLt_iff.mp hyz_n with ⟨_, hz_on, kz, hkz1, hkz_eq, hno_z⟩
    rcases mem_mapOrbit_iff.mp hz_on with ⟨m, hm1, hmz⟩
    obtain ⟨t, ht1, htle, hteq⟩ := hcycle m hm1
    have htz : (seq n)^[t] x = z := hteq.symm.trans hmz
    have hky_le_kz : ky ≤ kz := Nat.find_min' hy_ex ⟨hkz1, hkz_eq⟩
    rcases lt_or_eq_of_le htle with hlt_ky | rfl
    · exact absurd htz (hno_z t ht1 (hlt_ky.le.trans hky_le_kz))
    · exact absurd (hky.2.symm.trans htz) (asymptoticLt_ne hyz)
  · intro hfynot
    have hdom : ∀ γ : Ordinal.{0}, 1 ≤ γ → γ < α + 1 → (basicIterate seq f γ x).isSome := by
      intro γ h1γ hltγ
      exact basicIterate_isSome_of_le h1γ (Order.lt_succ_iff.mp hltγ)
        (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
    have hlt_fy : asymptoticLt seq x y (f y) :=
      orbitLt_of_not_mem_prefix h hy hfy_mem hfynot
    have hnext : IsNextBasicIterate seq x (basicOrbitPrefix seq f (α + 1) x) (f y) := by
      refine ⟨hfy_mem, hfynot, ?_, ?_⟩
      · rintro u ⟨γ, h1γ, hltγ, hγ⟩
        have hleγ : γ ≤ α := Order.lt_succ_iff.mp hltγ
        rcases eq_or_lt_of_le hleγ with rfl | hlt_y
        · rw [hy] at hγ; injection hγ with heq; subst heq; exact hlt_fy
        · exact asymptoticLt_trans (asymptoticLt_of_basicIterate_lt h1γ hlt_y hγ hy) hlt_fy
      · intro w hw hwnot hwne
        have hyw : asymptoticLt seq x y w := orbitLt_of_not_mem_prefix h hy hw hwnot
        rw [asymptoticLt_iff_eventually]
        refine ⟨hfy_mem, hw, ?_⟩
        have hy_fy_ev := (asymptoticLt_iff_eventually.mp hlt_fy).2.2
        have hyw_ev := (asymptoticLt_iff_eventually.mp hyw).2.2
        have hf_ev := isFinitelyConvergent_iff_eventually.mp h y
        filter_upwards [hy_fy_ev, hyw_ev, hf_ev] with n hfy_n hyw_n hfn
        rcases orbitLt_iff.mp hfy_n with ⟨_, hfy_on, _, _, _, _⟩
        rcases orbitLt_iff.mp hyw_n with ⟨_, hw_on, ky', hky'1, hky'_eq, hno_w⟩
        refine orbitLt_iff.mpr ⟨hfy_on, hw_on, ky' + 1, by omega, ?_, fun j hj1 hjle hjeq ↦ ?_⟩
        · rw [Function.iterate_succ_apply', hky'_eq, hfn]
        · rcases lt_or_eq_of_le hjle with hjk | rfl
          · exact hno_w j hj1 (Nat.lt_succ_iff.mp hjk) hjeq
          · have hfw : (seq n)^[ky' + 1] x = f y := by
              rw [Function.iterate_succ_apply', hky'_eq, hfn]
            exact hwne (hfw.symm.trans hjeq).symm
    have h1succ : 1 < α + 1 := Order.lt_succ_of_le h1α
    exact Option.isSome_iff_exists.mpr
      ⟨f y, (basicIterate_eq_some_iff_of_one_lt h1succ hwsucc x (f y)).mpr ⟨hdom, hnext⟩⟩

/-- When `[f]^α(x) = some y` and `f y ∉ O_[α+1](x)`, `[f]^(α+1)(x) = some (f y)`. -/
theorem basicIterate_succ_eq_some {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {α : Ordinal.{0}} {x y : X}
    (hy : basicIterate seq f α x = some y) (hnot : f y ∉ basicOrbitPrefix seq f (α + 1) x) :
    basicIterate seq f (α + 1) x = some (f y) := by
  have ⟨h1α, hwα⟩ := basicIterate_lt_omega_one hy
  have hwsucc : α + 1 < ω₁ :=
    (Ordinal.isPrincipal_add_omega 1) hwα (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
  have h1succ : 1 < α + 1 := Order.lt_succ_of_le h1α
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((basicIterate_succ_isSome_iff h hy).mpr hnot)
  have hfy_mem : f y ∈ asymptoticOrbit seq x :=
    asymptoticOrbit_subset_of_basicIterate h hy
      (mapOrbit_subset_asymptoticOrbit h y (map_mem_mapOrbit f y))
  have hz_next := ((basicIterate_eq_some_iff_of_one_lt h1succ hwsucc x z).mp hz).2
  by_cases hzeq : z = f y
  · rwa [← hzeq]
  · exfalso
    have hlt_z_fy : asymptoticLt seq x z (f y) := hz_next.2.2.2 (f y) hfy_mem hnot (Ne.symm hzeq)
    have hyz : asymptoticLt seq x y z :=
      asymptoticLt_of_basicIterate_lt h1α (Order.lt_succ α) hy hz
    have hyz_ev := (asymptoticLt_iff_eventually.mp hyz).2.2
    have hzy_ev := (asymptoticLt_iff_eventually.mp hlt_z_fy).2.2
    have hf_ev := isFinitelyConvergent_iff_eventually.mp h y
    obtain ⟨n, hyz_n, hzy_n, hfn⟩ :=
      (Eventually.and hyz_ev (Eventually.and hzy_ev hf_ev)).exists
    rcases orbitLt_iff.mp hyz_n with ⟨_, _, ky, hky1, hky_eq, hno_z⟩
    rcases orbitLt_iff.mp hzy_n with ⟨_, _, kz, hkz1, hkz_eq, hno_fy⟩
    have hkyz : ky < kz := by
      by_contra! hle
      exact hno_z kz hkz1 hle hkz_eq
    have hfy_le : kz < ky + 1 := by
      by_contra! hle
      have hky1_eq : (seq n)^[ky + 1] x = f y := by
        rw [Function.iterate_succ_apply', hky_eq, hfn]
      exact hno_fy (ky + 1) (by omega) hle hky1_eq
    omega

/-- Compatibility of asymptotic hitting order on `O_∞(y) \ O_[β+1](x)` when `[f]^β(x) = some y`. -/
theorem asymptoticLt_of_basicIterate_iff {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y a b : X}
    (hy : basicIterate seq f β x = some y)
    (ha_y : a ∈ asymptoticOrbit seq y) (hb_y : b ∈ asymptoticOrbit seq y)
    (ha_not : a ∉ basicOrbitPrefix seq f (β + 1) x)
    (hb_not : b ∉ basicOrbitPrefix seq f (β + 1) x) :
    asymptoticLt seq x a b ↔ asymptoticLt seq y a b := by
  classical
  have hsub := asymptoticOrbit_subset_of_basicIterate h hy
  have ha_x : a ∈ asymptoticOrbit seq x := hsub ha_y
  have hb_x : b ∈ asymptoticOrbit seq x := hsub hb_y
  have hya : asymptoticLt seq x y a := orbitLt_of_not_mem_prefix h hy ha_x ha_not
  have hyb : asymptoticLt seq x y b := orbitLt_of_not_mem_prefix h hy hb_x hb_not
  have hya_ev := (asymptoticLt_iff_eventually.mp hya).2.2
  have hyb_ev := (asymptoticLt_iff_eventually.mp hyb).2.2
  constructor
  · intro hab
    rw [asymptoticLt_iff_eventually] at hab ⊢
    refine ⟨ha_y, hb_y, ?_⟩
    filter_upwards [hya_ev, hyb_ev, hab.2.2] with n hya_n hyb_n hab_n
    rcases orbitLt_iff.mp hya_n with ⟨hy_on, _, ky, hky1, hky_eq, hno_a⟩
    rcases orbitLt_iff.mp hyb_n with ⟨_, _, ky', hky'1, hky'_eq, hno_b⟩
    have hy_ex : ∃ k : ℕ, 1 ≤ k ∧ (seq n)^[k] x = y := mem_mapOrbit_iff.mp hy_on
    let k0 := Nat.find hy_ex
    have hk0 : 1 ≤ k0 ∧ (seq n)^[k0] x = y := Nat.find_spec hy_ex
    have hk0_le_a : k0 ≤ ky := Nat.find_min' hy_ex ⟨hky1, hky_eq⟩
    have hk0_le_b : k0 ≤ ky' := Nat.find_min' hy_ex ⟨hky'1, hky'_eq⟩
    rcases orbitLt_iff.mp hab_n with ⟨_, hb_on, ka, hka1, hka_eq, hno_ab⟩
    have hka_gt : k0 < ka := by
      by_contra! hle
      exact hno_a ka hka1 (hle.trans hk0_le_a) hka_eq
    refine orbitLt_iff.mpr ⟨?_, ?_, ka - k0, by omega, ?_, fun j hj1 hjle hjb ↦ ?_⟩
    · exact mem_mapOrbit_iff.mpr ⟨ka - k0, by omega, by
        rw [← hk0.2, ← Function.iterate_add_apply (seq n) (ka - k0) k0 x,
          Nat.sub_add_cancel hka_gt.le, hka_eq]⟩
    · rcases mem_mapOrbit_iff.mp hb_on with ⟨mb, hmb1, hmb_eq⟩
      have hmb_gt : k0 < mb := by
        by_contra! hle
        exact hno_b mb hmb1 (hle.trans hk0_le_b) hmb_eq
      exact mem_mapOrbit_iff.mpr ⟨mb - k0, by omega, by
        rw [← hk0.2, ← Function.iterate_add_apply (seq n) (mb - k0) k0 x,
          Nat.sub_add_cancel hmb_gt.le, hmb_eq]⟩
    · rw [← hk0.2, ← Function.iterate_add_apply (seq n) (ka - k0) k0 x,
        Nat.sub_add_cancel hka_gt.le, hka_eq]
    · refine hno_ab (k0 + j) (by omega) (by omega) ?_
      rw [Nat.add_comm k0 j, Function.iterate_add_apply, hk0.2, hjb]
  · intro hab
    rw [asymptoticLt_iff_eventually] at hab ⊢
    refine ⟨ha_x, hb_x, ?_⟩
    filter_upwards [hyb_ev, hab.2.2] with n hyb_n hab_n
    rcases orbitLt_iff.mp hyb_n with ⟨_, _, ky', hky'1, hky'_eq, hno_b⟩
    rcases orbitLt_iff.mp hab_n with ⟨_, _, ka, hka1, hka_eq, hno_ab⟩
    refine orbitLt_iff.mpr
      ⟨mem_mapOrbit_iff.mpr ⟨ky' + ka, by omega, ?_⟩, mem_mapOrbit_iff.mpr ?_,
       ky' + ka, by omega, ?_, fun j hj1 hjle hjb ↦ ?_⟩
    · rw [Nat.add_comm, Function.iterate_add_apply, hky'_eq, hka_eq]
    · obtain ⟨hb_on, _, _⟩ := (orbitLt_iff.mp hab_n).2
      rcases mem_mapOrbit_iff.mp hb_on with ⟨mb, hmb1, hmb_eq⟩
      exact ⟨ky' + mb, by omega, by
        rw [Nat.add_comm, Function.iterate_add_apply, hky'_eq, hmb_eq]⟩
    · rw [Nat.add_comm, Function.iterate_add_apply, hky'_eq, hka_eq]
    · by_cases hjk : j ≤ ky'
      · exact hno_b j hj1 hjk hjb
      · refine hno_ab (j - ky') (by omega) (by omega) ?_
        rw [← hky'_eq, ← Function.iterate_add_apply (seq n) (j - ky') ky' x,
          Nat.sub_add_cancel (by omega : ky' ≤ j), hjb]

private lemma iterate_mod_eq_of_periodic (g : X → X) {y : X} {p : ℕ}
    (hp : 0 < p) (hper : g^[p] y = y) (m : ℕ) : g^[m] y = g^[m % p] y := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < p
    · rw [Nat.mod_eq_of_lt hm]
    · have hlt : m - p < m := by omega
      have hdiv : (m - p) % p = m % p := by
        conv_rhs => rw [show m = (m - p) + p by omega, Nat.add_mod_right]
      conv_lhs => rw [show m = (m - p) + p by omega, Function.iterate_add_apply, hper]
      rw [ih (m - p) hlt, hdiv]

private lemma orbit_cycle_lt_of_mem_asymptoticOrbit {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β : Ordinal.{0}} {x y w z : X}
    (hy : basicIterate seq f β x = some y)
    (hw_y : w ∈ asymptoticOrbit seq y) (hw_pre : w ∈ basicOrbitPrefix seq f (β + 1) x)
    (hz_x : z ∈ asymptoticOrbit seq x) (hz_not : z ∉ basicOrbitPrefix seq f (β + 1) x) :
    asymptoticLt seq y z w := by
  classical
  have hyz : asymptoticLt seq x y z := orbitLt_of_not_mem_prefix h hy hz_x hz_not
  have hyz_ne : y ≠ z := asymptoticLt_ne hyz
  have hwz_ne : w ≠ z := fun hweq ↦ hz_not (hweq ▸ hw_pre)
  have hwy : asymptoticLe seq x w y := by
    rcases hw_pre with ⟨α, h1α, hltα, hα⟩
    rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hltα) with rfl | hlt
    · rw [hy] at hα; injection hα with heq; exact asymptoticLe_iff.mpr (Or.inr heq.symm)
    · exact asymptoticLe_iff.mpr (Or.inl (asymptoticLt_of_basicIterate_lt h1α hlt hα hy))
  have hz_y : z ∈ asymptoticOrbit seq y := by
    by_contra hz_not_y
    exact hz_not (asymptoticOrbit_diff_subset_basicOrbitPrefix h hy ⟨hz_x, hz_not_y⟩)
  rw [asymptoticLt_iff_eventually]
  refine ⟨hz_y, hw_y, ?_⟩
  have hyz_ev := (asymptoticLt_iff_eventually.mp hyz).2.2
  have hw_ev := mem_asymptoticOrbit_iff.mp hw_y
  have hz_y_ev := mem_asymptoticOrbit_iff.mp hz_y
  have hwy_ev : ∀ᶠ n : ℕ in atTop, y ∈ mapOrbit (seq n) x ∧
      (w = y ∨ orbitLt (seq n) x w y) := by
    rcases asymptoticLe_iff.mp hwy with hlt | rfl
    · filter_upwards [(asymptoticLt_iff_eventually.mp hlt).2.2] with n hn
      exact ⟨(orbitLt_iff.mp hn).2.1, Or.inr hn⟩
    · filter_upwards [mem_asymptoticOrbit_iff.mp (basicIterate_mem_asymptoticOrbit h hy)] with n hn
      exact ⟨hn, Or.inl rfl⟩
  filter_upwards [hyz_ev, hw_ev, hz_y_ev, hwy_ev] with n hyz_n hw_n hz_y_n ⟨_, hwy_n⟩
  rcases orbitLt_iff.mp hyz_n with ⟨_, _, hy_hit, hhy1, hy_eq, hno_z⟩
  have hkw : ∃ kw : ℕ, 1 ≤ kw ∧ kw ≤ hy_hit ∧ (seq n)^[kw] x = w := by
    rcases hwy_n with rfl | hwy_lt
    · exact ⟨hy_hit, hhy1, le_rfl, hy_eq⟩
    · rcases orbitLt_iff.mp hwy_lt with ⟨_, _, kw, hkw1, hkw_eq, hno_y⟩
      have hkw_le : kw ≤ hy_hit := by
        by_contra! hgt
        exact hno_y hy_hit hhy1 hgt.le hy_eq
      exact ⟨kw, hkw1, hkw_le, hkw_eq⟩
  rcases hkw with ⟨kw, hkw1, hkw_le, hkw_eq⟩
  have hzy_ex : ∃ m : ℕ, 1 ≤ m ∧ (seq n)^[m] y = z := mem_mapOrbit_iff.mp hz_y_n
  let tz := Nat.find hzy_ex
  have htz : 1 ≤ tz ∧ (seq n)^[tz] y = z := Nat.find_spec hzy_ex
  refine orbitLt_iff.mpr ⟨hz_y_n, hw_n, tz, htz.1, htz.2, fun j hj1 hjle hjw ↦ ?_⟩
  have hjlt : j < tz := by
    rcases eq_or_lt_of_le hjle with rfl | hlt
    · exact False.elim (hwz_ne (hjw.symm.trans htz.2))
    · exact hlt
  let p := (hy_hit - kw) + j
  have hp : 0 < p := by omega
  have hper : (seq n)^[p] y = y := by
    rw [Function.iterate_add_apply, hjw, ← hkw_eq, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hkw_le, hy_eq]
  have hrem : (seq n)^[tz % p] y = z := by
    rw [← iterate_mod_eq_of_periodic (seq n) hp hper tz, htz.2]
  have hmod_lt : tz % p < p := Nat.mod_lt tz hp
  rcases Nat.eq_zero_or_pos (tz % p) with h0 | hr1
  · rw [h0] at hrem
    exact hyz_ne hrem
  · by_cases hrj : tz % p ≤ j
    · have hlt_tz : tz % p < tz := hrj.trans_lt hjlt
      exact Nat.find_min hzy_ex hlt_tz ⟨hr1, hrem⟩
    · have hgap1 : 1 ≤ tz % p - j := by omega
      have hgap2 : kw + (tz % p - j) ≤ hy_hit := by omega
      have hwrap : (seq n)^[kw + (tz % p - j)] x = z := by
        rw [Nat.add_comm kw _, Function.iterate_add_apply, hkw_eq, ← hjw,
          ← Function.iterate_add_apply, show (tz % p - j) + j = tz % p by omega, hrem]
      exact hno_z (kw + (tz % p - j)) (by omega) hgap2 hwrap

private lemma basicIterate_split_aux {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β η : Ordinal.{0}} {x y : X}
    (h1β : 1 ≤ β) (hy : basicIterate seq f β x = some y) :
    ∀ γ : Ordinal.{0}, 1 ≤ γ → γ ≤ η → ∀ u : X,
      basicIterate seq f (β + γ) x = some u → basicIterate seq f γ y = some u := by
  intro γ h1γ hγη u hu
  induction γ using Ordinal.lt_wf.induction generalizing u with
  | ind γ ih =>
  have hbu := basicIterate_lt_omega_one hu
  rcases eq_or_lt_of_le h1γ with rfl | h1lt
  · have hnot : f y ∉ basicOrbitPrefix seq f (β + 1) x :=
      (basicIterate_succ_isSome_iff h hy).mp (Option.isSome_iff_exists.mpr ⟨u, hu⟩)
    have heq := basicIterate_succ_eq_some h hy hnot
    rw [heq] at hu
    injection hu with hfu
    rw [basicIterate_one, hfu]
  · have hle_ba : γ ≤ β + γ := by simp
    have hwγ : γ < ω₁ := hle_ba.trans_lt hbu.2
    have hdom : ∀ α : Ordinal.{0}, 1 ≤ α → α < γ → (basicIterate seq f α y).isSome := by
      intro α h1α hlt
      have hle : β + α ≤ β + γ := add_le_add_right hlt.le β
      have h1ba : 1 ≤ β + α := h1β.trans le_self_add
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (basicIterate_isSome_of_le h1ba hle (Option.isSome_iff_exists.mpr ⟨u, hu⟩))
      exact Option.isSome_iff_exists.mpr ⟨v, ih α hlt h1α (hlt.le.trans hγη) v hv⟩
    have hpre : ∀ w : X, w ∈ basicOrbitPrefix seq f γ y ↔
        ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < γ ∧ basicIterate seq f (β + α) x = some w := by
      intro w
      constructor
      · rintro ⟨α, h1α, hlt, hw⟩
        have hle : β + α ≤ β + γ := add_le_add_right hlt.le β
        have h1ba : 1 ≤ β + α := h1β.trans le_self_add
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
          (basicIterate_isSome_of_le h1ba hle (Option.isSome_iff_exists.mpr ⟨u, hu⟩))
        have hvy := ih α hlt h1α (hlt.le.trans hγη) v hv
        rw [hvy] at hw
        injection hw with hvw
        exact ⟨α, h1α, hlt, hvw ▸ hv⟩
      · rintro ⟨α, h1α, hlt, hw⟩
        exact ⟨α, h1α, hlt, ih α hlt h1α (hlt.le.trans hγη) w hw⟩
    have hnot_pre_succ : ∀ {ξ : Ordinal.{0}} {v : X}, β < ξ →
        basicIterate seq f ξ x = some v → v ∉ basicOrbitPrefix seq f (β + 1) x := by
      intro ξ v hlt hv ⟨ι, h1ι, hltι, hι⟩
      have hi_le : ι ≤ β := Order.lt_succ_iff.mp hltι
      have heq := basicIterate_injective hι hv
      exact (hi_le.trans_lt hlt).ne heq
    have hu_not_pre1 : u ∉ basicOrbitPrefix seq f (β + 1) x :=
      hnot_pre_succ (lt_add_of_pos_right β (zero_lt_one.trans h1lt)) hu
    have hu_y : u ∈ asymptoticOrbit seq y := by
      by_contra hnu
      exact hu_not_pre1 (asymptoticOrbit_diff_subset_basicOrbitPrefix h hy
        ⟨basicIterate_mem_asymptoticOrbit h hu, hnu⟩)
    have hu_not_pre : u ∉ basicOrbitPrefix seq f γ y := by
      intro hmem
      obtain ⟨α, _, hlt, hba⟩ := (hpre u).mp hmem
      exact (add_lt_add_right hlt β).ne (basicIterate_injective hba hu)
    have h1bg : 1 < β + γ := h1β.trans_lt (lt_add_of_pos_right β (zero_lt_one.trans h1lt))
    have hu_next := ((basicIterate_eq_some_iff_of_one_lt h1bg hbu.2 x u).mp hu).2
    refine (basicIterate_eq_some_iff_of_one_lt h1lt hwγ y u).mpr ⟨hdom, hu_y, hu_not_pre, ?_, ?_⟩
    · intro v hv
      obtain ⟨α, h1α, hlt, hba⟩ := (hpre v).mp hv
      have hv_y : v ∈ asymptoticOrbit seq y :=
        basicIterate_mem_asymptoticOrbit h ((mem_basicOrbitPrefix_iff.mp hv).choose_spec.2.2)
      have hv_not1 : v ∉ basicOrbitPrefix seq f (β + 1) x :=
        hnot_pre_succ (lt_add_of_pos_right β (zero_lt_one.trans_le h1α)) hba
      have hlt_x : asymptoticLt seq x v u :=
        asymptoticLt_of_basicIterate_lt (h1β.trans le_self_add) (add_lt_add_right hlt β) hba hu
      exact (asymptoticLt_of_basicIterate_iff h hy hv_y hu_y hv_not1 hu_not_pre1).mp hlt_x
    · intro w hw_y hw_not hw_ne
      by_cases hw_pre1 : w ∈ basicOrbitPrefix seq f (β + 1) x
      · exact orbit_cycle_lt_of_mem_asymptoticOrbit h hy hw_y hw_pre1
          (basicIterate_mem_asymptoticOrbit h hu) hu_not_pre1
      · have hw_x : w ∈ asymptoticOrbit seq x := asymptoticOrbit_subset_of_basicIterate h hy hw_y
        have hw_not_bg : w ∉ basicOrbitPrefix seq f (β + γ) x := by
          rintro ⟨ι, h1ι, hltι, hι⟩
          have hbi : β < ι := by
            by_contra! hle
            exact hw_pre1 ⟨ι, h1ι, Order.lt_succ_of_le hle, hι⟩
          have hpos : 0 < ι - β := by
            by_contra! hle
            have hz0 : ι - β = 0 := le_antisymm hle bot_le
            exact hbi.not_ge (Ordinal.sub_eq_zero_iff_le.mp hz0)
          have hsub_lt : ι - β < γ :=
            Ordinal.sub_lt_of_lt_add hltι (zero_lt_one.trans h1lt)
          have heq_add : β + (ι - β) = ι := Ordinal.add_sub_cancel_of_le hbi.le
          exact hw_not ((hpre w).mpr ⟨ι - β, Order.one_le_iff_pos.mpr hpos, hsub_lt,
            by rw [heq_add]; exact hι⟩)
        have hlt_x : asymptoticLt seq x u w := hu_next.2.2.2 w hw_x hw_not_bg hw_ne
        exact (asymptoticLt_of_basicIterate_iff h hy hu_y hw_y hu_not_pre1 hw_pre1).mp hlt_x

/-- Splitting law for `Dynamics.basicIterate`: if `[f]^(β+η)(x) = some z` with `1 ≤ β` and
`1 ≤ η`, then `[f]^β(x) = some y` and `[f]^η(y) = some z` for some `y`. -/
theorem basicIterate_split {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β η : Ordinal.{0}} {x z : X}
    (h1β : 1 ≤ β) (h1η : 1 ≤ η) (hz : basicIterate seq f (β + η) x = some z) :
    ∃ y : X, basicIterate seq f β x = some y ∧ basicIterate seq f η y = some z := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (basicIterate_isSome_of_le h1β le_self_add (Option.isSome_iff_exists.mpr ⟨z, hz⟩))
  exact ⟨y, hy, basicIterate_split_aux h h1β hy η h1η le_rfl z hz⟩

/-- Existence criterion for additive composition of `Dynamics.basicIterate`. -/
theorem basicIterate_add_isSome_iff {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β η : Ordinal.{0}} {x y s : X}
    (hy : basicIterate seq f β x = some y) (hs : basicIterate seq f η y = some s) :
    (basicIterate seq f (β + η) x).isSome ↔ s ∉ basicOrbitPrefix seq f (β + η) x := by
  have ⟨h1β, hwβ⟩ := basicIterate_lt_omega_one hy
  have ⟨h1η, hwη⟩ := basicIterate_lt_omega_one hs
  constructor
  · intro hsome
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨y', hy', hzy'⟩ := basicIterate_split h h1β h1η hz
    rw [hy] at hy'
    injection hy' with heqy
    subst heqy
    rw [hs] at hzy'
    injection hzy' with heqz
    subst heqz
    exact basicIterate_not_mem_prefix hz
  · intro hs_not
    by_contra hnot_some
    let S : Set Ordinal.{0} := {α : Ordinal.{0} | 1 ≤ α ∧ α ≤ η ∧
      ∀ v : X, basicIterate seq f α y = some v → basicIterate seq f (β + α) x ≠ some v}
    have hSne : S.Nonempty := ⟨η, h1η, le_rfl, fun v _ hbx ↦
      hnot_some (Option.isSome_iff_exists.mpr ⟨v, hbx⟩)⟩
    let α := sInf S
    have hα : α ∈ S := csInf_mem hSne
    obtain ⟨h1α, hαη, hαne⟩ := hα
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (basicIterate_isSome_of_le h1α hαη (Option.isSome_iff_exists.mpr ⟨s, hs⟩))
    have hlt_α : ∀ ι : Ordinal.{0}, 1 ≤ ι → ι < α →
        ∃ w : X, basicIterate seq f ι y = some w ∧ basicIterate seq f (β + ι) x = some w := by
      intro ι h1ι hlt
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
        (basicIterate_isSome_of_le h1ι (hlt.le.trans hαη) (Option.isSome_iff_exists.mpr ⟨s, hs⟩))
      refine ⟨w, hw, ?_⟩
      by_contra hne
      have hmem : ι ∈ S := ⟨h1ι, hlt.le.trans hαη, fun w' hw' ↦ by
        rw [hw] at hw'; injection hw' with heq; subst heq; exact hne⟩
      exact hlt.not_ge (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ hmem)
    have hs_not1 : s ∉ basicOrbitPrefix seq f (β + 1) x := by
      rintro ⟨ι, h1ι, hltι, hι⟩
      exact hs_not ⟨ι, h1ι, hltι.trans_le (add_le_add_right h1η β), hι⟩
    have hv_not_pre1 : v ∉ basicOrbitPrefix seq f (β + 1) x := by
      intro hv_pre1
      rcases eq_or_lt_of_le hαη with hαeq | hlt
      · rw [hαeq, hs] at hv
        injection hv with heq
        subst heq
        exact hs_not1 hv_pre1
      · have hs_x : s ∈ asymptoticOrbit seq x :=
          asymptoticOrbit_subset_of_basicIterate h hy (basicIterate_mem_asymptoticOrbit h hs)
        have hv_y : v ∈ asymptoticOrbit seq y := basicIterate_mem_asymptoticOrbit h hv
        have hsv := orbit_cycle_lt_of_mem_asymptoticOrbit h hy hv_y hv_pre1 hs_x hs_not1
        have hvs := asymptoticLt_of_basicIterate_lt h1α hlt hv hs
        exact asymptoticLt_irrefl seq y v (asymptoticLt_trans hvs hsv)
    have hv_not_pre : v ∉ basicOrbitPrefix seq f (β + α) x := by
      rintro ⟨ι, h1ι, hltι, hι⟩
      by_cases hle : ι ≤ β
      · exact hv_not_pre1 ⟨ι, h1ι, Order.lt_succ_of_le hle, hι⟩
      · have hbi : β < ι := lt_of_not_ge hle
        have hpos : 0 < ι - β := by
          by_contra! hle0
          exact hbi.not_ge (Ordinal.sub_eq_zero_iff_le.mp (le_antisymm hle0 bot_le))
        have hsub_lt : ι - β < α := Ordinal.sub_lt_of_lt_add hltι (zero_lt_one.trans_le h1α)
        obtain ⟨w, hwy, hwx⟩ := hlt_α (ι - β) (Order.one_le_iff_pos.mpr hpos) hsub_lt
        rw [Ordinal.add_sub_cancel_of_le hbi.le, hι] at hwx
        injection hwx with heq
        rw [heq] at hv
        exact hsub_lt.ne (basicIterate_injective hwy hv)
    rcases eq_or_lt_of_le h1α with hα1 | h1lt
    · rw [← hα1, basicIterate_one] at hv
      injection hv with hfy
      rw [← hα1] at hv_not_pre
      have heq := basicIterate_succ_eq_some h hy (hfy ▸ hv_not_pre)
      exact hαne v (by rw [← hα1, basicIterate_one, hfy]) (by rw [← hα1, heq, hfy])
    · have hwα : α < ω₁ := hαη.trans_lt hwη
      have hwba : β + α < ω₁ := (Ordinal.isPrincipal_add_omega 1) hwβ hwα
      have h1ba : 1 < β + α := h1β.trans_lt (lt_add_of_pos_right β (zero_lt_one.trans h1lt))
      have hdom : ∀ ξ : Ordinal.{0}, 1 ≤ ξ → ξ < β + α → (basicIterate seq f ξ x).isSome := by
        intro ξ h1ξ hltξ
        by_cases hle : ξ ≤ β
        · exact basicIterate_isSome_of_le h1ξ hle (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
        · have hbi : β < ξ := lt_of_not_ge hle
          have hpos : 0 < ξ - β := by
            by_contra! hle0
            exact hbi.not_ge (Ordinal.sub_eq_zero_iff_le.mp (le_antisymm hle0 bot_le))
          have hsub_lt : ξ - β < α := Ordinal.sub_lt_of_lt_add hltξ (zero_lt_one.trans h1lt)
          obtain ⟨w, _, hwx⟩ := hlt_α (ξ - β) (Order.one_le_iff_pos.mpr hpos) hsub_lt
          rw [Ordinal.add_sub_cancel_of_le hbi.le] at hwx
          exact Option.isSome_iff_exists.mpr ⟨w, hwx⟩
      have hv_y : v ∈ asymptoticOrbit seq y := basicIterate_mem_asymptoticOrbit h hv
      have hv_x : v ∈ asymptoticOrbit seq x := asymptoticOrbit_subset_of_basicIterate h hy hv_y
      have hv_next := ((basicIterate_eq_some_iff_of_one_lt h1lt hwα y v).mp hv).2
      have hba_eq : basicIterate seq f (β + α) x = some v := by
        refine (basicIterate_eq_some_iff_of_one_lt h1ba hwba x v).mpr
          ⟨hdom, hv_x, hv_not_pre, ?_, ?_⟩
        · rintro a ⟨ξ, h1ξ, hltξ, hξ⟩
          rcases lt_trichotomy ξ β with hltb | rfl | hgtb
          · have hy_lt_v : asymptoticLt seq x y v :=
              orbitLt_of_not_mem_prefix h hy hv_x hv_not_pre1
            exact asymptoticLt_trans (asymptoticLt_of_basicIterate_lt h1ξ hltb hξ hy) hy_lt_v
          · rw [hy] at hξ
            injection hξ with heq
            subst heq
            exact orbitLt_of_not_mem_prefix h hy hv_x hv_not_pre1
          · have hpos : 0 < ξ - β := by
              by_contra! hle0
              exact hgtb.not_ge (Ordinal.sub_eq_zero_iff_le.mp (le_antisymm hle0 bot_le))
            have hsub_lt : ξ - β < α := Ordinal.sub_lt_of_lt_add hltξ (zero_lt_one.trans h1lt)
            obtain ⟨w, hwy, hwx⟩ := hlt_α (ξ - β) (Order.one_le_iff_pos.mpr hpos) hsub_lt
            rw [Ordinal.add_sub_cancel_of_le hgtb.le, hξ] at hwx
            injection hwx with hwa
            subst hwa
            have ha_y : a ∈ asymptoticOrbit seq y := basicIterate_mem_asymptoticOrbit h hwy
            have ha_not1 : a ∉ basicOrbitPrefix seq f (β + 1) x := by
              rintro ⟨ι, h1ι, hltι, hι⟩
              have hi_le : ι ≤ β := Order.lt_succ_iff.mp hltι
              exact (hi_le.trans_lt hgtb).ne (basicIterate_injective hι hξ)
            have hlt_y := asymptoticLt_of_basicIterate_lt
              (Order.one_le_iff_pos.mpr hpos) hsub_lt hwy hv
            exact (asymptoticLt_of_basicIterate_iff h hy ha_y hv_y ha_not1 hv_not_pre1).mpr hlt_y
        · intro w hw_x hw_not hw_ne
          have hw_not1 : w ∉ basicOrbitPrefix seq f (β + 1) x := fun ⟨ι, h1ι, hltι, hι⟩ ↦
            hw_not ⟨ι, h1ι, hltι.trans_le (add_le_add_right h1α β), hι⟩
          have hw_y : w ∈ asymptoticOrbit seq y := by
            by_contra hnw
            exact hw_not1 (asymptoticOrbit_diff_subset_basicOrbitPrefix h hy ⟨hw_x, hnw⟩)
          have hw_not_y : w ∉ basicOrbitPrefix seq f α y := by
            rintro ⟨ι, h1ι, hltι, hι⟩
            obtain ⟨u, huy, hux⟩ := hlt_α ι h1ι hltι
            rw [hι] at huy
            injection huy with heq
            exact hw_not ⟨β + ι, h1β.trans le_self_add, add_lt_add_right hltι β, heq ▸ hux⟩
          have hlt_y := hv_next.2.2.2 w hw_y hw_not_y hw_ne
          exact (asymptoticLt_of_basicIterate_iff h hy hv_y hw_y hv_not_pre1 hw_not1).mpr hlt_y
      exact hαne v hv hba_eq

/-- Value of additive composition of `Dynamics.basicIterate` when defined or non-prefix. -/
theorem basicIterate_add_eq {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {β η : Ordinal.{0}} {x y s : X}
    (hy : basicIterate seq f β x = some y) (hs : basicIterate seq f η y = some s)
    (hs_not : s ∉ basicOrbitPrefix seq f (β + η) x) :
    basicIterate seq f (β + η) x = some s := by
  have ⟨h1β, _⟩ := basicIterate_lt_omega_one hy
  have ⟨h1η, _⟩ := basicIterate_lt_omega_one hs
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((basicIterate_add_isSome_iff h hy hs).mpr hs_not)
  obtain ⟨y', hy', hzy'⟩ := basicIterate_split h h1β h1η hz
  rw [hy] at hy'
  injection hy' with heqy
  subst heqy
  rw [hs] at hzy'
  injection hzy' with heqz
  rwa [heqz]

/-- Monotonicity of basic prefix orbits in the ordinal cutoff. -/
lemma basicOrbitPrefix_mono {seq : ℕ → X → X} {f : X → X} {α β : Ordinal.{0}}
    (hle : α ≤ β) (x : X) :
    basicOrbitPrefix seq f α x ⊆ basicOrbitPrefix seq f β x := by
  rintro y ⟨γ, h1γ, hltγ, hy⟩
  exact ⟨γ, h1γ, hltγ.trans_le hle, hy⟩

/-- Every basic prefix orbit is contained in `Dynamics.basicOrbit`. -/
lemma basicOrbitPrefix_subset_basicOrbit {seq : ℕ → X → X} {f : X → X} (β : Ordinal.{0})
    (x : X) : basicOrbitPrefix seq f β x ⊆ basicOrbit seq f x := by
  rintro y ⟨γ, h1γ, _, hy⟩
  exact ⟨γ, h1γ, (basicIterate_lt_omega_one hy).2, hy⟩

/-- Undefined basic transfinite iterates propagate upward from `1 ≤ α ≤ β`. -/
lemma basicIterate_eq_none_of_le {seq : ℕ → X → X} {f : X → X} {α β : Ordinal.{0}} {x : X}
    (h1α : 1 ≤ α) (hle : α ≤ β) (hnone : basicIterate seq f α x = none) :
    basicIterate seq f β x = none := by
  by_contra hne
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  have hsome := basicIterate_isSome_of_le h1α hle (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
  rw [hnone] at hsome
  cases hsome

/-- Finite basic iterates coincide with ordinary iterates when the initial orbit segment is
pairwise distinct on `{1, ..., k}`. -/
theorem basicIterate_natCast_of_injOn {seq : ℕ → X → X} {f : X → X}
    (h : IsFinitelyConvergent seq f) {x : X} {k : ℕ} (hk : 1 ≤ k)
    (hinj : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ k → f^[a] x ≠ f^[b] x) :
    basicIterate seq f k x = some (f^[k] x) := by
  have hgen : ∀ j : ℕ, 1 ≤ j → j ≤ k → basicIterate seq f j x = some (f^[j] x) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj1 hjk
      rcases j with _ | j
      · omega
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · have ih' := ih j (Nat.lt_succ_self j) hj0 (by omega)
          have hnot : f (f^[j] x) ∉ basicOrbitPrefix seq f ((j : Ordinal.{0}) + 1) x := by
            rintro ⟨α, h1α, hltα, hα⟩
            have hα_le : α ≤ j := Order.lt_succ_iff.mp hltα
            have hα_w : α < ω := hα_le.trans_lt (Ordinal.natCast_lt_omega0 j)
            obtain ⟨a, rfl⟩ := Ordinal.lt_omega0.mp hα_w
            have ha1 : 1 ≤ a := by exact_mod_cast h1α
            have haj : a ≤ j := by exact_mod_cast hα_le
            have hstep : basicIterate seq f a x = some (f^[a] x) :=
              ih a (by omega) ha1 (by omega)
            rw [hstep] at hα
            injection hα with heq
            rw [← Function.iterate_succ_apply' f j x] at heq
            exact hinj a (j + 1) ha1 (by omega) hjk heq
          simpa [Nat.cast_succ, Function.iterate_succ_apply'] using
            basicIterate_succ_eq_some h ih' hnot
  exact hgen k hk le_rfl

end BasicIteration

end Dynamics
