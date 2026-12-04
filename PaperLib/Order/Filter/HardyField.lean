module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Germ.OrderedMonoid
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Order.Filter.Germ

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Eventually Smooth Germs and Bourbaki Hardy Fields

This module formalizes the differential-algebraic foundations of Hardy fields in the sense of
Bourbaki: the `ℝ`-subalgebra and subring `𝒞^{<∞}` of eventually smooth germs at `+∞` (built on
`TauCeti`'s `Filter.Germ.algebra` structure on `Filter.Germ`), its canonical germ derivation, and
Bourbaki's sign-persistence and total-order theorem showing that every Hardy field is a linearly
ordered differential `ℝ`-algebra and field.

## Main declarations

* `Filter.Germ.IsEventuallySmooth`, `Filter.Germ.eventuallySmoothSubalgebra`,
  `Filter.Germ.eventuallySmoothSubring`, `Filter.Germ.germDeriv`,
  `Filter.Germ.eventuallySmoothDerivation`: the differential `ℝ`-subalgebra and subring `𝒞^{<∞}`
  of eventually smooth germs at `+∞`.
* `Filter.Germ.IsHardyField`, `Filter.Germ.IsHardyField.le_total`,
  `Filter.Germ.IsHardyField.toField`, `Filter.Germ.IsHardyField.toLinearOrder`,
  `Filter.Germ.IsHardyField.isStrictOrderedRing`, `Filter.Germ.IsHardyField.toAlgebra`,
  `Filter.Germ.IsHardyField.instAlgebra`, `Filter.Germ.IsHardyField.derivation`: Bourbaki Hardy
  fields and Bourbaki's sign-persistence and total-order theorem.
* `Filter.Germ.constHardySubring`, `Filter.Germ.isHardyField_constHardySubring`,
  `Filter.Germ.not_isHardyField_bot`, `Filter.Germ.exists_isEventuallySmooth`,
  `Filter.Germ.exists_not_isEventuallySmooth`: canonical constant Hardy subring and positive and
  negative witnesses.
-/

@[expose] public section

section BourbakiHardyField

open Filter Set Topology

namespace Filter.Germ

/-- If `f : ℝ → ℝ` has derivative `g y` at every `y > A` and `g` is `C^n` at `x > A`, then `f`
is `C^{n + 1}` at `x`. -/
theorem contDiffAt_succ_of_hasDerivAt_Ioi {f g : ℝ → ℝ} {A x : ℝ} {n : ℕ} (hx : A < x)
    (hd : ∀ y > A, HasDerivAt f (g y) y) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ (n + 1 : ℕ) f x := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g y),
    ⟨Ioi A, Ioi_mem_nhds hx, fun y hy ↦ (hd y hy).hasFDerivAt⟩, ?_⟩
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff (n := n)).contDiffAt.comp
    x hg

/-- Given a sequence `F : ℕ → ℝ → ℝ` such that `F i` has derivative `F (i + 1) y` at every
`y > A` for all `i < n + 1`, each `F i` (`i + m ≤ n`) is `C^m` at every `x > A`. -/
theorem contDiffAt_iterated_of_hasDerivAt_Ioi {F : ℕ → ℝ → ℝ} {A x : ℝ} {n : ℕ} (hx : A < x)
    (hd : ∀ i < n + 1, ∀ y > A, HasDerivAt (F i) (F (i + 1) y) y) :
    ∀ (m i : ℕ), i + m ≤ n → ContDiffAt ℝ m (F i) x
  | 0, i, hi =>
    contDiffAt_zero.mpr ⟨Ioi A, Ioi_mem_nhds hx, fun y hy ↦
      (hd i (Nat.lt_succ_of_le hi) y hy).continuousAt.continuousWithinAt⟩
  | m + 1, i, hi =>
    contDiffAt_succ_of_hasDerivAt_Ioi hx (hd i (Nat.lt_succ_of_le (by omega)))
      (contDiffAt_iterated_of_hasDerivAt_Ioi hx hd m (i + 1) (by omega))

/-- If `f =ᶠ[atTop] g`, then eventually `f =ᶠ[𝓝 t] g`. -/
theorem eventually_eventuallyEq_nhds_of_eventuallyEq_atTop {β : Type*} {f g : ℝ → β}
    (hfg : f =ᶠ[atTop] g) : ∀ᶠ t in atTop, f =ᶠ[𝓝 t] g := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hfg
  exact (eventually_gt_atTop a).mono fun t ht ↦
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ha s hs.le

/-- Eventual `ContDiffAt` regularity transfers along eventual equality at `+∞`. -/
theorem eventually_contDiffAt_of_eventuallyEq {f g : ℝ → ℝ} (hfg : f =ᶠ[atTop] g) {k : ℕ}
    (hf : ∀ᶠ t in atTop, ContDiffAt ℝ k f t) : ∀ᶠ t in atTop, ContDiffAt ℝ k g t := by
  filter_upwards [hf, eventually_eventuallyEq_nhds_of_eventuallyEq_atTop hfg] with t ht heq
  exact ht.congr_of_eventuallyEq heq.symm

/-- Eventual equality `f =ᶠ[atTop] g` implies eventual equality `deriv f =ᶠ[atTop] deriv g`. -/
theorem eventuallyEq_deriv_of_eventuallyEq {f g : ℝ → ℝ} (hfg : f =ᶠ[atTop] g) :
    deriv f =ᶠ[atTop] deriv g := by
  filter_upwards [eventually_eventuallyEq_nhds_of_eventuallyEq_atTop hfg] with t ht
  exact ht.deriv_eq

/-- For real germs at `+∞`, `TauCeti`'s scalar algebra map `algebraMap ℝ (Germ atTop ℝ)` agrees
with the constant germ coercion `c ↦ ↑c`. -/
@[simp, grind =]
theorem algebraMap_real_apply (c : ℝ) :
    algebraMap ℝ (Germ (α := ℝ) atTop ℝ) c = (↑c : Germ (α := ℝ) atTop ℝ) := by
  rw [Filter.Germ.algebraMap_eq]
  rfl

/-- Predicate on germs in `Germ (atTop : Filter ℝ) ℝ` stating that a germ is eventually `C^k` at
`+∞` for every `k ∈ ℕ`. -/
def IsEventuallySmooth (f : Germ (α := ℝ) atTop ℝ) : Prop :=
  f.liftOn (fun g ↦ ∀ k : ℕ, ∀ᶠ t in atTop, ContDiffAt ℝ k g t) fun _ _ hfg ↦
    propext <| forall_congr' fun _ ↦
      ⟨eventually_contDiffAt_of_eventuallyEq hfg, eventually_contDiffAt_of_eventuallyEq hfg.symm⟩

/-- Definitional unfolding of `IsEventuallySmooth` via `Germ.liftOn`. -/
theorem isEventuallySmooth_def (f : Germ (α := ℝ) atTop ℝ) :
    IsEventuallySmooth f =
      f.liftOn (fun g ↦ ∀ k : ℕ, ∀ᶠ t in atTop, ContDiffAt ℝ k g t) fun _ _ hfg ↦
        propext <| forall_congr' fun _ ↦
          ⟨eventually_contDiffAt_of_eventuallyEq hfg,
            eventually_contDiffAt_of_eventuallyEq hfg.symm⟩ :=
  rfl

/-- A coerced function `↑f` satisfies `IsEventuallySmooth` if and only if `f` is eventually `C^k`
at `+∞` for every `k ∈ ℕ`. -/
@[simp, grind =]
theorem isEventuallySmooth_coe {f : ℝ → ℝ} :
    IsEventuallySmooth (f : Germ (α := ℝ) atTop ℝ) ↔
      ∀ k : ℕ, ∀ᶠ t in atTop, ContDiffAt ℝ k f t :=
  Iff.rfl

/-- A germ `f` satisfies `IsEventuallySmooth` if and only if it has a representative `g` that is
eventually `C^k` at `+∞` for every `k ∈ ℕ`. -/
theorem isEventuallySmooth_iff {f : Germ (α := ℝ) atTop ℝ} :
    IsEventuallySmooth f ↔ ∃ g : ℝ → ℝ, f = ↑g ∧ ∀ k : ℕ, ∀ᶠ t in atTop, ContDiffAt ℝ k g t := by
  induction f using Germ.inductionOn with
  | h g =>
    exact ⟨fun hg ↦ ⟨g, rfl, hg⟩, fun ⟨h, hgh, hh⟩ k ↦
      eventually_contDiffAt_of_eventuallyEq (Germ.coe_eq.mp hgh.symm) (hh k)⟩

/-- Every real constant germ `↑c` is eventually smooth at `+∞`. -/
@[simp]
theorem isEventuallySmooth_const (c : ℝ) :
    IsEventuallySmooth (↑c : Germ (α := ℝ) atTop ℝ) :=
  isEventuallySmooth_coe.mpr fun _ ↦ Eventually.of_forall fun _ ↦ contDiffAt_const

/-- Positive witness for `IsEventuallySmooth`: the constant germ `1` is eventually smooth. -/
theorem exists_isEventuallySmooth : ∃ f : Germ (α := ℝ) atTop ℝ, IsEventuallySmooth f :=
  ⟨1, isEventuallySmooth_const 1⟩

/-- Negative witness for `IsEventuallySmooth`: the indicator function of `ℕ ⊆ ℝ` defines a germ at
`+∞` that is not eventually smooth. -/
theorem exists_not_isEventuallySmooth :
    ∃ f : Germ (α := ℝ) atTop ℝ, ¬ IsEventuallySmooth f := by
  let s : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)
  refine ⟨↑(s.indicator (1 : ℝ → ℝ)), fun hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hf 0)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  have hcont : ContinuousAt (s.indicator (1 : ℝ → ℝ)) (n : ℝ) := (ha (n : ℝ) hn).continuousAt
  have h1 : s.indicator (1 : ℝ → ℝ) (n : ℝ) = 1 := Set.indicator_of_mem (⟨n, rfl⟩ : (n : ℝ) ∈ s) 1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp <|
    hcont.eventually (h1.symm ▸ Ioi_mem_nhds zero_lt_one)
  let d : ℝ := min (ε / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hε) (by norm_num)
  have hd_lt_eps : dist ((n : ℝ) + d) (n : ℝ) < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hpos : 0 < s.indicator (1 : ℝ → ℝ) ((n : ℝ) + d) := hball hd_lt_eps
  have hmem : (n : ℝ) + d ∈ s := by
    by_contra hnot
    exact (Set.indicator_of_notMem hnot (1 : ℝ → ℝ) ▸ hpos).false
  obtain ⟨m, hm⟩ := hmem
  have hd_lt_one : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlt1 : n < m := Nat.cast_lt (α := ℝ).mp (by linarith)
  have hlt2 : m < n + 1 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  omega

/-- The `ℝ`-subalgebra `𝒞^{<∞}` of eventually smooth germs in `Germ (atTop : Filter ℝ) ℝ`, built
on `TauCeti`'s `Filter.Germ.algebra` structure and consisting of all germs whose representatives
are eventually `C^k` at `+∞` for every `k ∈ ℕ`. -/
def eventuallySmoothSubalgebra : Subalgebra ℝ (Germ (α := ℝ) atTop ℝ) where
  carrier := {f | IsEventuallySmooth f}
  mul_mem' {f g} hf hg := by
    induction f, g using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_mul]
      exact fun k ↦ ((hf k).and (hg k)).mono fun _ ⟨ht₁, ht₂⟩ ↦ ht₁.mul ht₂
  one_mem' := isEventuallySmooth_const 1
  add_mem' {f g} hf hg := by
    induction f, g using Germ.inductionOn₂ with
    | h f g =>
      rw [← Germ.coe_add]
      exact fun k ↦ ((hf k).and (hg k)).mono fun _ ⟨ht₁, ht₂⟩ ↦ ht₁.add ht₂
  zero_mem' := isEventuallySmooth_const 0
  algebraMap_mem' c := by
    rw [algebraMap_real_apply]
    exact isEventuallySmooth_const c

/-- Membership in `eventuallySmoothSubalgebra` is equivalent to `IsEventuallySmooth`. -/
@[simp, grind =]
theorem mem_eventuallySmoothSubalgebra_iff {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallySmoothSubalgebra ↔ IsEventuallySmooth f :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` defines a germ in `eventuallySmoothSubalgebra` if and only if it is
eventually `C^k` at `+∞` for every `k ∈ ℕ`. -/
@[grind =]
theorem coe_mem_eventuallySmoothSubalgebra_iff {f : ℝ → ℝ} :
    (f : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubalgebra ↔
      ∀ k : ℕ, ∀ᶠ t in atTop, ContDiffAt ℝ k f t :=
  Iff.rfl

/-- The subring `𝒞^{<∞}` of eventually smooth germs in `Germ (atTop : Filter ℝ) ℝ`, obtained as
the underlying subring of `eventuallySmoothSubalgebra`. -/
def eventuallySmoothSubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  eventuallySmoothSubalgebra.toSubring

/-- Definitional equality expressing `eventuallySmoothSubring` as
`eventuallySmoothSubalgebra.toSubring`. -/
theorem eventuallySmoothSubring_def :
    eventuallySmoothSubring = eventuallySmoothSubalgebra.toSubring :=
  rfl

/-- Membership in `eventuallySmoothSubring` is equivalent to `IsEventuallySmooth`. -/
@[simp, grind =]
theorem mem_eventuallySmoothSubring_iff {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallySmoothSubring ↔ IsEventuallySmooth f :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` defines a germ in `eventuallySmoothSubring` if and only if it is
eventually `C^k` at `+∞` for every `k ∈ ℕ`. -/
@[grind =]
theorem coe_mem_eventuallySmoothSubring_iff {f : ℝ → ℝ} :
    (f : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubring ↔
      ∀ k : ℕ, ∀ᶠ t in atTop, ContDiffAt ℝ k f t :=
  Iff.rfl

/-- Every real constant germ belongs to `eventuallySmoothSubring`. -/
theorem const_mem_eventuallySmoothSubring (c : ℝ) :
    (↑c : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubring :=
  isEventuallySmooth_const c

/-- A function `f : ℝ → ℝ` defines an element of `𝒞^{<∞}` if and only if for every `k ∈ ℕ` there
exists `a ∈ ℝ` such that `f` is `C^k` on `(a, +∞)`. -/
theorem coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi {f : ℝ → ℝ} :
    (f : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubring ↔
      ∀ k : ℕ, ∃ a : ℝ, ContDiffOn ℝ k f (Ioi a) := by
  rw [coe_mem_eventuallySmoothSubring_iff]
  refine forall_congr' fun k ↦ ⟨?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := eventually_atTop.mp h
    exact ⟨a, fun t ht ↦ (ha t ht.le).contDiffWithinAt⟩
  · rintro ⟨a, ha⟩
    exact (eventually_gt_atTop a).mono fun t ht ↦ ha.contDiffAt (Ioi_mem_nhds ht)

/-- A germ `f ∈ Germ (atTop : Filter ℝ) ℝ` belongs to `𝒞^{<∞}` if and only if for every `k ∈ ℕ`
it has a representative that is `C^k` on `(a, +∞)` for some `a ∈ ℝ`. -/
theorem mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi {f : Germ (α := ℝ) atTop ℝ} :
    f ∈ eventuallySmoothSubring ↔
      ∀ k : ℕ, ∃ a : ℝ, ∃ g : ℝ → ℝ, f = ↑g ∧ ContDiffOn ℝ k g (Ioi a) := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi]
    refine forall_congr' fun k ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨a, f, rfl, ha⟩, ?_⟩
    rintro ⟨a, g, hfg, hg⟩
    obtain ⟨b, hb⟩ := eventually_atTop.mp (Germ.coe_eq.mp hfg)
    refine ⟨max a b, fun t ht ↦ ?_⟩
    have hgt : ContDiffAt ℝ k g t :=
      hg.contDiffAt (Ioi_mem_nhds (lt_of_le_of_lt (le_max_left a b) ht))
    have heq : f =ᶠ[𝓝 t] g := eventually_of_mem
      (Ioi_mem_nhds (lt_of_le_of_lt (le_max_right a b) ht)) fun s (hs : b < s) ↦ hb s hs.le
    exact (hgt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- If `↑f ∈ 𝒞^{<∞}` and `f` is eventually nonzero at `+∞`, then `(↑f)⁻¹ ∈ 𝒞^{<∞}`. -/
theorem inv_mem_eventuallySmoothSubring {f : ℝ → ℝ}
    (hf : (f : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubring)
    (hne : ∀ᶠ t in atTop, f t ≠ 0) :
    (f : Germ (α := ℝ) atTop ℝ)⁻¹ ∈ eventuallySmoothSubring := by
  rw [← Germ.coe_inv]
  exact fun k ↦ ((hf k).and hne).mono fun _ ⟨ht, hne_t⟩ ↦ ht.inv hne_t

/-- The germ derivation `germDeriv ([f]) = [deriv f]` on `Germ (atTop : Filter ℝ) ℝ`. -/
noncomputable def germDeriv (f : Germ (α := ℝ) atTop ℝ) : Germ (α := ℝ) atTop ℝ :=
  f.map' deriv fun _ _ ↦ eventuallyEq_deriv_of_eventuallyEq

/-- Definitional unfolding of `germDeriv` via `Germ.map'`. -/
theorem germDeriv_def (f : Germ (α := ℝ) atTop ℝ) :
    germDeriv f = f.map' deriv fun _ _ ↦ eventuallyEq_deriv_of_eventuallyEq :=
  rfl

/-- Evaluating `germDeriv` on a coerced function `↑f` gives `↑(deriv f)`. -/
@[simp, grind =]
theorem germDeriv_coe (f : ℝ → ℝ) : germDeriv (f : Germ (α := ℝ) atTop ℝ) = ↑(deriv f) :=
  rfl

/-- `germDeriv` vanishes on every real constant germ `↑c`. -/
@[simp, grind =]
theorem germDeriv_const (c : ℝ) : germDeriv (↑c : Germ (α := ℝ) atTop ℝ) = 0 := by
  have h : (↑c : Germ (α := ℝ) atTop ℝ) = ↑(fun _ : ℝ ↦ c) := rfl
  rw [h, germDeriv_coe, deriv_const']
  rfl

/-- `germDeriv` maps `0` to `0`. -/
@[simp, grind =]
theorem germDeriv_zero : germDeriv 0 = 0 :=
  germDeriv_const 0

/-- `germDeriv` maps `1` to `0`. -/
@[simp, grind =]
theorem germDeriv_one : germDeriv 1 = 0 :=
  germDeriv_const 1

/-- `germDeriv` commutes with negation. -/
@[simp, grind =]
theorem germDeriv_neg (f : Germ (α := ℝ) atTop ℝ) : germDeriv (-f) = -germDeriv f := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_neg, germDeriv_coe, germDeriv_coe, deriv.neg', ← Germ.coe_neg]
    rfl

/-- The subring `eventuallySmoothSubring` (`𝒞^{<∞}`) is closed under `germDeriv`. -/
theorem germDeriv_mem_eventuallySmoothSubring {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) : germDeriv f ∈ eventuallySmoothSubring := by
  induction f using Germ.inductionOn with
  | h f =>
    rw [germDeriv_coe, coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi]
    intro k
    obtain ⟨a, ha⟩ := coe_mem_eventuallySmoothSubring_iff_exists_contDiffOn_Ioi.mp hf (k + 1)
    exact ⟨a, ha.deriv_of_isOpen isOpen_Ioi (by norm_num)⟩

/-- The `ℝ`-subalgebra `eventuallySmoothSubalgebra` (`𝒞^{<∞}`) is closed under `germDeriv`. -/
theorem germDeriv_mem_eventuallySmoothSubalgebra {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubalgebra) : germDeriv f ∈ eventuallySmoothSubalgebra :=
  germDeriv_mem_eventuallySmoothSubring hf

/-- If `(f : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubring`, then `f` is eventually
differentiable at `+∞`. -/
theorem eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring {f : ℝ → ℝ}
    (hf : (f : Germ (α := ℝ) atTop ℝ) ∈ eventuallySmoothSubring) :
    ∀ᶠ t in atTop, DifferentiableAt ℝ f t :=
  (hf 1).mono fun _ ht ↦ ht.differentiableAt one_ne_zero

/-- Additivity of `germDeriv` on `𝒞^{<∞}`. -/
theorem germDeriv_add {f g : Germ (α := ℝ) atTop ℝ} (hf : f ∈ eventuallySmoothSubring)
    (hg : g ∈ eventuallySmoothSubring) : germDeriv (f + g) = germDeriv f + germDeriv g := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add, germDeriv_coe, germDeriv_coe, germDeriv_coe, ← Germ.coe_add]
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf,
      eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hg] with t htf htg
    exact deriv_add htf htg

/-- Subtraction law for `germDeriv` on `𝒞^{<∞}`. -/
theorem germDeriv_sub {f g : Germ (α := ℝ) atTop ℝ} (hf : f ∈ eventuallySmoothSubring)
    (hg : g ∈ eventuallySmoothSubring) : germDeriv (f - g) = germDeriv f - germDeriv g := by
  rw [sub_eq_add_neg, germDeriv_add hf (eventuallySmoothSubring.neg_mem hg), germDeriv_neg,
    sub_eq_add_neg]

/-- Leibniz product rule for `germDeriv` on `𝒞^{<∞}`. -/
theorem germDeriv_mul {f g : Germ (α := ℝ) atTop ℝ} (hf : f ∈ eventuallySmoothSubring)
    (hg : g ∈ eventuallySmoothSubring) :
    germDeriv (f * g) = f * germDeriv g + g * germDeriv f := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_mul, germDeriv_coe, germDeriv_coe, germDeriv_coe, ← Germ.coe_mul,
      ← Germ.coe_mul, ← Germ.coe_add]
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf,
      eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hg] with t htf htg
    exact (deriv_mul htf htg).trans (by dsimp; ring)

/-- Constant-factor rule for `germDeriv` on `𝒞^{<∞}`: for `c ∈ ℝ` and `f ∈ 𝒞^{<∞}`,
`germDeriv (↑c * f) = ↑c * germDeriv f`. -/
theorem germDeriv_const_mul (c : ℝ) {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) :
    germDeriv ((↑c : Germ (α := ℝ) atTop ℝ) * f) =
      (↑c : Germ (α := ℝ) atTop ℝ) * germDeriv f := by
  rw [germDeriv_mul (const_mem_eventuallySmoothSubring c) hf, germDeriv_const, mul_zero, add_zero]

/-- `ℝ`-linearity of `germDeriv` on `𝒞^{<∞}` with respect to `TauCeti`'s scalar action on germs. -/
theorem germDeriv_smul (c : ℝ) {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) :
    germDeriv (c • f) = c • germDeriv f := by
  rw [Algebra.smul_def, Algebra.smul_def, algebraMap_real_apply]
  exact germDeriv_const_mul c hf

/-- The `ℝ`-derivation on `eventuallySmoothSubalgebra` (`𝒞^{<∞}`) induced by `germDeriv`. -/
noncomputable def eventuallySmoothDerivation :
    Derivation ℝ eventuallySmoothSubalgebra eventuallySmoothSubalgebra where
  toFun f := ⟨germDeriv f.1, germDeriv_mem_eventuallySmoothSubalgebra f.2⟩
  map_add' f g := Subtype.ext (germDeriv_add f.2 g.2)
  map_smul' c f := Subtype.ext (germDeriv_smul c f.2)
  map_one_eq_zero' := Subtype.ext germDeriv_one
  leibniz' f g := Subtype.ext (germDeriv_mul f.2 g.2)

/-- Function-level unfolding of `eventuallySmoothDerivation`. -/
theorem eventuallySmoothDerivation_def :
    ⇑eventuallySmoothDerivation =
      fun f : eventuallySmoothSubalgebra ↦
        (⟨germDeriv f.1, germDeriv_mem_eventuallySmoothSubalgebra f.2⟩ :
          eventuallySmoothSubalgebra) :=
  rfl

/-- Coercing `eventuallySmoothDerivation f` to `Germ` equals `germDeriv f.1`. -/
@[simp, grind =]
theorem coe_eventuallySmoothDerivation_apply (f : eventuallySmoothSubalgebra) :
    (eventuallySmoothDerivation f : Germ (α := ℝ) atTop ℝ) = germDeriv f.1 :=
  rfl

/-- Compatibility of `germDeriv` with `ℤ`-scalar multiplication on `𝒞^{<∞}`. -/
theorem germDeriv_zsmul (n : ℤ) {f : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) :
    germDeriv (n • f) = n • germDeriv f := by
  simpa only [coe_eventuallySmoothDerivation_apply, AddSubgroupClass.coe_zsmul] using
    congr_arg Subtype.val (map_zsmul eventuallySmoothDerivation n ⟨f, hf⟩)

/-- Closure of `𝒞^{<∞}` under germ composition `compTendsto'`: if `f, g ∈ 𝒞^{<∞}` and
`g.Tendsto atTop`, then `f.compTendsto' g hgt` belongs to `eventuallySmoothSubring`. -/
theorem compTendsto'_mem_eventuallySmoothSubring {f g : Germ (α := ℝ) atTop ℝ}
    (hf : f ∈ eventuallySmoothSubring) (hg : g ∈ eventuallySmoothSubring) (hgt : g.Tendsto atTop) :
    f.compTendsto' g hgt ∈ eventuallySmoothSubring := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    have hgt' : Filter.Tendsto g atTop atTop := Germ.coe_tendsto.mp hgt
    intro k
    filter_upwards [hgt'.eventually (hf k), hg k] with t hft hgt_k
    exact hft.comp t hgt_k

/-- Chain rule for `germDeriv` on `𝒞^{<∞}`: for `f, g ∈ 𝒞^{<∞}` with `g.Tendsto atTop`, the
derivative of `f.compTendsto' g hgt` equals `(germDeriv f).compTendsto' g hgt * germDeriv g`. -/
theorem germDeriv_compTendsto' {f g : Germ (α := ℝ) atTop ℝ} (hf : f ∈ eventuallySmoothSubring)
    (hg : g ∈ eventuallySmoothSubring) (hgt : g.Tendsto atTop) :
    germDeriv (f.compTendsto' g hgt) =
      (germDeriv f).compTendsto' g hgt * germDeriv g := by
  induction f, g using Germ.inductionOn₂ with
  | h f g =>
    have hgt' : Filter.Tendsto g atTop atTop := Germ.coe_tendsto.mp hgt
    apply Germ.coe_eq.mpr
    filter_upwards [hgt'.eventually
      (eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hf),
      eventually_differentiableAt_of_coe_mem_eventuallySmoothSubring hg] with t hft hgt_diff
    exact deriv_comp t hft hgt_diff

/-- A *Hardy field* is a subring `H ⊆ Germ (atTop : Filter ℝ) ℝ` contained in `𝒞^{<∞}`, containing
all real constant germs, closed under `germDeriv`, and closed under multiplicative inversion of
nonzero germs (so that every nonzero `f ∈ H` satisfies `f⁻¹ ∈ H` and `f * f⁻¹ = 1`). -/
def IsHardyField (H : Subring (Germ (α := ℝ) atTop ℝ)) : Prop :=
  H ≤ eventuallySmoothSubring ∧
    (∀ c : ℝ, (↑c : Germ (α := ℝ) atTop ℝ) ∈ H) ∧
    (∀ {f : Germ (α := ℝ) atTop ℝ}, f ∈ H → germDeriv f ∈ H) ∧
    (∀ {f : Germ (α := ℝ) atTop ℝ}, f ∈ H → f ≠ 0 → f⁻¹ ∈ H ∧ f * f⁻¹ = 1)

/-- Definitional unfolding of `IsHardyField`. -/
theorem isHardyField_def (H : Subring (Germ (α := ℝ) atTop ℝ)) :
    IsHardyField H =
      (H ≤ eventuallySmoothSubring ∧
        (∀ c : ℝ, (↑c : Germ (α := ℝ) atTop ℝ) ∈ H) ∧
        (∀ {f : Germ (α := ℝ) atTop ℝ}, f ∈ H → germDeriv f ∈ H) ∧
        (∀ {f : Germ (α := ℝ) atTop ℝ}, f ∈ H → f ≠ 0 → f⁻¹ ∈ H ∧ f * f⁻¹ = 1)) :=
  rfl

/-- Logical equivalence characterizing `IsHardyField`. -/
@[simp, grind =]
theorem isHardyField_iff {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsHardyField H ↔
      H ≤ eventuallySmoothSubring ∧
      (∀ c : ℝ, (↑c : Germ (α := ℝ) atTop ℝ) ∈ H) ∧
      (∀ {f : Germ (α := ℝ) atTop ℝ}, f ∈ H → germDeriv f ∈ H) ∧
      (∀ {f : Germ (α := ℝ) atTop ℝ}, f ∈ H → f ≠ 0 → f⁻¹ ∈ H ∧ f * f⁻¹ = 1) :=
  Iff.rfl

/-- Every germ in a Hardy field `H` is eventually smooth (`H ≤ eventuallySmoothSubring`). -/
theorem IsHardyField.le_eventuallySmooth {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) : H ≤ eventuallySmoothSubring :=
  hH.1

/-- Every real constant germ belongs to a Hardy field `H`. -/
theorem IsHardyField.const_mem {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H)
    (c : ℝ) : (↑c : Germ (α := ℝ) atTop ℝ) ∈ H :=
  hH.2.1 c

/-- A Hardy field `H` is closed under `germDeriv`. -/
theorem IsHardyField.germDeriv_mem {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H)
    {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) : germDeriv f ∈ H :=
  hH.2.2.1 hf

/-- Every nonzero germ in a Hardy field `H` satisfies `f * f⁻¹ = 1`. -/
theorem IsHardyField.mul_inv_cancel {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H)
    {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) (hne : f ≠ 0) : f * f⁻¹ = 1 :=
  (hH.2.2.2 hf hne).2

/-- **Bourbaki's Sign Persistence Property**: every nonzero germ `[f] ∈ H` of a Hardy field `H` is
either eventually strictly positive (`∀ᶠ t in atTop, 0 < f t`) or eventually strictly negative
(`∀ᶠ t in atTop, f t < 0`). -/
theorem IsHardyField.eventually_pos_or_eventually_neg_of_ne_zero
    {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H) {f : ℝ → ℝ}
    (hf : (↑f : Germ (α := ℝ) atTop ℝ) ∈ H) (hne : (↑f : Germ (α := ℝ) atTop ℝ) ≠ 0) :
    (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t < 0) := by
  have hmul : (↑f : Germ (α := ℝ) atTop ℝ) * (↑f)⁻¹ = 1 := hH.mul_inv_cancel hf hne
  have hne_ev : ∀ᶠ t in atTop, f t ≠ 0 := by
    filter_upwards [Germ.coe_eq.mp hmul] with t (ht : f t * (f t)⁻¹ = 1) hft
    rw [hft, zero_mul] at ht
    exact zero_ne_one ht
  have hcont_ev : ∀ᶠ t in atTop, ContinuousAt f t :=
    (hH.le_eventuallySmooth hf 0).mono fun _ ht ↦ ht.continuousAt
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hcont_ev.and hne_ev)
  have hcont : ContinuousOn f (Ici a) := fun t ht ↦ (ha t ht).1.continuousWithinAt
  have hne_on : ∀ t ∈ Ici a, f t ≠ 0 := fun t ht ↦ (ha t ht).2
  exact (isPreconnected_Ici.mapsTo_Ioi_or_Iio hcont hne_on).imp
    (fun hpos ↦ eventually_atTop.mpr ⟨a, hpos⟩) (fun hneg ↦ eventually_atTop.mpr ⟨a, hneg⟩)

/-- In a Hardy field `H`, strict inequality of germs `↑f < ↑g` holds if and only if
`∀ᶠ t in atTop, f t < g t`. -/
theorem IsHardyField.coe_lt_coe_iff {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H)
    {f g : ℝ → ℝ} (hf : (↑f : Germ (α := ℝ) atTop ℝ) ∈ H)
    (hg : (↑g : Germ (α := ℝ) atTop ℝ) ∈ H) :
    (↑f : Germ (α := ℝ) atTop ℝ) < ↑g ↔ ∀ᶠ t in atTop, f t < g t := by
  constructor
  · intro hlt
    have hsub_mem : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ∈ H := by
      rw [Germ.coe_sub]
      exact H.sub_mem hg hf
    have hsub_ne : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ≠ 0 := by
      rw [Germ.coe_sub, sub_ne_zero]
      exact hlt.ne'
    rcases hH.eventually_pos_or_eventually_neg_of_ne_zero hsub_mem hsub_ne with hpos | hneg
    · exact hpos.mono fun _ ↦ sub_pos.mp
    · obtain ⟨_, h1, h2⟩ := ((Germ.coe_le.mp hlt.le).and hneg).exists
      exact False.elim ((sub_neg.mp h2).not_ge h1)
  · intro hlt
    refine lt_of_le_of_ne (Germ.coe_le.mpr (hlt.mono fun _ ht ↦ ht.le)) fun heq ↦ ?_
    obtain ⟨_, h1, h2⟩ := (hlt.and (Germ.coe_eq.mp heq)).exists
    exact h1.ne h2

/-- **Bourbaki's Total Order Property**: the induced partial order on any Hardy field `H` is total.
-/
theorem IsHardyField.le_total {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H)
    (x y : H) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : x = y
  · exact Or.inl hxy.le
  · rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    induction x, y using Germ.inductionOn₂ with
    | h f g =>
      have hsub_mem : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ∈ H := by
        rw [Germ.coe_sub]
        exact H.sub_mem hy hx
      have hsub_ne : (↑(g - f) : Germ (α := ℝ) atTop ℝ) ≠ 0 := by
        rw [Germ.coe_sub, sub_ne_zero]
        exact fun heq ↦ hxy (Subtype.ext heq.symm)
      exact (hH.eventually_pos_or_eventually_neg_of_ne_zero hsub_mem hsub_ne).imp
        (fun hpos ↦ Subtype.mk_le_mk.mpr <|
          Germ.coe_le.mpr (hpos.mono fun _ ht ↦ (sub_pos.mp ht).le))
        (fun hneg ↦ Subtype.mk_le_mk.mpr <|
          Germ.coe_le.mpr (hneg.mono fun _ ht ↦ (sub_neg.mp ht).le))

/-- A Hardy field `H` is closed under totalized multiplicative inversion `f ↦ f⁻¹` (with
`0⁻¹ = 0`). -/
theorem IsHardyField.inv_mem {H : Subring (Germ (α := ℝ) atTop ℝ)} (hH : IsHardyField H)
    {f : Germ (α := ℝ) atTop ℝ} (hf : f ∈ H) : f⁻¹ ∈ H := by
  by_cases h0 : f = 0
  · subst h0
    have h0_eq : (0 : Germ (α := ℝ) atTop ℝ) = ↑(0 : ℝ) := rfl
    rw [h0_eq, ← Germ.const_inv, inv_zero]
    exact H.zero_mem
  · exact (hH.2.2.2 hf h0).1

/-- The `Field` structure on a Hardy field `H`. -/
@[instance_reducible]
noncomputable def IsHardyField.toField {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) : Field H where
  __ := (inferInstance : CommRing H)
  inv x := ⟨(x : Germ (α := ℝ) atTop ℝ)⁻¹, hH.inv_mem x.2⟩
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_inv_cancel x hx := by
    ext
    exact hH.mul_inv_cancel x.2 (by rwa [ne_eq, Subtype.ext_iff] at hx)
  inv_zero := by
    ext
    exact (Germ.const_inv (0 : ℝ)).symm.trans (by simp; rfl)
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-- The `LinearOrder` structure on a Hardy field `H` given by `IsHardyField.le_total`. -/
@[instance_reducible]
noncomputable def IsHardyField.toLinearOrder {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) : LinearOrder H where
  __ := (inferInstance : PartialOrder H)
  le_total := hH.le_total
  toDecidableLE := Classical.decRel _

/-- Any subring `H ⊆ Germ (atTop : Filter ℝ) ℝ` is an ordered additive monoid under the induced
germ order. -/
instance instIsOrderedAddMonoidSubring {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    IsOrderedAddMonoid H where
  add_le_add_left _ _ hab c := add_le_add_left (α := Germ (α := ℝ) atTop ℝ) hab c.1

/-- In any subring `H ⊆ Germ (atTop : Filter ℝ) ℝ`, `0 ≤ 1`. -/
instance instZeroLEOneClassSubring {H : Subring (Germ (α := ℝ) atTop ℝ)} :
    ZeroLEOneClass H where
  zero_le_one := Subtype.mk_le_mk.mpr (Germ.const_le zero_le_one)

/-- Any Hardy field `H` is a strictly ordered commutative ring (`IsStrictOrderedRing H`). -/
theorem IsHardyField.isStrictOrderedRing {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) : IsStrictOrderedRing H := by
  refine IsStrictOrderedRing.of_mul_pos fun ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ hx hy ↦ ?_
  induction x, y using Germ.inductionOn₂ with
  | h f g =>
    have hf_pos : ∀ᶠ t in atTop, 0 < f t := (hH.coe_lt_coe_iff H.zero_mem hx_mem).mp hx
    have hg_pos : ∀ᶠ t in atTop, 0 < g t := (hH.coe_lt_coe_iff H.zero_mem hy_mem).mp hy
    exact Subtype.mk_lt_mk.mpr <|
      (hH.coe_lt_coe_iff H.zero_mem (H.mul_mem hx_mem hy_mem)).mpr
        (hf_pos.mp (hg_pos.mono fun _ hgt hft ↦ mul_pos hft hgt))

/-- Canonical ring homomorphism embedding real constants into a Hardy field `H`, obtained by
restricting `algebraMap ℝ (Germ (α := ℝ) atTop ℝ)`. -/
noncomputable def IsHardyField.constRingHom {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) : ℝ →+* H :=
  (algebraMap ℝ (Germ (α := ℝ) atTop ℝ)).codRestrict H fun c ↦ by
    rw [algebraMap_real_apply]
    exact hH.const_mem c

/-- Definitional unfolding of `IsHardyField.constRingHom` via `RingHom.codRestrict` on
`algebraMap ℝ (Germ (α := ℝ) atTop ℝ)`. -/
theorem IsHardyField.constRingHom_def {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) :
    hH.constRingHom =
      (algebraMap ℝ (Germ (α := ℝ) atTop ℝ)).codRestrict H (fun c ↦ by
        rw [algebraMap_real_apply]
        exact hH.const_mem c) :=
  rfl

/-- Coercing `hH.constRingHom c` to `Germ` recovers the constant germ `↑c`. -/
@[simp, grind =]
theorem IsHardyField.coe_constRingHom_apply {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) (c : ℝ) :
    (hH.constRingHom c : Germ (α := ℝ) atTop ℝ) = ↑c :=
  rfl

/-- Canonical `ℝ`-algebra structure on a Hardy field `H` given by constant germs. -/
@[instance_reducible]
noncomputable def IsHardyField.toAlgebra {H : Subring (Germ (α := ℝ) atTop ℝ)}
    (hH : IsHardyField H) : Algebra ℝ H :=
  hH.constRingHom.toAlgebra

/-- Canonical `Algebra ℝ H` instance on a Hardy subring `H` given `[Fact (IsHardyField H)]`. -/
noncomputable instance IsHardyField.instAlgebra {H : Subring (Germ (α := ℝ) atTop ℝ)}
    [hH : Fact (IsHardyField H)] : Algebra ℝ H :=
  hH.out.toAlgebra

/-- Coercing `algebraMap ℝ H c` to `Germ` recovers the constant germ `↑c`. -/
@[simp]
theorem IsHardyField.coe_algebraMap_apply {H : Subring (Germ (α := ℝ) atTop ℝ)}
    [Fact (IsHardyField H)] (c : ℝ) :
    (algebraMap ℝ H c : Germ (α := ℝ) atTop ℝ) = ↑c :=
  rfl

/-- The canonical `ℝ`-derivation `∂_H : H → H` on a Hardy field `H`, induced by `germDeriv`. -/
noncomputable def IsHardyField.derivation {H : Subring (Germ (α := ℝ) atTop ℝ)}
    [hH : Fact (IsHardyField H)] : Derivation ℝ H H where
  toFun x := ⟨germDeriv x.1, hH.out.germDeriv_mem x.2⟩
  map_add' x y := Subtype.ext (germDeriv_add (hH.out.le_eventuallySmooth x.2)
    (hH.out.le_eventuallySmooth y.2))
  map_smul' c x := by
    ext
    simp [Algebra.smul_def, germDeriv_const_mul c (hH.out.le_eventuallySmooth x.2)]
  map_one_eq_zero' := Subtype.ext germDeriv_one
  leibniz' x y := Subtype.ext (germDeriv_mul (hH.out.le_eventuallySmooth x.2)
    (hH.out.le_eventuallySmooth y.2))

/-- Function-level unfolding of `IsHardyField.derivation`. -/
theorem IsHardyField.derivation_def {H : Subring (Germ (α := ℝ) atTop ℝ)}
    [hH : Fact (IsHardyField H)] :
    ⇑(IsHardyField.derivation (H := H)) =
      fun x : H ↦ (⟨germDeriv x.1, hH.out.germDeriv_mem x.2⟩ : H) :=
  rfl

/-- Coercing `IsHardyField.derivation x` to `Germ` equals `germDeriv x.1`. -/
@[simp, grind =]
theorem IsHardyField.coe_derivation_apply {H : Subring (Germ (α := ℝ) atTop ℝ)}
    [Fact (IsHardyField H)] (x : H) :
    (IsHardyField.derivation x : Germ (α := ℝ) atTop ℝ) = germDeriv x.1 :=
  rfl

/-- The constant Hardy subring of `Germ (atTop : Filter ℝ) ℝ`, defined as the range of
`algebraMap ℝ (Germ (α := ℝ) atTop ℝ)`. -/
noncomputable def constHardySubring : Subring (Germ (α := ℝ) atTop ℝ) :=
  (algebraMap ℝ (Germ (α := ℝ) atTop ℝ)).range

/-- Definitional unfolding of `constHardySubring` as the range of
`algebraMap ℝ (Germ (α := ℝ) atTop ℝ)`. -/
theorem constHardySubring_def :
    constHardySubring = (algebraMap ℝ (Germ (α := ℝ) atTop ℝ)).range :=
  rfl

/-- Membership in `constHardySubring` holds if and only if the germ is a real constant germ `↑c`.
-/
@[simp, grind =]
theorem mem_constHardySubring_iff {x : Germ (α := ℝ) atTop ℝ} :
    x ∈ constHardySubring ↔ ∃ c : ℝ, (↑c : Germ (α := ℝ) atTop ℝ) = x :=
  Iff.rfl

/-- Positive witness for `IsHardyField`: `constHardySubring` is a Hardy field. -/
theorem isHardyField_constHardySubring : IsHardyField constHardySubring := by
  refine ⟨?_, fun c ↦ ⟨c, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [algebraMap_real_apply]
    exact const_mem_eventuallySmoothSubring c
  · rintro _ ⟨c, rfl⟩
    rw [algebraMap_real_apply, germDeriv_const]
    exact ⟨0, rfl⟩
  · rintro _ ⟨c, rfl⟩ hne
    have hc : c ≠ 0 := fun h0 ↦ hne (by subst h0; rfl)
    refine ⟨⟨c⁻¹, rfl⟩, ?_⟩
    rw [algebraMap_real_apply]
    exact (Germ.coe_mul (fun _ ↦ c) (fun _ ↦ c⁻¹)).symm.trans
      (Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ mul_inv_cancel₀ hc))

/-- Negative witness for `IsHardyField`: the bottom subring `⊥ ⊆ Germ (atTop : Filter ℝ) ℝ` (the
prime integer subring `ℤ`) is not a Hardy field, since `1 / 2 ∈ ℝ` has no integer preimage. -/
theorem not_isHardyField_bot : ¬ IsHardyField (⊥ : Subring (Germ (α := ℝ) atTop ℝ)) := by
  intro hbot
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp (hbot.const_mem (1 / 2))
  have heq : (n : ℝ) = 1 / 2 := Germ.const_inj.mp hn
  have h2z : 2 * n = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = 1)
  omega

end Filter.Germ

end BourbakiHardyField
