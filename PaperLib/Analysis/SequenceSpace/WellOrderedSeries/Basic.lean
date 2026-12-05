module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Well-Ordered Series Foundations: Hypersequences, Partial Sums, and Convergence

Foundational theory of transfinite hypersequences, partial sum hypersequences, and well-ordered
series $\Sigma a = (a, \sigma a)$ over ordinals in seminormed and normed additive commutative
groups.

## Main definitions

* `PaperLib.Ordinal.IsCountablyInfinite`: countably infinite ordinals
  ($\omega \le \beta < \omega_1$).
* `PaperLib.Hypersequence`, `PaperLib.Hypersequence.ofFun`, `PaperLib.Hypersequence.restrict`,
  `PaperLib.Hypersequence.instPartialOrder`, `PaperLib.Hypersequence.extendSucc`: ordinal-indexed
  hypersequences with restriction partial order and one-step successor extension.
* `PaperLib.HasOrdinalLimit`: limit of a hypersequence at an ordinal $\lambda$.
* `PaperLib.IsPartialSumHypersequence`, `PaperLib.trivialPartialSumHypersequence`,
  `PaperLib.partialSumDomSet`, `PaperLib.largestPartialSum`: partial sum hypersequences and the
  largest partial sum hypersequence $\sigma a$.
* `PaperLib.WellOrderedSeries.series`, `PaperLib.WellOrderedSeries.Converges`,
  `PaperLib.WellOrderedSeries.Diverges`, `PaperLib.WellOrderedSeries.sum`,
  `PaperLib.WellOrderedSeries.AbsConverges`, `PaperLib.restrictHyperseq`,
  `PaperLib.WellOrderedSeries.singleZeroHyperseq`: well-ordered series, convergence, divergence,
  sum, absolute convergence, and initial-segment restrictions.

## Main results

* `PaperLib.Order.IsSuccLimit.ne_succ`, `PaperLib.Ordinal.eq_zero_or_succ_or_isSuccLimit`,
  `PaperLib.Ordinal.isCountablyInfinite_iff_card_eq_aleph0`,
  `PaperLib.Ordinal.IsCountablyInfinite.nonempty_equiv_nat`,
  `PaperLib.Ordinal.IsCountablyInfinite.of_bijective_nat`.
* `PaperLib.HasOrdinalLimit.pos`, `PaperLib.hasOrdinalLimit_iff_tendsto_atTop`,
  `PaperLib.HasOrdinalLimit.unique`.
* `PaperLib.IsPartialSumHypersequence.eq_on_inter`, `PaperLib.isGreatest_largestPartialSum`,
  `PaperLib.largestPartialSum_dom_eq_succ_or_isSuccLimit`.
* `PaperLib.WellOrderedSeries.converges_or_diverges`,
  `PaperLib.WellOrderedSeries.diverges_iff_not_converges`,
  `PaperLib.largestPartialSum_restrictHyperseq_eq`,
  `PaperLib.WellOrderedSeries.converges_restrictHyperseq_iff`,
  `PaperLib.WellOrderedSeries.converges_succ_iff`,
  `PaperLib.WellOrderedSeries.converges_of_isSuccLimit_iff`,
  `PaperLib.WellOrderedSeries.not_converges_const_of_omega0_le`.

## References

* Georg Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Mathematische Annalen
  (1895), DOI: `10.1007/bf02124929`; part II, Mathematische Annalen 49 (1897),
  DOI: `10.1007/bf01444205`.
* Joseph Diestel, *Sequences and Series in Banach Spaces*, Springer (1984),
  DOI: `10.1007/978-1-4612-5200-9`.
* V. Kadets and M. Kadets, *Rearrangements of Series in Banach Spaces*, American Mathematical
  Society (1991), DOI: `10.1090/mmono/086`.
* Mikhail I. Kadets and Vladimir M. Kadets, *Series in Banach Spaces*, Birkhäuser (1996),
  DOI: `10.1007/978-3-0348-9196-7`.
-/

public section

namespace PaperLib

open Set _root_.Order
universe u v

/-- A successor limit element is not equal to the successor of any element. -/
theorem Order.IsSuccLimit.ne_succ {α : Type*} [Preorder α] [SuccOrder α] [NoMaxOrder α]
    {lam : α} (hlim : IsSuccLimit lam) (δ : α) : lam ≠ succ δ := (hlim.succ_ne δ).symm

namespace Ordinal

open _root_.Ordinal

/-- Every ordinal $\beta$ is either zero, the successor of an ordinal, or a limit ordinal. -/
theorem eq_zero_or_succ_or_isSuccLimit (β : _root_.Ordinal.{u}) :
    β = 0 ∨ (∃ δ : _root_.Ordinal.{u}, β = _root_.Order.succ δ) ∨ _root_.Order.IsSuccLimit β := by
  rcases _root_.Order.isMin_or_mem_range_succ_or_isSuccLimit β with hmin | ⟨δ, hδ⟩ | hlim
  · exact Or.inl hmin.eq_bot
  · exact Or.inr (Or.inl ⟨δ, hδ.symm⟩)
  · exact Or.inr (Or.inr hlim)

/-- An ordinal $\beta$ is countably infinite ($\omega \le \beta < \omega_1$). -/
@[expose] def IsCountablyInfinite (β : _root_.Ordinal.{u}) : Prop := omega0 ≤ β ∧ β < omega 1

@[grind =] lemma isCountablyInfinite_iff (β : _root_.Ordinal.{u}) :
    IsCountablyInfinite β ↔ omega0 ≤ β ∧ β < omega 1 := Iff.rfl

lemma IsCountablyInfinite.omega0_le {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) :
    omega0 ≤ β := hβ.1

lemma IsCountablyInfinite.lt_omega_one {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) :
    β < omega 1 := hβ.2

lemma IsCountablyInfinite.lt_aleph_one_ord {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) :
    β < (Cardinal.aleph 1).ord := (Cardinal.ord_aleph 1).symm ▸ hβ.2

lemma IsCountablyInfinite.pos {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) : 0 < β :=
  omega0_pos.trans_le hβ.1

lemma IsCountablyInfinite.countable_Iio {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) :
    (Iio β).Countable := Cardinal.countable_Iio_of_lt_omega_one hβ.2

/-- An ordinal $\beta$ is countably infinite iff its cardinality equals $\aleph_0$. -/
theorem isCountablyInfinite_iff_card_eq_aleph0 {β : _root_.Ordinal.{u}} :
    IsCountablyInfinite β ↔ β.card = Cardinal.aleph0 := by
  rw [isCountablyInfinite_iff, ← aleph0_le_card,
    show (1 : _root_.Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, ← card_le_aleph_iff,
    Cardinal.aleph_zero, le_antisymm_iff, and_comm]

/-- The first infinite ordinal $\omega$ is countably infinite. -/
theorem isCountablyInfinite_omega0 : IsCountablyInfinite (omega0 : _root_.Ordinal.{u}) := by
  rw [isCountablyInfinite_iff_card_eq_aleph0, card_omega0]

/-- If $\beta$ is countably infinite, then $\beta + 1$ is also countably infinite. -/
theorem isCountablyInfinite_add_one {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) :
    IsCountablyInfinite (β + 1) := by
  rw [isCountablyInfinite_iff_card_eq_aleph0] at hβ ⊢
  rw [card_add_one, hβ, Cardinal.add_one_of_aleph0_le le_rfl]

/-- If $\beta$ is countably infinite, then `Order.succ β` is also countably infinite. -/
theorem isCountablyInfinite_succ {β : _root_.Ordinal.{u}} (hβ : IsCountablyInfinite β) :
    IsCountablyInfinite (_root_.Order.succ β) := by
  rw [_root_.Order.succ_eq_add_one]; exact isCountablyInfinite_add_one hβ

/-- Every countably infinite ordinal $\beta$ admits a bijection `Set.Iio β ≃ ℕ`. -/
theorem IsCountablyInfinite.nonempty_equiv_nat {β : _root_.Ordinal.{u}}
    (hβ : IsCountablyInfinite β) : Nonempty (Iio β ≃ ℕ) := by
  have hcard : β.card = Cardinal.aleph0 := isCountablyInfinite_iff_card_eq_aleph0.mp hβ
  rw [← Cardinal.lift_mk_eq'.{u + 1, 0}, cardinalMk_Iio, hcard, Cardinal.mk_nat,
    Cardinal.lift_id', Cardinal.lift_aleph0, Cardinal.lift_aleph0]

/-- Any ordinal $\beta$ with a bijection `Set.Iio β → ℕ` is countably infinite. -/
theorem IsCountablyInfinite.of_bijective_nat {β : _root_.Ordinal.{u}} (f : Iio β → ℕ)
    (hf : Function.Bijective f) : IsCountablyInfinite β := by
  rw [isCountablyInfinite_iff_card_eq_aleph0]
  have h : Cardinal.lift.{0, u + 1} (Cardinal.mk (Iio β)) =
      Cardinal.lift.{u + 1, 0} (Cardinal.mk ℕ) :=
    Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f hf⟩
  rwa [cardinalMk_Iio, Cardinal.lift_id', Cardinal.mk_nat, Cardinal.lift_aleph0,
    ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_inj] at h

/-- Zero is not countably infinite. -/
theorem not_isCountablyInfinite_zero : ¬ IsCountablyInfinite (0 : _root_.Ordinal.{u}) := by
  rw [isCountablyInfinite_iff_card_eq_aleph0, card_zero]; exact Cardinal.aleph0_ne_zero.symm

/-- The first uncountable ordinal $\omega_1$ is not countably infinite. -/
theorem not_isCountablyInfinite_omega_one : ¬ IsCountablyInfinite (omega 1 : _root_.Ordinal.{u}) :=
  fun h ↦ (lt_irrefl _ h.2).elim

/-- Non-vacuity witness: there exists a countably infinite ordinal. -/
theorem exists_isCountablyInfinite : ∃ β : _root_.Ordinal.{u}, IsCountablyInfinite β :=
  ⟨omega0, isCountablyInfinite_omega0⟩

/-- Non-tautology witness: there exists an ordinal that is not countably infinite. -/
theorem exists_not_isCountablyInfinite : ∃ β : _root_.Ordinal.{u}, ¬ IsCountablyInfinite β :=
  ⟨0, not_isCountablyInfinite_zero⟩

end Ordinal

section Hypersequences

/-- A hypersequence with values in `X`: an ordinal domain `dom` and a map `Set.Iio dom → X`. -/
structure Hypersequence (X : Type v) : Type (max (u + 1) v) where
  /-- The ordinal domain of the hypersequence. -/
  dom : _root_.Ordinal.{u}
  /-- Evaluation of the hypersequence on indices strictly below `dom`. -/
  toFun : Iio dom → X

namespace Hypersequence
variable {X : Type v}

/-- Two hypersequences are equal iff they have the same domain and agree below it. -/
@[ext] lemma ext {s₁ s₂ : Hypersequence.{u, v} X} (hdom : s₁.dom = s₂.dom)
    (hfun : ∀ (α : _root_.Ordinal.{u}) (h₁ : α < s₁.dom) (h₂ : α < s₂.dom),
      s₁.toFun ⟨α, h₁⟩ = s₂.toFun ⟨α, h₂⟩) : s₁ = s₂ := by
  rcases s₁ with ⟨_, fun₁⟩; rcases s₂ with ⟨_, fun₂⟩; dsimp at hdom; subst hdom
  congr; funext ⟨α, hα⟩; exact hfun α hα hα

/-- Construct a `Hypersequence` from a function `a : Set.Iio β → X`. -/
@[expose] def ofFun {β : _root_.Ordinal.{u}} (a : Iio β → X) : Hypersequence.{u, v} X := ⟨β, a⟩

lemma ofFun_def {β : _root_.Ordinal.{u}} (a : Iio β → X) : ofFun a = ⟨β, a⟩ := rfl

@[simp, grind =] lemma ofFun_dom {β : _root_.Ordinal.{u}} (a : Iio β → X) : (ofFun a).dom = β := rfl

@[simp, grind =] lemma ofFun_toFun {β : _root_.Ordinal.{u}} (a : Iio β → X) (α : Iio β) :
    (ofFun a).toFun α = a α := rfl

/-- Restrict a hypersequence `s` to a smaller ordinal domain `δ ≤ s.dom`. -/
@[expose] def restrict (s : Hypersequence.{u, v} X) {δ : _root_.Ordinal.{u}} (hδ : δ ≤ s.dom) :
    Hypersequence.{u, v} X := ⟨δ, fun α ↦ s.toFun ⟨α.1, α.2.trans_le hδ⟩⟩

lemma restrict_def (s : Hypersequence.{u, v} X) {δ : _root_.Ordinal.{u}} (hδ : δ ≤ s.dom) :
    s.restrict hδ = ⟨δ, fun α ↦ s.toFun ⟨α.1, α.2.trans_le hδ⟩⟩ := rfl

@[simp, grind =] lemma restrict_dom (s : Hypersequence.{u, v} X) {δ : _root_.Ordinal.{u}}
    (hδ : δ ≤ s.dom) : (s.restrict hδ).dom = δ := rfl

@[simp, grind =] lemma restrict_toFun (s : Hypersequence.{u, v} X) {δ : _root_.Ordinal.{u}}
    (hδ : δ ≤ s.dom) (α : Iio δ) :
    (s.restrict hδ).toFun α = s.toFun ⟨α.1, α.2.trans_le hδ⟩ := rfl

@[simp] lemma restrict_self (s : Hypersequence.{u, v} X) : s.restrict le_rfl = s :=
  ext rfl (fun _ _ _ ↦ rfl)

@[simp] lemma restrict_restrict (s : Hypersequence.{u, v} X) {δ₁ δ₂ : _root_.Ordinal.{u}}
    (h₁ : δ₁ ≤ δ₂) (h₂ : δ₂ ≤ s.dom) :
    (s.restrict h₂).restrict h₁ = s.restrict (h₁.trans h₂) := ext rfl (fun _ _ _ ↦ rfl)

/-- Hypersequences are partially ordered by function restriction. -/
instance instPartialOrder : PartialOrder (Hypersequence.{u, v} X) where
  le s₁ s₂ := ∃ h : s₁.dom ≤ s₂.dom,
    ∀ α : Iio s₁.dom, s₁.toFun α = s₂.toFun ⟨α.1, α.2.trans_le h⟩
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1,
    fun α ↦ (h₁₂.2 α).trans (h₂₃.2 ⟨α.1, α.2.trans_le h₁₂.1⟩)⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    ext (le_antisymm h₁₂.1 h₂₁.1) (fun α h₁ _ ↦ h₁₂.2 ⟨α, h₁⟩)

@[grind =] lemma le_iff {s₁ s₂ : Hypersequence.{u, v} X} : s₁ ≤ s₂ ↔
    ∃ h : s₁.dom ≤ s₂.dom,
      ∀ α : Iio s₁.dom, s₁.toFun α = s₂.toFun ⟨α.1, α.2.trans_le h⟩ :=
  Iff.rfl

lemma dom_le_of_le {s₁ s₂ : Hypersequence.{u, v} X} (h : s₁ ≤ s₂) :
    s₁.dom ≤ s₂.dom := h.1

lemma toFun_eq_of_le {s₁ s₂ : Hypersequence.{u, v} X} (h : s₁ ≤ s₂) (α : _root_.Ordinal.{u})
    (h₁ : α < s₁.dom) (h₂ : α < s₂.dom := h₁.trans_le h.1) :
    s₁.toFun ⟨α, h₁⟩ = s₂.toFun ⟨α, h₂⟩ := h.2 ⟨α, h₁⟩

lemma restrict_le (s : Hypersequence.{u, v} X) {δ : _root_.Ordinal.{u}} (hδ : δ ≤ s.dom) :
    s.restrict hδ ≤ s := ⟨hδ, fun _ ↦ rfl⟩

lemma le_iff_eq_restrict {s₁ s₂ : Hypersequence.{u, v} X} :
    s₁ ≤ s₂ ↔ ∃ h : s₁.dom ≤ s₂.dom, s₁ = s₂.restrict h :=
  ⟨fun ⟨h, hf⟩ ↦ ⟨h, ext rfl (fun α h₁ _ ↦ hf ⟨α, h₁⟩)⟩,
    fun ⟨h, heq⟩ ↦ heq ▸ restrict_le s₂ h⟩

/-- Extend `s` by one step to domain `Order.succ s.dom`, taking value `x` at `s.dom`. -/
noncomputable def extendSucc (s : Hypersequence.{u, v} X) (x : X) : Hypersequence.{u, v} X :=
  ⟨succ s.dom, fun α ↦ by
    classical exact if h : α.1 < s.dom then s.toFun ⟨α.1, h⟩ else x⟩

lemma extendSucc_def (s : Hypersequence.{u, v} X) (x : X) : s.extendSucc x =
    ⟨succ s.dom, fun α ↦ by
      classical exact if h : α.1 < s.dom then s.toFun ⟨α.1, h⟩ else x⟩ := by
  rfl

@[simp, grind =] lemma extendSucc_dom (s : Hypersequence.{u, v} X) (x : X) :
    (s.extendSucc x).dom = succ s.dom := by rfl

lemma extendSucc_toFun_of_lt (s : Hypersequence.{u, v} X) (x : X) {α : _root_.Ordinal.{u}}
    (hα : α < s.dom)
    (hα' : α < (s.extendSucc x).dom := (extendSucc_dom s x).symm ▸ hα.trans (lt_succ s.dom)) :
    (s.extendSucc x).toFun ⟨α, hα'⟩ = s.toFun ⟨α, hα⟩ := by
  dsimp [extendSucc]; simp [hα]

lemma extendSucc_toFun_self (s : Hypersequence.{u, v} X) (x : X)
    (h : s.dom < (s.extendSucc x).dom := (extendSucc_dom s x).symm ▸ lt_succ s.dom) :
    (s.extendSucc x).toFun ⟨s.dom, h⟩ = x := by dsimp [extendSucc]; simp

lemma extendSucc_toFun_of_eq (s : Hypersequence.{u, v} X) (x : X) {α : _root_.Ordinal.{u}}
    (hα : α = s.dom) (hα' : α < (s.extendSucc x).dom) :
    (s.extendSucc x).toFun ⟨α, hα'⟩ = x := by subst hα; exact s.extendSucc_toFun_self x hα'

lemma le_extendSucc (s : Hypersequence.{u, v} X) (x : X) : s ≤ s.extendSucc x :=
  ⟨(extendSucc_dom s x).symm ▸ le_succ s.dom, fun ⟨_, hα⟩ ↦ (s.extendSucc_toFun_of_lt x hα).symm⟩

end Hypersequence
end Hypersequences

/-! ### Ordinal limits and partial sum hypersequences -/

section Seminormed
variable {X : Type v} [SeminormedAddCommGroup X]

/-- `s : Set.Iio γ → X` has ordinal limit `L` at `lam ≤ γ` if $\|L - s_\alpha\| < \varepsilon$
for sufficiently large $\alpha < \lambda$. -/
@[expose] def HasOrdinalLimit {γ : _root_.Ordinal.{u}} (s : Iio γ → X) (lam : _root_.Ordinal.{u})
    (hlam : lam ≤ γ) (L : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ α₀ < lam, ∀ (α : _root_.Ordinal.{u}) (hα : α < lam),
    α₀ ≤ α → ‖L - s ⟨α, hα.trans_le hlam⟩‖ < ε

lemma hasOrdinalLimit_def {γ : _root_.Ordinal.{u}} (s : Iio γ → X) (lam : _root_.Ordinal.{u})
    (hlam : lam ≤ γ) (L : X) : HasOrdinalLimit s lam hlam L ↔
      ∀ ε : ℝ, 0 < ε → ∃ α₀ < lam, ∀ (α : _root_.Ordinal.{u}) (hα : α < lam),
        α₀ ≤ α → ‖L - s ⟨α, hα.trans_le hlam⟩‖ < ε := Iff.rfl

@[grind =] lemma hasOrdinalLimit_iff {γ : _root_.Ordinal.{u}} (s : Iio γ → X)
    (lam : _root_.Ordinal.{u}) (hlam : lam ≤ γ) (L : X) : HasOrdinalLimit s lam hlam L ↔
      ∀ ε : ℝ, 0 < ε → ∃ α₀ < lam, ∀ (α : _root_.Ordinal.{u}) (hα : α < lam),
        α₀ ≤ α → ‖L - s ⟨α, hα.trans_le hlam⟩‖ < ε := Iff.rfl

lemma hasOrdinalLimit_iff_norm_sub_lt {γ : _root_.Ordinal.{u}} (s : Iio γ → X)
    (lam : _root_.Ordinal.{u}) (hlam : lam ≤ γ) (L : X) : HasOrdinalLimit s lam hlam L ↔
      ∀ ε : ℝ, 0 < ε → ∃ α₀ < lam, ∀ (α : _root_.Ordinal.{u}) (hα : α < lam),
        α₀ ≤ α → ‖s ⟨α, hα.trans_le hlam⟩ - L‖ < ε := by
  simp only [hasOrdinalLimit_iff, norm_sub_rev L]

/-- Having an ordinal limit at `lam` forces `0 < lam`. -/
theorem HasOrdinalLimit.pos {γ : _root_.Ordinal.{u}} {s : Iio γ → X} {lam : _root_.Ordinal.{u}}
    {hlam : lam ≤ γ} {L : X} (h : HasOrdinalLimit s lam hlam L) : 0 < lam :=
  let ⟨_, hα₀, _⟩ := h 1 zero_lt_one; bot_le.trans_lt hα₀

lemma not_hasOrdinalLimit_zero {γ : _root_.Ordinal.{u}} (s : Iio γ → X) (L : X) :
    ¬ HasOrdinalLimit s 0 bot_le L := fun h ↦ (lt_irrefl (0 : _root_.Ordinal.{u}) h.pos).elim

/-- For positive `lam`, `HasOrdinalLimit s lam le_rfl L` coincides with
`Filter.Tendsto s Filter.atTop (nhds L)` on `Set.Iio lam`. -/
theorem hasOrdinalLimit_iff_tendsto_atTop {lam : _root_.Ordinal.{u}} (hpos : 0 < lam)
    (s : Iio lam → X) (L : X) :
    HasOrdinalLimit s lam le_rfl L ↔ Filter.Tendsto s Filter.atTop (nhds L) := by
  have : Nonempty (Iio lam) := ⟨⟨0, hpos⟩⟩
  rw [hasOrdinalLimit_iff_norm_sub_lt, NormedAddCommGroup.tendsto_atTop]
  exact ⟨fun h ε hε ↦ let ⟨α₀, hα₀, hb⟩ := h ε hε
      ⟨⟨α₀, hα₀⟩, fun ⟨α, hα⟩ ↦ hb α hα⟩,
    fun h ε hε ↦ let ⟨⟨α₀, hα₀⟩, hb⟩ := h ε hε
      ⟨α₀, hα₀, fun α hα ↦ hb ⟨α, hα⟩⟩⟩

/-- $s : \gamma \to X$ is a partial sum hypersequence of $a : \beta \to X$ if
$1 \le \gamma \le \beta + 1$, $s_0 = 0$, $s_{\alpha + 1} = s_\alpha + a_\alpha$, and
$s_\lambda = \lim_{\alpha \to \lambda} s_\alpha$ at limits $\lambda < \gamma$. -/
@[expose] def IsPartialSumHypersequence {β : _root_.Ordinal.{u}} (a : Iio β → X)
    (s : Hypersequence.{u, v} X) : Prop :=
  (1 ≤ s.dom ∧ s.dom ≤ succ β) ∧
  (∀ h0 : (0 : _root_.Ordinal.{u}) < s.dom, s.toFun ⟨0, h0⟩ = 0) ∧
  (∀ (α : _root_.Ordinal.{u}) (hα : α < β) (hα1 : succ α < s.dom),
    s.toFun ⟨succ α, hα1⟩ = s.toFun ⟨α, (lt_succ α).trans hα1⟩ + a ⟨α, hα⟩) ∧
  (∀ (lam : _root_.Ordinal.{u}) (hlam : lam < s.dom), IsSuccLimit lam →
    HasOrdinalLimit s.toFun lam hlam.le (s.toFun ⟨lam, hlam⟩))

lemma isPartialSumHypersequence_def {β : _root_.Ordinal.{u}} (a : Iio β → X)
    (s : Hypersequence.{u, v} X) : IsPartialSumHypersequence a s ↔
      (1 ≤ s.dom ∧ s.dom ≤ succ β) ∧
      (∀ h0 : (0 : _root_.Ordinal.{u}) < s.dom, s.toFun ⟨0, h0⟩ = 0) ∧
      (∀ (α : _root_.Ordinal.{u}) (hα : α < β) (hα1 : succ α < s.dom),
        s.toFun ⟨succ α, hα1⟩ =
          s.toFun ⟨α, (lt_succ α).trans hα1⟩ + a ⟨α, hα⟩) ∧
      (∀ (lam : _root_.Ordinal.{u}) (hlam : lam < s.dom), IsSuccLimit lam →
        HasOrdinalLimit s.toFun lam hlam.le (s.toFun ⟨lam, hlam⟩)) := Iff.rfl

@[grind =] lemma isPartialSumHypersequence_iff {β : _root_.Ordinal.{u}} (a : Iio β → X)
    (s : Hypersequence.{u, v} X) : IsPartialSumHypersequence a s ↔
      (1 ≤ s.dom ∧ s.dom ≤ succ β) ∧
      (∀ h0 : (0 : _root_.Ordinal.{u}) < s.dom, s.toFun ⟨0, h0⟩ = 0) ∧
      (∀ (α : _root_.Ordinal.{u}) (hα : α < β) (hα1 : succ α < s.dom),
        s.toFun ⟨succ α, hα1⟩ =
          s.toFun ⟨α, (lt_succ α).trans hα1⟩ + a ⟨α, hα⟩) ∧
      (∀ (lam : _root_.Ordinal.{u}) (hlam : lam < s.dom), IsSuccLimit lam →
        HasOrdinalLimit s.toFun lam hlam.le (s.toFun ⟨lam, hlam⟩)) := Iff.rfl

namespace IsPartialSumHypersequence
variable {β : _root_.Ordinal.{u}} {a : Iio β → X} {s : Hypersequence.{u, v} X}
lemma one_le_dom (hs : IsPartialSumHypersequence a s) : 1 ≤ s.dom := hs.1.1

lemma dom_le (hs : IsPartialSumHypersequence a s) : s.dom ≤ succ β := hs.1.2

lemma pos_dom (hs : IsPartialSumHypersequence a s) : (0 : _root_.Ordinal.{u}) < s.dom :=
  one_le_iff_pos.mp hs.1.1

lemma toFun_zero (hs : IsPartialSumHypersequence a s)
    (h0 : (0 : _root_.Ordinal.{u}) < s.dom := hs.pos_dom) : s.toFun ⟨0, h0⟩ = 0 := hs.2.1 h0

lemma lt_of_succ_lt_dom (hs : IsPartialSumHypersequence a s) {α : _root_.Ordinal.{u}}
    (hα1 : succ α < s.dom) : α < β := succ_lt_succ_iff.mp (hα1.trans_le hs.dom_le)

lemma toFun_succ (hs : IsPartialSumHypersequence a s) {α : _root_.Ordinal.{u}}
    (hα1 : succ α < s.dom) (hα : α < β := hs.lt_of_succ_lt_dom hα1) :
    s.toFun ⟨succ α, hα1⟩ =
      s.toFun ⟨α, (lt_succ α).trans hα1⟩ + a ⟨α, hα⟩ := hs.2.2.1 α hα hα1

lemma tendsto_limit (hs : IsPartialSumHypersequence a s) {lam : _root_.Ordinal.{u}}
    (hlam : lam < s.dom) (hlim : IsSuccLimit lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ < lam, ∀ (α : _root_.Ordinal.{u}) (hα : α < lam), α₀ ≤ α →
      ‖s.toFun ⟨lam, hlam⟩ - s.toFun ⟨α, hα.trans hlam⟩‖ < ε :=
  hs.2.2.2 lam hlam hlim ε hε

lemma hasOrdinalLimit_of_isSuccLimit (hs : IsPartialSumHypersequence a s) {lam : _root_.Ordinal.{u}}
    (hlam : lam < s.dom) (hlim : IsSuccLimit lam) :
    HasOrdinalLimit s.toFun lam hlam.le (s.toFun ⟨lam, hlam⟩) := hs.2.2.2 lam hlam hlim

lemma restrict (hs : IsPartialSumHypersequence a s) {δ : _root_.Ordinal.{u}}
    (hδ1 : 1 ≤ δ) (hδ : δ ≤ s.dom) : IsPartialSumHypersequence a (s.restrict hδ) :=
  ⟨⟨hδ1, hδ.trans hs.dom_le⟩, fun h0 ↦ hs.toFun_zero (h0.trans_le hδ),
    fun _ hα hα1 ↦ hs.toFun_succ (hα1.trans_le hδ) hα,
    fun _ hlam hlim _ hε ↦ hs.tendsto_limit (hlam.trans_le hδ) hlim hε⟩
end IsPartialSumHypersequence

/-- The trivial partial sum hypersequence $\langle 0 \rangle$ with domain $1$. -/
@[expose] def trivialPartialSumHypersequence (X : Type v) [Zero X] : Hypersequence.{u, v} X :=
  ⟨1, fun _ ↦ 0⟩

@[simp, grind =] lemma trivialPartialSumHypersequence_dom (X : Type v) [Zero X] :
    (trivialPartialSumHypersequence.{u, v} X).dom = 1 := rfl

@[simp, grind =] lemma trivialPartialSumHypersequence_toFun (X : Type v) [Zero X]
    (α : Iio (1 : _root_.Ordinal.{u})) :
    (trivialPartialSumHypersequence.{u, v} X).toFun α = 0 := rfl

/-- The trivial hypersequence $\langle 0 \rangle$ is a partial sum hypersequence of any $a$. -/
theorem isPartialSumHypersequence_trivial {β : _root_.Ordinal.{u}} (a : Iio β → X) :
    IsPartialSumHypersequence a (trivialPartialSumHypersequence.{u, v} X) :=
  ⟨⟨le_rfl, one_le_iff_pos.mpr (bot_lt_succ β)⟩, fun _ ↦ rfl,
    fun α _ hα1 ↦ absurd hα1 (not_lt_of_ge (one_le_iff_pos.mpr (bot_lt_succ α))),
    fun _ hlam hlim ↦ absurd hlam (not_lt_of_ge (one_le_iff_pos.mpr hlim.bot_lt))⟩

/-- On nontrivial $X$, a domain-$1$ non-zero hypersequence is not a partial sum hypersequence. -/
theorem exists_not_isPartialSumHypersequence [Nontrivial X] (β : _root_.Ordinal.{u})
    (a : Iio β → X) : ∃ s : Hypersequence.{u, v} X, ¬ IsPartialSumHypersequence a s := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨⟨1, fun _ ↦ x⟩, fun hs ↦ hx (hs.toFun_zero zero_lt_one)⟩

end Seminormed

/-! ### Largest partial sum hypersequence and domain dichotomy -/

section Normed
variable {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}

/-- In a normed additive commutative group, ordinal limits at any ordinal $\lambda$ are unique. -/
theorem HasOrdinalLimit.unique {γ : _root_.Ordinal.{u}} {s : Iio γ → X} {lam : _root_.Ordinal.{u}}
    {hlam : lam ≤ γ} {L₁ L₂ : X} (h₁ : HasOrdinalLimit s lam hlam L₁)
    (h₂ : HasOrdinalLimit s lam hlam L₂) : L₁ = L₂ := by
  by_contra hne
  have hnorm : 0 < ‖L₁ - L₂‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨α₁, hα₁, hε₁⟩ := h₁ _ (half_pos hnorm)
  obtain ⟨α₂, hα₂, hε₂⟩ := h₂ _ (half_pos hnorm)
  let α := max α₁ α₂
  have hα : α < lam := max_lt hα₁ hα₂
  have hlt₁ := hε₁ α hα (le_max_left α₁ α₂)
  have hlt₂ := hε₂ α hα (le_max_right α₁ α₂)
  have htri : ‖L₁ - L₂‖ ≤
      ‖L₁ - s ⟨α, hα.trans_le hlam⟩‖ + ‖L₂ - s ⟨α, hα.trans_le hlam⟩‖ := by
    simpa [norm_sub_rev (s ⟨α, hα.trans_le hlam⟩)] using
      norm_sub_le_norm_sub_add_norm_sub L₁ (s ⟨α, hα.trans_le hlam⟩) L₂
  linarith

namespace IsPartialSumHypersequence
variable {a : Iio β → X} {s₁ s₂ : Hypersequence.{u, v} X}
/-- Any two partial sum hypersequences $s_1, s_2$ of $a$ agree on their common domain. -/
theorem eq_on_inter (hs₁ : IsPartialSumHypersequence a s₁)
    (hs₂ : IsPartialSumHypersequence a s₂) (α : _root_.Ordinal.{u}) (h₁ : α < s₁.dom)
    (h₂ : α < s₂.dom) : s₁.toFun ⟨α, h₁⟩ = s₂.toFun ⟨α, h₂⟩ := by
  induction α using SuccOrder.limitRecOn with
  | isMin α hmin =>
    obtain rfl : α = 0 := hmin.eq_bot; rw [hs₁.toFun_zero h₁, hs₂.toFun_zero h₂]
  | succ α _ ih =>
    have hαβ : α < β := hs₁.lt_of_succ_lt_dom h₁
    rw [hs₁.toFun_succ h₁ hαβ, hs₂.toFun_succ h₂ hαβ,
      ih ((lt_succ α).trans h₁) ((lt_succ α).trans h₂)]
  | isSuccLimit α hlim ih =>
    refine (hs₁.hasOrdinalLimit_of_isSuccLimit h₁ hlim).unique fun ε hε ↦ ?_
    obtain ⟨α₀, hα₀, hε₂⟩ := hs₂.tendsto_limit h₂ hlim hε
    exact ⟨α₀, hα₀, fun γ hγ hα₀γ ↦ by
      rw [ih γ hγ (hγ.trans h₁) (hγ.trans h₂)]; exact hε₂ γ hγ hα₀γ⟩

lemma le_of_dom_le (hs₁ : IsPartialSumHypersequence a s₁)
    (hs₂ : IsPartialSumHypersequence a s₂) (hdom : s₁.dom ≤ s₂.dom) : s₁ ≤ s₂ :=
  ⟨hdom, fun ⟨α, hα⟩ ↦ hs₁.eq_on_inter hs₂ α hα (hα.trans_le hdom)⟩

lemma le_or_le (hs₁ : IsPartialSumHypersequence a s₁)
    (hs₂ : IsPartialSumHypersequence a s₂) : s₁ ≤ s₂ ∨ s₂ ≤ s₁ :=
  (le_total s₁.dom s₂.dom).imp (hs₁.le_of_dom_le hs₂) (hs₂.le_of_dom_le hs₁)

lemma eq_of_dom_eq (hs₁ : IsPartialSumHypersequence a s₁)
    (hs₂ : IsPartialSumHypersequence a s₂) (hdom : s₁.dom = s₂.dom) : s₁ = s₂ :=
  le_antisymm (hs₁.le_of_dom_le hs₂ hdom.le) (hs₂.le_of_dom_le hs₁ hdom.ge)
end IsPartialSumHypersequence

/-- The set of ordinal domains of all partial sum hypersequences of $a$. -/
def partialSumDomSet (a : Iio β → X) : Set _root_.Ordinal.{u} :=
  {γ : _root_.Ordinal.{u} | ∃ s : Hypersequence.{u, v} X, IsPartialSumHypersequence a s ∧ s.dom = γ}

@[grind =] lemma mem_partialSumDomSet_iff {a : Iio β → X} {γ : _root_.Ordinal.{u}} :
    γ ∈ partialSumDomSet a ↔
      ∃ s : Hypersequence.{u, v} X, IsPartialSumHypersequence a s ∧ s.dom = γ := Iff.rfl

lemma partialSumDomSet_nonempty (a : Iio β → X) : (partialSumDomSet a).Nonempty :=
  ⟨1, trivialPartialSumHypersequence X, isPartialSumHypersequence_trivial a, rfl⟩

lemma bddAbove_partialSumDomSet (a : Iio β → X) : BddAbove (partialSumDomSet a) :=
  ⟨succ β, fun _ ⟨_, hs, h⟩ ↦ h ▸ hs.dom_le⟩

lemma lt_sSup_partialSumDomSet_iff {a : Iio β → X} {α : _root_.Ordinal.{u}} :
    α < sSup (partialSumDomSet a) ↔
      ∃ s : Hypersequence.{u, v} X, IsPartialSumHypersequence a s ∧ α < s.dom := by
  rw [lt_csSup_iff (bddAbove_partialSumDomSet a) (partialSumDomSet_nonempty a)]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hα⟩ ↦ ⟨s, hs, hα⟩,
    fun ⟨s, hs, hα⟩ ↦ ⟨s.dom, ⟨s, hs, rfl⟩, hα⟩⟩

/-- The largest partial sum hypersequence $\sigma a$ of a hypersequence $a : \beta \to X$. -/
noncomputable def largestPartialSum (a : Iio β → X) : Hypersequence.{u, v} X :=
  ⟨sSup (partialSumDomSet a), fun α ↦ (lt_sSup_partialSumDomSet_iff.mp α.2).choose.toFun
    ⟨α.1, (lt_sSup_partialSumDomSet_iff.mp α.2).choose_spec.2⟩⟩

lemma largestPartialSum_dom (a : Iio β → X) :
    (largestPartialSum a).dom = sSup (partialSumDomSet a) := by rfl

lemma IsPartialSumHypersequence.dom_le_largestPartialSum_dom {a : Iio β → X}
    {s : Hypersequence.{u, v} X} (hs : IsPartialSumHypersequence a s) :
    s.dom ≤ (largestPartialSum a).dom := le_csSup (bddAbove_partialSumDomSet a) ⟨s, hs, rfl⟩

lemma IsPartialSumHypersequence.toFun_eq_largestPartialSum {a : Iio β → X}
    {s : Hypersequence.{u, v} X} (hs : IsPartialSumHypersequence a s) (α : _root_.Ordinal.{u})
    (hα : α < s.dom)
    (hα' : α < (largestPartialSum a).dom := hα.trans_le hs.dom_le_largestPartialSum_dom) :
    s.toFun ⟨α, hα⟩ = (largestPartialSum a).toFun ⟨α, hα'⟩ := by
  dsimp [largestPartialSum]; have h := lt_sSup_partialSumDomSet_iff.mp hα'
  exact hs.eq_on_inter h.choose_spec.1 α hα h.choose_spec.2

lemma IsPartialSumHypersequence.le_largestPartialSum {a : Iio β → X}
    {s : Hypersequence.{u, v} X} (hs : IsPartialSumHypersequence a s) :
    s ≤ largestPartialSum a :=
  ⟨hs.dom_le_largestPartialSum_dom, fun ⟨α, hα⟩ ↦ hs.toFun_eq_largestPartialSum α hα⟩

/-- For every $a : \beta \to X$, $\sigma a$ is a partial sum hypersequence of $a$. -/
theorem isPartialSumHypersequence_largestPartialSum (a : Iio β → X) :
    IsPartialSumHypersequence a (largestPartialSum a) := by
  refine ⟨⟨(isPartialSumHypersequence_trivial a).dom_le_largestPartialSum_dom,
    csSup_le (partialSumDomSet_nonempty a) fun _ ⟨_, hs, h⟩ ↦ h ▸ hs.dom_le⟩,
    fun h0 ↦ ?_, fun α hα hα1 ↦ ?_, fun lam hlam hlim ε hε ↦ ?_⟩
  · have htriv := isPartialSumHypersequence_trivial a
    exact (htriv.toFun_eq_largestPartialSum 0 zero_lt_one h0).symm.trans htriv.toFun_zero
  · obtain ⟨s, hs, hα1s⟩ := lt_sSup_partialSumDomSet_iff.mp hα1
    rw [← hs.toFun_eq_largestPartialSum (succ α) hα1s hα1,
      ← hs.toFun_eq_largestPartialSum α ((lt_succ α).trans hα1s) ((lt_succ α).trans hα1)]
    exact hs.toFun_succ hα1s hα
  · obtain ⟨s, hs, hlams⟩ := lt_sSup_partialSumDomSet_iff.mp hlam
    obtain ⟨α₀, hα₀, hεs⟩ := hs.tendsto_limit hlams hlim hε
    exact ⟨α₀, hα₀, fun α hα hα₀α ↦ by
      rw [← hs.toFun_eq_largestPartialSum lam hlams hlam,
        ← hs.toFun_eq_largestPartialSum α (hα.trans hlams) (hα.trans hlam)]
      exact hεs α hα hα₀α⟩

/-- $\sigma a$ is the greatest partial sum hypersequence of $a$ under restriction order. -/
theorem isGreatest_largestPartialSum (a : Iio β → X) :
    IsGreatest {s : Hypersequence.{u, v} X | IsPartialSumHypersequence a s}
      (largestPartialSum a) :=
  ⟨isPartialSumHypersequence_largestPartialSum a, fun _ hs ↦ hs.le_largestPartialSum⟩

/-- Any greatest partial sum hypersequence of $a$ equals $\sigma a$. -/
theorem eq_largestPartialSum_of_isGreatest {a : Iio β → X} {s : Hypersequence.{u, v} X}
    (hs : IsGreatest {t : Hypersequence.{u, v} X | IsPartialSumHypersequence a t} s) :
    s = largestPartialSum a := hs.unique (isGreatest_largestPartialSum a)

private lemma IsPartialSumHypersequence.extendSucc_aux {a : Iio β → X}
    {s : Hypersequence.{u, v} X} (hs : IsPartialSumHypersequence a s) (hdom : s.dom ≤ β) {x : X}
    (hsucc : ∀ (α : _root_.Ordinal.{u}) (hα : α < β) (hsd : succ α = s.dom),
      x = s.toFun ⟨α, (lt_succ α).trans_eq hsd⟩ + a ⟨α, hα⟩)
    (hlim_top : IsSuccLimit s.dom → HasOrdinalLimit s.toFun s.dom le_rfl x) :
    IsPartialSumHypersequence a (s.extendSucc x) := by
  refine ⟨⟨hs.one_le_dom.trans (le_succ s.dom), succ_le_succ_iff.mpr hdom⟩,
    fun h0 ↦ by rw [s.extendSucc_toFun_of_lt x hs.pos_dom h0]; exact hs.toFun_zero,
    fun α hα hα1 ↦ ?_, fun lam hlam hlim ε hε ↦ ?_⟩
  · have hα1' : succ α ≤ s.dom := lt_succ_iff.mp (Hypersequence.extendSucc_dom s x ▸ hα1)
    rcases hα1'.lt_or_eq with hlt | heq
    · rw [s.extendSucc_toFun_of_lt x hlt, s.extendSucc_toFun_of_lt x ((lt_succ α).trans hlt)]
      exact hs.toFun_succ hlt hα
    · rw [s.extendSucc_toFun_of_eq x heq hα1,
        s.extendSucc_toFun_of_lt x ((lt_succ α).trans_eq heq)]
      exact hsucc α hα heq
  · rw [Hypersequence.extendSucc_dom, lt_succ_iff] at hlam
    rcases hlam.lt_or_eq with hlt | heq
    · obtain ⟨α₀, hα₀, hεs⟩ := hs.tendsto_limit hlt hlim hε
      exact ⟨α₀, hα₀, fun α hα hα₀α ↦ by
        rw [s.extendSucc_toFun_of_lt x hlt, s.extendSucc_toFun_of_lt x (hα.trans hlt)]
        exact hεs α hα hα₀α⟩
    · subst heq; obtain ⟨α₀, hα₀, hεL⟩ := hlim_top hlim ε hε
      exact ⟨α₀, hα₀, fun α hα hα₀α ↦ by
        rw [s.extendSucc_toFun_self x, s.extendSucc_toFun_of_lt x hα]
        exact hεL α hα hα₀α⟩

/-- Extending a domain-$(\delta + 1 \le \beta)$ partial sum hypersequence by $s_\delta + a_\delta$
preserves `IsPartialSumHypersequence`. -/
lemma IsPartialSumHypersequence.extendSucc {a : Iio β → X} {s : Hypersequence.{u, v} X}
    (hs : IsPartialSumHypersequence a s) {δ : _root_.Ordinal.{u}} (hsdom : s.dom = succ δ)
    (hδ : δ < β) :
    IsPartialSumHypersequence a
      (s.extendSucc (s.toFun ⟨δ, hsdom ▸ lt_succ δ⟩ + a ⟨δ, hδ⟩)) :=
  hs.extendSucc_aux (hsdom ▸ succ_le_iff.mpr hδ)
    (fun _ _ heq ↦ by obtain rfl := succ_eq_succ_iff.mp (heq.trans hsdom); rfl)
    (fun hlim ↦ absurd hsdom.symm (Order.IsSuccLimit.ne_succ hlim δ).symm)

/-- Extending a limit-domain ($\lambda \le \beta$) partial sum hypersequence by its limit $L$
preserves `IsPartialSumHypersequence`. -/
lemma IsPartialSumHypersequence.extendSucc_of_isSuccLimit {a : Iio β → X}
    {s : Hypersequence.{u, v} X} (hs : IsPartialSumHypersequence a s)
    (hlim : IsSuccLimit s.dom) (hdom : s.dom ≤ β) {L : X}
    (hL : HasOrdinalLimit s.toFun s.dom le_rfl L) : IsPartialSumHypersequence a (s.extendSucc L) :=
  hs.extendSucc_aux hdom (fun α _ heq ↦ absurd heq (hlim.succ_ne α)) (fun _ ↦ hL)

/-- For $a : \beta \to X$, `dom (σ a)` is either $\beta + 1$ or a limit ordinal $\le \beta$. -/
theorem largestPartialSum_dom_eq_succ_or_isSuccLimit (a : Iio β → X) :
    (largestPartialSum a).dom = succ β ∨
      (IsSuccLimit (largestPartialSum a).dom ∧ (largestPartialSum a).dom ≤ β) := by
  have hs := isPartialSumHypersequence_largestPartialSum a
  rcases Ordinal.eq_zero_or_succ_or_isSuccLimit (largestPartialSum a).dom with
    h0 | ⟨δ, hδ⟩ | hlim
  · exact absurd h0 (ne_of_gt hs.pos_dom)
  · left; by_contra hne
    have hδβ : δ < β := succ_lt_succ_iff.mp (lt_of_le_of_ne (hδ ▸ hs.dom_le) (hδ ▸ hne))
    have hle := (hs.extendSucc hδ hδβ).dom_le_largestPartialSum_dom
    rw [Hypersequence.extendSucc_dom] at hle
    exact absurd hle (not_le_of_gt (lt_succ (largestPartialSum a).dom))
  · exact Or.inr ⟨hlim,
      lt_succ_iff.mp (lt_of_le_of_ne hs.dom_le (Order.IsSuccLimit.ne_succ hlim β))⟩

/-! ### Well-ordered series, convergence, divergence, sum, and absolute convergence -/

namespace WellOrderedSeries

/-- The well-ordered series $\Sigma a = (a, \sigma a)$ associated to $a : \beta \to X$. -/
noncomputable def series (a : Iio β → X) : (Iio β → X) × Hypersequence.{u, v} X :=
  (a, largestPartialSum a)

/-- Definitional unfolding of `WellOrderedSeries.series`. -/
lemma series_def (a : Iio β → X) : series a = (a, largestPartialSum a) := by rfl

@[simp, grind =] lemma series_fst (a : Iio β → X) : (series a).1 = a := by rfl

@[simp, grind =] lemma series_snd (a : Iio β → X) : (series a).2 = largestPartialSum a := by rfl

/-- $\Sigma a$ over $\beta$ converges if $\mathrm{dom}(\sigma a) = \beta + 1$. -/
@[expose] def Converges (a : Iio β → X) : Prop := (largestPartialSum a).dom = succ β

/-- $\Sigma a$ over $\beta$ diverges if $\mathrm{dom}(\sigma a)$ is a limit ordinal $\le \beta$. -/
@[expose] def Diverges (a : Iio β → X) : Prop :=
  IsSuccLimit (largestPartialSum a).dom ∧ (largestPartialSum a).dom ≤ β

/-- The sum $\sum_{\alpha \in \beta} a_\alpha = (\sigma a)_\beta$, defaulting to $0$ if
$\beta \not< \mathrm{dom}(\sigma a)$. -/
noncomputable def sum (a : Iio β → X) : X := by classical
  exact if h : β < (largestPartialSum a).dom then (largestPartialSum a).toFun ⟨β, h⟩ else 0

lemma sum_def (a : Iio β → X) : sum a = by classical
    exact if h : β < (largestPartialSum a).dom then
      (largestPartialSum a).toFun ⟨β, h⟩ else 0 := by
  rfl

@[simp, grind =] lemma converges_iff (a : Iio β → X) :
    Converges a ↔ (largestPartialSum a).dom = succ β := Iff.rfl

@[grind =] lemma diverges_iff (a : Iio β → X) : Diverges a ↔
    IsSuccLimit (largestPartialSum a).dom ∧ (largestPartialSum a).dom ≤ β := Iff.rfl

/-- $\Sigma a$ absolutely converges if $\Sigma(\|a_\alpha\|)$ converges. -/
@[expose] def AbsConverges (a : Iio β → X) : Prop := Converges (fun α : Iio β ↦ ‖a α‖)

@[simp, grind =] lemma absConverges_iff (a : Iio β → X) :
    AbsConverges a ↔ Converges (fun α : Iio β ↦ ‖a α‖) := Iff.rfl

/-- Every well-ordered series $\Sigma a$ either converges or diverges. -/
theorem converges_or_diverges (a : Iio β → X) : Converges a ∨ Diverges a :=
  largestPartialSum_dom_eq_succ_or_isSuccLimit a

lemma Converges.not_diverges {a : Iio β → X} (hc : Converges a) : ¬ Diverges a :=
  fun ⟨hlim, _⟩ ↦ Order.IsSuccLimit.ne_succ hlim β hc

/-- A well-ordered series $\Sigma a$ diverges iff it does not converge. -/
theorem diverges_iff_not_converges (a : Iio β → X) : Diverges a ↔ ¬ Converges a :=
  ⟨fun hd hc ↦ hc.not_diverges hd, (converges_or_diverges a).resolve_left⟩

/-- A well-ordered series $\Sigma a$ converges iff it does not diverge. -/
theorem converges_iff_not_diverges (a : Iio β → X) : Converges a ↔ ¬ Diverges a := by
  rw [diverges_iff_not_converges, not_not]

lemma Converges.lt_dom {a : Iio β → X} (ha : Converges a) : β < (largestPartialSum a).dom :=
  ha ▸ lt_succ β

lemma converges_iff_lt_dom (a : Iio β → X) : Converges a ↔ β < (largestPartialSum a).dom :=
  ⟨Converges.lt_dom, fun hlt ↦
    le_antisymm (isPartialSumHypersequence_largestPartialSum a).dom_le (succ_le_iff.mpr hlt)⟩

lemma sum_eq_of_lt_dom {a : Iio β → X} (h : β < (largestPartialSum a).dom) :
    sum a = (largestPartialSum a).toFun ⟨β, h⟩ := by simp [sum_def, h]

lemma sum_eq_zero_of_not_lt_dom {a : Iio β → X} (h : ¬ β < (largestPartialSum a).dom) :
    sum a = 0 := by simp [sum_def, h]

lemma Converges.sum_eq {a : Iio β → X} (ha : Converges a) :
    sum a = (largestPartialSum a).toFun ⟨β, ha.lt_dom⟩ := sum_eq_of_lt_dom ha.lt_dom

lemma Diverges.sum_eq_zero {a : Iio β → X} (ha : Diverges a) : sum a = 0 :=
  sum_eq_zero_of_not_lt_dom (not_lt_of_ge ha.2)

end WellOrderedSeries
end Normed

/-! ### Initial-segment restrictions and recursive convergence criteria -/

section InitialSegmentRestriction

/-- Restrict a hypersequence $a : \beta \to X$ to an initial segment $\gamma \le \beta$. -/
@[expose] def restrictHyperseq {X : Type v} {β : _root_.Ordinal.{u}} (a : Iio β → X)
    {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) : Iio γ → X := fun i ↦ a ⟨i.1, i.2.trans_le hγ⟩

lemma restrictHyperseq_def {X : Type v} {β : _root_.Ordinal.{u}} (a : Iio β → X)
    {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) :
    restrictHyperseq a hγ = fun i ↦ a ⟨i.1, i.2.trans_le hγ⟩ := rfl

@[simp, grind =] lemma restrictHyperseq_apply {X : Type v} {β : _root_.Ordinal.{u}} (a : Iio β → X)
    {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) (i : Iio γ) :
    restrictHyperseq a hγ i = a ⟨i.1, i.2.trans_le hγ⟩ := rfl

@[simp] lemma restrictHyperseq_self {X : Type v} {β : _root_.Ordinal.{u}} (a : Iio β → X) :
    restrictHyperseq a le_rfl = a := rfl

@[simp] lemma restrictHyperseq_restrictHyperseq {X : Type v} {β : _root_.Ordinal.{u}}
    (a : Iio β → X) {γ δ : _root_.Ordinal.{u}} (hδ : δ ≤ γ) (hγ : γ ≤ β) :
    restrictHyperseq (restrictHyperseq a hγ) hδ = restrictHyperseq a (hδ.trans hγ) := rfl

section NormedInitialSegment
variable {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}

lemma IsPartialSumHypersequence.of_restrictHyperseq {a : Iio β → X} {γ : _root_.Ordinal.{u}}
    {hγ : γ ≤ β} {s : Hypersequence.{u, v} X}
    (hs : IsPartialSumHypersequence (restrictHyperseq a hγ) s) :
    IsPartialSumHypersequence a s :=
  ⟨⟨hs.one_le_dom, hs.dom_le.trans (succ_le_succ hγ)⟩, fun h0 ↦ hs.toFun_zero h0,
    fun _ _ hα1 ↦ hs.toFun_succ hα1 (hs.lt_of_succ_lt_dom hα1),
    fun _ hlam hlim _ hε ↦ hs.tendsto_limit hlam hlim hε⟩

lemma IsPartialSumHypersequence.to_restrictHyperseq {a : Iio β → X} {γ : _root_.Ordinal.{u}}
    (hγ : γ ≤ β) {s : Hypersequence.{u, v} X} (hs : IsPartialSumHypersequence a s)
    (hdom : s.dom ≤ succ γ) : IsPartialSumHypersequence (restrictHyperseq a hγ) s :=
  ⟨⟨hs.one_le_dom, hdom⟩, fun h0 ↦ hs.toFun_zero h0,
    fun _ hαγ hα1 ↦ hs.toFun_succ hα1 (hαγ.trans_le hγ),
    fun _ hlam hlim _ hε ↦ hs.tendsto_limit hlam hlim hε⟩

/-- The largest partial sum hypersequence of `restrictHyperseq a hγ` is the restriction of
`largestPartialSum a` to domain `min (Order.succ γ) (largestPartialSum a).dom`. -/
theorem largestPartialSum_restrictHyperseq_eq (a : Iio β → X)
    {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) :
    largestPartialSum (restrictHyperseq a hγ) =
      (largestPartialSum a).restrict (min_le_right (succ γ) (largestPartialSum a).dom) := by
  have hsa := isPartialSumHypersequence_largestPartialSum a
  have hsr := isPartialSumHypersequence_largestPartialSum (restrictHyperseq a hγ)
  have h1 : (1 : _root_.Ordinal.{u}) ≤ min (succ γ) (largestPartialSum a).dom :=
    le_min (one_le_iff_pos.mpr (bot_lt_succ γ)) hsa.one_le_dom
  have hrest := (hsa.restrict h1 (min_le_right _ _)).to_restrictHyperseq hγ (min_le_left _ _)
  exact hsr.eq_of_dom_eq hrest (le_antisymm
    (le_min hsr.dom_le hsr.of_restrictHyperseq.le_largestPartialSum.1)
    hrest.dom_le_largestPartialSum_dom)

lemma largestPartialSum_restrictHyperseq_dom (a : Iio β → X)
    {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) :
    (largestPartialSum (restrictHyperseq a hγ)).dom =
      min (succ γ) (largestPartialSum a).dom := by rw [largestPartialSum_restrictHyperseq_eq]; rfl

lemma largestPartialSum_restrictHyperseq_toFun (a : Iio β → X) {γ : _root_.Ordinal.{u}}
    (hγ : γ ≤ β) (α : _root_.Ordinal.{u})
    (hα : α < (largestPartialSum (restrictHyperseq a hγ)).dom)
    (hα' : α < (largestPartialSum a).dom :=
      hα.trans_le ((largestPartialSum_restrictHyperseq_dom a hγ).le.trans (min_le_right _ _))) :
    (largestPartialSum (restrictHyperseq a hγ)).toFun ⟨α, hα⟩ =
      (largestPartialSum a).toFun ⟨α, hα'⟩ :=
  (isPartialSumHypersequence_largestPartialSum
    (restrictHyperseq a hγ)).of_restrictHyperseq.toFun_eq_largestPartialSum α hα hα'

namespace WellOrderedSeries

/-- For $\gamma \le \beta$, the restricted series over $\gamma$ converges iff
$\gamma < \mathrm{dom}(\sigma a)$. -/
theorem converges_restrictHyperseq_iff (a : Iio β → X) {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) :
    Converges (restrictHyperseq a hγ) ↔ γ < (largestPartialSum a).dom := by
  rw [converges_iff, largestPartialSum_restrictHyperseq_dom, min_eq_left_iff, succ_le_iff]

lemma Converges.restrictHyperseq {a : Iio β → X} (ha : Converges a) {γ : _root_.Ordinal.{u}}
    (hγ : γ ≤ β) : Converges (PaperLib.restrictHyperseq a hγ) :=
  (converges_restrictHyperseq_iff a hγ).mpr (hγ.trans_lt ha.lt_dom)

lemma AbsConverges.restrictHyperseq {a : Iio β → X} (ha : AbsConverges a) {γ : _root_.Ordinal.{u}}
    (hγ : γ ≤ β) : AbsConverges (PaperLib.restrictHyperseq a hγ) :=
  Converges.restrictHyperseq ha hγ

/-- For $\gamma < \mathrm{dom}(\sigma a)$, the restricted sum over $\gamma$ equals
$(\sigma a)_\gamma$. -/
theorem sum_restrictHyperseq_eq (a : Iio β → X) {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β)
    (h : γ < (largestPartialSum a).dom) :
    sum (restrictHyperseq a hγ) = (largestPartialSum a).toFun ⟨γ, h⟩ := by
  have hc : Converges (restrictHyperseq a hγ) := (converges_restrictHyperseq_iff a hγ).mpr h
  rw [hc.sum_eq]; exact largestPartialSum_restrictHyperseq_toFun a hγ γ hc.lt_dom h

lemma Converges.sum_restrictHyperseq_eq {a : Iio β → X} (ha : Converges a) {γ : _root_.Ordinal.{u}}
    (hγ : γ ≤ β) : sum (PaperLib.restrictHyperseq a hγ) =
      (largestPartialSum a).toFun ⟨γ, hγ.trans_lt ha.lt_dom⟩ :=
  WellOrderedSeries.sum_restrictHyperseq_eq a hγ (hγ.trans_lt ha.lt_dom)

/-- Every well-ordered series over the empty ordinal $0$ converges. -/
theorem converges_zero (a : Iio (0 : _root_.Ordinal.{u}) → X) : Converges a := by
  have hs := isPartialSumHypersequence_largestPartialSum a
  have h1 : succ (0 : _root_.Ordinal.{u}) = 1 := by rw [succ_eq_add_one, zero_add]
  rw [converges_iff]; exact le_antisymm hs.dom_le (h1 ▸ hs.one_le_dom)

/-- The sum of any well-ordered series over the empty ordinal $0$ is $0$. -/
@[simp, grind =] theorem sum_zero (a : Iio (0 : _root_.Ordinal.{u}) → X) : sum a = 0 := by
  have hc := converges_zero a
  rw [hc.sum_eq]; exact (isPartialSumHypersequence_largestPartialSum a).toFun_zero hc.lt_dom

lemma converges_of_eq_zero {a : Iio β → X} (hβ : β = 0) : Converges a := by
  subst hβ; exact converges_zero a

lemma sum_of_eq_zero {a : Iio β → X} (hβ : β = 0) : sum a = 0 := by subst hβ; exact sum_zero a

lemma absConverges_zero (a : Iio (0 : _root_.Ordinal.{u}) → X) : AbsConverges a :=
  converges_zero (fun α ↦ ‖a α‖)

/-- A well-ordered series over $\delta + 1$ converges iff its restriction to $\delta$ converges. -/
theorem converges_succ_iff {δ : _root_.Ordinal.{u}} (a : Iio (succ δ) → X) :
    Converges a ↔ Converges (restrictHyperseq a (le_succ δ)) := by
  refine ⟨fun ha ↦ ha.restrictHyperseq (le_succ δ), fun hδ ↦ ?_⟩
  have hlt := (converges_restrictHyperseq_iff a (le_succ δ)).mp hδ
  rcases converges_or_diverges a with hc | ⟨hlim, hdom⟩
  · exact hc
  · exact absurd (le_antisymm hdom (succ_le_iff.mpr hlt)) (Order.IsSuccLimit.ne_succ hlim δ)

/-- For a convergent restriction over $\delta$, `sum a = sum (restrictHyperseq a _) + a δ`. -/
theorem sum_succ {δ : _root_.Ordinal.{u}} (a : Iio (succ δ) → X)
    (h : Converges (restrictHyperseq a (le_succ δ))) :
    sum a = sum (restrictHyperseq a (le_succ δ)) + a ⟨δ, lt_succ δ⟩ := by
  have ha : Converges a := (converges_succ_iff a).mpr h
  rw [ha.sum_eq, ha.sum_restrictHyperseq_eq (le_succ δ)]
  exact (isPartialSumHypersequence_largestPartialSum a).toFun_succ ha.lt_dom (lt_succ δ)

lemma Converges.tendsto_of_isSuccLimit {a : Iio β → X} (ha : Converges a)
    (hlim : IsSuccLimit β) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ < β, ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
      γ₀ ≤ γ → ‖sum a - sum (PaperLib.restrictHyperseq a hγ.le)‖ < ε := by
  obtain ⟨γ₀, hγ₀, h⟩ :=
    (isPartialSumHypersequence_largestPartialSum a).tendsto_limit ha.lt_dom hlim hε
  exact ⟨γ₀, hγ₀, fun γ hγ hγ₀γ ↦ by
    rw [ha.sum_eq, ha.sum_restrictHyperseq_eq hγ.le]; exact h γ hγ hγ₀γ⟩

lemma Converges.of_isSuccLimit_tendsto {a : Iio β → X} (hlim : IsSuccLimit β)
    (hconv : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β), Converges (PaperLib.restrictHyperseq a hγ.le))
    {L : X} (htend : ∀ ε : ℝ, 0 < ε → ∃ γ₀ < β,
      ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
        γ₀ ≤ γ → ‖L - sum (PaperLib.restrictHyperseq a hγ.le)‖ < ε) : Converges a := by
  rcases converges_or_diverges a with hc | ⟨_, hdom_le⟩
  · exact hc
  · exfalso
    have hle_dom : β ≤ (largestPartialSum a).dom := by
      by_contra hnot; have hlt : (largestPartialSum a).dom < β := not_le.mp hnot
      exact (lt_irrefl _ ((converges_restrictHyperseq_iff a hlt.le).mp
        (hconv (largestPartialSum a).dom hlt))).elim
    have heq_dom : (largestPartialSum a).dom = β := le_antisymm hdom_le hle_dom
    have hL : HasOrdinalLimit (largestPartialSum a).toFun (largestPartialSum a).dom le_rfl L := by
      intro ε hε; obtain ⟨γ₀, hγ₀, hεL⟩ := htend ε hε
      exact ⟨γ₀, heq_dom.symm ▸ hγ₀, fun γ hγ hγ₀γ ↦ by
        have hγβ : γ < β := heq_dom ▸ hγ
        rw [← WellOrderedSeries.sum_restrictHyperseq_eq a hγβ.le hγ]
        exact hεL γ hγβ hγ₀γ⟩
    have hle := ((isPartialSumHypersequence_largestPartialSum a).extendSucc_of_isSuccLimit
      (heq_dom.symm ▸ hlim) hdom_le hL).dom_le_largestPartialSum_dom
    rw [Hypersequence.extendSucc_dom] at hle
    exact not_lt_of_ge hle (lt_succ (largestPartialSum a).dom)

/-- If limit-ordinal restrictions $\gamma < \beta$ converge with limit $L$, then `sum a = L`. -/
theorem sum_eq_of_isSuccLimit_tendsto {a : Iio β → X} (hlim : IsSuccLimit β)
    (hconv : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β), Converges (restrictHyperseq a hγ.le))
    {L : X} (htend : ∀ ε : ℝ, 0 < ε → ∃ γ₀ < β,
      ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
        γ₀ ≤ γ → ‖L - sum (restrictHyperseq a hγ.le)‖ < ε) : sum a = L := by
  have ha : Converges a := Converges.of_isSuccLimit_tendsto hlim hconv htend
  let s : Iio β → X := fun γ ↦ sum (restrictHyperseq a γ.2.le)
  exact HasOrdinalLimit.unique (hlam := le_rfl) (s := s)
    (fun _ hε ↦ ha.tendsto_of_isSuccLimit hlim hε) htend

/-- At a limit $\beta$ whose proper restrictions converge, $\Sigma a$ converges iff their sums
have a limit in $X$ as $\gamma \to \beta$. -/
theorem converges_of_isSuccLimit_iff {a : Iio β → X} (hlim : IsSuccLimit β)
    (hconv : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β), Converges (restrictHyperseq a hγ.le)) :
    Converges a ↔
      ∃ L : X, ∀ ε : ℝ, 0 < ε → ∃ γ₀ < β, ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
        γ₀ ≤ γ → ‖L - sum (restrictHyperseq a hγ.le)‖ < ε :=
  ⟨fun ha ↦ ⟨sum a, fun _ hε ↦ ha.tendsto_of_isSuccLimit hlim hε⟩,
    fun ⟨_, hL⟩ ↦ Converges.of_isSuccLimit_tendsto hlim hconv hL⟩

end WellOrderedSeries
end NormedInitialSegment

/-! ### Positive and negative convergence witnesses -/

namespace WellOrderedSeries

/-- The hypersequence on $\beta$ taking value $x$ at index $0$ and $0$ at all higher indices. -/
noncomputable def singleZeroHyperseq {X : Type v} [Zero X] (β : _root_.Ordinal.{u}) (x : X) :
    Iio β → X := fun α ↦ by classical exact if α.1 = 0 then x else 0

@[simp, grind =] lemma singleZeroHyperseq_zero {X : Type v} [Zero X] {β : _root_.Ordinal.{u}}
    (h0 : (0 : _root_.Ordinal.{u}) < β) (x : X) :
    singleZeroHyperseq β x ⟨0, h0⟩ = x := by dsimp [singleZeroHyperseq]; simp

@[simp, grind =] lemma singleZeroHyperseq_of_ne_zero {X : Type v} [Zero X]
    {β α : _root_.Ordinal.{u}} (hα : α < β) (hne : α ≠ 0) (x : X) :
    singleZeroHyperseq β x ⟨α, hα⟩ = 0 := by dsimp [singleZeroHyperseq]; simp [hne]

section Witnesses
variable {X : Type v} [NormedAddCommGroup X]

private noncomputable def singleZeroPartialSum (β : _root_.Ordinal.{u}) (x : X) :
    Hypersequence.{u, v} X := ⟨succ β, fun α ↦ by classical exact if α.1 = 0 then 0 else x⟩

private lemma isPartialSumHypersequence_singleZeroPartialSum {β : _root_.Ordinal.{u}}
    (hβ : 0 < β) (x : X) :
    IsPartialSumHypersequence (singleZeroHyperseq β x) (singleZeroPartialSum β x) := by
  refine ⟨⟨one_le_iff_pos.mpr (bot_lt_succ β), le_rfl⟩,
    fun _ ↦ by dsimp [singleZeroPartialSum]; simp,
    fun α hα _ ↦ ?_, fun lam _ hlim ε hε ↦ ?_⟩
  · dsimp [singleZeroPartialSum]
    by_cases hα0 : α = 0
    · subst hα0; simp [singleZeroHyperseq_zero hβ x]
    · simp [hα0, singleZeroHyperseq_of_ne_zero hα hα0 x]
  · have h01 : succ (0 : _root_.Ordinal.{u}) = 1 := by rw [succ_eq_add_one, zero_add]
    have hlam0 : lam ≠ 0 := ne_of_gt (bot_le.trans_lt hlim.bot_lt)
    refine ⟨1, h01 ▸ hlim.succ_lt hlim.bot_lt, fun α _ h1α ↦ ?_⟩
    have hα0 : α ≠ 0 := ne_of_gt (one_le_iff_pos.mp h1α)
    dsimp [singleZeroPartialSum]; simpa [hlam0, hα0] using hε

/-- For any $\beta > 0$ and $x \in X$, `singleZeroHyperseq β x` converges. -/
theorem converges_singleZeroHyperseq {β : _root_.Ordinal.{u}} (hβ : 0 < β) (x : X) :
    Converges (singleZeroHyperseq β x) :=
  le_antisymm (isPartialSumHypersequence_largestPartialSum _).dom_le
    (isPartialSumHypersequence_singleZeroPartialSum hβ x).dom_le_largestPartialSum_dom

/-- For any $\beta > 0$ and $x \in X$, the sum of `singleZeroHyperseq β x` is $x$. -/
theorem sum_singleZeroHyperseq {β : _root_.Ordinal.{u}} (hβ : 0 < β) (x : X) :
    sum (singleZeroHyperseq β x) = x := by
  have hc := converges_singleZeroHyperseq hβ x
  rw [hc.sum_eq,
    ← (isPartialSumHypersequence_singleZeroPartialSum hβ x).toFun_eq_largestPartialSum
      β (lt_succ β) hc.lt_dom]
  dsimp [singleZeroPartialSum]; simp [ne_of_gt hβ]

/-- For any $\beta > 0$ and $x \in X$, `singleZeroHyperseq β x` absolutely converges. -/
theorem absConverges_singleZeroHyperseq {β : _root_.Ordinal.{u}} (hβ : 0 < β) (x : X) :
    AbsConverges (singleZeroHyperseq β x) := by
  have heq :
      (fun α : Iio β ↦ ‖singleZeroHyperseq β x α‖) = singleZeroHyperseq β ‖x‖ := by
    funext ⟨α, hα⟩; by_cases h0 : α = 0
    · subst h0; rw [singleZeroHyperseq_zero hα, singleZeroHyperseq_zero hα]
    · rw [singleZeroHyperseq_of_ne_zero hα h0, singleZeroHyperseq_of_ne_zero hα h0, norm_zero]
  rw [absConverges_iff, heq]; exact converges_singleZeroHyperseq hβ ‖x‖

/-- For any non-zero $x \in X$ and $\beta \ge \omega$, the constant hypersequence $x$ diverges. -/
theorem not_converges_const_of_omega0_le {β : _root_.Ordinal.{u}} (hβ : _root_.Ordinal.omega0 ≤ β)
    {x : X} (hx : x ≠ 0) : ¬ Converges (fun _ : Iio β ↦ x) := by
  intro hc
  let s := largestPartialSum (fun _ : Iio β ↦ x)
  have hsa := isPartialSumHypersequence_largestPartialSum (fun _ : Iio β ↦ x)
  have hω_lt : _root_.Ordinal.omega0 < s.dom := hβ.trans_lt hc.lt_dom
  obtain ⟨α₀, hα₀, hε⟩ :=
    hsa.tendsto_limit hω_lt _root_.Ordinal.isSuccLimit_omega0 (half_pos (norm_pos_iff.mpr hx))
  have hα₀1 : succ α₀ < _root_.Ordinal.omega0 := _root_.Ordinal.isSuccLimit_omega0.succ_lt hα₀
  have h1 := hε α₀ hα₀ le_rfl; have h2 := hε (succ α₀) hα₀1 (le_succ α₀)
  have hsub : s.toFun ⟨succ α₀, hα₀1.trans hω_lt⟩ -
      s.toFun ⟨α₀, hα₀.trans hω_lt⟩ = x :=
    sub_eq_iff_eq_add'.mpr (hsa.toFun_succ (hα₀1.trans hω_lt) (hα₀.trans_le hβ))
  have htri : ‖x‖ ≤
      ‖s.toFun ⟨_root_.Ordinal.omega0, hω_lt⟩ - s.toFun ⟨succ α₀, hα₀1.trans hω_lt⟩‖ +
      ‖s.toFun ⟨_root_.Ordinal.omega0, hω_lt⟩ - s.toFun ⟨α₀, hα₀.trans hω_lt⟩‖ := by
    rw [← hsub]; simpa [norm_sub_rev (s.toFun ⟨_root_.Ordinal.omega0, hω_lt⟩)] using
      norm_sub_le_norm_sub_add_norm_sub (s.toFun ⟨succ α₀, hα₀1.trans hω_lt⟩)
        (s.toFun ⟨_root_.Ordinal.omega0, hω_lt⟩) (s.toFun ⟨α₀, hα₀.trans hω_lt⟩)
  linarith

/-- For any non-zero $x \in X$ and $\beta \ge \omega$, the constant hypersequence $x$ diverges. -/
theorem diverges_const_of_omega0_le {β : _root_.Ordinal.{u}} (hβ : _root_.Ordinal.omega0 ≤ β)
    {x : X} (hx : x ≠ 0) : Diverges (fun _ : Iio β ↦ x) :=
  (diverges_iff_not_converges _).mpr (not_converges_const_of_omega0_le hβ hx)

/-- For $x \ne 0$ and $\beta \ge \omega$, constant $x$ does not absolutely converge. -/
theorem not_absConverges_const_of_omega0_le {β : _root_.Ordinal.{u}}
    (hβ : _root_.Ordinal.omega0 ≤ β) {x : X} (hx : x ≠ 0) :
    ¬ AbsConverges (fun _ : Iio β ↦ x) :=
  not_converges_const_of_omega0_le hβ (norm_ne_zero_iff.mpr hx)

/-- On nontrivial $X$ and $\beta \ge \omega$, convergent and divergent series exist. -/
theorem exists_converges_and_not_converges [Nontrivial X] {β : _root_.Ordinal.{u}}
    (hβ : _root_.Ordinal.omega0 ≤ β) :
    (∃ a : Iio β → X, Converges a) ∧ (∃ b : Iio β → X, ¬ Converges b) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨⟨singleZeroHyperseq β x,
    converges_singleZeroHyperseq (_root_.Ordinal.omega0_pos.trans_le hβ) x⟩,
    ⟨fun _ ↦ x, not_converges_const_of_omega0_le hβ hx⟩⟩

/-- On nontrivial $X$ and $\beta \ge \omega$, absolutely convergent and divergent series exist. -/
theorem exists_absConverges_and_not_absConverges [Nontrivial X] {β : _root_.Ordinal.{u}}
    (hβ : _root_.Ordinal.omega0 ≤ β) :
    (∃ a : Iio β → X, AbsConverges a) ∧ (∃ b : Iio β → X, ¬ AbsConverges b) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨⟨singleZeroHyperseq β x,
    absConverges_singleZeroHyperseq (_root_.Ordinal.omega0_pos.trans_le hβ) x⟩,
    ⟨fun _ ↦ x, not_absConverges_const_of_omega0_le hβ hx⟩⟩

end Witnesses
end WellOrderedSeries
end InitialSegmentRestriction

end PaperLib
