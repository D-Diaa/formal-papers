module

public import PaperLib.SetTheory.Cardinal.PartitionCalculus

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Iterated Cardinal Exponentiation (`bethFrom`) and the Erdős–Rado Partition Theorem

This module defines the relative beth hierarchy $\beth_\alpha(\theta)$ starting from an arbitrary
cardinal $\theta$, introduces the cardinal-colour balanced partition relation
`Cardinal.CardPartitionArrow` ($\kappa \to (\lambda)^n_\theta$), and proves the Erdős–Rado
partition theorem $\beth_n(\theta)^+ \to (\theta^+)^{n+1}_\theta$ for every infinite cardinal
$\theta$ and natural number $n$, together with its $\beth_\omega(\theta) \to (\aleph_0)^n_\theta$
corollary.

## Main declarations

- `Cardinal.bethFrom`, `Cardinal.bethFrom_zero`, `Cardinal.bethFrom_add_one`,
  `Cardinal.bethFrom_limit`, `Cardinal.le_bethFrom`, `Cardinal.bethFrom_lt_bethFrom`,
  `Cardinal.bethFrom_strictMono`, `Cardinal.bethFrom_mono`, `Cardinal.bethFrom_aleph0`:
  transfinite iterated base-$2$ cardinal exponentiation $\beth_\alpha(\theta)$ starting at $\theta$.
- `Cardinal.CardPartitionArrow`, `Cardinal.cardPartitionArrow_def`,
  `Cardinal.cardPartitionArrow_iff`, `Cardinal.cardPartitionArrow_natCast_iff`,
  `Cardinal.cardPartitionArrow_zero`, `Cardinal.CardPartitionArrow.mono_left`,
  `Cardinal.CardPartitionArrow.mono_right`, `Cardinal.CardPartitionArrow.mono_colors`:
  balanced Erdős–Rado partition arrow $\kappa \to (\lambda)^n_\theta$ for arbitrary colour
  cardinalities $\theta$.
- `Cardinal.cardPartitionArrow_succ_one`: pigeonhole base case $\theta^+ \to (\theta^+)^1_\theta$
  for infinite cardinals $\theta$.
- `Cardinal.cardPartitionArrow_two_pow_succ`: ramification stepping lemma from
  $\mu^+ \to (\theta^+)^{n+1}_\theta$ to $(2^\mu)^+ \to (\theta^+)^{n+2}_\theta$.
- `Cardinal.cardPartitionArrow_bethFrom_succ`: the Erdős–Rado partition theorem
  $\beth_n(\theta)^+ \to (\theta^+)^{n+1}_\theta$ for infinite $\theta$ and $n \in \mathbb{N}$.
- `Cardinal.cardPartitionArrow_bethFrom_omega_aleph0`: countable monochromatic set corollary
  $\beth_\omega(\theta) \to (\aleph_0)^n_\theta$ for infinite $\theta$ and $n \in \mathbb{N}$.
-/

@[expose] public section

open Function Order Ordinal Set

namespace Cardinal

universe u

section BethFrom

/-- Transfinite iterated base-$2$ cardinal exponentiation $\beth_\alpha(\theta)$ starting at
$\beth_0(\theta) = \theta$, with $\beth_{\alpha+1}(\theta) = 2^{\beth_\alpha(\theta)}$ and
$\beth_\alpha(\theta) = \sup_{\xi < \alpha} \beth_\xi(\theta)$ at limit ordinals $\alpha$. -/
noncomputable def bethFrom (θ : Cardinal.{u}) (o : Ordinal.{u}) : Cardinal.{u} :=
  Ordinal.limitRecOn o θ (fun _ ih ↦ (2 : Cardinal.{u}) ^ ih)
    (fun o _ ih ↦ ⨆ ξ : Iio o, ih ξ.1 ξ.2)

/-- Base value $\beth_0(\theta) = \theta$. -/
@[simp, grind =]
theorem bethFrom_zero (θ : Cardinal.{u}) : bethFrom θ 0 = θ :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor step $\beth_{\alpha+1}(\theta) = 2^{\beth_\alpha(\theta)}$. -/
@[simp, grind =]
theorem bethFrom_add_one (θ : Cardinal.{u}) (o : Ordinal.{u}) :
    bethFrom θ (o + 1) = 2 ^ bethFrom θ o :=
  Ordinal.limitRecOn_add_one _ _ _ _

/-- Limit step $\beth_\alpha(\theta) = \sup_{\xi < \alpha} \beth_\xi(\theta)$ for a limit
ordinal $\alpha$. -/
theorem bethFrom_limit (θ : Cardinal.{u}) {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    bethFrom θ o = ⨆ ξ : Iio o, bethFrom θ ξ.1 :=
  Ordinal.limitRecOn_limit _ _ _ _ ho

/-- Every $\beth_\alpha(\theta)$ is bounded below by the base cardinal $\theta$. -/
theorem le_bethFrom (θ : Cardinal.{u}) (o : Ordinal.{u}) : θ ≤ bethFrom θ o := by
  induction o using Ordinal.limitRecOn with
  | zero => simp
  | add_one o ih =>
    rw [bethFrom_add_one]
    exact ih.trans (cantor (bethFrom θ o)).le
  | limit o ho ih =>
    rw [bethFrom_limit θ ho]
    exact (ih 0 ho.pos).trans (le_ciSup (f := fun ξ : Iio o ↦ bethFrom θ ξ.1)
      bddAbove_of_small ⟨0, ho.pos⟩)

/-- Strict monotonicity of $\alpha \mapsto \beth_\alpha(\theta)$ for every cardinal $\theta$. -/
theorem bethFrom_lt_bethFrom (θ : Cardinal.{u}) {a b : Ordinal.{u}}
    (hab : a < b) : bethFrom θ a < bethFrom θ b := by
  induction b using Ordinal.limitRecOn generalizing a with
  | zero => exact (not_lt_of_ge bot_le hab).elim
  | add_one b ih =>
    rw [bethFrom_add_one]
    rcases (Order.lt_add_one_iff.mp hab).lt_or_eq with hlt | rfl
    · exact (ih hlt).trans (cantor (bethFrom θ b))
    · exact cantor (bethFrom θ a)
  | limit b ho ih =>
    rw [bethFrom_limit θ ho]
    have hsucc : a + 1 < b := ho.add_one_lt hab
    exact (ih (a + 1) hsucc (Order.lt_succ a)).trans_le
      (le_ciSup (f := fun ξ : Iio b ↦ bethFrom θ ξ.1) bddAbove_of_small ⟨a + 1, hsucc⟩)

/-- $\alpha \mapsto \beth_\alpha(\theta)$ is strictly monotone for every cardinal $\theta$. -/
theorem bethFrom_strictMono (θ : Cardinal.{u}) : StrictMono (bethFrom θ) :=
  fun _ _ hab ↦ bethFrom_lt_bethFrom θ hab

/-- $\alpha \mapsto \beth_\alpha(\theta)$ is monotone for every cardinal $\theta$. -/
theorem bethFrom_mono (θ : Cardinal.{u}) : Monotone (bethFrom θ) :=
  (bethFrom_strictMono θ).monotone

/-- Starting from $\aleph_0$, `bethFrom ℵ₀` agrees with `Cardinal.beth`. -/
theorem bethFrom_aleph0 (o : Ordinal.{u}) : bethFrom ℵ₀ o = ℶ_ o := by
  induction o using Ordinal.limitRecOn with
  | zero => rw [bethFrom_zero, Cardinal.beth_zero]
  | add_one o ih => rw [bethFrom_add_one, Cardinal.beth_add_one, ih]
  | limit o ho ih =>
    rw [bethFrom_limit ℵ₀ ho, Cardinal.beth_limit ho]
    exact iSup_congr fun ξ ↦ ih ξ.1 ξ.2

end BethFrom

section CardPartitionArrow

/-- The balanced Erdős–Rado partition relation `CardPartitionArrow κ lam n θ`
(`κ → (lam)^n_θ`) for an arbitrary colour cardinal `θ : Cardinal.{u}`: for every `X : Type u`
with `#X = κ`, every `Θ : Type u` with `#Θ = θ`, and every colouring
`c : {s : Finset X // s.card = n} → Θ`, there exists `H : Set X` with `#H = lam` such that `H`
is `c`-monochromatic. -/
def CardPartitionArrow (κ lam : Cardinal.{u}) (n : ℕ) (θ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u), #X = κ → ∀ (Θ : Type u), #Θ = θ →
    ∀ c : {s : Finset X // s.card = n} → Θ,
      ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H

/-- Definitional unfolding of `Cardinal.CardPartitionArrow`. -/
theorem cardPartitionArrow_def (κ lam : Cardinal.{u}) (n : ℕ) (θ : Cardinal.{u}) :
    CardPartitionArrow κ lam n θ =
      ∀ (X : Type u), #X = κ → ∀ (Θ : Type u), #Θ = θ →
        ∀ c : {s : Finset X // s.card = n} → Θ,
          ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H := rfl

/-- Unfolding equivalence for `Cardinal.CardPartitionArrow`. -/
@[simp, grind =]
theorem cardPartitionArrow_iff {κ lam : Cardinal.{u}} {n : ℕ} {θ : Cardinal.{u}} :
    CardPartitionArrow κ lam n θ ↔
      ∀ (X : Type u), #X = κ → ∀ (Θ : Type u), #Θ = θ →
        ∀ c : {s : Finset X // s.card = n} → Θ,
          ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H := Iff.rfl

/-- Compatibility of `Cardinal.CardPartitionArrow` at finite colour cardinalities
`(k : Cardinal.{u})` with `Cardinal.PartitionArrow`. -/
theorem cardPartitionArrow_natCast_iff (κ lam : Cardinal.{u}) (n k : ℕ) :
    CardPartitionArrow κ lam n (k : Cardinal.{u}) ↔ PartitionArrow κ lam n k := by
  rw [cardPartitionArrow_iff, partitionArrow_iff]
  refine ⟨fun h X hX c ↦ ?_, fun h X hX Θ hΘ c ↦ ?_⟩
  · have hfin : #(ULift.{u} (Fin k)) = (k : Cardinal.{u}) := by simp
    obtain ⟨H, hHcard, hHmono⟩ := h X hX (ULift.{u} (Fin k)) hfin (fun s ↦ ULift.up (c s))
    obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
    exact ⟨H, hHcard, Set.isMonochromatic_iff.mpr
      ⟨col.down, fun s hs ↦ ULift.up.inj (hcol s hs)⟩⟩
  · have heq : #Θ = #(ULift.{u} (Fin k)) := by rw [hΘ]; simp
    obtain ⟨e⟩ := Cardinal.eq.mp heq
    let e' : Θ ≃ Fin k := e.trans Equiv.ulift
    obtain ⟨H, hHcard, hHmono⟩ := h X hX (e' ∘ c)
    obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
    exact ⟨H, hHcard, Set.isMonochromatic_iff.mpr
      ⟨e'.symm col, fun s hs ↦ e'.injective (by simpa using hcol s hs)⟩⟩

/-- At exponent `n = 0`, `κ → (lam)^0_θ` holds whenever `lam ≤ κ`. -/
theorem cardPartitionArrow_zero {κ lam : Cardinal.{u}} (hlam : lam ≤ κ) (θ : Cardinal.{u}) :
    CardPartitionArrow κ lam 0 θ := by
  intro X hX Θ _ c
  have hle : lam ≤ #(Set.univ : Set X) := by rw [mk_univ, hX]; exact hlam
  obtain ⟨H, _, hHcard⟩ := le_mk_iff_exists_subset.mp hle
  exact ⟨H, hHcard, isMonochromatic_zero c H⟩

/-- Monotonicity of `CardPartitionArrow` in the source cardinal `κ`. -/
theorem CardPartitionArrow.mono_left {κ κ' lam θ : Cardinal.{u}} {n : ℕ} (hκ : κ ≤ κ')
    (h : CardPartitionArrow κ lam n θ) : CardPartitionArrow κ' lam n θ := by
  intro X' hX' Θ hΘ c
  have hle : κ ≤ #(Set.univ : Set X') := by rw [mk_univ, hX']; exact hκ
  obtain ⟨Y, _, hYcard⟩ := le_mk_iff_exists_subset.mp hle
  let cY : {s : Finset Y // s.card = n} → Θ := fun s ↦
    c ⟨s.1.map (Function.Embedding.subtype _), by rw [Finset.card_map, s.2]⟩
  obtain ⟨H, hHcard, hHmono⟩ := h Y hYcard Θ hΘ cY
  refine ⟨Subtype.val '' H, (mk_image_eq Subtype.val_injective).trans hHcard, ?_⟩
  exact hHmono.image_embedding (Function.Embedding.subtype _)

/-- Monotonicity of `CardPartitionArrow` in the target cardinal `lam`. -/
theorem CardPartitionArrow.mono_right {κ lam lam' θ : Cardinal.{u}} {n : ℕ} (hlam : lam' ≤ lam)
    (h : CardPartitionArrow κ lam n θ) : CardPartitionArrow κ lam' n θ := by
  intro X hX Θ hΘ c
  obtain ⟨H, hHcard, hHmono⟩ := h X hX Θ hΘ c
  obtain ⟨H', hH'H, hH'card⟩ := le_mk_iff_exists_subset.mp (hlam.trans_eq hHcard.symm)
  exact ⟨H', hH'card, hHmono.mono hH'H⟩

/-- Monotonicity of `CardPartitionArrow` in the number of colours `θ`: if `1 ≤ θ₁ ≤ θ₂`
and `κ → (lam)^n_{θ₂}`, then `κ → (lam)^n_{θ₁}`. -/
theorem CardPartitionArrow.mono_colors {κ lam θ₁ θ₂ : Cardinal.{u}} {n : ℕ} (hθ₁ : 1 ≤ θ₁)
    (hθ : θ₁ ≤ θ₂) (h : CardPartitionArrow κ lam n θ₂) : CardPartitionArrow κ lam n θ₁ := by
  intro X hX Θ₁ hΘ₁ c
  let Θ₂ : Type u := Quotient.out θ₂
  have hΘ₂ : #Θ₂ = θ₂ := mk_out θ₂
  have hle : #Θ₁ ≤ #Θ₂ := by rw [hΘ₁, hΘ₂]; exact hθ
  rw [Cardinal.le_def] at hle
  obtain ⟨f⟩ := hle
  obtain ⟨H, hHcard, hHmono⟩ := h X hX Θ₂ hΘ₂ (f ∘ c)
  obtain ⟨col₂, hcol₂⟩ := Set.isMonochromatic_iff.mp hHmono
  by_cases hne : ∃ s : {s : Finset X // s.card = n}, (s.1 : Set X) ⊆ H
  · obtain ⟨s₀, hs₀H⟩ := hne
    refine ⟨H, hHcard, Set.isMonochromatic_iff.mpr
      ⟨c s₀, fun s hs ↦ f.injective ((hcol₂ s hs).trans (hcol₂ s₀ hs₀H).symm)⟩⟩
  · push Not at hne
    have hΘ₁ne : Nonempty Θ₁ :=
      mk_ne_zero_iff.mp (by rw [hΘ₁]; exact (zero_lt_one.trans_le hθ₁).ne')
    exact ⟨H, hHcard, Set.isMonochromatic_iff.mpr ⟨hΘ₁ne.some, fun s hs ↦ (hne s hs).elim⟩⟩

end CardPartitionArrow

section ErdosRado

private lemma mk_finset_le_of_le_inf {A : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hA : #A ≤ μ) : #(Finset A) ≤ μ := by
  have hle_ms : #(Finset A) ≤ #(Multiset A) := mk_le_of_injective Finset.val_injective
  have hsurj : Function.Surjective (fun l : List A ↦ (l : Multiset A)) := Quot.exists_rep
  have hle_list : #(Multiset A) ≤ #(List A) := mk_le_of_surjective hsurj
  exact hle_ms.trans (hle_list.trans ((mk_list_le_max A).trans (max_le hμ hA)))

/-- **Base Case of Erdős–Rado ($\theta^+ \to (\theta^+)^1_\theta$)**: for any infinite cardinal
$\theta$, every $\theta$-colouring of singletons of a set of size $\theta^+$ has a monochromatic
subset of size $\theta^+$. -/
theorem cardPartitionArrow_succ_one {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    CardPartitionArrow (Order.succ θ) (Order.succ θ) 1 θ := by
  intro X hX Θ hΘ c
  have hreg : (Order.succ θ).IsRegular := isRegular_succ hθ
  have hXinf : ℵ₀ ≤ #X := hX.symm ▸ hθ.trans (Order.le_succ θ)
  let f : X → Θ := fun x ↦ c ⟨{x}, Finset.card_singleton x⟩
  have hf_lt : #Θ < (#X).ord.cof := by
    rw [hX, hreg.cof_ord, hΘ]
    exact Order.lt_succ θ
  obtain ⟨i, hi⟩ := infinite_pigeonhole f hXinf hf_lt
  rw [hX] at hi
  refine ⟨f ⁻¹' {i}, le_antisymm ((mk_set_le _).trans hX.le) hi.ge,
    Set.isMonochromatic_iff.mpr ⟨i, fun s hs ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.2
  have hxs : x ∈ s.1 := hx ▸ Finset.mem_singleton_self x
  have hxi : f x = i := hs hxs
  have hseq : s = ⟨{x}, Finset.card_singleton x⟩ := Subtype.ext hx
  rw [hseq]
  exact hxi

private abbrev RamNode (I Θ : Type u) (n : ℕ) (α : I) [LinearOrder I] : Type u :=
  ∀ β : Iio α, ULift.{u} Bool × ({s : Finset (Iic β.1) // s.card = n + 1} → Θ)

private noncomputable def fibreRep {X T : Type u} (x₀ : X) (f : X → T) (t : T) : X := by
  classical
  exact if h : ∃ y : X, f y = t then h.choose else x₀

private lemma fibreRep_apply_eq {X T : Type u} (x₀ : X) (f : X → T) (x : X) :
    f (fibreRep x₀ f (f x)) = f x := by
  classical
  have hex : ∃ y : X, f y = f x := ⟨x, rfl⟩
  simp only [fibreRep, hex, ↓reduceDIte]
  exact hex.choose_spec

private noncomputable def ramificationLabel {I X Θ : Type u} [LinearOrder I] [WellFoundedLT I]
    (x₀ : X) (θ₀ : Θ) {n : ℕ} (c : {s : Finset X // s.card = n + 2} → Θ) :
    ∀ α : I, X → RamNode I Θ n α :=
  WellFounded.fix wellFounded_lt fun α rec x β ↦ by
    classical
    let profile : {s : Finset (Iic β.1) // s.card = n + 1} → Θ := fun s ↦
      let S : Finset X := s.1.image fun γ : Iic β.1 ↦
        have hγα : γ.1 < α := lt_of_le_of_lt (show γ.1 ≤ β.1 from γ.2) β.2
        fibreRep x₀ (rec γ.1 hγα) (rec γ.1 hγα x)
      if h : S.card = n + 1 ∧ x ∉ S then
        c ⟨insert x S, by rw [Finset.card_insert_of_notMem h.2, h.1]⟩
      else θ₀
    exact (ULift.up (decide (x = fibreRep x₀ (rec β.1 β.2) (rec β.1 β.2 x))), profile)

private lemma ramificationLabel_apply {I X Θ : Type u} [LinearOrder I] [WellFoundedLT I]
    (x₀ : X) (θ₀ : Θ) {n : ℕ} (c : {s : Finset X // s.card = n + 2} → Θ)
    (α : I) (x : X) (β : Iio α) :
    ramificationLabel x₀ θ₀ c α x β =
      (ULift.up (@decide (x = fibreRep x₀ (ramificationLabel x₀ θ₀ c β.1)
          (ramificationLabel x₀ θ₀ c β.1 x)) (Classical.propDecidable _)),
        fun s : {s : Finset (Iic β.1) // s.card = n + 1} ↦ by
          classical
          let S : Finset X := s.1.image fun γ : Iic β.1 ↦
            fibreRep x₀ (ramificationLabel x₀ θ₀ c γ.1) (ramificationLabel x₀ θ₀ c γ.1 x)
          exact if h : S.card = n + 1 ∧ x ∉ S then
            c ⟨insert x S, by rw [Finset.card_insert_of_notMem h.2, h.1]⟩
          else θ₀) := by
  conv_lhs => unfold ramificationLabel; rw [WellFounded.fix_eq]
  rfl

private lemma ramificationLabel_mono {I X Θ : Type u} [LinearOrder I] [WellFoundedLT I]
    (x₀ : X) (θ₀ : Θ) {n : ℕ} (c : {s : Finset X // s.card = n + 2} → Θ)
    {α α' : I} (hα : α ≤ α') {x y : X}
    (hxy : ramificationLabel x₀ θ₀ c α' x = ramificationLabel x₀ θ₀ c α' y) :
    ramificationLabel x₀ θ₀ c α x = ramificationLabel x₀ θ₀ c α y := by
  funext β
  have hβ' := congrFun hxy ⟨β.1, lt_of_lt_of_le β.2 hα⟩
  rw [ramificationLabel_apply, ramificationLabel_apply] at hβ' ⊢
  exact hβ'

/-- **Ramification Stepping Lemma ($\mu^+ \to (\theta^+)^{n+1}_\theta \implies
(2^\mu)^+ \to (\theta^+)^{n+2}_\theta$)**: stepping up one exponent in the Erdős–Rado
hierarchy using transfinite ramification along $(\mu^+).\mathrm{ord}$. -/
theorem cardPartitionArrow_two_pow_succ {θ μ : Cardinal.{u}} {n : ℕ} (hθ : ℵ₀ ≤ θ) (hθμ : θ ≤ μ)
    (ih : CardPartitionArrow (Order.succ μ) (Order.succ θ) (n + 1) θ) :
    CardPartitionArrow (Order.succ (2 ^ μ)) (Order.succ θ) (n + 2) θ := by
  classical
  intro X hX Θ hΘ c
  have hμ : ℵ₀ ≤ μ := hθ.trans hθμ
  let κ : Cardinal.{u} := 2 ^ μ
  let I : Type u := (Order.succ μ).ord.ToType
  have hI_card : #I = Order.succ μ := by simp [I]
  have hXne : Nonempty X := mk_ne_zero_iff.mp (hX ▸ (Order.lt_succ κ).ne_bot)
  have hΘne : Nonempty Θ := mk_ne_zero_iff.mp (hΘ ▸ (aleph0_pos.trans_le hθ).ne')
  let x₀ : X := hXne.some
  let θ₀ : Θ := hΘne.some
  have hκ_inf : ℵ₀ ≤ κ := hμ.trans (cantor μ).le
  let f := ramificationLabel (I := I) x₀ θ₀ c
  let rep : ∀ α : I, RamNode I Θ n α → X := fun α ↦ fibreRep x₀ (f α)
  -- Cardinality bound `#(RamNode I Θ n α) ≤ κ` for every `α : I`.
  have hT_card : ∀ α : I, #(RamNode I Θ n α) ≤ κ := by
    intro α
    have hIio : #(Iio α) ≤ μ := by
      have hlt : #(Iio α) < Order.succ μ := (mk_Iio_lt α (by simp [I])).trans_eq hI_card
      exact Order.lt_succ_iff.mp hlt
    have hfactor : ∀ β : Iio α,
        #(ULift.{u} Bool × ({s : Finset (Iic β.1) // s.card = n + 1} → Θ)) ≤ κ := by
      intro β
      have hIic : #(Iic β.1) ≤ μ := by
        have hIic_eq : Iic β.1 = Iio β.1 ∪ {β.1} := Iio_union_right.symm
        have hlt : #(Iic β.1) < Order.succ μ := by
          rw [hIic_eq]
          refine (mk_union_le _ _).trans_lt ?_
          rw [mk_singleton]
          exact add_lt_of_lt (hμ.trans (Order.le_succ μ))
            ((mk_Iio_lt β.1 (by simp [I])).trans_eq hI_card)
            (one_lt_aleph0.trans_le (hμ.trans (Order.le_succ μ)))
        exact Order.lt_succ_iff.mp hlt
      have hdom : #{s : Finset (Iic β.1) // s.card = n + 1} ≤ μ :=
        (mk_subtype_le _).trans (mk_finset_le_of_le_inf hμ hIic)
      have hfn : #({s : Finset (Iic β.1) // s.card = n + 1} → Θ) ≤ κ := by
        simp only [mk_pi, prod_const, lift_id, hΘ]
        calc θ ^ #{s : Finset (Iic β.1) // s.card = n + 1}
            ≤ κ ^ μ := (power_le_power_right (hθμ.trans (cantor μ).le)).trans
              (power_le_power_left (aleph0_pos.trans_le hκ_inf).ne' hdom)
          _ = (2 ^ μ) ^ μ := rfl
          _ = 2 ^ (μ * μ) := by rw [power_mul]
          _ = 2 ^ μ := by rw [mul_eq_self hμ]
          _ = κ := rfl
      simp only [mk_prod, lift_id]
      calc #(ULift.{u} Bool) * #({s : Finset (Iic β.1) // s.card = n + 1} → Θ)
          ≤ ℵ₀ * κ := mul_le_mul' (by simp) hfn
        _ = κ := mul_eq_right hκ_inf hκ_inf (aleph0_pos.ne')
    simp only [mk_pi]
    calc Cardinal.prod (fun β : Iio α ↦
          #(ULift.{u} Bool × ({s : Finset (Iic β.1) // s.card = n + 1} → Θ)))
        ≤ Cardinal.prod (fun _ : Iio α ↦ κ) := prod_le_prod _ _ hfactor
      _ = κ ^ #(Iio α) := by simp
      _ ≤ κ ^ μ :=
        power_le_power_left (aleph0_pos.trans_le hκ_inf).ne' hIio
      _ = 2 ^ (μ * μ) := by rw [power_mul]
      _ = κ := by rw [mul_eq_self hμ]
  -- The union of all chosen node representatives across `α : I` has size `< Order.succ κ = #X`.
  let chosenSet : Set X := ⋃ α : I, range (rep α)
  have hchosen_lt : #chosenSet < #X := by
    have hsum : #chosenSet ≤ κ := by
      calc #chosenSet
          ≤ Cardinal.sum (fun α : I ↦ #(range (rep α))) := mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun α : I ↦ #(RamNode I Θ n α)) := sum_le_sum _ _ fun _ ↦ mk_range_le
        _ ≤ Cardinal.sum (fun _ : I ↦ κ) := sum_le_sum _ _ hT_card
        _ = #I * κ := by simp
        _ = Order.succ μ * κ := by rw [hI_card]
        _ ≤ κ * κ := mul_le_mul' (Order.succ_le_of_lt (cantor μ)) le_rfl
        _ = κ := mul_eq_self hκ_inf
    rw [hX]
    exact hsum.trans_lt (Order.lt_succ κ)
  have hdiff_ne : (Set.univ \ chosenSet).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty, univ_subset_iff] at hemp
    exact not_lt_of_ge (by rw [hemp, mk_univ]) hchosen_lt
  obtain ⟨z, -, hz_not⟩ := hdiff_ne
  -- Define the branch sequence `b : I → X` following `z`.
  let b : I → X := fun α ↦ rep α (f α z)
  have hb_ne_z : ∀ α : I, z ≠ b α := fun α heq ↦
    hz_not (mem_iUnion.mpr ⟨α, ⟨f α z, heq.symm⟩⟩)
  have hb_label : ∀ α : I, f α (b α) = f α z := fun α ↦ fibreRep_apply_eq x₀ (f α) z
  have hb_strictMono_aux : ∀ {α β : I}, α < β → b α ≠ b β := by
    intro α β hlt heq
    have hβ_pair := congrFun (hb_label β) ⟨α, hlt⟩
    dsimp only [f] at hβ_pair
    rw [ramificationLabel_apply, ramificationLabel_apply] at hβ_pair
    have hbool_val := congrArg ULift.down (Prod.mk.inj hβ_pair).1
    have hfalse : @decide (z = rep α (f α z)) (Classical.propDecidable _) = false :=
      decide_eq_false (hb_ne_z α)
    have hfα : f α (b β) = f α z := ramificationLabel_mono x₀ θ₀ c hlt.le (hb_label β)
    have htrue : @decide (b β = rep α (f α (b β))) (Classical.propDecidable _) = true :=
      decide_eq_true (by rw [hfα]; exact heq.symm)
    rw [htrue, hfalse] at hbool_val
    exact Bool.noConfusion hbool_val
  have hb_inj : Injective b := by
    intro α β heq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact (hb_strictMono_aux hlt heq).elim
    · rfl
    · exact (hb_strictMono_aux hgt heq.symm).elim
  -- Key branch homogeneity: `c {b α₀, ..., b αₙ, b β} = c {b α₀, ..., b αₙ, z}` for `αₙ < β`.
  have hbranch_hom : ∀ (α β : I) (hαβ : α < β)
      (s : Finset (Iic α)) (hs : s.card = n + 1),
        let img : Finset X := s.image fun γ ↦ b γ.1
        ∀ (himg : img.card = n + 1),
          c ⟨insert (b β) img, by
            rw [Finset.card_insert_of_notMem, himg]
            intro hmem
            obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hmem
            exact hb_strictMono_aux ((show γ.1 ≤ α from γ.2).trans_lt hαβ) hγ⟩ =
          c ⟨insert z img, by
            rw [Finset.card_insert_of_notMem, himg]
            intro hmem
            obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hmem
            exact hb_ne_z γ.1 hγ.symm⟩ := by
    intro α β hαβ s hs img himg
    have hβ_pair := congrFun (hb_label β) ⟨α, hαβ⟩
    dsimp only [f] at hβ_pair
    rw [ramificationLabel_apply, ramificationLabel_apply] at hβ_pair
    have hfn_eq := congrFun (Prod.mk.inj hβ_pair).2 ⟨s, hs⟩
    dsimp only at hfn_eq
    have himg_b : (s.image fun γ : Iic α ↦ rep γ.1 (f γ.1 (b β))) = img := by
      ext y; simp only [img, b, Finset.mem_image]
      constructor
      · rintro ⟨γ, hγs, rfl⟩
        have hγβ : γ.1 ≤ β := ((show γ.1 ≤ α from γ.2).trans_lt hαβ).le
        exact ⟨γ, hγs, by
          dsimp only [f]
          rw [ramificationLabel_mono x₀ θ₀ c hγβ (hb_label β)]⟩
      · rintro ⟨γ, hγs, rfl⟩
        have hγβ : γ.1 ≤ β := ((show γ.1 ≤ α from γ.2).trans_lt hαβ).le
        exact ⟨γ, hγs, by
          dsimp only [f]
          rw [ramificationLabel_mono x₀ θ₀ c hγβ (hb_label β)]⟩
    have himg_z : (s.image fun γ : Iic α ↦ rep γ.1 (f γ.1 z)) = img := rfl
    have hcond_b : (s.image fun γ : Iic α ↦ rep γ.1 (f γ.1 (b β))).card = n + 1 ∧
        b β ∉ s.image fun γ : Iic α ↦ rep γ.1 (f γ.1 (b β)) := by
      rw [himg_b]
      refine ⟨himg, fun hmem ↦ ?_⟩
      obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hmem
      exact hb_strictMono_aux ((show γ.1 ≤ α from γ.2).trans_lt hαβ) hγ
    have hcond_z : (s.image fun γ : Iic α ↦ rep γ.1 (f γ.1 z)).card = n + 1 ∧
        z ∉ s.image fun γ : Iic α ↦ rep γ.1 (f γ.1 z) := by
      rw [himg_z]
      refine ⟨himg, fun hmem ↦ ?_⟩
      obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hmem
      exact hb_ne_z γ.1 hγ.symm
    dsimp only [rep, f] at himg_b himg_z hcond_b hcond_z
    rw [dite_eq_left hcond_b, dite_eq_left hcond_z] at hfn_eq
    simp only [himg_b, himg_z] at hfn_eq
    exact hfn_eq
  -- Define the induced `(n + 1)`-colouring on `I` via `z`.
  let c' : {s : Finset I // s.card = n + 1} → Θ := fun s ↦
    c ⟨insert z (s.1.image b), by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hb_inj, s.2]
      intro hmem
      obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hmem
      exact hb_ne_z γ hγ.symm⟩
  obtain ⟨H₀, hH₀_card, hH₀_mono⟩ := ih I hI_card Θ hΘ c'
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hH₀_mono
  refine ⟨b '' H₀, (mk_image_eq hb_inj).trans hH₀_card,
    Set.isMonochromatic_iff.mpr ⟨col, fun t ht ↦ ?_⟩⟩
  choose g hgH₀ hgb using fun x : t.1 ↦ ht x.2
  have hg_inj : Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hgb x₁, ← hgb x₂, h])
  let u : Finset I := t.1.attach.map ⟨g, hg_inj⟩
  have hu_card : u.card = n + 2 := by rw [Finset.card_map, Finset.card_attach, t.2]
  have hu_sub : (u : Set I) ⊆ H₀ := by
    intro α hα
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hα)
    exact hgH₀ x
  have hu_img : u.image b = t.1 := by
    ext x
    simp only [u, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; rw [hgb y]; exact y.2
    · intro hx; exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hgb ⟨x, hx⟩⟩
  have hu_ne : u.Nonempty := Finset.card_pos.mp (by omega)
  let β : I := u.max' hu_ne
  have hβ_mem : β ∈ u := Finset.max'_mem u hu_ne
  let u₀ : Finset I := u.erase β
  have hu₀_card : u₀.card = n + 1 := by rw [Finset.card_erase_of_mem hβ_mem, hu_card]; omega
  have hu₀_ne : u₀.Nonempty := Finset.card_pos.mp (by omega)
  let α : I := u₀.max' hu₀_ne
  have hα_mem : α ∈ u₀ := Finset.max'_mem u₀ hu₀_ne
  have hαβ : α < β := by
    have hne : α ≠ β := Finset.ne_of_mem_erase hα_mem
    exact lt_of_le_of_ne (Finset.le_max' u α (Finset.mem_of_mem_erase hα_mem)) hne
  let s : Finset (Iic α) := u₀.subtype (· ∈ Iic α)
  have hs_map : s.map (Function.Embedding.subtype _) = u₀ := by
    rw [Finset.subtype_map, Finset.filter_true_of_mem]
    intro γ hγ
    exact Finset.le_max' u₀ γ hγ
  have hs_card : s.card = n + 1 := by
    rw [← Finset.card_map (Function.Embedding.subtype _), hs_map, hu₀_card]
  have hs_img : (s.image fun γ : Iic α ↦ b γ.1) = u₀.image b := by
    ext y
    simp only [s, Finset.mem_image, Finset.mem_subtype]
    exact ⟨fun ⟨γ, hγs, hy⟩ ↦ ⟨γ.1, hγs, hy⟩,
      fun ⟨γ, hγu, hy⟩ ↦ ⟨⟨γ, Finset.le_max' u₀ γ hγu⟩, hγu, hy⟩⟩
  have hs_img_card : (s.image fun γ : Iic α ↦ b γ.1).card = n + 1 := by
    rw [hs_img, Finset.card_image_of_injective _ hb_inj, hu₀_card]
  have ht_eq : t = ⟨insert (b β) (s.image fun γ : Iic α ↦ b γ.1), by
      rw [Finset.card_insert_of_notMem, hs_img_card]
      rw [hs_img]
      intro hmem
      obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp hmem
      exact Finset.ne_of_mem_erase hγ (hb_inj hγeq)⟩ := by
    apply Subtype.ext
    dsimp only
    rw [← hu_img, hs_img, ← Finset.image_insert, Finset.insert_erase hβ_mem]
  rw [ht_eq, hbranch_hom α β hαβ s hs_card hs_img_card]
  have hz_eq : (⟨insert z (s.image fun γ : Iic α ↦ b γ.1), by
      rw [Finset.card_insert_of_notMem, hs_img_card]
      rw [hs_img]
      intro hmem
      obtain ⟨γ, _, hγeq⟩ := Finset.mem_image.mp hmem
      exact hb_ne_z γ hγeq.symm⟩ : {r : Finset X // r.card = n + 2}) =
      ⟨insert z (u₀.image b), by
        rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hb_inj, hu₀_card]
        intro hmem
        obtain ⟨γ, _, hγeq⟩ := Finset.mem_image.mp hmem
        exact hb_ne_z γ hγeq.symm⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hs_img]
  rw [hz_eq]
  exact hcol ⟨u₀, hu₀_card⟩ ((Finset.coe_subset.mpr (Finset.erase_subset β u)).trans hu_sub)

/-- **Erdős–Rado Partition Theorem**: for every infinite cardinal $\theta$ and every
$n \in \mathbb{N}$,
$$(\beth_n(\theta))^+ \to (\theta^+)^{n+1}_\theta.$$ -/
theorem cardPartitionArrow_bethFrom_succ {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (n : ℕ) :
    CardPartitionArrow (Order.succ (bethFrom θ n)) (Order.succ θ) (n + 1) θ := by
  induction n with
  | zero =>
    simpa using cardPartitionArrow_succ_one hθ
  | succ n ih =>
    have hnat : ((n + 1 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 1 := Nat.cast_succ n
    rw [hnat, bethFrom_add_one]
    exact cardPartitionArrow_two_pow_succ hθ (le_bethFrom θ n) ih

/-- **Erdős–Rado Countable Monochromatic Corollary at $\beth_\omega(\theta)$**: for every infinite
cardinal $\theta$ and every $n \in \mathbb{N}$,
$$\beth_\omega(\theta) \to (\aleph_0)^n_\theta.$$ -/
theorem cardPartitionArrow_bethFrom_omega_aleph0 {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (n : ℕ) :
    CardPartitionArrow (bethFrom θ Ordinal.omega0) ℵ₀ n θ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact cardPartitionArrow_zero (hθ.trans (le_bethFrom θ Ordinal.omega0)) θ
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hstep : Order.succ (bethFrom θ m) ≤ bethFrom θ Ordinal.omega0 := by
      rw [Order.succ_le_iff]
      exact bethFrom_lt_bethFrom θ (Ordinal.natCast_lt_omega0 m)
    exact ((cardPartitionArrow_bethFrom_succ hθ m).mono_left hstep).mono_right
      (hθ.trans (Order.le_succ θ))

end ErdosRado

end Cardinal

end
