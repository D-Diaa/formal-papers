module

public import PaperLib.ModelTheory.Classification.StrongOrderProperty
public import PaperLib.ModelTheory.Stability.ShelahOrderPropertyRank.OrderPropertyRank
public import PaperLib.ModelTheory.Ultraproduct.CountablyIncompleteSaturation.AlephOneSaturation
public import PaperLib.Order.Filter.GoodUltrafilter.Basic
public import Mathlib.Data.Finset.Sort

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.Defs
import PaperLib.ModelTheory.Saturation.GoodUltraproduct
import PaperLib.ModelTheory.Saturation.KappaOneStep
import PaperLib.ModelTheory.Ultraproduct.RegularUltrafilterKeisler.RegularUltrafilterSaturation
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Ultrafilter Saturation, Strict Order Property, and Prefix-Tree Laminar Embeddings

Provides the shared foundations for Shelah's Theorem VI.2.6 and Keisler's saturation preorder:
1. `IsUltrafilterSaturating`: $\kappa^+$-saturation of ultrapowers of all nonempty models of a
   first-order theory `T`, with antitonicity `IsUltrafilterSaturating.of_le` and saturation under
   $\kappa^+$-good regular ultrafilters (`IsUltrafilterSaturating.of_isKappaGood`).
2. `HasStrictOrderProperty` and `DefinesStrictPartialOrderIn`: theory-level strict order property
   bridged to `FirstOrder.Language.Formula.HasStrictOrderProperty`, `Formula.HasOrderPropertyIn`,
   `Formula.HasSOPIn`, and `Theory.IsStable`.
3. `exists_realize_fin_of_directed` and `exists_realize_fin_of_isFinitelySatisfiableOver`:
   realization of finitely satisfiable finite-tuple types in $\lambda$-saturated structures.
4. `prefMaskNat`, `prefixExtLe`, and `exists_prefixTree_laminar_intervals`: finite prefix-tree
   depth-first laminar interval embedding.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.ModelTheory.GrothendieckKeislerVaught

universe u₁ v₁ u v w

/-! ### 1. Ultrafilter Saturation and the Strict Order Property -/

section SaturationAndSOP

/-- An ultrafilter `U : Ultrafilter I` saturates a first-order theory `T : L.Theory` at `κ⁺` (for
models in universe `w`) if `((U : Filter I).Product fun _ : I ↦ M)` is
`(Order.succ (Cardinal.lift.{w} κ))`-saturated for every nonempty model `M ⊨ T` in `Type w`. -/
def IsUltrafilterSaturating {L : Language.{u₁, v₁}} (T : L.Theory)
    {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T →
    FirstOrder.Language.IsLambdaSaturated L ((U : Filter I).Product fun _ : I ↦ M)
      (Order.succ (Cardinal.lift.{w} κ))

/-- Logical unfolding of `IsUltrafilterSaturating`. -/
@[grind =]
theorem isUltrafilterSaturating_iff {L : Language.{u₁, v₁}} {T : L.Theory}
    {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} :
    IsUltrafilterSaturating.{u₁, v₁, u, w} T U κ ↔
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T →
        FirstOrder.Language.IsLambdaSaturated L ((U : Filter I).Product fun _ : I ↦ M)
          (Order.succ (Cardinal.lift.{w} κ)) :=
  Iff.rfl

/-- Definitional unfolding of `IsUltrafilterSaturating`. -/
theorem isUltrafilterSaturating_def {L : Language.{u₁, v₁}} (T : L.Theory)
    {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) :
    IsUltrafilterSaturating.{u₁, v₁, u, w} T U κ =
      (∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T →
        FirstOrder.Language.IsLambdaSaturated L ((U : Filter I).Product fun _ : I ↦ M)
          (Order.succ (Cardinal.lift.{w} κ))) :=
  propext isUltrafilterSaturating_iff

/-- Antitonicity of `IsUltrafilterSaturating` in the cardinal parameter `κ`. -/
theorem IsUltrafilterSaturating.of_le {L : Language.{u₁, v₁}} {T : L.Theory}
    {I : Type u} {U : Ultrafilter I} {μ κ : Cardinal.{u}}
    (h : IsUltrafilterSaturating.{u₁, v₁, u, w} T U κ) (hμκ : μ ≤ κ) :
    IsUltrafilterSaturating.{u₁, v₁, u, w} T U μ := by
  rw [isUltrafilterSaturating_iff] at h ⊢
  exact fun M _ _ hM ↦ (h M hM).mono (Order.succ_le_succ (Cardinal.lift_le.mpr hμκ))

private lemma isKappaGood_lift_succ_of_isKappaGood_succ {I : Type u} {U : Ultrafilter I}
    {κ : Cardinal.{u}} (hgood : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ)) :
    PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ (Cardinal.lift.{w} κ)) := by
  rw [PaperLib.Filter.isKappaGood_succ_iff] at hgood ⊢
  have hcard : #(ULift.{w} κ.ord.ToType) = Cardinal.lift.{w} κ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp
    ((Cardinal.mk_ord_toType (Cardinal.lift.{w} κ)).trans hcard.symm)
  exact (hgood.powcof_of_embedding _root_.Equiv.ulift.toEmbedding).powcof_of_embedding
    e.toEmbedding

/-- Every `κ`-regular `(Order.succ κ)`-good ultrafilter (`κ ≥ ℵ₀`) saturates every theory over a
countable language. -/
theorem IsUltrafilterSaturating.of_isKappaGood
    {L : Language.{u₁, v₁}} [Countable L.Symbols]
    (T : L.Theory) {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hreg : PaperLib.Ultrafilter.IsRegular U κ)
    (hgood : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ)) :
    IsUltrafilterSaturating.{u₁, v₁, u, w} T U κ := by
  rw [isUltrafilterSaturating_iff]
  intro M _ _ _
  have hL_le : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  have hκ_lift : (ℵ₀ : Cardinal.{max u w}) ≤ Cardinal.lift.{w} κ := by
    simpa using Cardinal.lift_le.{w}.mpr hκ
  have hL : Cardinal.lift.{max u w} L.card <
      Order.succ (Cardinal.lift.{max u₁ v₁} (Cardinal.lift.{w} κ)) := by
    rw [Order.lt_succ_iff]
    calc Cardinal.lift.{max u w} L.card
        ≤ Cardinal.lift.{max u w} (ℵ₀ : Cardinal.{max u₁ v₁}) :=
          Cardinal.lift_le.mpr hL_le
      _ = (ℵ₀ : Cardinal.{max u₁ v₁ u w}) := Cardinal.lift_aleph0
      _ ≤ Cardinal.lift.{max u₁ v₁} (Cardinal.lift.{w} κ) := by
          simpa using Cardinal.lift_le.{max u₁ v₁}.mpr hκ_lift
  exact Ultrafilter.isLambdaSaturated_ultrapower_of_isKappaGood M hκ_lift
    (isRegular_isSeqCountablyIncomplete hκ hreg)
    (isKappaGood_lift_succ_of_isKappaGood_succ hgood) hL

/-- A first-order theory `T : L.Theory` has the *strict order property* (`HasStrictOrderProperty`)
if some partitioned formula `φ : L.Formula (Fin m ⊕ Fin k)` has `Formula.HasStrictOrderProperty`
in a nonempty model `M : Type (max u₁ v₁)` of `T`. -/
def HasStrictOrderProperty {L : Language.{u₁, v₁}} (T : L.Theory) : Prop :=
  ∃ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k))
    (M : Type (max u₁ v₁)) (_ : L.Structure M) (_ : Nonempty M),
    M ⊨ T ∧ φ.HasStrictOrderProperty M

/-- Logical unfolding of `HasStrictOrderProperty`. -/
@[grind =]
theorem hasStrictOrderProperty_iff {L : Language.{u₁, v₁}} {T : L.Theory} :
    HasStrictOrderProperty T ↔
      ∃ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k))
        (M : Type (max u₁ v₁)) (_ : L.Structure M) (_ : Nonempty M),
        M ⊨ T ∧ φ.HasStrictOrderProperty M :=
  Iff.rfl

/-- Definitional unfolding of `HasStrictOrderProperty`. -/
theorem hasStrictOrderProperty_def {L : Language.{u₁, v₁}} (T : L.Theory) :
    HasStrictOrderProperty T =
      (∃ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k))
        (M : Type (max u₁ v₁)) (_ : L.Structure M) (_ : Nonempty M),
        M ⊨ T ∧ φ.HasStrictOrderProperty M) :=
  propext hasStrictOrderProperty_iff

/-- Every theory with `HasStrictOrderProperty` fails stability (`Theory.IsStable`). -/
theorem HasStrictOrderProperty.not_isStable {L : Language.{u₁, v₁}} {T : L.Theory}
    (h : HasStrictOrderProperty T) : ¬ T.IsStable := by
  intro hst
  rcases hasStrictOrderProperty_iff.mp h with ⟨m, k, φ, M, _, _, hM, hSOP⟩
  have hop : T.HasOrderProperty φ := by
    rw [FirstOrder.Language.Theory.hasOrderProperty_iff_forall_nat]
    intro r
    exact ⟨M, inferInstance, inferInstance, hM,
      FirstOrder.Language.Formula.hasOrderPropertyAt_of_hasKLadder_succ
        ((FirstOrder.Language.Formula.hasOrderProperty_iff.mp
          (FirstOrder.Language.Formula.HasStrictOrderProperty.hasOrderProperty hSOP))
          (r + 1))⟩
  exact (hst m k φ) hop

/-- A partitioned formula `φ(x; y)` defines a strict partial order with an infinite ascending
chain in `M` (`DefinesStrictPartialOrderIn φ M`) if `φ` is asymmetric, transitive, and admits an
infinite sequence `(aᵢ)_{i ∈ ℕ}` in `α → M` with `M ⊨ φ(aᵢ; aⱼ)` for all `i < j`. -/
def DefinesStrictPartialOrderIn {L : Language.{u₁, v₁}} {α : Type u}
    (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] : Prop :=
  (∀ x y : α → M, φ.Realize (Sum.elim x y) → ¬ φ.Realize (Sum.elim y x)) ∧
  (∀ x y z : α → M, φ.Realize (Sum.elim x y) → φ.Realize (Sum.elim y z) →
    φ.Realize (Sum.elim x z)) ∧
  (∃ a : ℕ → α → M, ∀ i j : ℕ, i < j → φ.Realize (Sum.elim (a i) (a j)))

/-- Logical unfolding of `DefinesStrictPartialOrderIn`. -/
@[grind =]
theorem definesStrictPartialOrderIn_iff {L : Language.{u₁, v₁}} {α : Type u}
    {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M] :
    DefinesStrictPartialOrderIn φ M ↔
      ((∀ x y : α → M, φ.Realize (Sum.elim x y) → ¬ φ.Realize (Sum.elim y x)) ∧
      (∀ x y z : α → M, φ.Realize (Sum.elim x y) → φ.Realize (Sum.elim y z) →
        φ.Realize (Sum.elim x z)) ∧
      (∃ a : ℕ → α → M, ∀ i j : ℕ, i < j → φ.Realize (Sum.elim (a i) (a j)))) :=
  Iff.rfl

/-- Definitional unfolding of `DefinesStrictPartialOrderIn`. -/
theorem definesStrictPartialOrderIn_def {L : Language.{u₁, v₁}} {α : Type u}
    (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] :
    DefinesStrictPartialOrderIn φ M =
      ((∀ x y : α → M, φ.Realize (Sum.elim x y) → ¬ φ.Realize (Sum.elim y x)) ∧
      (∀ x y z : α → M, φ.Realize (Sum.elim x y) → φ.Realize (Sum.elim y z) →
        φ.Realize (Sum.elim x z)) ∧
      (∃ a : ℕ → α → M, ∀ i j : ℕ, i < j → φ.Realize (Sum.elim (a i) (a j)))) :=
  propext definesStrictPartialOrderIn_iff

/-- Any formula defining a strict partial order with an infinite ascending chain in `M` satisfies
`FirstOrder.Language.Formula.HasStrictOrderProperty` in `M`. -/
theorem DefinesStrictPartialOrderIn.hasStrictOrderProperty {L : Language.{u₁, v₁}} {α : Type u}
    {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M]
    (h : DefinesStrictPartialOrderIn φ M) :
    φ.HasStrictOrderProperty M := by
  rcases definesStrictPartialOrderIn_iff.mp h with ⟨hasym, htrans, a, ha⟩
  rw [FirstOrder.Language.Formula.hasStrictOrderProperty_iff]
  intro N
  rw [FirstOrder.Language.Formula.hasStrictOrderChain_iff]
  refine ⟨fun r ↦ a r.1, fun i j hij ↦ ?_⟩
  refine ⟨fun x hx ↦ htrans x (a i.1) (a j.1) hx (ha i.1 j.1 hij), ?_⟩
  intro hsub
  exact hasym (a i.1) (a i.1) (hsub (ha i.1 j.1 hij)) (hsub (ha i.1 j.1 hij))

/-- `DefinesStrictPartialOrderIn` implies `Formula.HasOrderPropertyIn` in the same model. -/
theorem DefinesStrictPartialOrderIn.hasOrderPropertyIn {L : Language.{u₁, v₁}} {α : Type u}
    {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M]
    (h : DefinesStrictPartialOrderIn φ M) : φ.HasOrderPropertyIn M := by
  rcases definesStrictPartialOrderIn_iff.mp h with ⟨hasym, _, a, ha⟩
  refine ⟨a, a, fun i j ↦ ⟨fun hreal ↦ ?_, ha i j⟩⟩
  by_contra hnot
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with hji | hji
  · subst hji
    exact hasym (a j) (a j) hreal hreal
  · exact hasym (a j) (a i) (ha j i hji) hreal

/-- `DefinesStrictPartialOrderIn` implies `Formula.HasSOPIn` for every `n ≥ 3`. -/
theorem DefinesStrictPartialOrderIn.hasSOPIn {L : Language.{u₁, v₁}} {α : Type u}
    {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M]
    (h : DefinesStrictPartialOrderIn φ M) {n : ℕ} (hn : 3 ≤ n) :
    FirstOrder.Language.Formula.HasSOPIn φ M n := by
  rcases definesStrictPartialOrderIn_iff.mp h with ⟨hasym, htrans, a, ha⟩
  refine ⟨hn, ⟨a, ha⟩, ?_⟩
  rintro ⟨h0, c, hc⟩
  have hwalk : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      φ.Realize (Sum.elim (c ⟨0, h0⟩) (c ⟨m % n, Nat.mod_lt _ h0⟩)) := by
    intro m hm1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simpa using hc ⟨0, h0⟩
      · have hmlt : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have ihm := ih (Nat.pos_of_ne_zero hm0) hmlt.le
        have hstep := hc ⟨m, hmlt⟩
        have hmod : m % n = m := Nat.mod_eq_of_lt hmlt
        have ihm' : φ.Realize (Sum.elim (c ⟨0, h0⟩) (c ⟨m, hmlt⟩)) := by
          simpa [hmod] using ihm
        exact htrans (c ⟨0, h0⟩) (c ⟨m, hmlt⟩)
          (c ⟨(m + 1) % n, Nat.mod_lt _ h0⟩) ihm' hstep
  have hcyc : φ.Realize (Sum.elim (c ⟨0, h0⟩) (c ⟨0, h0⟩)) := by
    have := hwalk n (by omega) le_rfl
    simpa [Nat.mod_self] using this
  exact hasym (c ⟨0, h0⟩) (c ⟨0, h0⟩) hcyc hcyc

end SaturationAndSOP

/-! ### 2. Finite-Tuple Type Realization from $\lambda$-Saturation -/

section FinTypeRealization

private lemma relabel_top {L : Language.{u₁, v₁}} {α β : Type*} (f : α → β) :
    (⊤ : L.Formula α).relabel f = (⊤ : L.Formula β) :=
  rfl

private lemma relabel_inf {L : Language.{u₁, v₁}} {α β : Type*} (f : α → β)
    (φ ψ : L.Formula α) :
    (φ ⊓ ψ).relabel f = φ.relabel f ⊓ ψ.relabel f :=
  rfl

/-- In a `λ`-saturated structure `M` (`ℵ₀ ≤ lam`), every directed finitely satisfiable `m`-type
over `< lam` parameters is realized by an `m`-tuple in `M`. -/
theorem exists_realize_fin_of_directed
    {L : Language.{u₁, v₁}} {M : Type w} [L.Structure M] {lam : Cardinal.{w}}
    (hsat : L.IsLambdaSaturated M lam) (hlam : ℵ₀ ≤ lam) :
    ∀ {m : ℕ} {J : Type w}, #J < lam → ∀ (a : J → M)
      (p : Set (L.Formula (J ⊕ Fin m))),
      ⊤ ∈ p →
      (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) →
      (∀ ψ ∈ p, ∃ x : Fin m → M, ψ.Realize (Sum.elim a x)) →
      ∃ x : Fin m → M, ∀ ψ ∈ p, ψ.Realize (Sum.elim a x)
  | 0, J, _, a, p, _, _, h_sat => by
    refine ⟨Fin.elim0, fun ψ hψ ↦ ?_⟩
    obtain ⟨x, hx⟩ := h_sat ψ hψ
    rwa [Subsingleton.elim x Fin.elim0] at hx
  | m + 1, J, hJ, a, p, h_top, h_inf, h_sat => by
    let q₀ : Set (L.Formula (J ⊕ Unit)) :=
      {ψ : L.Formula (J ⊕ Unit) | ∃ φ ∈ p, ∀ x : M,
        (∃ y : Fin m → M, φ.Realize (Sum.elim a (Fin.cons x y))) →
          ψ.Realize (Sum.elim a (fun _ ↦ x))}
    have hq₀_top : ⊤ ∈ q₀ := ⟨⊤, h_top, fun _ _ ↦ Formula.realize_top.mpr trivial⟩
    have hq₀_inf : ∀ ψ₁ ∈ q₀, ∀ ψ₂ ∈ q₀, ψ₁ ⊓ ψ₂ ∈ q₀ := by
      rintro ψ₁ ⟨φ₁, hφ₁, h₁⟩ ψ₂ ⟨φ₂, hφ₂, h₂⟩
      refine ⟨φ₁ ⊓ φ₂, h_inf φ₁ hφ₁ φ₂ hφ₂, fun x ⟨y, hy⟩ ↦ ?_⟩
      rw [Formula.realize_inf] at hy ⊢
      exact ⟨h₁ x ⟨y, hy.1⟩, h₂ x ⟨y, hy.2⟩⟩
    have hq₀_sat : ∀ ψ ∈ q₀, ∃ x : M, ψ.Realize (Sum.elim a (fun _ ↦ x)) := by
      rintro ψ ⟨φ, hφ, himp⟩
      obtain ⟨z, hz⟩ := h_sat φ hφ
      have hzeq : Sum.elim a (Fin.cons (z 0) (Fin.tail z)) = Sum.elim a z := by
        funext z'
        rcases z' with j | i
        · rfl
        · exact Fin.cases rfl (fun _ ↦ rfl) i
      exact ⟨z 0, himp (z 0) ⟨Fin.tail z, hzeq.symm ▸ hz⟩⟩
    obtain ⟨x₀, hx₀⟩ :=
      hsat.exists_realize_of_directed_one_type hJ a q₀ hq₀_top hq₀_inf hq₀_sat
    let f : J ⊕ Fin (m + 1) → (J ⊕ Unit) ⊕ Fin m :=
      Sum.elim (fun j ↦ Sum.inl (Sum.inl j))
        (Fin.cases (Sum.inl (Sum.inr ())) Sum.inr)
    have hf_real : ∀ (φ : L.Formula (J ⊕ Fin (m + 1))) (x : M) (y : Fin m → M),
        (φ.relabel f).Realize (Sum.elim (Sum.elim a (fun _ ↦ x)) y) ↔
          φ.Realize (Sum.elim a (Fin.cons x y)) := by
      intro φ x y
      rw [Formula.realize_relabel]
      refine iff_of_eq (congrArg φ.Realize ?_)
      funext z'
      rcases z' with j | i
      · rfl
      · exact Fin.cases rfl (fun _ ↦ rfl) i
    have hJ' : #(J ⊕ Unit) < lam := by
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_uzero, Cardinal.lift_one]
      rcases lt_or_ge #J ℵ₀ with hfin | hinf
      · have hfin1 : #J + (1 : Cardinal.{w}) < ℵ₀ :=
          Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0
        exact hfin1.trans_le hlam
      · rw [Cardinal.add_eq_left hinf (Cardinal.one_le_aleph0.trans hinf)]
        exact hJ
    let p' : Set (L.Formula ((J ⊕ Unit) ⊕ Fin m)) := Formula.relabel f '' p
    have hp'_top : ⊤ ∈ p' := ⟨⊤, h_top, relabel_top f⟩
    have hp'_inf : ∀ ψ₁ ∈ p', ∀ ψ₂ ∈ p', ψ₁ ⊓ ψ₂ ∈ p' := by
      rintro _ ⟨φ₁, hφ₁, rfl⟩ _ ⟨φ₂, hφ₂, rfl⟩
      exact ⟨φ₁ ⊓ φ₂, h_inf φ₁ hφ₁ φ₂ hφ₂, relabel_inf f φ₁ φ₂⟩
    have hp'_sat : ∀ ψ ∈ p', ∃ y : Fin m → M,
        ψ.Realize (Sum.elim (Sum.elim a (fun _ ↦ x₀)) y) := by
      rintro _ ⟨φ, hφ, rfl⟩
      let exTail : L.Formula (J ⊕ Unit) := Formula.iExs (Fin m) (φ.relabel f)
      have hexTail_mem : exTail ∈ q₀ := ⟨φ, hφ, fun x ⟨y, hy⟩ ↦ by
        rw [Formula.realize_iExs]
        exact ⟨y, (hf_real φ x y).mpr hy⟩⟩
      have hx₀_ex := hx₀ exTail hexTail_mem
      rw [Formula.realize_iExs] at hx₀_ex
      exact hx₀_ex
    obtain ⟨y, hy⟩ := exists_realize_fin_of_directed hsat hlam hJ'
      (Sum.elim a (fun _ ↦ x₀)) p' hp'_top hp'_inf hp'_sat
    refine ⟨Fin.cons x₀ y, fun φ hφ ↦ ?_⟩
    exact (hf_real φ x₀ y).mp (hy (φ.relabel f) ⟨φ, hφ, rfl⟩)

/-- In a `λ`-saturated structure `M` (`ℵ₀ ≤ lam`), every finitely satisfiable `m`-type over
`< lam` parameters is realized by an `m`-tuple in `M`. -/
theorem exists_realize_fin_of_isFinitelySatisfiableOver
    {L : Language.{u₁, v₁}} {M : Type w} [L.Structure M] {lam : Cardinal.{w}}
    (hsat : L.IsLambdaSaturated M lam) (hlam : ℵ₀ ≤ lam)
    {m : ℕ} {J : Type w} (hJ : #J < lam) (a : J → M)
    (p : Set (L.Formula (J ⊕ Fin m)))
    (hp : L.IsFinitelySatisfiableOver a p) :
    ∃ x : Fin m → M, ∀ ψ ∈ p, ψ.Realize (Sum.elim a x) := by
  have hsat_cl : ∀ ψ ∈ FirstOrder.Language.conjClosure p,
      ∃ x : Fin m → M, ψ.Realize (Sum.elim a x) := fun ψ hψ ↦ by
    obtain ⟨s, hs, himp⟩ := FirstOrder.Language.exists_finset_imp_of_mem_conjClosure hψ
    obtain ⟨x, hx⟩ := hp s hs
    exact ⟨x, himp _ hx⟩
  obtain ⟨x, hx⟩ := exists_realize_fin_of_directed hsat hlam hJ a
    (FirstOrder.Language.conjClosure p)
    (FirstOrder.Language.top_mem_conjClosure p)
    (fun _ h₁ _ h₂ ↦ FirstOrder.Language.inf_mem_conjClosure h₁ h₂)
    hsat_cl
  exact ⟨x, FirstOrder.Language.forall_realize_conjClosure_iff.mp hx⟩

end FinTypeRealization

/-! ### 3. Finite Prefix Tree Depth-First Laminar Interval Embedding -/

section PrefixTreeLaminar

/-- Prefix mask of the first `l` coordinates of `γ : Fin r → β`. -/
@[expose] def prefMaskNat {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β)
    (l : ℕ) : Finset β :=
  (Finset.univ.filter fun j : Fin r ↦ j.1 < l).image γ

/-- Definitional unfolding of `prefMaskNat`. -/
theorem prefMaskNat_def {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β) (l : ℕ) :
    prefMaskNat γ l = (Finset.univ.filter fun j : Fin r ↦ j.1 < l).image γ :=
  rfl

/-- End-extension partial order on finite prefix-tree nodes `(u, k) : Finset β × Fin (r + 1)`. -/
def prefixExtLe {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β)
    (w₁ w₂ : Finset β × Fin (r + 1)) : Prop :=
  w₁.2 ≤ w₂.2 ∧ w₁.1 = w₂.1 ∩ prefMaskNat γ w₁.2.1

/-- Logical unfolding of `prefixExtLe`. -/
@[grind =]
theorem prefixExtLe_iff {β : Type*} [DecidableEq β] {r : ℕ} {γ : Fin r → β}
    {w₁ w₂ : Finset β × Fin (r + 1)} :
    prefixExtLe γ w₁ w₂ ↔ w₁.2 ≤ w₂.2 ∧ w₁.1 = w₂.1 ∩ prefMaskNat γ w₁.2.1 :=
  Iff.rfl

/-- Definitional unfolding of `prefixExtLe`. -/
theorem prefixExtLe_def {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β)
    (w₁ w₂ : Finset β × Fin (r + 1)) :
    prefixExtLe γ w₁ w₂ = (w₁.2 ≤ w₂.2 ∧ w₁.1 = w₂.1 ∩ prefMaskNat γ w₁.2.1) :=
  propext prefixExtLe_iff

/-- The `0`-prefix mask is empty. -/
@[simp]
theorem prefMaskNat_zero {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β) :
    prefMaskNat γ 0 = ∅ := by
  ext a
  simp [prefMaskNat]

/-- Monotonicity of `prefMaskNat` in the prefix length `l`. -/
theorem prefMaskNat_mono {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β)
    {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) : prefMaskNat γ l₁ ⊆ prefMaskNat γ l₂ := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans_le hle⟩, rfl⟩

/-- For any downward-closed predicate `P` on a linear order `β`, the prefix mask of length
`(S.filter P).card` along the order-preserving enumeration `S.orderEmbOfFin rfl` equals
`S.filter P`. -/
theorem prefMaskNat_filter_orderEmb {β : Type*} [LinearOrder β]
    (S : Finset β) (P : β → Prop) [DecidablePred P]
    (hP_down : ∀ ⦃x y : β⦄, x ≤ y → P y → P x) :
    prefMaskNat (S.orderEmbOfFin rfl) (S.filter P).card = S.filter P := by
  classical
  let r := S.card
  let γ : Fin r ↪o β := S.orderEmbOfFin rfl
  let A : Finset (Fin r) := Finset.univ.filter fun j ↦ P (γ j)
  let B : Finset (Fin r) := Finset.univ.filter fun j ↦ j.1 < (S.filter P).card
  have hA_img : A.image γ = S.filter P := by
    ext b
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl j, hj⟩
    · rintro ⟨hbS, hbP⟩
      have hb_rng : b ∈ Set.range γ := by rw [Finset.range_orderEmbOfFin]; exact hbS
      rcases hb_rng with ⟨j, rfl⟩
      exact ⟨j, hbP, rfl⟩
  have hA_card : A.card = (S.filter P).card := by
    rw [← hA_img, Finset.card_image_of_injective A γ.injective]
  have hAB : A ⊆ B := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have _hle : (S.filter P).card ≤ j.1 := not_lt.mp hge
    let emb : Fin (j.1 + 1) ↪ Fin r :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    have hsub : (Finset.univ.map emb) ⊆ A := by
      intro j' hj'
      rcases Finset.mem_map.mp hj' with ⟨k, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hP_down (γ.monotone (show emb k ≤ j from Nat.lt_succ_iff.mp k.2))
        (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hA_card] at hcard
    omega
  have hBA_card : B.card ≤ A.card := by
    rw [hA_card]
    let f : B → Finset.range (S.filter P).card := fun j ↦
      ⟨j.1.1, Finset.mem_range.mpr (Finset.mem_filter.mp j.2).2⟩
    have hf_inj : Function.Injective f := fun _ _ hxy ↦
      Subtype.ext (Fin.ext (congrArg Subtype.val hxy))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hEq : A = B := Finset.eq_of_subset_of_card_le hAB hBA_card
  change B.image γ = S.filter P
  rw [← hEq, hA_img]

private lemma prefMaskNat_succ {β : Type*} [DecidableEq β] {r : ℕ} (γ : Fin r → β)
    {k : ℕ} (hk : k < r) :
    prefMaskNat γ (k + 1) = insert (γ ⟨k, hk⟩) (prefMaskNat γ k) := by
  ext a
  simp only [prefMaskNat, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · exact Or.inl (congrArg γ (Fin.ext heq))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact ⟨j, hj.trans (Nat.lt_succ_self k), rfl⟩

private lemma notMem_prefMaskNat {β : Type*} [DecidableEq β] {r : ℕ} {γ : Fin r → β}
    (hγ : Function.Injective γ) {k : ℕ} (hk : k < r) :
    γ ⟨k, hk⟩ ∉ prefMaskNat γ k := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
  have hjk := Fin.val_eq_of_eq (hγ heq)
  have hjlt : j.1 < k := (Finset.mem_filter.mp hj).2
  change j.1 = k at hjk
  omega

private noncomputable def treeLeafCount {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    {r : ℕ} (γ : Fin r → β) : ℕ → Finset β → ℕ
  | d, u =>
    if hd : r - d < r then
      treeLeafCount F γ (d - 1) u +
        if insert (γ ⟨r - d, hd⟩) u ∈ F then
          treeLeafCount F γ (d - 1) (insert (γ ⟨r - d, hd⟩) u)
        else 0
    else 1

private lemma treeLeafCount_pos {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    {r : ℕ} (γ : Fin r → β) : ∀ d u, 0 < treeLeafCount F γ d u
  | 0, u => by
    unfold treeLeafCount
    split_ifs <;> omega
  | d + 1, u => by
    unfold treeLeafCount
    split_ifs with hd hmem
    · exact Nat.add_pos_left (treeLeafCount_pos F γ d u) _
    · simpa using treeLeafCount_pos F γ d u
    · omega

private lemma treeLeafCount_eq_succ {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    {r : ℕ} (γ : Fin r → β) {k : ℕ} (hk : k < r) (u : Finset β) :
    treeLeafCount F γ (r - k) u =
      treeLeafCount F γ (r - (k + 1)) u +
        if insert (γ ⟨k, hk⟩) u ∈ F then
          treeLeafCount F γ (r - (k + 1)) (insert (γ ⟨k, hk⟩) u)
        else 0 := by
  have hd : r - (r - k) = k := Nat.sub_sub_self hk.le
  have hd1 : r - k - 1 = r - (k + 1) := by omega
  conv_lhs => unfold treeLeafCount
  have hcond : r - (r - k) < r := hd.symm ▸ hk
  simp only [hcond, ↓reduceDIte, hd1]
  have hfin : (⟨r - (r - k), hcond⟩ : Fin r) = ⟨k, hk⟩ := Fin.ext hd
  simp only [hfin]

private noncomputable def treeLeftEnd {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    {r : ℕ} (γ : Fin r → β) : ℕ → Finset β → ℕ
  | 0, _ => 0
  | k + 1, u =>
    if hk : k < r then
      let a := γ ⟨k, hk⟩
      let u₀ := u.erase a
      if a ∈ u then
        treeLeftEnd F γ k u₀ + treeLeafCount F γ (r - (k + 1)) u₀
      else
        treeLeftEnd F γ k u₀
    else 0

private lemma erase_eq_of_notMem_prefMaskNat {β : Type*} [DecidableEq β] {r : ℕ}
    {γ : Fin r → β} (hγ : Function.Injective γ) {k : ℕ} (hk : k < r)
    {u : Finset β} (hu : u ⊆ prefMaskNat γ (k + 1)) :
    u.erase (γ ⟨k, hk⟩) = u ∩ prefMaskNat γ k := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_inter]
  constructor
  · rintro ⟨hne, hxu⟩
    have hx' := hu hxu
    rw [prefMaskNat_succ γ hk, Finset.mem_insert] at hx'
    exact ⟨hxu, hx'.resolve_left hne⟩
  · rintro ⟨hxu, hxp⟩
    refine ⟨fun heq ↦ notMem_prefMaskNat hγ hk (heq ▸ hxp), hxu⟩

private lemma insert_erase_of_mem {β : Type*} [DecidableEq β] {a : β} {u : Finset β}
    (ha : a ∈ u) : insert a (u.erase a) = u :=
  Finset.insert_erase ha

private lemma step_interval_sub {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    {r : ℕ} {γ : Fin r → β} (hγ : Function.Injective γ)
    {k : ℕ} (hk : k < r) {u : Finset β} (huF : u ∈ F)
    (hu : u ⊆ prefMaskNat γ (k + 1)) :
    let u₀ := u ∩ prefMaskNat γ k
    treeLeftEnd F γ k u₀ ≤ treeLeftEnd F γ (k + 1) u ∧
    treeLeftEnd F γ (k + 1) u + treeLeafCount F γ (r - (k + 1)) u ≤
      treeLeftEnd F γ k u₀ + treeLeafCount F γ (r - k) u₀ := by
  intro u₀
  have herase : u.erase (γ ⟨k, hk⟩) = u₀ := erase_eq_of_notMem_prefMaskNat hγ hk hu
  have hlc := treeLeafCount_eq_succ F γ hk u₀
  rw [treeLeftEnd]
  simp only [hk, ↓reduceDIte]
  rw [herase]
  split_ifs with hmem
  · have hins : insert (γ ⟨k, hk⟩) u₀ = u := by rw [← herase]; exact insert_erase_of_mem hmem
    rw [hlc, hins]
    simp only [huF, ↓reduceIte]
    omega
  · have hueq : u = u₀ := by rw [← herase, Finset.erase_eq_of_notMem hmem]
    rw [hlc, hueq]
    omega

private lemma le_tree_interval_of_prefixExtLe {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    (hF_down : ∀ ⦃s t : Finset β⦄, t ∈ F → s ⊆ t → s ∈ F)
    {r : ℕ} {γ : Fin r → β} (hγ : Function.Injective γ) :
    ∀ (d : ℕ) (w₁ w₂ : Finset β × Fin (r + 1)),
      w₂.1 ∈ F → w₂.1 ⊆ prefMaskNat γ w₂.2.1 →
      prefixExtLe γ w₁ w₂ → w₂.2.1 - w₁.2.1 = d →
      treeLeftEnd F γ w₁.2.1 w₁.1 ≤ treeLeftEnd F γ w₂.2.1 w₂.1 ∧
      treeLeftEnd F γ w₂.2.1 w₂.1 + treeLeafCount F γ (r - w₂.2.1) w₂.1 ≤
        treeLeftEnd F γ w₁.2.1 w₁.1 + treeLeafCount F γ (r - w₁.2.1) w₁.1
  | 0, w₁, w₂, _, _, hex, hd => by
    rw [prefixExtLe_iff] at hex
    have hkeq : w₁.2.1 = w₂.2.1 := by
      have _hle : w₁.2.1 ≤ w₂.2.1 := hex.1
      omega
    have hueq : w₁.1 = w₂.1 := by
      have : w₂.1 ⊆ prefMaskNat γ w₁.2.1 := hkeq ▸ ‹w₂.1 ⊆ prefMaskNat γ w₂.2.1›
      rw [hex.2, Finset.inter_eq_left.mpr this]
    rw [hkeq, hueq]
    exact ⟨le_rfl, le_rfl⟩
  | d + 1, w₁, w₂, hw₂F, hw₂sub, hex, hd => by
    rw [prefixExtLe_iff] at hex
    have _hle : w₁.2.1 ≤ w₂.2.1 := hex.1
    have hlt : w₁.2.1 < w₂.2.1 := by omega
    obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, w₂.2.1 = k + 1 := ⟨w₂.2.1 - 1, by omega⟩
    have hkr : k < r := by
      have := w₂.2.isLt
      omega
    let u₀ : Finset β := w₂.1 ∩ prefMaskNat γ k
    let kFin : Fin (r + 1) := ⟨k, by omega⟩
    let w₀ : Finset β × Fin (r + 1) := (u₀, kFin)
    have hw₀F : u₀ ∈ F := hF_down hw₂F Finset.inter_subset_left
    have hw₀sub : u₀ ⊆ prefMaskNat γ kFin.1 := Finset.inter_subset_right
    have hex₁₀ : prefixExtLe γ w₁ w₀ := by
      rw [prefixExtLe_iff]
      refine ⟨?_, ?_⟩
      · change w₁.2.1 ≤ k; omega
      · rw [hex.2, Finset.inter_assoc, Finset.inter_eq_right.mpr (prefMaskNat_mono γ (by omega))]
    have ih := le_tree_interval_of_prefixExtLe F hF_down hγ d w₁ w₀ hw₀F hw₀sub hex₁₀ (by
      change k - w₁.2.1 = d; omega)
    have hstep := step_interval_sub F hγ hkr hw₂F (hk_eq ▸ hw₂sub)
    dsimp only at hstep
    rw [hk_eq]
    have hkfin : w₀.2.1 = k := rfl
    rw [hkfin] at ih
    exact ⟨ih.1.trans hstep.1, hstep.2.trans ih.2⟩

private lemma disjoint_tree_interval_of_incomp {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    (hF_down : ∀ ⦃s t : Finset β⦄, t ∈ F → s ⊆ t → s ∈ F)
    {r : ℕ} {γ : Fin r → β} (hγ : Function.Injective γ)
    {w₁ w₂ : Finset β × Fin (r + 1)}
    (hw₁F : w₁.1 ∈ F) (hw₁sub : w₁.1 ⊆ prefMaskNat γ w₁.2.1)
    (hw₂F : w₂.1 ∈ F) (hw₂sub : w₂.1 ⊆ prefMaskNat γ w₂.2.1)
    (hn₁₂ : ¬ prefixExtLe γ w₁ w₂) (hn₂₁ : ¬ prefixExtLe γ w₂ w₁) :
    treeLeftEnd F γ w₁.2.1 w₁.1 + treeLeafCount F γ (r - w₁.2.1) w₁.1 ≤
      treeLeftEnd F γ w₂.2.1 w₂.1 ∨
    treeLeftEnd F γ w₂.2.1 w₂.1 + treeLeafCount F γ (r - w₂.2.1) w₂.1 ≤
      treeLeftEnd F γ w₁.2.1 w₁.1 := by
  let S : Finset ℕ := (Finset.range (min w₁.2.1 w₂.2.1 + 1)).filter fun k ↦
    w₁.1 ∩ prefMaskNat γ k ≠ w₂.1 ∩ prefMaskNat γ k
  have hS_ne : S.Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have heq_min : w₁.1 ∩ prefMaskNat γ (min w₁.2.1 w₂.2.1) =
        w₂.1 ∩ prefMaskNat γ (min w₁.2.1 w₂.2.1) := by
      by_contra hne
      have : min w₁.2.1 w₂.2.1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hne⟩
      rw [hnone] at this
      exact Finset.notMem_empty _ this
    rcases le_total w₁.2.1 w₂.2.1 with h12 | h21
    · apply hn₁₂
      rw [prefixExtLe_iff]
      refine ⟨h12, ?_⟩
      rw [min_eq_left h12] at heq_min
      rw [← Finset.inter_eq_left.mpr hw₁sub, heq_min]
    · apply hn₂₁
      rw [prefixExtLe_iff]
      refine ⟨h21, ?_⟩
      rw [min_eq_right h21] at heq_min
      rw [← Finset.inter_eq_left.mpr hw₂sub, ← heq_min]
  let m := S.min' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  have hm_lt : m ≤ min w₁.2.1 w₂.2.1 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_ne : w₁.1 ∩ prefMaskNat γ m ≠ w₂.1 ∩ prefMaskNat γ m := (Finset.mem_filter.mp hm_mem).2
  have hm_pos : 0 < m := by
    by_contra hz
    have hm0 : m = 0 := by omega
    apply hm_ne
    rw [hm0, prefMaskNat_zero, Finset.inter_empty, Finset.inter_empty]
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hkr : k < r := by
    have h1 := w₁.2.isLt
    omega
  have hk_not : k ∉ S := fun hkS ↦ by
    have hk_le : k < m := hk_eq ▸ Nat.lt_succ_self k
    exact Nat.not_lt_of_ge (Finset.min'_le S k hkS) hk_le
  have hk_eq_set : w₁.1 ∩ prefMaskNat γ k = w₂.1 ∩ prefMaskNat γ k := by
    by_contra hne
    apply hk_not
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
  let u₀ : Finset β := w₁.1 ∩ prefMaskNat γ k
  let k1 : Fin (r + 1) := ⟨k + 1, by omega⟩
  let c₁ : Finset β × Fin (r + 1) := (w₁.1 ∩ prefMaskNat γ (k + 1), k1)
  let c₂ : Finset β × Fin (r + 1) := (w₂.1 ∩ prefMaskNat γ (k + 1), k1)
  have _hc₁F : c₁.1 ∈ F := hF_down hw₁F Finset.inter_subset_left
  have _hc₂F : c₂.1 ∈ F := hF_down hw₂F Finset.inter_subset_left
  have hc₁sub : c₁.1 ⊆ prefMaskNat γ c₁.2.1 := Finset.inter_subset_right
  have hc₂sub : c₂.1 ⊆ prefMaskNat γ c₂.2.1 := Finset.inter_subset_right
  have hex₁ : prefixExtLe γ c₁ w₁ := by
    rw [prefixExtLe_iff]
    refine ⟨?_, ?_⟩
    · change k + 1 ≤ w₁.2.1; omega
    · rfl
  have hex₂ : prefixExtLe γ c₂ w₂ := by
    rw [prefixExtLe_iff]
    refine ⟨?_, ?_⟩
    · change k + 1 ≤ w₂.2.1; omega
    · rfl
  have hI₁ := le_tree_interval_of_prefixExtLe F hF_down hγ (w₁.2.1 - c₁.2.1) c₁ w₁
    hw₁F hw₁sub hex₁ rfl
  have hI₂ := le_tree_interval_of_prefixExtLe F hF_down hγ (w₂.2.1 - c₂.2.1) c₂ w₂
    hw₂F hw₂sub hex₂ rfl
  have hk1_val : c₁.2.1 = k + 1 := rfl
  have hk2_val : c₂.2.1 = k + 1 := rfl
  rw [hk1_val] at hI₁
  rw [hk2_val] at hI₂
  have her₁ : c₁.1.erase (γ ⟨k, hkr⟩) = u₀ := by
    rw [erase_eq_of_notMem_prefMaskNat hγ hkr hc₁sub]
    change (w₁.1 ∩ prefMaskNat γ (k + 1)) ∩ prefMaskNat γ k = w₁.1 ∩ prefMaskNat γ k
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (prefMaskNat_mono γ (Nat.le_succ k))]
  have her₂ : c₂.1.erase (γ ⟨k, hkr⟩) = u₀ := by
    rw [erase_eq_of_notMem_prefMaskNat hγ hkr hc₂sub]
    change (w₂.1 ∩ prefMaskNat γ (k + 1)) ∩ prefMaskNat γ k = w₁.1 ∩ prefMaskNat γ k
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (prefMaskNat_mono γ (Nat.le_succ k)),
      ← hk_eq_set]
  have hc_ne : c₁.1 ≠ c₂.1 := by
    intro hce
    apply hm_ne
    rw [hk_eq]
    exact hce
  by_cases ha₁ : γ ⟨k, hkr⟩ ∈ c₁.1
  · have ha₂ : γ ⟨k, hkr⟩ ∉ c₂.1 := by
      intro ha₂
      apply hc_ne
      rw [← insert_erase_of_mem ha₁, ← insert_erase_of_mem ha₂, her₁, her₂]
    have hL₁ : treeLeftEnd F γ (k + 1) c₁.1 =
        treeLeftEnd F γ k u₀ + treeLeafCount F γ (r - (k + 1)) u₀ := by
      rw [treeLeftEnd]
      simp only [hkr, ↓reduceDIte, ha₁, ↓reduceIte, her₁]
    have hL₂ : treeLeftEnd F γ (k + 1) c₂.1 = treeLeftEnd F γ k u₀ := by
      rw [treeLeftEnd]
      simp only [hkr, ↓reduceDIte, ha₂, ↓reduceIte, her₂]
    have hc₂_eq : c₂.1 = u₀ := by
      rw [← her₂, Finset.erase_eq_of_notMem ha₂]
    rw [hc₂_eq] at hI₂ hL₂
    right
    omega
  · have ha₂ : γ ⟨k, hkr⟩ ∈ c₂.1 := by
      by_contra ha₂
      apply hc_ne
      have h1 : c₁.1 = u₀ := by rw [← her₁, Finset.erase_eq_of_notMem ha₁]
      have h2 : c₂.1 = u₀ := by rw [← her₂, Finset.erase_eq_of_notMem ha₂]
      exact h1.trans h2.symm
    have hL₁ : treeLeftEnd F γ (k + 1) c₁.1 = treeLeftEnd F γ k u₀ := by
      rw [treeLeftEnd]
      simp only [hkr, ↓reduceDIte, ha₁, ↓reduceIte, her₁]
    have hL₂ : treeLeftEnd F γ (k + 1) c₂.1 =
        treeLeftEnd F γ k u₀ + treeLeafCount F γ (r - (k + 1)) u₀ := by
      rw [treeLeftEnd]
      simp only [hkr, ↓reduceDIte, ha₂, ↓reduceIte, her₂]
    have hc₁_eq : c₁.1 = u₀ := by
      rw [← her₁, Finset.erase_eq_of_notMem ha₁]
    rw [hc₁_eq] at hI₁ hL₁
    left
    omega

/-- **Finite Prefix Tree DFS Laminar Interval Embedding**: every downward-closed finite family
`F : Finset (Finset β)` with an injective enumeration `γ : Fin r → β` embeds into subintervals
`[L w, R w) ⊆ [0, N)` (`0 < N`) preserving `prefixExtLe` by reverse inclusion and mapping
incomparable nodes to disjoint intervals. -/
theorem exists_prefixTree_laminar_intervals
    {β : Type*} [DecidableEq β] (F : Finset (Finset β))
    (hF_down : ∀ ⦃s t : Finset β⦄, t ∈ F → s ⊆ t → s ∈ F)
    {r : ℕ} (γ : Fin r → β) (hγ : Function.Injective γ) :
    ∃ (N : ℕ)
      (L R : { w : Finset β × Fin (r + 1) // w.1 ∈ F ∧ w.1 ⊆ prefMaskNat γ w.2.1 } → ℕ),
      0 < N ∧
      (∀ w, L w < R w ∧ R w ≤ N) ∧
      (∀ w₁ w₂, prefixExtLe γ w₁.1 w₂.1 → L w₁ ≤ L w₂ ∧ R w₂ ≤ R w₁) ∧
      (∀ w₁ w₂, ¬ prefixExtLe γ w₁.1 w₂.1 → ¬ prefixExtLe γ w₂.1 w₁.1 →
        R w₁ ≤ L w₂ ∨ R w₂ ≤ L w₁) := by
  let N := treeLeafCount F γ r ∅
  let L : { w : Finset β × Fin (r + 1) // w.1 ∈ F ∧ w.1 ⊆ prefMaskNat γ w.2.1 } → ℕ :=
    fun w ↦ treeLeftEnd F γ w.1.2.1 w.1.1
  let R : { w : Finset β × Fin (r + 1) // w.1 ∈ F ∧ w.1 ⊆ prefMaskNat γ w.2.1 } → ℕ :=
    fun w ↦ treeLeftEnd F γ w.1.2.1 w.1.1 + treeLeafCount F γ (r - w.1.2.1) w.1.1
  refine ⟨N, L, R, treeLeafCount_pos F γ r ∅, fun w ↦ ?_, fun w₁ w₂ hex ↦ ?_,
    fun w₁ w₂ hn₁₂ hn₂₁ ↦ ?_⟩
  · let root : Finset β × Fin (r + 1) := (∅, 0)
    have hroot_ext : prefixExtLe γ root w.1 := by
      rw [prefixExtLe_iff]
      refine ⟨Fin.zero_le _, ?_⟩
      change ∅ = w.1.1 ∩ prefMaskNat γ 0
      rw [prefMaskNat_zero, Finset.inter_empty]
    have hroot_int := le_tree_interval_of_prefixExtLe F hF_down hγ w.1.2.1 root w.1
      w.2.1 w.2.2 hroot_ext (Nat.sub_zero w.1.2.1)
    have hpos := treeLeafCount_pos F γ (r - w.1.2.1) w.1.1
    have hR_le : R w ≤ N := by
      have := hroot_int.2
      change treeLeftEnd F γ w.1.2.1 w.1.1 + treeLeafCount F γ (r - w.1.2.1) w.1.1 ≤
        treeLeftEnd F γ 0 ∅ + treeLeafCount F γ (r - 0) ∅ at this
      have h0 : treeLeftEnd F γ 0 ∅ = 0 := rfl
      have hr0 : treeLeafCount F γ (r - 0) ∅ = N := by simp [N]
      rw [h0, hr0, Nat.zero_add] at this
      exact this
    exact ⟨by dsimp only [R, L]; omega, hR_le⟩
  · exact le_tree_interval_of_prefixExtLe F hF_down hγ (w₂.1.2.1 - w₁.1.2.1) w₁.1 w₂.1
      w₂.2.1 w₂.2.2 hex rfl
  · exact disjoint_tree_interval_of_incomp F hF_down hγ
      w₁.2.1 w₁.2.2 w₂.2.1 w₂.2.2 hn₁₂ hn₂₁

end PrefixTreeLaminar

end PaperLib.ModelTheory.GrothendieckKeislerVaught
