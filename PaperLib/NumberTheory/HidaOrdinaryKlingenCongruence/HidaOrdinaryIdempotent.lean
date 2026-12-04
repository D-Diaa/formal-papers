/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import TauCeti.Topology.Algebra.Module.Compact

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Finiteness.Quotient
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Topology.Algebra.Module.GroupAction
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Hida's Ordinary Projector on Profinite and Adically Complete Modules

This module develops Hida's ordinary idempotent projector $e_{\mathrm{ord}} = \lim_{n \to \infty}
u^{n!}$ in four layers:

1. **Finite-type factorial stabilization**: on any finite set $Q$ and self-map $u : Q \to Q$, the
   iterates $u^{[n!]}$ stabilize at $n = |Q|$ (`iterate_factorial_eq_iterate_card_factorial`),
   yielding an idempotent `u^[Nat.card Q !]` whose restriction to its range is bijective with
   explicit inverse `u^[(Nat.card Q + 1)! - 1]`.
2. **Profinitely locally finite operators**: for a Hausdorff complete uniform $R$-module $M$ with a
   neighborhood basis of $u$-invariant open submodules of finite quotient
   (`HidaOrdinary.IsProfinitelyLocallyFinite`), `(fun n ↦ u^[n!] x)` and
   `(fun n ↦ u^[n! - 1] x)` converge to continuous $R$-linear endomorphisms
   `HidaOrdinary.hidaOrdinaryProjector` ($e_{\mathrm{ord}}$) and
   `HidaOrdinary.hidaOrdinaryInverse`, yielding:
   - idempotence, commutativity with every continuous endomorphism commuting with $u$, and
     uniqueness;
   - invertible restriction `HidaOrdinary.ordinaryContinuousEquiv` on
     $M^{\mathrm{ord}} = \mathrm{range}(e_{\mathrm{ord}})$ and characterization
     $M^{\mathrm{ord}} = \bigcap_{k \ge 1} \mathrm{range}(u^k)$;
   - topological nilpotence of $u$ on $\ker(e_{\mathrm{ord}})$ and the direct sum decomposition
     $M = M^{\mathrm{ord}} \oplus \ker(e_{\mathrm{ord}})$;
   - functoriality and exactness of $M \mapsto M^{\mathrm{ord}}$ on short exact sequences.
3. **Adically complete Noetherian modules**: for any Noetherian ring $R$ with an ideal $I$ such
   that $R \mathbin{/} I$ is finite (e.g., $\mathbb{Z}_p$, $\mathcal{O}_K$, or
   $\mathcal{O}_K\llbracket T_1, \dots, T_d \rrbracket$), any finitely generated $I$-adically
   complete $R$-module $M$ satisfies $\mathrm{Finite}(M \mathbin{/} I^k M)$, giving the purely
   algebraic projector `HidaOrdinary.adicOrdinaryProjector`, invertibility on the ordinary
   submodule, and exactness of the ordinary-part functor.
4. **Concrete witness**: explicit realization on $\mathbb{Z}_p \times \mathbb{Z}_p$ with
   $u(x, y) = (x, p y)$, verifying $e_{\mathrm{ord}}(x, y) = (x, 0)$ with nontrivial ordinary and
   nilpotent summands.
-/

public section

open Filter Topology

namespace HidaOrdinary

/-! ### 1. Finite-type factorial stabilization -/

section FiniteStabilization

private lemma exists_period_iterate_of_finite {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ i d : ℕ, 0 < d ∧ i ≤ Nat.card α ∧ d ≤ Nat.card α ∧
      ∀ k m : ℕ, i ≤ m → f^[m + k * d] x = f^[m] x := by
  have _ : Fintype α := Fintype.ofFinite α
  set c : ℕ := Nat.card α
  have hcard_lt : Fintype.card α < Fintype.card (Fin (c + 1)) := by
    simp [c, Nat.card_eq_fintype_card]
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (c + 1) ↦ f^[k.1] x) hcard_lt
  wlog hlt : i.1 < j.1 generalizing i j with hw
  · exact hw j i hij.symm hEq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun heq ↦ hij (Fin.ext heq).symm))
  have hi_le : i.1 ≤ c := Nat.lt_succ_iff.mp i.2
  have hj_le : j.1 ≤ c := Nat.lt_succ_iff.mp j.2
  set d : ℕ := j.1 - i.1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_le : d ≤ c := le_trans (Nat.sub_le _ _) hj_le
  have hshift : ∀ m : ℕ, i.1 ≤ m → f^[m + d] x = f^[m] x := by
    intro m hm
    have hdecomp : m + d = (m - i.1) + j.1 := by omega
    have hdecomp' : m = (m - i.1) + i.1 := by omega
    rw [hdecomp, Function.iterate_add_apply, ← hEq, ← Function.iterate_add_apply, ← hdecomp']
  refine ⟨i.1, d, hd_pos, hi_le, hd_le, fun k ↦ ?_⟩
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    have h1 : m + (k + 1) * d = (m + k * d) + d := by ring
    rw [h1, hshift _ (le_trans hm (Nat.le_add_right _ _)), ih m hm]

/-- On any finite type `α`, the factorial iterates of any self-map `f : α → α` stabilize for all
`n ≥ Nat.card α`: `f^[Nat.factorial n] x = f^[Nat.factorial (Nat.card α)] x`. -/
theorem iterate_factorial_eq_iterate_card_factorial {α : Type*} [Finite α] (f : α → α)
    {n : ℕ} (hn : Nat.card α ≤ n) (x : α) :
    f^[Nat.factorial n] x = f^[Nat.factorial (Nat.card α)] x := by
  obtain ⟨i, d, hd_pos, hi_le, hd_le, hmul_shift⟩ := exists_period_iterate_of_finite f x
  have hi_le_fac : i ≤ Nat.factorial (Nat.card α) := le_trans hi_le (Nat.self_le_factorial _)
  have hd_dvd_c : d ∣ Nat.factorial (Nat.card α) := Nat.dvd_factorial hd_pos hd_le
  have hd_dvd_n : d ∣ Nat.factorial n := dvd_trans hd_dvd_c (Nat.factorial_dvd_factorial hn)
  have hfac_le : Nat.factorial (Nat.card α) ≤ Nat.factorial n := Nat.factorial_le hn
  rcases Nat.dvd_sub hd_dvd_n hd_dvd_c with ⟨q, hq⟩
  rw [mul_comm] at hq
  have hn_eq : Nat.factorial n = Nat.factorial (Nat.card α) + q * d := by omega
  rw [hn_eq, hmul_shift q (Nat.factorial (Nat.card α)) hi_le_fac]

/-- On any finite type `α`, `f^[Nat.factorial (Nat.card α)]` is idempotent. -/
theorem iterate_factorial_idem {α : Type*} [Finite α] (f : α → α) (x : α) :
    f^[Nat.factorial (Nat.card α)] (f^[Nat.factorial (Nat.card α)] x) =
      f^[Nat.factorial (Nat.card α)] x := by
  obtain ⟨i, d, hd_pos, hi_le, hd_le, hmul_shift⟩ := exists_period_iterate_of_finite f x
  have hi_le_fac : i ≤ Nat.factorial (Nat.card α) := le_trans hi_le (Nat.self_le_factorial _)
  rcases Nat.dvd_factorial hd_pos hd_le with ⟨q, hq⟩
  rw [← Function.iterate_add_apply]
  nth_rw 2 [hq]
  rw [mul_comm d q, hmul_shift q (Nat.factorial (Nat.card α)) hi_le_fac]

/-- On any finite type `α`, `f^[Nat.factorial (Nat.card α)]` fixes
`f^[Nat.factorial (Nat.card α + 1) - 1] x`. -/
theorem iterate_factorial_apply_factorial_sub_one {α : Type*} [Finite α] (f : α → α) (x : α) :
    f^[Nat.factorial (Nat.card α)] (f^[Nat.factorial (Nat.card α + 1) - 1] x) =
      f^[Nat.factorial (Nat.card α + 1) - 1] x := by
  obtain ⟨i, d, hd_pos, hi_le, hd_le, hmul_shift⟩ := exists_period_iterate_of_finite f x
  have hc1_le_fac : Nat.card α + 1 ≤ Nat.factorial (Nat.card α + 1) := Nat.self_le_factorial _
  have hi_le_sub : i ≤ Nat.factorial (Nat.card α + 1) - 1 := by omega
  rcases Nat.dvd_factorial hd_pos hd_le with ⟨q, hq⟩
  rw [← Function.iterate_add_apply, Nat.add_comm, hq, mul_comm d q,
    hmul_shift q (Nat.factorial (Nat.card α + 1) - 1) hi_le_sub]

/-- On any finite type `α`, the shifted iterates `f^[Nat.factorial n - 1]` stabilize for all
`n ≥ Nat.card α + 1`. -/
theorem iterate_factorial_sub_one_eq_iterate_succ {α : Type*} [Finite α] (f : α → α)
    {n : ℕ} (hn : Nat.card α + 1 ≤ n) (x : α) :
    f^[Nat.factorial n - 1] x = f^[Nat.factorial (Nat.card α + 1) - 1] x := by
  obtain ⟨i, d, hd_pos, hi_le, hd_le, hmul_shift⟩ := exists_period_iterate_of_finite f x
  have hc1_le_fac : Nat.card α + 1 ≤ Nat.factorial (Nat.card α + 1) := Nat.self_le_factorial _
  have hi_le_sub : i ≤ Nat.factorial (Nat.card α + 1) - 1 := by omega
  have hd_dvd_c1 : d ∣ Nat.factorial (Nat.card α + 1) :=
    Nat.dvd_factorial hd_pos (le_trans hd_le (Nat.le_succ _))
  have hd_dvd_n : d ∣ Nat.factorial n := dvd_trans hd_dvd_c1 (Nat.factorial_dvd_factorial hn)
  have hfac_le : Nat.factorial (Nat.card α + 1) ≤ Nat.factorial n := Nat.factorial_le hn
  have hc1_pos : 1 ≤ Nat.factorial (Nat.card α + 1) := Nat.succ_le_of_lt (Nat.factorial_pos _)
  rcases Nat.dvd_sub hd_dvd_n hd_dvd_c1 with ⟨q, hq⟩
  rw [mul_comm] at hq
  have hn_eq : Nat.factorial n - 1 = (Nat.factorial (Nat.card α + 1) - 1) + q * d := by omega
  rw [hn_eq, hmul_shift q (Nat.factorial (Nat.card α + 1) - 1) hi_le_sub]

/-- For any `n`, `f (f^[Nat.factorial n - 1] x) = f^[Nat.factorial n] x`. -/
theorem iterate_succ_factorial_sub_one {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    f (f^[Nat.factorial n - 1] x) = f^[Nat.factorial n] x := by
  have hpos : 1 ≤ Nat.factorial n := Nat.succ_le_of_lt (Nat.factorial_pos n)
  rw [← Function.iterate_succ_apply' f (Nat.factorial n - 1), Nat.succ_eq_add_one,
    Nat.sub_add_cancel hpos]

/-- For any `n`, `f^[Nat.factorial n - 1] (f x) = f^[Nat.factorial n] x`. -/
theorem iterate_factorial_sub_one_apply {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    f^[Nat.factorial n - 1] (f x) = f^[Nat.factorial n] x := by
  have hpos : 1 ≤ Nat.factorial n := Nat.succ_le_of_lt (Nat.factorial_pos n)
  rw [← Function.iterate_succ_apply f (Nat.factorial n - 1), Nat.succ_eq_add_one,
    Nat.sub_add_cancel hpos]

/-- On a finite type `α`, if `x ∈ Set.range (f^[m])` for all `m`, then
`f^[Nat.factorial (Nat.card α)] x = x`. -/
theorem iterate_factorial_eq_self_of_mem_range_pow {α : Type*} [Finite α] (f : α → α) {x : α}
    (hx : ∀ m : ℕ, ∃ y : α, f^[m] y = x) :
    f^[Nat.factorial (Nat.card α)] x = x := by
  obtain ⟨y, hy⟩ := hx (Nat.factorial (Nat.card α))
  rw [← hy, iterate_factorial_idem]

/-- On a finite `R`-module `Q`, `u ^ Nat.factorial (Nat.card Q)` is an idempotent `R`-linear
endomorphism. -/
theorem linearMap_pow_factorial_idem {R Q : Type*} [Semiring R] [AddCommMonoid Q] [Module R Q]
    [Finite Q] (u : Module.End R Q) :
    IsIdempotentElem (u ^ Nat.factorial (Nat.card Q)) := by
  ext x
  simpa [mul_apply_eq_comp, pow_apply_eq_iterate] using iterate_factorial_idem u x

/-- On a finite `R`-module `Q`, if `(u ^ N) x = 0` then `(u ^ m) x = 0` for all `m ≥ N`. -/
theorem linearMap_pow_eq_zero_of_pow_factorial_eq_zero {R Q : Type*} [Semiring R]
    [AddCommMonoid Q] [Module R Q] {u : Module.End R Q} {N : ℕ} {x : Q}
    (hx : (u ^ N) x = 0) {m : ℕ} (hm : N ≤ m) :
    (u ^ m) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]

end FiniteStabilization

/-! ### 2. Profinitely locally finite operators and topological Hida projector -/

section ProfiniteProjector

/-- A linear endomorphism `u : M →ₗ[R] M` of a topological `R`-module `M` is *profinitely locally
finite* if `0 : M` has a neighborhood basis of open `u`-invariant `R`-submodules with finite
quotients.

This is the exact topological condition ensuring that $u^{n!}$ converges pointwise and continuously
to Hida's ordinary idempotent projector $e_{\mathrm{ord}} = \lim_{n \to \infty} u^{n!}$. -/
class IsProfinitelyLocallyFinite (R : Type*) {M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] (u : M →ₗ[R] M) : Prop where
  /-- `0 : M` admits a neighborhood basis of open `u`-invariant finite-quotient submodules. -/
  hasBasis_invariant :
    (𝓝 (0 : M)).HasBasis
      (fun V : Submodule R M ↦
        IsOpen (V : Set M) ∧ Finite (M ⧸ V) ∧ ∀ x ∈ V, u x ∈ V)
      (fun V ↦ (V : Set M))

/-- Definitional characterization of `IsProfinitelyLocallyFinite`. -/
theorem isProfinitelyLocallyFinite_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (u : M →ₗ[R] M) :
    IsProfinitelyLocallyFinite R u ↔
      (𝓝 (0 : M)).HasBasis
        (fun V : Submodule R M ↦
          IsOpen (V : Set M) ∧ Finite (M ⧸ V) ∧ ∀ x ∈ V, u x ∈ V)
        (fun V ↦ (V : Set M)) :=
  ⟨fun h ↦ h.hasBasis_invariant, fun h ↦ ⟨h⟩⟩

/-- Any linear endomorphism of a finite discrete `R`-module is profinitely locally finite. -/
instance isProfinitelyLocallyFinite_of_discrete_finite {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [DiscreteTopology M] [Finite M] (u : M →ₗ[R] M) :
    IsProfinitelyLocallyFinite R u where
  hasBasis_invariant := by
    rw [nhds_discrete]
    refine ⟨fun s ↦ ?_⟩
    refine ⟨fun hs ↦ ⟨⊥, ⟨isOpen_discrete _,
      Finite.of_equiv M (Submodule.quotEquivOfEqBot ⊥ rfl).toEquiv.symm, fun x hx ↦ ?_⟩, ?_⟩, ?_⟩
    · simp only [Submodule.mem_bot] at hx
      simp [hx]
    · intro x hx
      simp only [SetLike.mem_coe, Submodule.mem_bot] at hx
      subst hx
      exact mem_of_mem_nhds (by simpa [nhds_discrete] using hs)
    · rintro ⟨V, ⟨-, -, -⟩, hV⟩
      rw [Filter.mem_pure]
      exact hV V.zero_mem

/-- In a `TauCeti.IsCompactModule R M` over a compact ring `R` equipped with a continuous
`R`-linear action of a compact monoid `Γ`, every operator `u` coming from an element of `Γ` is
profinitely locally finite. -/
theorem isProfinitelyLocallyFinite_of_compactModule {Γ R M : Type*} [Monoid Γ] [TopologicalSpace Γ]
    [CompactSpace Γ] [Ring R] [TopologicalSpace R] [CompactSpace R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (hM : TauCeti.IsCompactModule R M) [DistribMulAction Γ M]
    [SMulCommClass Γ R M] [ContinuousSMul Γ M] (γ₀ : Γ) :
    IsProfinitelyLocallyFinite R
      ({ toFun := fun m ↦ γ₀ • m
         map_add' := smul_add γ₀
         map_smul' := fun r m ↦ smul_comm γ₀ r m } : M →ₗ[R] M) := by
  have _ : IsTopologicalAddGroup M := hM.isTopologicalAddGroup
  have _ : ContinuousSMul R M := hM.continuousSMul
  have _ : CompactSpace M := hM.compactSpace
  have _ : TotallyDisconnectedSpace M := hM.totallyDisconnectedSpace
  have _ : IsLinearTopology R M := hM.isLinearTopology
  refine ⟨⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩
  · obtain ⟨U, hUo, hUs⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp hs
    let W : Submodule R M := U.invariantCore Γ
    have hWo : IsOpen (W : Set M) := Submodule.isOpen_invariantCore Γ U hUo
    have _ : DiscreteTopology (M ⧸ W) := Submodule.Quotient.discreteTopology_of_isOpen W hWo
    have _ : CompactSpace (M ⧸ W) := ⟨by
      rw [← Set.image_univ_of_surjective W.mkQ_surjective]
      exact isCompact_univ.image W.continuous_mkQ⟩
    exact ⟨W, ⟨hWo, finite_of_compact_of_discrete,
        fun _ hx ↦ Submodule.smul_mem_invariantCore γ₀ hx⟩,
      le_trans (Submodule.invariantCore_le Γ U) hUs⟩
  · rintro ⟨V, ⟨hVo, _, _⟩, hVs⟩
    exact Filter.mem_of_superset (hVo.mem_nhds V.zero_mem) hVs

/-- A finite product of profinitely locally finite operators is profinitely locally finite. -/
instance isProfinitelyLocallyFinite_prod {R M₁ M₂ : Type*} [Ring R] [AddCommGroup M₁]
    [Module R M₁] [TopologicalSpace M₁] [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂]
    (u₁ : M₁ →ₗ[R] M₁) (u₂ : M₂ →ₗ[R] M₂)
    [h₁ : IsProfinitelyLocallyFinite R u₁] [h₂ : IsProfinitelyLocallyFinite R u₂] :
    IsProfinitelyLocallyFinite R (u₁.prodMap u₂) where
  hasBasis_invariant := by
    refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
    · rw [nhds_prod_eq, Filter.mem_prod_iff] at hs
      rcases hs with ⟨s₁, hs₁, s₂, hs₂, hs⟩
      obtain ⟨V₁, ⟨hV₁o, _, hV₁u⟩, hV₁s⟩ := h₁.hasBasis_invariant.mem_iff.mp hs₁
      obtain ⟨V₂, ⟨hV₂o, _, hV₂u⟩, hV₂s⟩ := h₂.hasBasis_invariant.mem_iff.mp hs₂
      refine ⟨V₁.prod V₂, ⟨hV₁o.prod hV₂o, ?_, ?_⟩, fun _ hp ↦ hs ⟨hV₁s hp.1, hV₂s hp.2⟩⟩
      · let e : (M₁ × M₂) ⧸ (V₁.prod V₂) ≃+ (M₁ ⧸ V₁) × (M₂ ⧸ V₂) :=
          { toFun := Submodule.liftQ (V₁.prod V₂)
              ((V₁.mkQ.comp (LinearMap.fst R M₁ M₂)).prod
                (V₂.mkQ.comp (LinearMap.snd R M₁ M₂)))
              (fun x hx ↦ by
                simp only [Submodule.mem_prod] at hx
                simp [LinearMap.mem_ker, hx.1, hx.2])
            invFun := fun p ↦ Quotient.liftOn₂' p.1 p.2
              (fun a b ↦ Submodule.Quotient.mk (a, b))
              (fun a₁ b₁ a₂ b₂ ha hb ↦ by
                rw [Submodule.Quotient.eq]
                exact ⟨(Submodule.Quotient.eq V₁).mp (Quotient.sound ha),
                  (Submodule.Quotient.eq V₂).mp (Quotient.sound hb)⟩)
            left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun ⟨a, b⟩ ↦ rfl
            right_inv := fun ⟨q₁, q₂⟩ ↦
              Submodule.Quotient.induction_on _ q₁ fun a ↦
                Submodule.Quotient.induction_on _ q₂ fun b ↦ rfl
            map_add' := fun x y ↦ map_add _ x y }
        exact Finite.of_equiv _ e.toEquiv.symm
      · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
        exact ⟨hV₁u x₁ hx₁, hV₂u x₂ hx₂⟩
    · rintro ⟨V, ⟨hVo, _, _⟩, hVs⟩
      exact Filter.mem_of_superset (hVo.mem_nhds V.zero_mem) hVs

/-- Restriction of a profinitely locally finite operator to an invariant submodule (with the
subspace topology) is profinitely locally finite. -/
theorem IsProfinitelyLocallyFinite.restrict {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] {u : M →ₗ[R] M} (hu : IsProfinitelyLocallyFinite R u)
    {S : Submodule R M} (hS : ∀ x ∈ S, u x ∈ S) :
    IsProfinitelyLocallyFinite R (u.restrict hS) := by
  refine ⟨⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩
  · rw [nhds_induced, Filter.mem_comap] at hs
    rcases hs with ⟨t, ht, hts⟩
    obtain ⟨V, ⟨hVo, _, hVu⟩, hVt⟩ := hu.hasBasis_invariant.mem_iff.mp ht
    refine ⟨V.comap S.subtype,
      ⟨hVo.preimage continuous_subtype_val, ?_, fun x hx ↦ hVu x.1 hx⟩, fun x hx ↦ hts (hVt hx)⟩
    refine Finite.of_injective
      (Submodule.liftQ (V.comap S.subtype) (V.mkQ.comp S.subtype) (fun y hy ↦ by
        simpa [Submodule.mem_comap, LinearMap.mem_ker, Submodule.ker_mkQ] using hy)) ?_
    intro q₁ q₂ hq
    induction q₁ using Submodule.Quotient.induction_on with | _ x₁ =>
    induction q₂ using Submodule.Quotient.induction_on with | _ x₂ =>
    simpa [Submodule.liftQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] using hq
  · rintro ⟨W, ⟨hWo, _, _⟩, hWs⟩
    exact Filter.mem_of_superset (hWo.mem_nhds W.zero_mem) hWs

/-- A profinitely locally finite operator descends to a profinitely locally finite operator on
any invariant quotient `M ⧸ S`. -/
theorem IsProfinitelyLocallyFinite.quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [SeparatelyContinuousAdd M] {u : M →ₗ[R] M}
    (hu : IsProfinitelyLocallyFinite R u) {S : Submodule R M} (hS : ∀ x ∈ S, u x ∈ S) :
    IsProfinitelyLocallyFinite R (S.mapQ S u hS) := by
  refine ⟨⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩
  · have hcont : Continuous (S.mkQ : M → M ⧸ S) := continuous_quotient_mk'
    have hpre : S.mkQ ⁻¹' s ∈ 𝓝 (0 : M) := by
      simpa [map_zero] using hcont.continuousAt.preimage_mem_nhds hs
    obtain ⟨V, ⟨hVo, _, hVu⟩, hVs⟩ := hu.hasBasis_invariant.mem_iff.mp hpre
    refine ⟨V.map S.mkQ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← Submodule.coe_toAddSubgroup]
      exact QuotientAddGroup.isOpenMap_coe _ hVo
    · refine Finite.of_surjective (V.mapQ (V.map S.mkQ) S.mkQ (fun _ hx ↦
        Submodule.mem_map_of_mem hx)) ?_
      intro q
      induction q using Submodule.Quotient.induction_on with | _ y =>
      induction y using Submodule.Quotient.induction_on with | _ x =>
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    · rintro q ⟨x, hx, rfl⟩
      exact ⟨u x, hVu x hx, rfl⟩
    · rintro q ⟨x, hx, rfl⟩
      exact hVs hx
  · rintro ⟨W, ⟨hWo, _, _⟩, hWs⟩
    exact Filter.mem_of_superset (hWo.mem_nhds W.zero_mem) hWs

private lemma mapQ_iterate {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (V : Submodule R M) (u : M →ₗ[R] M) (hVu : ∀ x ∈ V, u x ∈ V) (k : ℕ) (z : M) :
    (V.mapQ V u hVu)^[k] (V.mkQ z) = V.mkQ ((u : M → M)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

private lemma mapQ_iterate_clm {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (V : Submodule R M) (u : M →L[R] M)
    (hVu : ∀ x ∈ V, (u : M →ₗ[R] M) x ∈ V) (k : ℕ) (z : M) :
    (V.mapQ V (u : M →ₗ[R] M) hVu)^[k] (V.mkQ z) = V.mkQ ((u : M → M)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

private lemma iterate_add_apply_clm {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (u : M →L[R] M) (k : ℕ) (x y : M) :
    (u : M → M)^[k] (x + y) = (u : M → M)^[k] x + (u : M → M)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_smul_apply_clm {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (u : M →L[R] M) (k : ℕ) (r : R) (x : M) :
    (u : M → M)^[k] (r • x) = r • (u : M → M)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_smul]

private lemma iterate_zero_clm {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (u : M →L[R] M) (k : ℕ) : (u : M → M)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_mem_invariant {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) {V : Submodule R M} (hVu : ∀ x ∈ V, u x ∈ V) (k : ℕ) {x : M}
    (hx : x ∈ V) : (u : M → M)^[k] x ∈ V := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hVu _ ih

private lemma iterate_semiconj_linear {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u₁ : M →ₗ[R] M) (u₂ : N →ₗ[R] N) (f : M →ₗ[R] N)
    (hf : f.comp u₁ = u₂.comp f) (k : ℕ) (x : M) :
    f (u₁^[k] x) = u₂^[k] (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact congrArg (fun g : M →ₗ[R] N ↦ g (u₁^[k] x)) hf

private lemma iterate_semiconj_clm {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (u₁ : M →L[R] M) (u₂ : N →L[R] N) (f : M →L[R] N)
    (hf : f.comp u₁ = u₂.comp f) (k : ℕ) (x : M) :
    f ((u₁ : M → M)^[k] x) = (u₂ : N → N)^[k] (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact congrArg (fun g : M →L[R] N ↦ g ((u₁ : M → M)^[k] x)) hf

private lemma eq_zero_of_forall_mem_basis {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [T2Space M] (u : M →ₗ[R] M) [hu : IsProfinitelyLocallyFinite R u]
    {x : M} (hx : ∀ V : Submodule R M, IsOpen (V : Set M) → Finite (M ⧸ V) →
      (∀ y ∈ V, u y ∈ V) → x ∈ V) :
    x = 0 := by
  by_contra hne
  obtain ⟨U, V, hUo, _, h0U, hxV, hUV⟩ := t2_separation (Ne.symm hne)
  obtain ⟨W, ⟨hWo, hWf, hWu⟩, hWU⟩ := hu.hasBasis_invariant.mem_iff.mp (hUo.mem_nhds h0U)
  exact Set.disjoint_iff.mp hUV ⟨hWU (hx W hWo hWf hWu), hxV⟩

section UniformComplete

universe uR uM

variable (R : Type uR) {M : Type uM} [Ring R] [AddCommGroup M] [Module R M]
  [UniformSpace M] [IsUniformAddGroup M] [T2Space M] [CompleteSpace M]

omit [T2Space M] [CompleteSpace M] in
private lemma cauchySeq_iterate_of_stabilizes (u : M →ₗ[R] M)
    [hu : IsProfinitelyLocallyFinite R u] (idx : ℕ → ℕ)
    (hstab : ∀ (Q : Type uM) [Finite Q] (f : Q → Q), ∃ N : ℕ,
      ∀ {n : ℕ}, N ≤ n → ∀ q : Q, f^[idx n] q = f^[idx N] q) (x : M) :
    CauchySeq (fun n : ℕ ↦ (u : M → M)^[idx n] x) := by
  rw [cauchySeq_iff]
  intro U hU
  rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hU
  rcases hU with ⟨s, hs, hsU⟩
  obtain ⟨V, ⟨_, hVf, hVu⟩, hVs⟩ := hu.hasBasis_invariant.mem_iff.mp hs
  let uV := V.mapQ V u hVu
  obtain ⟨N, hN⟩ := hstab (M ⧸ V) uV
  refine ⟨N, fun n hn m hm ↦ hsU (hVs ?_)⟩
  have hdiff : V.mkQ ((u : M → M)^[idx m] x - (u : M → M)^[idx n] x) = 0 := by
    rw [map_sub, ← mapQ_iterate V u hVu, ← mapQ_iterate V u hVu, hN hm, hN hn, sub_self]
  dsimp only
  rw [SetLike.mem_coe, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  exact hdiff

omit [T2Space M] [CompleteSpace M] in
private lemma cauchySeq_iterate_factorial_aux (u : M →ₗ[R] M)
    [IsProfinitelyLocallyFinite R u] (x : M) :
    CauchySeq (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n] x) :=
  cauchySeq_iterate_of_stabilizes R u Nat.factorial
    (fun Q _ f ↦ ⟨Nat.card Q, fun {_} hn q ↦ iterate_factorial_eq_iterate_card_factorial f hn q⟩) x

omit [T2Space M] [CompleteSpace M] in
private lemma cauchySeq_iterate_factorial_sub_one_aux (u : M →ₗ[R] M)
    [IsProfinitelyLocallyFinite R u] (x : M) :
    CauchySeq (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n - 1] x) :=
  cauchySeq_iterate_of_stabilizes R u (fun n ↦ Nat.factorial n - 1)
    (fun Q _ f ↦ ⟨Nat.card Q + 1,
      fun {_} hn q ↦ iterate_factorial_sub_one_eq_iterate_succ f hn q⟩) x

private noncomputable def limUnderIterateCLM [ContinuousConstSMul R M] (u : M →L[R] M)
    [hu : IsProfinitelyLocallyFinite R (u : M →ₗ[R] M)] (idx : ℕ → ℕ)
    (hcauchy : ∀ x : M, CauchySeq (fun n : ℕ ↦ (u : M → M)^[idx n] x)) : M →L[R] M :=
  { toFun := fun x ↦ limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] x)
    map_add' := fun x y ↦ by
      have hadd : Tendsto (fun n : ℕ ↦ (u : M → M)^[idx n] (x + y)) atTop
          (𝓝 (limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] x) +
              limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] y))) := by
        simpa [iterate_add_apply_clm] using
          (hcauchy x).tendsto_limUnder.add (hcauchy y).tendsto_limUnder
      exact tendsto_nhds_unique (hcauchy (x + y)).tendsto_limUnder hadd
    map_smul' := fun r x ↦ by
      have hsmul : Tendsto (fun n : ℕ ↦ (u : M → M)^[idx n] (r • x)) atTop
          (𝓝 (r • limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] x))) := by
        simp only [iterate_smul_apply_clm]
        exact (hcauchy x).tendsto_limUnder.const_smul r
      exact tendsto_nhds_unique (hcauchy (r • x)).tendsto_limUnder hsmul
    cont := by
      let toAdd : M →+ M :=
        { toFun := fun x ↦ limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] x)
          map_zero' := by
            simp only [iterate_zero_clm]
            exact tendsto_const_nhds.limUnder_eq
          map_add' := fun x y ↦ by
            have hadd : Tendsto (fun n : ℕ ↦ (u : M → M)^[idx n] (x + y)) atTop
                (𝓝 (limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] x) +
                    limUnder atTop (fun n : ℕ ↦ (u : M → M)^[idx n] y))) := by
              simpa [iterate_add_apply_clm] using
                (hcauchy x).tendsto_limUnder.add (hcauchy y).tendsto_limUnder
            exact tendsto_nhds_unique (hcauchy (x + y)).tendsto_limUnder hadd }
      refine continuous_of_continuousAt_zero toAdd ?_
      rw [ContinuousAt, map_zero, Filter.tendsto_iff_forall_eventually_mem]
      intro s hs
      obtain ⟨V, ⟨hVo, _, hVu⟩, hVs⟩ := hu.hasBasis_invariant.mem_iff.mp hs
      filter_upwards [hVo.mem_nhds V.zero_mem] with x hx
      refine hVs ((V.toAddSubgroup.isClosed_of_isOpen hVo).mem_of_tendsto
        (hcauchy x).tendsto_limUnder ?_)
      exact Filter.Eventually.of_forall fun n ↦ iterate_mem_invariant (u : M →ₗ[R] M) hVu _ hx }

/-- **Hida's ordinary projector** $e_{\mathrm{ord}} = \lim_{n \to \infty} u^{n!}$ on a Hausdorff
complete uniform $R$-module `M` for any profinitely locally finite continuous `R`-linear
endomorphism `u : M →L[R] M`. -/
noncomputable def hidaOrdinaryProjector [ContinuousConstSMul R M] (u : M →L[R] M)
    [IsProfinitelyLocallyFinite R (u : M →ₗ[R] M)] : M →L[R] M :=
  limUnderIterateCLM R u Nat.factorial (cauchySeq_iterate_factorial_aux R (u : M →ₗ[R] M))

/-- **Hida's ordinary inverse** $e_{\mathrm{ord}}^{-} = \lim_{n \to \infty} u^{n! - 1}$, acting
as the inverse of $u$ on the ordinary submodule $M^{\mathrm{ord}}$. -/
noncomputable def hidaOrdinaryInverse [ContinuousConstSMul R M] (u : M →L[R] M)
    [IsProfinitelyLocallyFinite R (u : M →ₗ[R] M)] : M →L[R] M :=
  limUnderIterateCLM R u (fun n ↦ Nat.factorial n - 1)
    (cauchySeq_iterate_factorial_sub_one_aux R (u : M →ₗ[R] M))

section ProjectorTheory

variable [ContinuousConstSMul R M] (u : M →L[R] M)
  [hu : IsProfinitelyLocallyFinite R (u : M →ₗ[R] M)]

/-- Pointwise convergence of $u^{n!} x$ to `hidaOrdinaryProjector R u x`. -/
theorem tendsto_iterate_factorial_hidaOrdinaryProjector (x : M) :
    Tendsto (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n] x) atTop
      (𝓝 (hidaOrdinaryProjector R u x)) := by
  rw [hidaOrdinaryProjector, limUnderIterateCLM]
  exact (cauchySeq_iterate_factorial_aux R (u : M →ₗ[R] M) x).tendsto_limUnder

/-- Pointwise convergence of $u^{n! - 1} x$ to `hidaOrdinaryInverse R u x`. -/
theorem tendsto_iterate_factorial_sub_one_hidaOrdinaryInverse (x : M) :
    Tendsto (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n - 1] x) atTop
      (𝓝 (hidaOrdinaryInverse R u x)) := by
  rw [hidaOrdinaryInverse, limUnderIterateCLM]
  exact (cauchySeq_iterate_factorial_sub_one_aux R (u : M →ₗ[R] M) x).tendsto_limUnder

/-- Explicit limit formula for `hidaOrdinaryProjector R u x`. -/
theorem hidaOrdinaryProjector_apply (x : M) :
    hidaOrdinaryProjector R u x = limUnder atTop (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n] x) := by
  rw [hidaOrdinaryProjector, limUnderIterateCLM]
  rfl

/-- Explicit limit formula for `hidaOrdinaryInverse R u x`. -/
theorem hidaOrdinaryInverse_apply (x : M) :
    hidaOrdinaryInverse R u x =
      limUnder atTop (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n - 1] x) := by
  rw [hidaOrdinaryInverse, limUnderIterateCLM]
  rfl

private lemma mkQ_hidaOrdinaryProjector {V : Submodule R M} (hVo : IsOpen (V : Set M))
    (_hVf : Finite (M ⧸ V)) (hVu : ∀ x ∈ V, (u : M →ₗ[R] M) x ∈ V) (y : M) :
    V.mkQ (hidaOrdinaryProjector R u y) =
      (V.mapQ V (u : M →ₗ[R] M) hVu)^[Nat.factorial (Nat.card (M ⧸ V))] (V.mkQ y) := by
  let uV := V.mapQ V (u : M →ₗ[R] M) hVu
  have _ : DiscreteTopology (M ⧸ V) := Submodule.Quotient.discreteTopology_of_isOpen V hVo
  have ht := V.continuous_mkQ.continuousAt.tendsto.comp
    (tendsto_iterate_factorial_hidaOrdinaryProjector R u y)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (Nat.card (M ⧸ V))] with n hn
  change uV^[Nat.factorial (Nat.card (M ⧸ V))] (V.mkQ y) =
    V.mkQ ((u : M → M)^[Nat.factorial n] y)
  rw [← mapQ_iterate_clm V u hVu, iterate_factorial_eq_iterate_card_factorial uV hn]

private lemma mkQ_hidaOrdinaryInverse {V : Submodule R M} (hVo : IsOpen (V : Set M))
    (_hVf : Finite (M ⧸ V)) (hVu : ∀ x ∈ V, (u : M →ₗ[R] M) x ∈ V) (y : M) :
    V.mkQ (hidaOrdinaryInverse R u y) =
      (V.mapQ V (u : M →ₗ[R] M) hVu)^[Nat.factorial (Nat.card (M ⧸ V) + 1) - 1] (V.mkQ y) := by
  let uV := V.mapQ V (u : M →ₗ[R] M) hVu
  have _ : DiscreteTopology (M ⧸ V) := Submodule.Quotient.discreteTopology_of_isOpen V hVo
  have ht := V.continuous_mkQ.continuousAt.tendsto.comp
    (tendsto_iterate_factorial_sub_one_hidaOrdinaryInverse R u y)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (Nat.card (M ⧸ V) + 1)] with n hn
  change uV^[Nat.factorial (Nat.card (M ⧸ V) + 1) - 1] (V.mkQ y) =
    V.mkQ ((u : M → M)^[Nat.factorial n - 1] y)
  rw [← mapQ_iterate_clm V u hVu, iterate_factorial_sub_one_eq_iterate_succ uV hn]

/-- Any continuous `R`-linear map `f : M →L[R] N` intertwining `u₁` and `u₂` intertwines their
Hida ordinary projectors: `f ∘L e_ord(u₁) = e_ord(u₂) ∘L f`. -/
theorem comp_hidaOrdinaryProjector_of_semiconj {N : Type*} [AddCommGroup N] [Module R N]
    [UniformSpace N] [IsUniformAddGroup N] [T2Space N] [CompleteSpace N]
    [ContinuousConstSMul R N] (u₂ : N →L[R] N)
    [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f) :
    f.comp (hidaOrdinaryProjector R u) = (hidaOrdinaryProjector R u₂).comp f := by
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ f ((u : M → M)^[Nat.factorial n] x)) atTop
      (𝓝 (f (hidaOrdinaryProjector R u x))) :=
    f.continuous.continuousAt.tendsto.comp (tendsto_iterate_factorial_hidaOrdinaryProjector R u x)
  simp only [iterate_semiconj_clm u u₂ f hf] at h1
  exact tendsto_nhds_unique h1 (tendsto_iterate_factorial_hidaOrdinaryProjector R u₂ (f x))

/-- Any continuous `R`-linear map `f : M →L[R] N` intertwining `u` and `u₂` intertwines their
Hida ordinary inverses. -/
theorem comp_hidaOrdinaryInverse_of_semiconj {N : Type*} [AddCommGroup N] [Module R N]
    [UniformSpace N] [IsUniformAddGroup N] [T2Space N] [CompleteSpace N]
    [ContinuousConstSMul R N] (u₂ : N →L[R] N)
    [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f) :
    f.comp (hidaOrdinaryInverse R u) = (hidaOrdinaryInverse R u₂).comp f := by
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ f ((u : M → M)^[Nat.factorial n - 1] x)) atTop
      (𝓝 (f (hidaOrdinaryInverse R u x))) :=
    f.continuous.continuousAt.tendsto.comp
      (tendsto_iterate_factorial_sub_one_hidaOrdinaryInverse R u x)
  simp only [iterate_semiconj_clm u u₂ f hf] at h1
  exact tendsto_nhds_unique h1 (tendsto_iterate_factorial_sub_one_hidaOrdinaryInverse R u₂ (f x))

/-- Any continuous endomorphism `t : M →L[R] M` commuting with `u` commutes with
`hidaOrdinaryProjector R u`. -/
theorem comp_hidaOrdinaryProjector_comm (t : M →L[R] M) (ht : t.comp u = u.comp t) :
    t.comp (hidaOrdinaryProjector R u) = (hidaOrdinaryProjector R u).comp t :=
  comp_hidaOrdinaryProjector_of_semiconj R u u t ht

/-- Pointwise commutation of `t` with `hidaOrdinaryProjector R u`. -/
theorem apply_hidaOrdinaryProjector_comm (t : M →L[R] M) (ht : t.comp u = u.comp t) (x : M) :
    t (hidaOrdinaryProjector R u x) = hidaOrdinaryProjector R u (t x) :=
  congrArg (fun g : M →L[R] M ↦ g x) (comp_hidaOrdinaryProjector_comm R u t ht)

/-- Any continuous endomorphism `t : M →L[R] M` commuting with `u` commutes with
`hidaOrdinaryInverse R u`. -/
theorem comp_hidaOrdinaryInverse_comm (t : M →L[R] M) (ht : t.comp u = u.comp t) :
    t.comp (hidaOrdinaryInverse R u) = (hidaOrdinaryInverse R u).comp t :=
  comp_hidaOrdinaryInverse_of_semiconj R u u t ht

/-- $u \circ e_{\mathrm{ord}}^{-} = e_{\mathrm{ord}}$. -/
theorem u_comp_hidaOrdinaryInverse_eq :
    u.comp (hidaOrdinaryInverse R u) = hidaOrdinaryProjector R u := by
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ u ((u : M → M)^[Nat.factorial n - 1] x)) atTop
      (𝓝 (u (hidaOrdinaryInverse R u x))) :=
    u.continuous.continuousAt.tendsto.comp
      (tendsto_iterate_factorial_sub_one_hidaOrdinaryInverse R u x)
  simp only [iterate_succ_factorial_sub_one (u : M → M)] at h1
  exact tendsto_nhds_unique h1 (tendsto_iterate_factorial_hidaOrdinaryProjector R u x)

/-- $e_{\mathrm{ord}}^{-} \circ u = e_{\mathrm{ord}}$. -/
theorem hidaOrdinaryInverse_comp_u_eq :
    (hidaOrdinaryInverse R u).comp u = hidaOrdinaryProjector R u := by
  rw [← comp_hidaOrdinaryInverse_comm R u u rfl, u_comp_hidaOrdinaryInverse_eq]

/-- **Idempotence** of Hida's ordinary projector: $e_{\mathrm{ord}} \circ e_{\mathrm{ord}} =
e_{\mathrm{ord}}$. -/
@[simp]
theorem hidaOrdinaryProjector_comp_self :
    (hidaOrdinaryProjector R u).comp (hidaOrdinaryProjector R u) = hidaOrdinaryProjector R u := by
  ext x
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_basis (u : M →ₗ[R] M) fun V hVo hVf hVu ↦ ?_)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
  change V.mkQ (hidaOrdinaryProjector R u (hidaOrdinaryProjector R u x)) -
    V.mkQ (hidaOrdinaryProjector R u x) = 0
  rw [mkQ_hidaOrdinaryProjector R u hVo hVf hVu, mkQ_hidaOrdinaryProjector R u hVo hVf hVu,
    iterate_factorial_idem, sub_self]

/-- Pointwise idempotence of `hidaOrdinaryProjector R u`. -/
@[simp]
theorem hidaOrdinaryProjector_apply_hidaOrdinaryProjector (x : M) :
    hidaOrdinaryProjector R u (hidaOrdinaryProjector R u x) = hidaOrdinaryProjector R u x :=
  congrArg (fun g : M →L[R] M ↦ g x) (hidaOrdinaryProjector_comp_self R u)

/-- `IsIdempotentElem` version of `hidaOrdinaryProjector_comp_self`. -/
theorem isIdempotentElem_hidaOrdinaryProjector :
    IsIdempotentElem (hidaOrdinaryProjector R u) :=
  hidaOrdinaryProjector_comp_self R u

/-- $e_{\mathrm{ord}} \circ e_{\mathrm{ord}}^{-} = e_{\mathrm{ord}}^{-}$. -/
theorem hidaOrdinaryProjector_comp_hidaOrdinaryInverse :
    (hidaOrdinaryProjector R u).comp (hidaOrdinaryInverse R u) = hidaOrdinaryInverse R u := by
  ext x
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_basis (u : M →ₗ[R] M) fun V hVo hVf hVu ↦ ?_)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
  change V.mkQ (hidaOrdinaryProjector R u (hidaOrdinaryInverse R u x)) -
    V.mkQ (hidaOrdinaryInverse R u x) = 0
  rw [mkQ_hidaOrdinaryProjector R u hVo hVf hVu, mkQ_hidaOrdinaryInverse R u hVo hVf hVu,
    iterate_factorial_apply_factorial_sub_one, sub_self]

/-- $e_{\mathrm{ord}}^{-} \circ e_{\mathrm{ord}} = e_{\mathrm{ord}}^{-}$. -/
theorem hidaOrdinaryInverse_comp_hidaOrdinaryProjector :
    (hidaOrdinaryInverse R u).comp (hidaOrdinaryProjector R u) = hidaOrdinaryInverse R u := by
  rw [← comp_hidaOrdinaryInverse_comm R u (hidaOrdinaryProjector R u)
    (comp_hidaOrdinaryProjector_comm R u u rfl).symm,
    hidaOrdinaryProjector_comp_hidaOrdinaryInverse]

/-- **Ordinary submodule** $M^{\mathrm{ord}} = \mathrm{range}(e_{\mathrm{ord}})$. -/
noncomputable def ordinarySubmodule : Submodule R M :=
  (hidaOrdinaryProjector R u : M →ₗ[R] M).range

/-- Membership characterization for `ordinarySubmodule R u`. -/
@[simp]
theorem mem_ordinarySubmodule_iff {x : M} :
    x ∈ ordinarySubmodule R u ↔ hidaOrdinaryProjector R u x = x := by
  rw [ordinarySubmodule]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hidaOrdinaryProjector_apply_hidaOrdinaryProjector R u y,
    fun hx ↦ ⟨x, hx⟩⟩

/-- `ordinarySubmodule R u` is closed in `M`. -/
theorem isClosed_ordinarySubmodule : IsClosed (ordinarySubmodule R u : Set M) := by
  rw [ordinarySubmodule]
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isIdempotentElem_hidaOrdinaryProjector R u)

/-- Intersection characterization: $x \in M^{\mathrm{ord}}$ if and only if $x \in
\mathrm{range}(u^m)$ for all $m \in \mathbb{N}$. -/
theorem mem_ordinarySubmodule_iff_forall_mem_range_pow {x : M} :
    x ∈ ordinarySubmodule R u ↔ ∀ m : ℕ, ∃ y : M, (u : M → M)^[m] y = x := by
  constructor
  · intro hx m
    rw [mem_ordinarySubmodule_iff] at hx
    rcases m with _ | m
    · exact ⟨x, rfl⟩
    · refine ⟨(hidaOrdinaryInverse R u : M → M)^[m + 1] x, ?_⟩
      have hstep : ∀ (j : ℕ) (z : M),
          (u : M → M)^[j] (hidaOrdinaryInverse R u z) =
            hidaOrdinaryInverse R u ((u : M → M)^[j] z) := fun j z ↦
        (iterate_semiconj_clm u u (hidaOrdinaryInverse R u)
          (comp_hidaOrdinaryInverse_comm R u u rfl).symm j z).symm
      have huinv : ∀ k : ℕ, (u : M → M)^[k + 1] ((hidaOrdinaryInverse R u : M → M)^[k + 1] x) =
          hidaOrdinaryProjector R u x := fun k ↦ by
        induction k with
        | zero =>
          simpa using congrArg (fun g : M →L[R] M ↦ g x) (u_comp_hidaOrdinaryInverse_eq R u)
        | succ k ih =>
          rw [Function.iterate_succ_apply' (u : M → M), Function.iterate_succ_apply'
            (hidaOrdinaryInverse R u : M → M), hstep (k + 1), ih]
          have hcomp2 := congrArg (fun g : M →L[R] M ↦ g (hidaOrdinaryProjector R u x))
            (u_comp_hidaOrdinaryInverse_eq R u)
          simpa [hidaOrdinaryProjector_apply_hidaOrdinaryProjector] using hcomp2
      rw [huinv m, hx]
  · intro hx
    rw [mem_ordinarySubmodule_iff]
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_basis (u : M →ₗ[R] M) fun V hVo hVf hVu ↦ ?_)
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
    change V.mkQ (hidaOrdinaryProjector R u x) - V.mkQ x = 0
    rw [mkQ_hidaOrdinaryProjector R u hVo hVf hVu]
    let uV := V.mapQ V (u : M →ₗ[R] M) hVu
    have hxV : ∀ m : ℕ, ∃ y : M ⧸ V, uV^[m] y = V.mkQ x := fun m ↦ by
      obtain ⟨y, hy⟩ := hx m
      exact ⟨V.mkQ y, by rw [mapQ_iterate_clm V u hVu, hy]⟩
    rw [iterate_factorial_eq_self_of_mem_range_pow uV hxV, sub_self]

/-- **Invertibility of $u$ on $M^{\mathrm{ord}}$**: the restriction of $u$ to
`ordinarySubmodule R u` is a continuous $R$-linear automorphism with explicit inverse given by
`hidaOrdinaryInverse`. -/
noncomputable def ordinaryContinuousEquiv : ordinarySubmodule R u ≃L[R] ordinarySubmodule R u :=
  { toFun := fun x ↦ ⟨u x, (mem_ordinarySubmodule_iff R u).mpr (by
      rw [← apply_hidaOrdinaryProjector_comm R u u rfl, (mem_ordinarySubmodule_iff R u).mp x.2])⟩
    invFun := fun x ↦ ⟨hidaOrdinaryInverse R u x, (mem_ordinarySubmodule_iff R u).mpr
      (congrArg (fun g : M →L[R] M ↦ g x.1) (hidaOrdinaryProjector_comp_hidaOrdinaryInverse R u))⟩
    map_add' := fun x y ↦ Subtype.ext (map_add u x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (map_smul u r x.1)
    left_inv := fun x ↦ Subtype.ext (by
      have h := congrArg (fun g : M →L[R] M ↦ g x.1) (hidaOrdinaryInverse_comp_u_eq R u)
      simpa [(mem_ordinarySubmodule_iff R u).mp x.2] using h)
    right_inv := fun x ↦ Subtype.ext (by
      have h := congrArg (fun g : M →L[R] M ↦ g x.1) (u_comp_hidaOrdinaryInverse_eq R u)
      simpa [(mem_ordinarySubmodule_iff R u).mp x.2] using h)
    continuous_toFun := u.continuous.comp continuous_subtype_val |>.subtype_mk _
    continuous_invFun :=
      (hidaOrdinaryInverse R u).continuous.comp continuous_subtype_val |>.subtype_mk _ }

/-- **Topological nilpotence on $\ker(e_{\mathrm{ord}})$**: for every $x \in
\ker(e_{\mathrm{ord}})$, $u^k x \to 0$ as $k \to \infty$. -/
theorem tendsto_iterate_zero_of_mem_ker {x : M}
    (hx : x ∈ (hidaOrdinaryProjector R u : M →ₗ[R] M).ker) :
    Tendsto (fun k : ℕ ↦ (u : M → M)^[k] x) atTop (𝓝 0) := by
  rw [LinearMap.mem_ker] at hx
  change hidaOrdinaryProjector R u x = 0 at hx
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨V, ⟨hVo, hVf, hVu⟩, hVs⟩ := hu.hasBasis_invariant.mem_iff.mp hs
  have hN : (u : M → M)^[Nat.factorial (Nat.card (M ⧸ V))] x ∈ V := by
    have h1 := mkQ_hidaOrdinaryProjector R u hVo hVf hVu x
    change V.mkQ (hidaOrdinaryProjector R u x) = _ at h1
    rw [hx, map_zero, mapQ_iterate_clm V u hVu] at h1
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    exact h1.symm
  rw [Filter.eventually_atTop]
  refine ⟨Nat.factorial (Nat.card (M ⧸ V)), fun m hm ↦ hVs ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iterate_mem_invariant (u : M →ₗ[R] M) hVu k hN

/-- **Topological nilpotence on $(1 - e_{\mathrm{ord}}) M$**: for every $x \in M$,
$u^k (x - e_{\mathrm{ord}}(x)) \to 0$ as $k \to \infty$. -/
theorem tendsto_iterate_sub_hidaOrdinaryProjector_zero (x : M) :
    Tendsto (fun k : ℕ ↦ (u : M → M)^[k] (x - hidaOrdinaryProjector R u x)) atTop (𝓝 0) :=
  tendsto_iterate_zero_of_mem_ker R u (by
    rw [LinearMap.mem_ker]
    change hidaOrdinaryProjector R u (x - hidaOrdinaryProjector R u x) = 0
    rw [map_sub, hidaOrdinaryProjector_apply_hidaOrdinaryProjector, sub_self])

/-- **Direct sum decomposition**: $M = M^{\mathrm{ord}} \oplus \ker(e_{\mathrm{ord}})$. -/
theorem isCompl_ordinarySubmodule_ker :
    IsCompl (ordinarySubmodule R u) (hidaOrdinaryProjector R u : M →ₗ[R] M).ker :=
  (⟨fun x ↦ ⟨x, rfl⟩, fun _ hx ↦ (mem_ordinarySubmodule_iff R u).mp hx⟩ :
    LinearMap.IsProj (ordinarySubmodule R u) (hidaOrdinaryProjector R u : M →ₗ[R] M)).isCompl

/-- **Uniqueness of Hida's ordinary projector**: any continuous idempotent `p : M →L[R] M`
such that `p.range` is $u$-divisible (every element of `p.range` lies in
$\mathrm{range}(u^m)$ for all $m$) and $u^{n!} x \to 0$ on `p.ker` equals
`hidaOrdinaryProjector R u`. -/
theorem hidaOrdinaryProjector_eq_of_isIdempotent {p : M →L[R] M} (hp : IsIdempotentElem p)
    (hdiv : ∀ x ∈ p.range, ∀ m : ℕ, ∃ y : M, (u : M → M)^[m] y = x)
    (hker : ∀ x ∈ p.ker, Tendsto (fun n : ℕ ↦ (u : M → M)^[Nat.factorial n] x) atTop (𝓝 0)) :
    p = hidaOrdinaryProjector R u := by
  ext x
  have h1 : hidaOrdinaryProjector R u (p x) = p x := by
    rw [← mem_ordinarySubmodule_iff, mem_ordinarySubmodule_iff_forall_mem_range_pow]
    exact hdiv (p x) ⟨x, rfl⟩
  have h2 : hidaOrdinaryProjector R u (x - p x) = 0 := by
    have hmem : x - p x ∈ p.ker := by
      change p (x - p x) = 0
      rw [map_sub, show p (p x) = p x from congrArg (fun g : M →L[R] M ↦ g x) hp, sub_self]
    exact tendsto_nhds_unique (tendsto_iterate_factorial_hidaOrdinaryProjector R u (x - p x))
      (hker _ hmem)
  calc
    p x = hidaOrdinaryProjector R u (p x) + hidaOrdinaryProjector R u (x - p x) := by
      rw [h1, h2, add_zero]
    _ = hidaOrdinaryProjector R u (p x + (x - p x)) := (map_add _ _ _).symm
    _ = hidaOrdinaryProjector R u x := by rw [add_sub_cancel]

/-- Functoriality on ordinary parts: a continuous `R`-linear map `f : M →L[R] N` intertwining
`u` and `u₂` induces `ordinaryMap : M^ord →L[R] N^ord`. -/
noncomputable def ordinaryMap {N : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [T2Space N] [CompleteSpace N] [ContinuousConstSMul R N]
    (u₂ : N →L[R] N) [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f) :
    ordinarySubmodule R u →L[R] ordinarySubmodule R u₂ :=
  (f.comp (Submodule.subtypeL (ordinarySubmodule R u))).codRestrict (ordinarySubmodule R u₂)
    fun x ↦ by
      rw [mem_ordinarySubmodule_iff]
      have hcomm : f (hidaOrdinaryProjector R u x.1) = hidaOrdinaryProjector R u₂ (f x.1) :=
        congrArg (fun g : M →L[R] N ↦ g x.1)
          (comp_hidaOrdinaryProjector_of_semiconj R u u₂ f hf)
      change hidaOrdinaryProjector R u₂ (f x.1) = f x.1
      rw [← hcomm, (mem_ordinarySubmodule_iff R u).mp x.2]

@[simp]
theorem ordinaryMap_apply {N : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [T2Space N] [CompleteSpace N] [ContinuousConstSMul R N]
    (u₂ : N →L[R] N) [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f) (x : ordinarySubmodule R u) :
    ((ordinaryMap R u u₂ f hf x : ordinarySubmodule R u₂) : N) = f x.1 := by
  rw [ordinaryMap]
  rfl

/-- Exactness (left): `ordinaryMap` preserves injectivity. -/
theorem ordinaryMap_injective {N : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [T2Space N] [CompleteSpace N] [ContinuousConstSMul R N]
    (u₂ : N →L[R] N) [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f) (hinj : Function.Injective f) :
    Function.Injective (ordinaryMap R u u₂ f hf) :=
  fun _ _ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy))

/-- Exactness (right): `ordinaryMap` preserves surjectivity. -/
theorem ordinaryMap_surjective {N : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [T2Space N] [CompleteSpace N] [ContinuousConstSMul R N]
    (u₂ : N →L[R] N) [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f) (hsurj : Function.Surjective f) :
    Function.Surjective (ordinaryMap R u u₂ f hf) := by
  intro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hsurj y
  refine ⟨⟨hidaOrdinaryProjector R u x, (mem_ordinarySubmodule_iff R u).mpr
    (hidaOrdinaryProjector_apply_hidaOrdinaryProjector R u x)⟩, Subtype.ext ?_⟩
  have hcomm := congrArg (fun g : M →L[R] N ↦ g x)
    (comp_hidaOrdinaryProjector_of_semiconj R u u₂ f hf)
  exact hcomm.trans ((mem_ordinarySubmodule_iff R u₂).mp hy)

/-- **Exactness of Hida's ordinary functor**: for any short exact sequence of profinitely locally
finite modules `0 → M →f→ N →g→ P → 0` intertwining `u₁, u₂, u₃`, the induced sequence on
ordinary submodules `0 → M^ord → N^ord → P^ord → 0` is exact. -/
theorem ordinaryMap_exact {N P : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [T2Space N] [CompleteSpace N] [ContinuousConstSMul R N]
    [AddCommGroup P] [Module R P] [UniformSpace P] [IsUniformAddGroup P] [T2Space P]
    [CompleteSpace P] [ContinuousConstSMul R P]
    (u₂ : N →L[R] N) [IsProfinitelyLocallyFinite R (u₂ : N →ₗ[R] N)]
    (u₃ : P →L[R] P) [IsProfinitelyLocallyFinite R (u₃ : P →ₗ[R] P)]
    (f : M →L[R] N) (hf : f.comp u = u₂.comp f)
    (g : N →L[R] P) (hg : g.comp u₂ = u₃.comp g)
    (hex : Function.Exact (f : M →ₗ[R] N) (g : N →ₗ[R] P))
    (hinj : Function.Injective f) :
    Function.Exact
      (ordinaryMap R u u₂ f hf :
          ordinarySubmodule R u →L[R] ordinarySubmodule R u₂).toLinearMap
      (ordinaryMap R u₂ u₃ g hg :
          ordinarySubmodule R u₂ →L[R] ordinarySubmodule R u₃).toLinearMap := by
  intro ⟨z, hz⟩
  simp only [Set.mem_range, ContinuousLinearMap.coe_coe, Subtype.ext_iff, ordinaryMap_apply]
  constructor
  · intro hgz
    obtain ⟨w, hw⟩ := (hex z).mp hgz
    have hfw : f w = z := hw
    have hord_w : hidaOrdinaryProjector R u w = w := by
      apply hinj
      have hcomm : f (hidaOrdinaryProjector R u w) = hidaOrdinaryProjector R u₂ (f w) :=
        congrArg (fun h : M →L[R] N ↦ h w)
          (comp_hidaOrdinaryProjector_of_semiconj R u u₂ f hf)
      rw [hcomm, hfw, (mem_ordinarySubmodule_iff R u₂).mp hz]
    exact ⟨⟨w, (mem_ordinarySubmodule_iff R u).mpr hord_w⟩, hfw⟩
  · rintro ⟨⟨x, _⟩, rfl⟩
    exact hex.apply_apply_eq_zero x

/-- Definitional unfolding of `ordinarySubmodule`. -/
theorem ordinarySubmodule_def :
    ordinarySubmodule R u = (hidaOrdinaryProjector R u : M →ₗ[R] M).range := by
  rw [ordinarySubmodule]

@[simp]
theorem ordinaryContinuousEquiv_apply (x : ordinarySubmodule R u) :
    ((ordinaryContinuousEquiv R u x : ordinarySubmodule R u) : M) = u x.1 := by
  rw [ordinaryContinuousEquiv]
  rfl

@[simp]
theorem ordinaryContinuousEquiv_symm_apply (x : ordinarySubmodule R u) :
    (((ordinaryContinuousEquiv R u).symm x : ordinarySubmodule R u) : M) =
      hidaOrdinaryInverse R u x.1 := by
  rw [ordinaryContinuousEquiv]
  rfl

end ProjectorTheory

end UniformComplete

end ProfiniteProjector

/-! ### 3. Purely algebraic Hida projector on adically complete Noetherian modules -/

section AdicCompleteProjector

/-- If `R` is Noetherian, `I : Ideal R` has finite quotient `R ⧸ I`, and `M` is a finitely
generated `R`-module, then every quotient `M ⧸ (I ^ n • ⊤)` is finite. -/
theorem finite_quotient_pow_smul_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (n : ℕ) :
    Finite (M ⧸ (I ^ n • (⊤ : Submodule R M))) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    have _ : Subsingleton (M ⧸ (⊤ : Submodule R M)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | succ n _ =>
    let N : Submodule R M := I ^ n • (⊤ : Submodule R M)
    let N' : Submodule R M := I ^ (n + 1) • (⊤ : Submodule R M)
    have hN'_eq : N' = I • N := by
      change I ^ (n + 1) • (⊤ : Submodule R M) = I • (I ^ n • (⊤ : Submodule R M))
      rw [pow_succ', mul_smul]
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
    let φ : (M ⧸ N) × (s → (R ⧸ I)) → M ⧸ N' := fun p ↦
      N'.mkQ (Quotient.out p.1 + ∑ i : s, (Quotient.out (p.2 i)) • (i : M))
    refine Finite.of_surjective φ ?_
    intro q
    induction q using Submodule.Quotient.induction_on with | _ m =>
    have hm_sub : m - Quotient.out (N.mkQ m) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      change N.mkQ m - N.mkQ (Quotient.out (N.mkQ m)) = 0; simp
    have hm_span : m - Quotient.out (N.mkQ m) ∈ Submodule.span R (s : Set M) := hs.symm ▸ hm_sub
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp hm_span
    refine ⟨(N.mkQ m, fun i ↦ Ideal.Quotient.mk I (c i.1)), ?_⟩
    dsimp only [φ]
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hsum : ∑ i : s, c i.1 • (i : M) = m - Quotient.out (N.mkQ m) := by
      rw [Finset.sum_coe_sort s (fun x ↦ c x • x)]; exact hc.2
    have hdiff : Quotient.out (N.mkQ m) +
        (∑ i : s, Quotient.out (Ideal.Quotient.mk I (c i.1)) • (i : M)) - m =
        ∑ i : s, (Quotient.out (Ideal.Quotient.mk I (c i.1)) - c i.1) • (i : M) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [hsum]; abel
    rw [hdiff, hN'_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul ?_ ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      change Ideal.Quotient.mk I (Quotient.out (Ideal.Quotient.mk I (c i.1))) -
        Ideal.Quotient.mk I (c i.1) = 0; simp
    · rw [← hs]; exact Submodule.subset_span i.2

private lemma linearMap_mem_pow_smul_top {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (n : ℕ) (f : M →ₗ[R] N)
    {z : M} (hz : z ∈ I ^ n • (⊤ : Submodule R M)) :
    f z ∈ I ^ n • (⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on hz (fun r hr _ _ ↦ ?_) (fun _ _ ha hb ↦ ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

private lemma mapQ_pow_smul_top_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (n : ℕ) (u : M →ₗ[R] M) (k : ℕ) (z : M) :
    ((I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R M)) u
        (fun _ hx ↦ linearMap_mem_pow_smul_top I n u hx))^[k]
      ((I ^ n • (⊤ : Submodule R M)).mkQ z) =
      (I ^ n • (⊤ : Submodule R M)).mkQ ((u ^ k) z) := by
  rw [mapQ_iterate, pow_apply_eq_iterate]

private lemma card_quotient_pow_smul_top_le {R M : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {m n : ℕ} (hle : m ≤ n) :
    Nat.card (M ⧸ (I ^ m • (⊤ : Submodule R M))) ≤
      Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))) := by
  have _ := finite_quotient_pow_smul_top I M m
  have _ := finite_quotient_pow_smul_top I M n
  exact Nat.card_le_card_of_surjective
    (Submodule.factorPow I M hle) (Submodule.factor_surjective _)

section AdicProjectorDef

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [Finite (R ⧸ I)]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [IsAdicComplete I M]
  (u : M →ₗ[R] M)

omit [IsAdicComplete I M] in
private lemma adic_projFamily_compat {m n : ℕ} (hle : m ≤ n) :
    Submodule.factorPow I M hle ∘ₗ
      ((I ^ n • (⊤ : Submodule R M)).mkQ ∘ₗ
        (u ^ Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M)))))) =
      ((I ^ m • (⊤ : Submodule R M)).mkQ ∘ₗ
        (u ^ Nat.factorial (Nat.card (M ⧸ (I ^ m • (⊤ : Submodule R M)))))) := by
  have _ := finite_quotient_pow_smul_top I M m
  let u_m := (I ^ m • (⊤ : Submodule R M)).mapQ (I ^ m • (⊤ : Submodule R M)) u
    (fun _ hx ↦ linearMap_mem_pow_smul_top I m u hx)
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply]
  change Submodule.factor _ ((I ^ n • (⊤ : Submodule R M)).mkQ _) = _
  rw [Submodule.factor_mk, ← mapQ_pow_smul_top_pow, ← mapQ_pow_smul_top_pow]
  exact iterate_factorial_eq_iterate_card_factorial u_m (card_quotient_pow_smul_top_le I hle) _

omit [IsAdicComplete I M] in
private lemma adic_invFamily_compat {m n : ℕ} (hle : m ≤ n) :
    Submodule.factorPow I M hle ∘ₗ
      ((I ^ n • (⊤ : Submodule R M)).mkQ ∘ₗ
        (u ^ (Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))) + 1) - 1))) =
      ((I ^ m • (⊤ : Submodule R M)).mkQ ∘ₗ
        (u ^ (Nat.factorial (Nat.card (M ⧸ (I ^ m • (⊤ : Submodule R M))) + 1) - 1))) := by
  have _ := finite_quotient_pow_smul_top I M m
  let u_m := (I ^ m • (⊤ : Submodule R M)).mapQ (I ^ m • (⊤ : Submodule R M)) u
    (fun _ hx ↦ linearMap_mem_pow_smul_top I m u hx)
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply]
  change Submodule.factor _ ((I ^ n • (⊤ : Submodule R M)).mkQ _) = _
  rw [Submodule.factor_mk, ← mapQ_pow_smul_top_pow, ← mapQ_pow_smul_top_pow]
  exact iterate_factorial_sub_one_eq_iterate_succ u_m
    (Nat.add_le_add_right (card_quotient_pow_smul_top_le I hle) 1) _

/-- **Algebraic Hida ordinary projector** $e_{\mathrm{ord}} = \varprojlim_n u^{|M / I^n M|!}$ on
any finitely generated $I$-adically complete module over a Noetherian ring with `R ⧸ I` finite. -/
noncomputable def adicOrdinaryProjector : M →ₗ[R] M :=
  IsAdicComplete.lift I
    (fun n ↦ (I ^ n • (⊤ : Submodule R M)).mkQ ∘ₗ
      (u ^ Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))))))
    (fun {_ _} hle ↦ adic_projFamily_compat I u hle)

/-- **Algebraic Hida ordinary inverse** $e_{\mathrm{ord}}^{-} =
\varprojlim_n u^{(|M / I^n M| + 1)! - 1}$. -/
noncomputable def adicOrdinaryInverse : M →ₗ[R] M :=
  IsAdicComplete.lift I
    (fun n ↦ (I ^ n • (⊤ : Submodule R M)).mkQ ∘ₗ
      (u ^ (Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))) + 1) - 1)))
    (fun {_ _} hle ↦ adic_invFamily_compat I u hle)

/-- Reduction of `adicOrdinaryProjector I u` modulo `I ^ n • ⊤`. -/
theorem mkQ_adicOrdinaryProjector (n : ℕ) (x : M) :
    (I ^ n • (⊤ : Submodule R M)).mkQ (adicOrdinaryProjector I u x) =
      (I ^ n • (⊤ : Submodule R M)).mkQ
        ((u ^ Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))))) x) := by
  rw [adicOrdinaryProjector]
  exact congrArg (fun f : M →ₗ[R] M ⧸ (I ^ n • (⊤ : Submodule R M)) ↦ f x)
    (IsAdicComplete.mkQ_comp_lift (I := I)
      (f := fun k ↦ (I ^ k • (⊤ : Submodule R M)).mkQ ∘ₗ
        (u ^ Nat.factorial (Nat.card (M ⧸ (I ^ k • (⊤ : Submodule R M))))))
      (fun {_ _} hle ↦ adic_projFamily_compat I u hle) n)

/-- Reduction of `adicOrdinaryInverse I u` modulo `I ^ n • ⊤`. -/
theorem mkQ_adicOrdinaryInverse (n : ℕ) (x : M) :
    (I ^ n • (⊤ : Submodule R M)).mkQ (adicOrdinaryInverse I u x) =
      (I ^ n • (⊤ : Submodule R M)).mkQ
        ((u ^ (Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))) + 1) - 1)) x) := by
  rw [adicOrdinaryInverse]
  exact congrArg (fun f : M →ₗ[R] M ⧸ (I ^ n • (⊤ : Submodule R M)) ↦ f x)
    (IsAdicComplete.mkQ_comp_lift (I := I)
      (f := fun k ↦ (I ^ k • (⊤ : Submodule R M)).mkQ ∘ₗ
        (u ^ (Nat.factorial (Nat.card (M ⧸ (I ^ k • (⊤ : Submodule R M))) + 1) - 1)))
      (fun {_ _} hle ↦ adic_invFamily_compat I u hle) n)

omit [IsNoetherianRing R] [Finite (R ⧸ I)] [Module.Finite R M] in
private lemma adic_eq_of_forall_mkQ_eq {x y : M}
    (h : ∀ n : ℕ, (I ^ n • (⊤ : Submodule R M)).mkQ x = (I ^ n • (⊤ : Submodule R M)).mkQ y) :
    x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot R, ← (inferInstance : IsHausdorff I M).iInf_pow_smul,
    Submodule.mem_iInf]
  intro n
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h n, sub_self]

/-- Idempotence of `adicOrdinaryProjector I u`. -/
@[simp]
theorem adicOrdinaryProjector_comp_self :
    (adicOrdinaryProjector I u).comp (adicOrdinaryProjector I u) = adicOrdinaryProjector I u := by
  ext x; refine adic_eq_of_forall_mkQ_eq I fun n ↦ ?_
  have _ := finite_quotient_pow_smul_top I M n; simp only [LinearMap.comp_apply]
  rw [mkQ_adicOrdinaryProjector, mkQ_adicOrdinaryProjector, ← mapQ_pow_smul_top_pow,
    ← mapQ_pow_smul_top_pow, mkQ_adicOrdinaryProjector, ← mapQ_pow_smul_top_pow,
    iterate_factorial_idem]

@[simp]
theorem adicOrdinaryProjector_apply_adicOrdinaryProjector (x : M) :
    adicOrdinaryProjector I u (adicOrdinaryProjector I u x) = adicOrdinaryProjector I u x :=
  congrArg (fun f : M →ₗ[R] M ↦ f x) (adicOrdinaryProjector_comp_self I u)

/-- $e_{\mathrm{ord}} \circ e_{\mathrm{ord}}^{-} = e_{\mathrm{ord}}^{-}$ in the $I$-adically
complete setting. -/
theorem adicOrdinaryProjector_comp_adicOrdinaryInverse :
    (adicOrdinaryProjector I u).comp (adicOrdinaryInverse I u) = adicOrdinaryInverse I u := by
  ext x; refine adic_eq_of_forall_mkQ_eq I fun n ↦ ?_
  have _ := finite_quotient_pow_smul_top I M n; simp only [LinearMap.comp_apply]
  rw [mkQ_adicOrdinaryProjector, mkQ_adicOrdinaryInverse, ← mapQ_pow_smul_top_pow,
    ← mapQ_pow_smul_top_pow, mkQ_adicOrdinaryInverse, ← mapQ_pow_smul_top_pow,
    iterate_factorial_apply_factorial_sub_one]

/-- $u \circ e_{\mathrm{ord}}^{-} = e_{\mathrm{ord}}$ in the $I$-adically complete setting. -/
theorem u_comp_adicOrdinaryInverse_eq :
    u.comp (adicOrdinaryInverse I u) = adicOrdinaryProjector I u := by
  ext x; refine adic_eq_of_forall_mkQ_eq I fun n ↦ ?_
  have _ := finite_quotient_pow_smul_top I M n
  let u_n := (I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R M)) u
    (fun _ hx ↦ linearMap_mem_pow_smul_top I n u hx)
  simp only [LinearMap.comp_apply]
  change u_n ((I ^ n • (⊤ : Submodule R M)).mkQ (adicOrdinaryInverse I u x)) = _
  rw [mkQ_adicOrdinaryInverse, ← mapQ_pow_smul_top_pow,
    iterate_succ_factorial_sub_one (u_n : _ → _),
    iterate_factorial_eq_iterate_card_factorial u_n (Nat.le_succ _), mapQ_pow_smul_top_pow,
    ← mkQ_adicOrdinaryProjector]

/-- $e_{\mathrm{ord}}^{-} \circ u = e_{\mathrm{ord}}$ in the $I$-adically complete setting. -/
theorem adicOrdinaryInverse_comp_u_eq :
    (adicOrdinaryInverse I u).comp u = adicOrdinaryProjector I u := by
  ext x; refine adic_eq_of_forall_mkQ_eq I fun n ↦ ?_
  have _ := finite_quotient_pow_smul_top I M n
  let u_n := (I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R M)) u
    (fun _ hx ↦ linearMap_mem_pow_smul_top I n u hx)
  simp only [LinearMap.comp_apply]
  rw [mkQ_adicOrdinaryInverse, ← mapQ_pow_smul_top_pow,
    show (I ^ n • (⊤ : Submodule R M)).mkQ (u x) = u_n ((I ^ n • (⊤ : Submodule R M)).mkQ x)
      from rfl,
    iterate_factorial_sub_one_apply (u_n : _ → _),
    iterate_factorial_eq_iterate_card_factorial u_n (Nat.le_succ _),
    mapQ_pow_smul_top_pow, ← mkQ_adicOrdinaryProjector]

/-- Commutativity / functoriality of `adicOrdinaryProjector` under any intertwining linear map
`f : M →ₗ[R] N`. -/
theorem comp_adicOrdinaryProjector_of_semiconj {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [IsAdicComplete I N] (u₂ : N →ₗ[R] N) (f : M →ₗ[R] N)
    (hf : f.comp u = u₂.comp f) :
    f.comp (adicOrdinaryProjector I u) = (adicOrdinaryProjector I u₂).comp f := by
  ext x; refine adic_eq_of_forall_mkQ_eq I fun n ↦ ?_
  have _ := finite_quotient_pow_smul_top I M n
  have _ := finite_quotient_pow_smul_top I N n
  let K := max (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))))
    (Nat.card (N ⧸ (I ^ n • (⊤ : Submodule R N))))
  let u_n := (I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R M)) u
    (fun _ hx ↦ linearMap_mem_pow_smul_top I n u hx)
  let u₂_n := (I ^ n • (⊤ : Submodule R N)).mapQ (I ^ n • (⊤ : Submodule R N)) u₂
    (fun _ hx ↦ linearMap_mem_pow_smul_top I n u₂ hx)
  let f_n := (I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R N)) f
    (fun _ hx ↦ linearMap_mem_pow_smul_top I n f hx)
  have hpow : ∀ k : ℕ, f ((u ^ k) x) = (u₂ ^ k) (f x) := fun k ↦ by
    rw [pow_apply_eq_iterate, pow_apply_eq_iterate, iterate_semiconj_linear u u₂ f hf]
  simp only [LinearMap.comp_apply]
  change f_n ((I ^ n • (⊤ : Submodule R M)).mkQ (adicOrdinaryProjector I u x)) = _
  rw [mkQ_adicOrdinaryProjector, ← mapQ_pow_smul_top_pow,
    ← iterate_factorial_eq_iterate_card_factorial u_n (le_max_left _ _), mapQ_pow_smul_top_pow]
  change (I ^ n • (⊤ : Submodule R N)).mkQ (f ((u ^ Nat.factorial K) x)) = _
  rw [hpow, ← mapQ_pow_smul_top_pow, iterate_factorial_eq_iterate_card_factorial u₂_n
    (le_max_right _ _), mapQ_pow_smul_top_pow, ← mkQ_adicOrdinaryProjector]

/-- Any `R`-linear endomorphism `t : M →ₗ[R] M` commuting with `u` commutes with
`adicOrdinaryProjector I u`. -/
theorem comp_adicOrdinaryProjector_comm (t : M →ₗ[R] M) (ht : t.comp u = u.comp t) :
    t.comp (adicOrdinaryProjector I u) = (adicOrdinaryProjector I u).comp t :=
  comp_adicOrdinaryProjector_of_semiconj I u u t ht

/-- Pointwise commutation of `t` with `adicOrdinaryProjector I u`. -/
theorem apply_adicOrdinaryProjector_comm (t : M →ₗ[R] M) (ht : t.comp u = u.comp t) (x : M) :
    t (adicOrdinaryProjector I u x) = adicOrdinaryProjector I u (t x) :=
  congrArg (fun g : M →ₗ[R] M ↦ g x) (comp_adicOrdinaryProjector_comm I u t ht)

/-- **Algebraic ordinary submodule** $M^{\mathrm{ord}} = \mathrm{range}(e_{\mathrm{ord}})$. -/
noncomputable def adicOrdinarySubmodule : Submodule R M :=
  LinearMap.range (adicOrdinaryProjector I u)

/-- Definitional unfolding of `adicOrdinarySubmodule`. -/
theorem adicOrdinarySubmodule_def :
    adicOrdinarySubmodule I u = LinearMap.range (adicOrdinaryProjector I u) := by
  rw [adicOrdinarySubmodule]

@[simp]
theorem mem_adicOrdinarySubmodule_iff {x : M} :
    x ∈ adicOrdinarySubmodule I u ↔ adicOrdinaryProjector I u x = x := by
  rw [adicOrdinarySubmodule]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ adicOrdinaryProjector_apply_adicOrdinaryProjector I u y,
    fun hx ↦ ⟨x, hx⟩⟩

/-- Any endomorphism `t` commuting with `u` preserves `adicOrdinarySubmodule I u`. -/
theorem map_mem_adicOrdinarySubmodule {t : M →ₗ[R] M} (ht : t.comp u = u.comp t) {x : M}
    (hx : x ∈ adicOrdinarySubmodule I u) : t x ∈ adicOrdinarySubmodule I u := by
  rw [mem_adicOrdinarySubmodule_iff] at hx ⊢
  rw [← apply_adicOrdinaryProjector_comm I u t ht, hx]

/-- Over a Noetherian ring `R`, `adicOrdinarySubmodule I u` is finitely generated. -/
theorem moduleFinite_adicOrdinarySubmodule :
    Module.Finite R (adicOrdinarySubmodule I u) :=
  inferInstance

/-- If `M` is `R`-torsion-free, so is `adicOrdinarySubmodule I u`. -/
theorem isTorsionFree_adicOrdinarySubmodule [Module.IsTorsionFree R M] :
    Module.IsTorsionFree R (adicOrdinarySubmodule I u) :=
  inferInstance

/-- Direct sum decomposition $M = M^{\mathrm{ord}} \oplus \ker(e_{\mathrm{ord}})$ for
`adicOrdinaryProjector`. -/
theorem isCompl_adicOrdinarySubmodule_ker :
    IsCompl (adicOrdinarySubmodule I u) (LinearMap.ker (adicOrdinaryProjector I u)) :=
  (⟨fun x ↦ ⟨x, rfl⟩, fun _ hx ↦ (mem_adicOrdinarySubmodule_iff I u).mp hx⟩ :
    LinearMap.IsProj (adicOrdinarySubmodule I u) (adicOrdinaryProjector I u)).isCompl

/-- **Uniform $I$-adic nilpotency on $\ker(e_{\mathrm{ord}})$**: for every $n \in \mathbb{N}$ and
every $m \ge |M / I^n M|!$, $(u^m)(\ker(e_{\mathrm{ord}})) \subseteq I^n M$. -/
theorem forall_pow_mem_pow_smul_top_of_mem_ker (n : ℕ) :
    ∀ x ∈ LinearMap.ker (adicOrdinaryProjector I u),
      ∀ m : ℕ, Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M)))) ≤ m →
        (u ^ m) x ∈ I ^ n • (⊤ : Submodule R M) := by
  have _ := finite_quotient_pow_smul_top I M n
  intro x hx m hm
  rw [LinearMap.mem_ker] at hx
  have hmk : (I ^ n • (⊤ : Submodule R M)).mkQ
      ((u ^ Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M))))) x) = 0 := by
    rw [← mkQ_adicOrdinaryProjector, hx, map_zero]
  let u_n := (I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R M)) u
    (fun _ hz ↦ linearMap_mem_pow_smul_top I n u hz)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← mapQ_pow_smul_top_pow]
  change (u_n : _ → _)^[m] ((I ^ n • (⊤ : Submodule R M)).mkQ x) = 0
  rw [← pow_apply_eq_iterate u_n]
  have hzero : (u_n ^ Nat.factorial (Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M)))))
      ((I ^ n • (⊤ : Submodule R M)).mkQ x) = 0 := by
    rw [pow_apply_eq_iterate, mapQ_pow_smul_top_pow]; exact hmk
  exact linearMap_pow_eq_zero_of_pow_factorial_eq_zero hzero hm

/-- **Invertibility of $u$ on $M^{\mathrm{ord}}$** in the $I$-adically complete setting. -/
noncomputable def adicOrdinaryLinearEquiv :
    adicOrdinarySubmodule I u ≃ₗ[R] adicOrdinarySubmodule I u :=
  { toFun := fun x ↦ ⟨u x, (mem_adicOrdinarySubmodule_iff I u).mpr (by
      have h1 : u (adicOrdinaryProjector I u x.1) = adicOrdinaryProjector I u (u x.1) :=
        congrArg (fun g : M →ₗ[R] M ↦ g x.1) (comp_adicOrdinaryProjector_of_semiconj I u u u rfl)
      rw [← h1, (mem_adicOrdinarySubmodule_iff I u).mp x.2])⟩
    invFun := fun x ↦ ⟨adicOrdinaryInverse I u x, (mem_adicOrdinarySubmodule_iff I u).mpr
      (congrArg (fun g : M →ₗ[R] M ↦ g x.1)
        (adicOrdinaryProjector_comp_adicOrdinaryInverse I u))⟩
    map_add' := fun x y ↦ Subtype.ext (map_add u x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (map_smul u r x.1)
    left_inv := fun x ↦ Subtype.ext (by
      have h := congrArg (fun g : M →ₗ[R] M ↦ g x.1) (adicOrdinaryInverse_comp_u_eq I u)
      simpa [(mem_adicOrdinarySubmodule_iff I u).mp x.2] using h)
    right_inv := fun x ↦ Subtype.ext (by
      have h := congrArg (fun g : M →ₗ[R] M ↦ g x.1) (u_comp_adicOrdinaryInverse_eq I u)
      simpa [(mem_adicOrdinarySubmodule_iff I u).mp x.2] using h) }

@[simp]
theorem adicOrdinaryLinearEquiv_apply (x : adicOrdinarySubmodule I u) :
    ((adicOrdinaryLinearEquiv I u x : adicOrdinarySubmodule I u) : M) = u x.1 := by
  rw [adicOrdinaryLinearEquiv]; rfl

@[simp]
theorem adicOrdinaryLinearEquiv_symm_apply (x : adicOrdinarySubmodule I u) :
    (((adicOrdinaryLinearEquiv I u).symm x : adicOrdinarySubmodule I u) : M) =
      adicOrdinaryInverse I u x.1 := by
  rw [adicOrdinaryLinearEquiv]; rfl

/-- Functorial induced map on $I$-adic ordinary submodules. -/
noncomputable def adicOrdinaryMap {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [IsAdicComplete I N] (u₂ : N →ₗ[R] N) (f : M →ₗ[R] N) (hf : f.comp u = u₂.comp f) :
    adicOrdinarySubmodule I u →ₗ[R] adicOrdinarySubmodule I u₂ :=
  (f.comp (adicOrdinarySubmodule I u).subtype).codRestrict (adicOrdinarySubmodule I u₂)
    fun x ↦ by
      rw [mem_adicOrdinarySubmodule_iff]
      have hcomm : f (adicOrdinaryProjector I u x.1) = adicOrdinaryProjector I u₂ (f x.1) :=
        congrArg (fun g : M →ₗ[R] N ↦ g x.1)
          (comp_adicOrdinaryProjector_of_semiconj I u u₂ f hf)
      change adicOrdinaryProjector I u₂ (f x.1) = f x.1
      rw [← hcomm, (mem_adicOrdinarySubmodule_iff I u).mp x.2]

@[simp]
theorem adicOrdinaryMap_apply {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [IsAdicComplete I N] (u₂ : N →ₗ[R] N) (f : M →ₗ[R] N) (hf : f.comp u = u₂.comp f)
    (x : adicOrdinarySubmodule I u) :
    ((adicOrdinaryMap I u u₂ f hf x : adicOrdinarySubmodule I u₂) : N) = f x.1 := by
  rw [adicOrdinaryMap]; rfl

/-- Exactness of `adicOrdinaryMap`: preserves injectivity, surjectivity, and middle exactness. -/
theorem adicOrdinaryMap_exact {N P : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [IsAdicComplete I N] [AddCommGroup P] [Module R P] [Module.Finite R P] [IsAdicComplete I P]
    (u₂ : N →ₗ[R] N) (u₃ : P →ₗ[R] P) (f : M →ₗ[R] N) (hf : f.comp u = u₂.comp f)
    (g : N →ₗ[R] P) (hg : g.comp u₂ = u₃.comp g) (hex : Function.Exact f g)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g) :
    Function.Injective (adicOrdinaryMap I u u₂ f hf) ∧
      Function.Surjective (adicOrdinaryMap I u₂ u₃ g hg) ∧
      Function.Exact (adicOrdinaryMap I u u₂ f hf) (adicOrdinaryMap I u₂ u₃ g hg) := by
  refine ⟨fun _ _ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)), ?_, ?_⟩
  · intro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨adicOrdinaryProjector I u₂ x, (mem_adicOrdinarySubmodule_iff I u₂).mpr
      (adicOrdinaryProjector_apply_adicOrdinaryProjector I u₂ x)⟩, Subtype.ext ?_⟩
    have hcomm := congrArg (fun h : N →ₗ[R] P ↦ h x)
      (comp_adicOrdinaryProjector_of_semiconj I u₂ u₃ g hg)
    exact hcomm.trans ((mem_adicOrdinarySubmodule_iff I u₃).mp hy)
  · intro ⟨z, hz⟩
    simp only [Set.mem_range, Subtype.ext_iff, adicOrdinaryMap_apply]
    constructor
    · intro hgz
      obtain ⟨w, hw⟩ := (hex z).mp hgz
      have hord_w : adicOrdinaryProjector I u w = w := by
        apply hinj
        have hcomm : f (adicOrdinaryProjector I u w) = adicOrdinaryProjector I u₂ (f w) :=
          congrArg (fun h : M →ₗ[R] N ↦ h w)
            (comp_adicOrdinaryProjector_of_semiconj I u u₂ f hf)
        rw [hcomm, hw, (mem_adicOrdinarySubmodule_iff I u₂).mp hz]
      exact ⟨⟨w, (mem_adicOrdinarySubmodule_iff I u).mpr hord_w⟩, hw⟩
    · rintro ⟨⟨x, _⟩, rfl⟩
      exact hex.apply_apply_eq_zero x

/-- Compatibility bridge: on a uniform complete Hausdorff module with closed `I ^ n • ⊤`
submodules, `adicOrdinaryProjector` coincides with `hidaOrdinaryProjector`. -/
theorem adicOrdinaryProjector_eq_hidaOrdinaryProjector [UniformSpace M] [IsUniformAddGroup M]
    [T2Space M] [CompleteSpace M] [ContinuousConstSMul R M] (u : M →L[R] M)
    [IsProfinitelyLocallyFinite R (u : M →ₗ[R] M)]
    (hclosed : ∀ n : ℕ, IsClosed ((I ^ n • (⊤ : Submodule R M) : Submodule R M) : Set M)) :
    adicOrdinaryProjector I (u : M →ₗ[R] M) = (hidaOrdinaryProjector R u : M →ₗ[R] M) := by
  ext x
  refine adic_eq_of_forall_mkQ_eq I fun n ↦ ?_
  rw [mkQ_adicOrdinaryProjector]
  have _ := finite_quotient_pow_smul_top I M n
  set c := Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M)))
  let u_n := (I ^ n • (⊤ : Submodule R M)).mapQ (I ^ n • (⊤ : Submodule R M)) (u : M →ₗ[R] M)
    (fun _ hx ↦ linearMap_mem_pow_smul_top I n (u : M →ₗ[R] M) hx)
  have hmem : (u : M → M)^[Nat.factorial c] x - hidaOrdinaryProjector R u x ∈
      (I ^ n • (⊤ : Submodule R M)) := by
    refine (hclosed n).mem_of_tendsto
      (tendsto_const_nhds.sub (tendsto_iterate_factorial_hidaOrdinaryProjector R u x)) ?_
    filter_upwards [Filter.eventually_ge_atTop c] with k hk
    change (u : M → M)^[Nat.factorial c] x - (u : M → M)^[Nat.factorial k] x ∈
      (I ^ n • (⊤ : Submodule R M))
    have hcoe : (u : M → M) = ((u : M →ₗ[R] M) : M → M) := rfl
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hcoe,
      ← pow_apply_eq_iterate (u : M →ₗ[R] M), ← pow_apply_eq_iterate (u : M →ₗ[R] M),
      ← mapQ_pow_smul_top_pow, ← mapQ_pow_smul_top_pow,
      iterate_factorial_eq_iterate_card_factorial u_n hk, sub_self]
  rw [pow_apply_eq_iterate (u : M →ₗ[R] M), Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact hmem

end AdicProjectorDef

end AdicCompleteProjector

/-! ### 4. Concrete witness on `ℤ_[p] × ℤ_[p]` -/

section ConcreteWitness

/-- Endomorphism $u(x, y) = (x, p y)$ on $\mathbb{Z}_p \times \mathbb{Z}_p$. -/
noncomputable def padicProdEnd (p : ℕ) [Fact p.Prime] :
    (ℤ_[p] × ℤ_[p]) →L[ℤ_[p]] (ℤ_[p] × ℤ_[p]) :=
  (ContinuousLinearMap.id ℤ_[p] ℤ_[p]).prodMap
    ((p : ℤ_[p]) • ContinuousLinearMap.id ℤ_[p] ℤ_[p])

/-- Definitional unfolding of `padicProdEnd`. -/
theorem padicProdEnd_def (p : ℕ) [Fact p.Prime] :
    padicProdEnd p = (ContinuousLinearMap.id ℤ_[p] ℤ_[p]).prodMap
      ((p : ℤ_[p]) • ContinuousLinearMap.id ℤ_[p] ℤ_[p]) := by rw [padicProdEnd]

@[simp, grind =]
theorem padicProdEnd_apply (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    padicProdEnd p (x, y) = (x, (p : ℤ_[p]) * y) := by rw [padicProdEnd]; rfl

private lemma isProfinitelyLocallyFinite_padicInt_smul (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    IsProfinitelyLocallyFinite ℤ_[p] (a • LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) := by
  refine ⟨⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩
  · rw [Metric.mem_nhds_iff] at hs
    rcases hs with ⟨ε, hε, hball⟩
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    let V : Submodule ℤ_[p] ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
    refine ⟨V, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hV_eq : (V : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
        ext x
        simpa [V, Metric.mem_closedBall, dist_zero_right] using
          (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
      rw [hV_eq]
      exact IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p])
        (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _).ne'
    · exact Finite.of_equiv _ (PadicInt.quotientSpanPowEquivZMod n).toEquiv.symm
    · exact fun x hx ↦ V.smul_mem a hx
    · intro x hx
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr hx) hn
  · rintro ⟨V, ⟨hVo, _, _⟩, hVs⟩
    exact Filter.mem_of_superset (hVo.mem_nhds V.zero_mem) hVs

/-- `padicProdEnd p` is profinitely locally finite on `ℤ_[p] × ℤ_[p]`. -/
instance isProfinitelyLocallyFinite_padicProdEnd (p : ℕ) [Fact p.Prime] :
    IsProfinitelyLocallyFinite ℤ_[p]
      (padicProdEnd p : (ℤ_[p] × ℤ_[p]) →ₗ[ℤ_[p]] (ℤ_[p] × ℤ_[p])) := by
  have hcoe : (padicProdEnd p : (ℤ_[p] × ℤ_[p]) →ₗ[ℤ_[p]] (ℤ_[p] × ℤ_[p])) =
      ((1 : ℤ_[p]) • (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])).prodMap
        ((p : ℤ_[p]) • (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) :=
    LinearMap.ext fun ⟨x, y⟩ ↦
      Prod.ext (by simp [padicProdEnd_apply]) (by simp [padicProdEnd_apply])
  rw [hcoe]
  exact isProfinitelyLocallyFinite_prod _ _
    (h₁ := isProfinitelyLocallyFinite_padicInt_smul p 1)
    (h₂ := isProfinitelyLocallyFinite_padicInt_smul p (p : ℤ_[p]))

/-- Explicit formula for Hida's ordinary projector on `padicProdEnd p`:
$e_{\mathrm{ord}}(x, y) = (x, 0)$. -/
theorem hidaOrdinaryProjector_padicProdEnd (p : ℕ) [Fact p.Prime] (x y : ℤ_[p]) :
    hidaOrdinaryProjector ℤ_[p] (padicProdEnd p) (x, y) = (x, 0) := by
  have hiter : ∀ k : ℕ, ((padicProdEnd p : (ℤ_[p] × ℤ_[p]) → (ℤ_[p] × ℤ_[p]))^[k]) (x, y) =
      (x, (p : ℤ_[p]) ^ k * y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext <;> simp [padicProdEnd_apply, pow_succ', mul_assoc]
  have htend_p : Tendsto (fun n : ℕ ↦ (p : ℤ_[p]) ^ Nat.factorial n * y) atTop (𝓝 0) := by
    have hnorm_lt : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
    have hfac_atTop : Tendsto Nat.factorial atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (Nat.self_le_factorial n)⟩
    simpa [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_lt).comp hfac_atTop).mul_const y
  have htend : Tendsto (fun n : ℕ ↦
      ((padicProdEnd p : (ℤ_[p] × ℤ_[p]) → (ℤ_[p] × ℤ_[p]))^[Nat.factorial n]) (x, y))
      atTop (𝓝 (x, 0)) := by
    simp only [hiter]; exact Filter.Tendsto.prodMk_nhds tendsto_const_nhds htend_p
  exact tendsto_nhds_unique
    (tendsto_iterate_factorial_hidaOrdinaryProjector ℤ_[p] (padicProdEnd p) (x, y)) htend

/-- **Non-vacuity and nontrivial summands witness** for `padicProdEnd p`: both the ordinary
summand `M^ord` and the topologically nilpotent summand `ker(e_ord)` are nontrivial. -/
theorem padicProdEnd_ordinary_and_ker_nontrivial (p : ℕ) [Fact p.Prime] :
    ((1, 0) : ℤ_[p] × ℤ_[p]) ≠ 0 ∧
      ((1, 0) : ℤ_[p] × ℤ_[p]) ∈ ordinarySubmodule ℤ_[p] (padicProdEnd p) ∧
      ((0, 1) : ℤ_[p] × ℤ_[p]) ≠ 0 ∧
      ((0, 1) : ℤ_[p] × ℤ_[p]) ∈
        (hidaOrdinaryProjector ℤ_[p] (padicProdEnd p) :
          (ℤ_[p] × ℤ_[p]) →ₗ[ℤ_[p]] (ℤ_[p] × ℤ_[p])).ker ∧
      Tendsto (fun k : ℕ ↦
        ((padicProdEnd p : (ℤ_[p] × ℤ_[p]) → (ℤ_[p] × ℤ_[p]))^[k]) (0, 1)) atTop (𝓝 0) := by
  refine ⟨by simp, (mem_ordinarySubmodule_iff ℤ_[p] (padicProdEnd p)).mpr
    (hidaOrdinaryProjector_padicProdEnd p 1 0), by simp, ?_, ?_⟩
  · rw [LinearMap.mem_ker]; exact hidaOrdinaryProjector_padicProdEnd p 0 1
  · exact tendsto_iterate_zero_of_mem_ker ℤ_[p] (padicProdEnd p)
      (LinearMap.mem_ker.mpr (hidaOrdinaryProjector_padicProdEnd p 0 1))

end ConcreteWitness

end HidaOrdinary
