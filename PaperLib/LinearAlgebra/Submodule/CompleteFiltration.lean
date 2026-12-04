/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Uniqueness of Limits, Products, Equivalences, and Closed Submodules for Complete Filtrations

Extending `TauCeti.IsCompleteFiltration` from `TauCeti.LinearAlgebra.Submodule.CompleteFiltration`,
this module establishes uniqueness and linearity of Cauchy limits in separated filtrations,
completeness of bounded-length (stationary) filtrations, invariance of complete separated
filtrations under linear equivalences, closure under binary and indexed products, and the
characterization of submodules whose induced trace filtration is complete as the filtration-closed
submodules (`⨅ n, (S ⊔ F n) ≤ S`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Submodule.IsFiltrationClosed`: predicate characterizing submodules `S` closed in the
  filtration topology defined by `F` (`∀ x, (∀ n, x ∈ S ⊔ F n) → x ∈ S`).
- `PaperLib.IsCompleteFiltration.limit`: canonical limit of a Cauchy sequence `x` with
  `∀ n, x (n + 1) - x n ∈ F n` in a complete separated filtration.

## Main results

- `PaperLib.Submodule.eq_of_forall_sub_mem_of_iInf_eq_bot`: uniqueness of limits when
  `⨅ n, F n = ⊥`.
- `PaperLib.IsCompleteFiltration.existsUnique_limit`, `PaperLib.IsCompleteFiltration.limit_sub_mem`,
  `PaperLib.IsCompleteFiltration.eq_limit_iff`: unique existence and characterization of limits.
- `PaperLib.Submodule.forall_sub_mem_add`, `PaperLib.Submodule.forall_sub_mem_neg`,
  `PaperLib.Submodule.forall_sub_mem_sub`, `PaperLib.Submodule.forall_sub_mem_smul`,
  `PaperLib.Submodule.forall_sub_mem_map`: closure of Cauchy sequences under module operations and
  linear maps.
- `PaperLib.IsCompleteFiltration.limit_const`, `PaperLib.IsCompleteFiltration.limit_add`,
  `PaperLib.IsCompleteFiltration.limit_neg`, `PaperLib.IsCompleteFiltration.limit_sub`,
  `PaperLib.IsCompleteFiltration.limit_smul`: linearity of canonical filtration limits.
- `PaperLib.IsCompleteFiltration.isCompleteFiltration_of_eq_bot`: descending filtrations reaching
  `⊥` at a finite index are complete and separated.
- `PaperLib.IsCompleteFiltration.isCompleteFiltration_map_equiv_iff`,
  `PaperLib.IsCompleteFiltration.isCompleteFiltration_comap_equiv_iff`: invariance under
  `M ≃ₗ[R] N`.
- `PaperLib.IsCompleteFiltration.isCompleteFiltration_prod_iff`,
  `PaperLib.IsCompleteFiltration.pi`: binary product characterization and indexed products.
- `PaperLib.IsCompleteFiltration.isCompleteFiltration_submoduleOf_iff`: the trace filtration on `S`
  is complete and separated if and only if `PaperLib.Submodule.IsFiltrationClosed S F`.
- `PaperLib.Submodule.isFiltrationClosed_of_isCompl`,
  `PaperLib.IsCompleteFiltration.submoduleOf_of_isCompl`: direct summands admitting a compatible
  complement are filtration-closed and complete in the trace filtration.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley, Ch. 10 (Completions), MR242802.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 8 (Completions), doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. III, §2, nos. 1--6 (Filtered groups and modules, completions), ISBN 3-540-19371-5.

## Tags

complete filtration, separated filtration, filtration-closed submodule, trace filtration
-/

public section

namespace PaperLib

namespace Submodule

open _root_.Submodule (mem_iInf mem_bot mem_sup prod_sup_prod)

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A submodule `S` of `M` is closed with respect to a filtration `F : ℕ → Submodule R M` when
every element lying in `S ⊔ F n` for all `n` already belongs to `S`. -/
def IsFiltrationClosed (S : _root_.Submodule R M) (F : ℕ → _root_.Submodule R M) : Prop :=
  ∀ ⦃x : M⦄, (∀ n, x ∈ S ⊔ F n) → x ∈ S

/-- Characterization of `PaperLib.Submodule.IsFiltrationClosed` by membership in `S ⊔ F n`. -/
theorem isFiltrationClosed_iff {S : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M} :
    IsFiltrationClosed S F ↔ ∀ ⦃x : M⦄, (∀ n, x ∈ S ⊔ F n) → x ∈ S :=
  Iff.rfl

/-- An element lying in `S ⊔ F n` for all `n` belongs to an `F`-closed submodule `S`. -/
theorem IsFiltrationClosed.mem_of_forall_mem_sup {S : _root_.Submodule R M}
    {F : ℕ → _root_.Submodule R M} (hS : IsFiltrationClosed S F) {x : M}
    (hx : ∀ n, x ∈ S ⊔ F n) : x ∈ S :=
  hS hx

/-- A submodule `S` is `F`-closed if and only if `⨅ n, S ⊔ F n ≤ S`. -/
@[grind =]
theorem isFiltrationClosed_iff_iInf_le {S : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M} :
    IsFiltrationClosed S F ↔ (⨅ n, S ⊔ F n) ≤ S :=
  ⟨fun h _ hx ↦ h ((mem_iInf _).mp hx), fun h _ hx ↦ h ((mem_iInf _).mpr hx)⟩

/-- A submodule `S` is `F`-closed if and only if `⨅ n, S ⊔ F n = S`. -/
theorem isFiltrationClosed_iff_iInf_eq {S : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M} :
    IsFiltrationClosed S F ↔ (⨅ n, S ⊔ F n) = S := by
  rw [isFiltrationClosed_iff_iInf_le]
  exact ⟨fun h ↦ le_antisymm h (le_iInf fun _ ↦ le_sup_left), fun h ↦ h.le⟩

/-- If `S` is `F`-closed, then `⨅ n, S ⊔ F n ≤ S`. -/
theorem IsFiltrationClosed.iInf_sup_le {S : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M}
    (hS : IsFiltrationClosed S F) : (⨅ n, S ⊔ F n) ≤ S :=
  isFiltrationClosed_iff_iInf_le.mp hS

/-- If `S` is `F`-closed, then `⨅ n, S ⊔ F n = S`. -/
theorem IsFiltrationClosed.iInf_sup_eq {S : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M}
    (hS : IsFiltrationClosed S F) : (⨅ n, S ⊔ F n) = S :=
  isFiltrationClosed_iff_iInf_eq.mp hS

/-- The top submodule `⊤` is filtration-closed with respect to any filtration `F`. -/
@[simp]
theorem isFiltrationClosed_top (F : ℕ → _root_.Submodule R M) :
    IsFiltrationClosed (⊤ : _root_.Submodule R M) F :=
  fun _ _ ↦ trivial

/-- The intersection of two filtration-closed submodules is filtration-closed. -/
theorem IsFiltrationClosed.inf {S₁ S₂ : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M}
    (h₁ : IsFiltrationClosed S₁ F) (h₂ : IsFiltrationClosed S₂ F) :
    IsFiltrationClosed (S₁ ⊓ S₂) F :=
  fun _ hx ↦
    ⟨h₁ fun n ↦ sup_le_sup_right inf_le_left (F n) (hx n),
      h₂ fun n ↦ sup_le_sup_right inf_le_right (F n) (hx n)⟩

/-- An arbitrary infimum of filtration-closed submodules is filtration-closed. -/
theorem isFiltrationClosed_iInf {ι : Sort*} {S : ι → _root_.Submodule R M}
    {F : ℕ → _root_.Submodule R M} (hS : ∀ i, IsFiltrationClosed (S i) F) :
    IsFiltrationClosed (⨅ i, S i) F :=
  fun _ hx ↦ (mem_iInf S).mpr fun i ↦ hS i fun n ↦ sup_le_sup_right (iInf_le S i) (F n) (hx n)

/-- A submodule closed with respect to a coarser filtration `F₂` is also closed with respect to any
finer filtration `F₁ ≤ F₂`. -/
theorem IsFiltrationClosed.of_filtration_le {S : _root_.Submodule R M}
    {F₁ F₂ : ℕ → _root_.Submodule R M} (hS : IsFiltrationClosed S F₂)
    (hle : ∀ n, F₁ n ≤ F₂ n) : IsFiltrationClosed S F₁ :=
  fun _ hx ↦ hS fun n ↦ sup_le_sup_left (hle n) S (hx n)

/-- Any submodule `S` containing some term `F N₀` is filtration-closed with respect to `F`. -/
theorem isFiltrationClosed_of_le {S : _root_.Submodule R M} {F : ℕ → _root_.Submodule R M}
    {N₀ : ℕ} (hle : F N₀ ≤ S) : IsFiltrationClosed S F :=
  fun _ hx ↦ (sup_eq_left.mpr hle) ▸ hx N₀

/-- The zero submodule is filtration-closed with respect to `F` if and only if `⨅ n, F n = ⊥`. -/
theorem isFiltrationClosed_bot_iff_iInf_eq_bot {F : ℕ → _root_.Submodule R M} :
    IsFiltrationClosed (⊥ : _root_.Submodule R M) F ↔ (⨅ n, F n) = ⊥ := by
  simp only [isFiltrationClosed_iff_iInf_eq, bot_sup_eq]

/-- Mapping along a linear equivalence preserves and reflects filtration-closedness. -/
@[simp]
theorem isFiltrationClosed_map_equiv_iff (S : _root_.Submodule R M) (F : ℕ → _root_.Submodule R M)
    (e : M ≃ₗ[R] N) :
    IsFiltrationClosed (S.map (e : M →ₗ[R] N)) (fun n ↦ (F n).map (e : M →ₗ[R] N)) ↔
      IsFiltrationClosed S F := by
  constructor
  · intro h x hx
    have hex : e x ∈ S.map (e : M →ₗ[R] N) := h fun n ↦ by
      rw [← _root_.Submodule.map_sup]
      exact ⟨x, hx n, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := hex
    exact e.injective hyeq ▸ hy
  · intro h y hy
    have hsymm : e.symm y ∈ S := h fun n ↦ by
      have hmem : y ∈ (S ⊔ F n).map (e : M →ₗ[R] N) := by
        simpa only [_root_.Submodule.map_sup] using hy n
      obtain ⟨x, hx, rfl⟩ := hmem
      simpa using hx
    exact ⟨e.symm y, hsymm, e.apply_symm_apply y⟩

/-- Pulling back along a linear equivalence preserves and reflects filtration-closedness. -/
@[simp]
theorem isFiltrationClosed_comap_equiv_iff (S : _root_.Submodule R N)
    (F : ℕ → _root_.Submodule R N) (e : M ≃ₗ[R] N) :
    IsFiltrationClosed (S.comap (e : M →ₗ[R] N)) (fun n ↦ (F n).comap (e : M →ₗ[R] N)) ↔
      IsFiltrationClosed S F := by
  simp only [_root_.Submodule.comap_equiv_eq_map_symm, isFiltrationClosed_map_equiv_iff]

/-- A product submodule `S.prod T` is closed for the product filtration `(F n).prod (G n)` if and
only if `S` is `F`-closed and `T` is `G`-closed. -/
theorem isFiltrationClosed_prod_iff {S : _root_.Submodule R M} {T : _root_.Submodule R N}
    {F : ℕ → _root_.Submodule R M} {G : ℕ → _root_.Submodule R N} :
    IsFiltrationClosed (S.prod T) (fun n ↦ (F n).prod (G n)) ↔
      IsFiltrationClosed S F ∧ IsFiltrationClosed T G := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ (h (x := (x, 0)) fun n ↦ ?_).1,
      fun y hy ↦ (h (x := (0, y)) fun n ↦ ?_).2⟩, fun ⟨hS, hT⟩ p hp ↦ ?_⟩
  · rw [prod_sup_prod]
    exact ⟨hx n, zero_mem _⟩
  · rw [prod_sup_prod]
    exact ⟨zero_mem _, hy n⟩
  · exact ⟨hS fun n ↦ (prod_sup_prod S (F n) T (G n) ▸ hp n).1,
      hT fun n ↦ (prod_sup_prod S (F n) T (G n) ▸ hp n).2⟩

/-- Product of two filtration-closed submodules is filtration-closed in the product filtration. -/
theorem IsFiltrationClosed.prod {S : _root_.Submodule R M} {T : _root_.Submodule R N}
    {F : ℕ → _root_.Submodule R M} {G : ℕ → _root_.Submodule R N}
    (hS : IsFiltrationClosed S F) (hT : IsFiltrationClosed T G) :
    IsFiltrationClosed (S.prod T) (fun n ↦ (F n).prod (G n)) :=
  isFiltrationClosed_prod_iff.mpr ⟨hS, hT⟩

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- In a separated family of submodules (`⨅ n, F n = ⊥`), any sequence `x : ℕ → M` has at most one
limit `L` satisfying `∀ n, L - x n ∈ F n`. -/
theorem eq_of_forall_sub_mem_of_iInf_eq_bot {F : ℕ → _root_.Submodule R M}
    (hsep : ⨅ n, F n = ⊥) {x : ℕ → M} {L₁ L₂ : M}
    (h₁ : ∀ n, L₁ - x n ∈ F n) (h₂ : ∀ n, L₂ - x n ∈ F n) :
    L₁ = L₂ := by
  have hmem : L₁ - L₂ ∈ ⨅ n, F n := (mem_iInf F).mpr fun n ↦ by
    simpa only [sub_sub_sub_cancel_right] using (F n).sub_mem (h₁ n) (h₂ n)
  rw [hsep] at hmem
  exact sub_eq_zero.mp ((mem_bot R).mp hmem)

/-- Every direct summand `S` with a filtration-compatible complement `T` satisfying
`F n ≤ (S ⊓ F n) ⊔ (T ⊓ F n)` for all `n` is closed with respect to any separated family `F`. -/
theorem isFiltrationClosed_of_isCompl_of_iInf_eq_bot {F : ℕ → _root_.Submodule R M}
    (hsep : (⨅ n, F n) = ⊥) {S T : _root_.Submodule R M} (hST : IsCompl S T)
    (hcompat : ∀ n, F n ≤ (S ⊓ F n) ⊔ (T ⊓ F n)) :
    IsFiltrationClosed S F := by
  intro x hx
  obtain ⟨s₀, hs₀, t₀, ht₀, rfl⟩ :=
    mem_sup.mp (hST.sup_eq_top.symm ▸ _root_.Submodule.mem_top : x ∈ S ⊔ T)
  have ht0_mem : t₀ ∈ ⨅ n, F n := (mem_iInf F).mpr fun n ↦ by
    obtain ⟨s', hs', f, hf, hsum⟩ := mem_sup.mp (hx n)
    obtain ⟨s'', hs'', t'', ht'', rfl⟩ := mem_sup.mp (hcompat n hf)
    have hsub : (s' + s'') - s₀ = t₀ - t'' := by
      rw [sub_eq_sub_iff_add_eq_add, add_assoc, hsum, add_comm]
    have hmemT : t₀ - t'' ∈ S ⊓ T :=
      ⟨hsub ▸ S.sub_mem (S.add_mem hs' hs''.1) hs₀, T.sub_mem ht₀ ht''.1⟩
    rw [hST.inf_eq_bot] at hmemT
    exact sub_eq_zero.mp ((mem_bot R).mp hmemT) ▸ ht''.2
  rw [hsep] at ht0_mem
  have ht0_eq : t₀ = 0 := (mem_bot R).mp ht0_mem
  rwa [ht0_eq, add_zero]

/-- The zero submodule is closed with respect to any complete separated filtration. -/
theorem isFiltrationClosed_bot_of_isCompleteFiltration {F : ℕ → _root_.Submodule R M}
    (hF : TauCeti.IsCompleteFiltration F) :
    IsFiltrationClosed (⊥ : _root_.Submodule R M) F := by
  rw [isFiltrationClosed_bot_iff_iInf_eq_bot]
  exact eq_bot_iff.mpr fun x hx ↦
    (mem_bot R).mpr (hF.eq_zero_of_forall_mem x ((mem_iInf F).mp hx))

/-- Every direct summand `S` with a filtration-compatible complement `T` satisfying
`F n ≤ (S ⊓ F n) ⊔ (T ⊓ F n)` for all `n` is closed with respect to a complete separated
filtration `F`. -/
theorem isFiltrationClosed_of_isCompl {F : ℕ → _root_.Submodule R M}
    (hF : TauCeti.IsCompleteFiltration F) {S T : _root_.Submodule R M} (hST : IsCompl S T)
    (hcompat : ∀ n, F n ≤ (S ⊓ F n) ⊔ (T ⊓ F n)) :
    IsFiltrationClosed S F :=
  isFiltrationClosed_of_isCompl_of_iInf_eq_bot
    (isFiltrationClosed_bot_iff_iInf_eq_bot.mp (isFiltrationClosed_bot_of_isCompleteFiltration hF))
    hST hcompat

/-- Pointwise sums of `F`-Cauchy sequences remain `F`-Cauchy. -/
theorem forall_sub_mem_add {F : ℕ → _root_.Submodule R M} {x y : ℕ → M}
    (hx : ∀ n, x (n + 1) - x n ∈ F n) (hy : ∀ n, y (n + 1) - y n ∈ F n) :
    ∀ n, (x + y) (n + 1) - (x + y) n ∈ F n := fun n ↦ by
  simpa only [Pi.add_apply, add_sub_add_comm] using (F n).add_mem (hx n) (hy n)

/-- Pointwise negations of `F`-Cauchy sequences remain `F`-Cauchy. -/
theorem forall_sub_mem_neg {F : ℕ → _root_.Submodule R M} {x : ℕ → M}
    (hx : ∀ n, x (n + 1) - x n ∈ F n) :
    ∀ n, (-x) (n + 1) - (-x) n ∈ F n := fun n ↦ by
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub]
  exact (F n).neg_mem (hx n)

/-- Pointwise differences of `F`-Cauchy sequences remain `F`-Cauchy. -/
theorem forall_sub_mem_sub {F : ℕ → _root_.Submodule R M} {x y : ℕ → M}
    (hx : ∀ n, x (n + 1) - x n ∈ F n) (hy : ∀ n, y (n + 1) - y n ∈ F n) :
    ∀ n, (x - y) (n + 1) - (x - y) n ∈ F n := fun n ↦ by
  simpa only [Pi.sub_apply, sub_sub_sub_comm] using (F n).sub_mem (hx n) (hy n)

/-- Pointwise scalar multiples of `F`-Cauchy sequences remain `F`-Cauchy. -/
theorem forall_sub_mem_smul {F : ℕ → _root_.Submodule R M} (c : R) {x : ℕ → M}
    (hx : ∀ n, x (n + 1) - x n ∈ F n) :
    ∀ n, (c • x) (n + 1) - (c • x) n ∈ F n := fun n ↦ by
  simpa only [Pi.smul_apply, ← smul_sub] using (F n).smul_mem c (hx n)

/-- Pushing an `F`-Cauchy sequence forward along a linear map `f : M →ₗ[R] N` produces an
`f(F)`-Cauchy sequence. -/
theorem forall_sub_mem_map {N : Type*} [AddCommGroup N] [Module R N]
    {F : ℕ → _root_.Submodule R M} (f : M →ₗ[R] N) {x : ℕ → M}
    (hx : ∀ n, x (n + 1) - x n ∈ F n) :
    ∀ n, f (x (n + 1)) - f (x n) ∈ (F n).map f := fun n ↦ by
  rw [← map_sub]
  exact _root_.Submodule.mem_map_of_mem (hx n)

end Ring

end Submodule

namespace IsCompleteFiltration

open TauCeti (IsCompleteFiltration)

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A complete separated filtration has trivial intersection `⨅ n, F n = ⊥`. -/
theorem iInf_eq_bot {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) :
    (⨅ n, F n) = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦
    (_root_.Submodule.mem_bot R).mpr
      (hF.eq_zero_of_forall_mem x ((_root_.Submodule.mem_iInf F).mp hx))

/-- Limits in a complete separated filtration are unique. -/
theorem eq_of_forall_sub_mem {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {x : ℕ → M} {L₁ L₂ : M} (h₁ : ∀ n, L₁ - x n ∈ F n) (h₂ : ∀ n, L₂ - x n ∈ F n) :
    L₁ = L₂ :=
  Submodule.eq_of_forall_sub_mem_of_iInf_eq_bot (iInf_eq_bot hF) h₁ h₂

/-- Every Cauchy sequence `x : ℕ → M` with `x (n + 1) - x n ∈ F n` admits a unique limit `L`
satisfying `L - x n ∈ F n` for all `n`. -/
theorem existsUnique_limit {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {x : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n) : ∃! L : M, ∀ n, L - x n ∈ F n := by
  obtain ⟨L, hL⟩ := hF.exists_limit x hx
  exact ⟨L, hL, fun L' hL' ↦ eq_of_forall_sub_mem hF hL' hL⟩

/-- The canonical limit of a sequence `x : ℕ → M` satisfying `x (n + 1) - x n ∈ F n` in a complete
separated filtration. -/
noncomputable def limit {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) (x : ℕ → M)
    (hx : ∀ n, x (n + 1) - x n ∈ F n) : M :=
  (hF.exists_limit x hx).choose

/-- The canonical limit `limit hF x hx` satisfies `limit hF x hx - x n ∈ F n` for every `n`. -/
@[simp]
theorem limit_sub_mem {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) (x : ℕ → M)
    (hx : ∀ n, x (n + 1) - x n ∈ F n) (n : ℕ) :
    limit hF x hx - x n ∈ F n :=
  (hF.exists_limit x hx).choose_spec n

/-- An element `L : M` satisfies `∀ n, L - x n ∈ F n` if and only if `L = limit hF x hx`. -/
theorem eq_limit_iff {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) {x : ℕ → M}
    (hx : ∀ n, x (n + 1) - x n ∈ F n) {L : M} :
    (∀ n, L - x n ∈ F n) ↔ L = limit hF x hx :=
  ⟨fun hL ↦ eq_of_forall_sub_mem hF hL (limit_sub_mem hF x hx),
    fun h ↦ h ▸ limit_sub_mem hF x hx⟩

/-- Any element `L` satisfying `∀ n, L - x n ∈ F n` equals `limit hF x hx`. -/
theorem limit_eq_of_forall_sub_mem {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {x : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n) {L : M} (hL : ∀ n, L - x n ∈ F n) :
    limit hF x hx = L :=
  ((eq_limit_iff hF hx).mp hL).symm

/-- The canonical limit of a constant sequence is that constant. -/
@[simp]
theorem limit_const {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) (c : M)
    (hc : ∀ n : ℕ, c - c ∈ F n) :
    limit hF (fun _ ↦ c) hc = c :=
  limit_eq_of_forall_sub_mem hF hc fun n ↦ by simpa only [sub_self] using (F n).zero_mem

/-- Canonical filtration limits are additive. -/
theorem limit_add {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {x y : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n) (hy : ∀ n, y (n + 1) - y n ∈ F n)
    (hxy : ∀ n, (x + y) (n + 1) - (x + y) n ∈ F n) :
    limit hF (x + y) hxy = limit hF x hx + limit hF y hy := by
  refine limit_eq_of_forall_sub_mem hF hxy fun n ↦ ?_
  simpa only [Pi.add_apply, add_sub_add_comm] using
    (F n).add_mem (limit_sub_mem hF x hx n) (limit_sub_mem hF y hy n)

/-- Canonical filtration limits commute with negation. -/
theorem limit_neg {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {x : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n)
    (hnx : ∀ n, (-x) (n + 1) - (-x) n ∈ F n) :
    limit hF (-x) hnx = -limit hF x hx := by
  refine limit_eq_of_forall_sub_mem hF hnx fun n ↦ ?_
  rw [Pi.neg_apply, neg_sub_neg, ← neg_sub]
  exact (F n).neg_mem (limit_sub_mem hF x hx n)

/-- Canonical filtration limits commute with subtraction. -/
theorem limit_sub {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {x y : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n) (hy : ∀ n, y (n + 1) - y n ∈ F n)
    (hxy : ∀ n, (x - y) (n + 1) - (x - y) n ∈ F n) :
    limit hF (x - y) hxy = limit hF x hx - limit hF y hy := by
  refine limit_eq_of_forall_sub_mem hF hxy fun n ↦ ?_
  simpa only [Pi.sub_apply, sub_sub_sub_comm] using
    (F n).sub_mem (limit_sub_mem hF x hx n) (limit_sub_mem hF y hy n)

/-- Canonical filtration limits commute with left scalar multiplication. -/
theorem limit_smul {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) (c : R)
    {x : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n)
    (hcx : ∀ n, (c • x) (n + 1) - (c • x) n ∈ F n) :
    limit hF (c • x) hcx = c • limit hF x hx := by
  refine limit_eq_of_forall_sub_mem hF hcx fun n ↦ ?_
  simpa only [Pi.smul_apply, ← smul_sub] using (F n).smul_mem c (limit_sub_mem hF x hx n)

/-- Transporting a complete separated filtration forward along a linear equivalence yields a
complete separated filtration. -/
theorem map_equiv {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F) (e : M ≃ₗ[R] N) :
    IsCompleteFiltration (fun n ↦ (F n).map (e : M →ₗ[R] N)) where
  antitone _ _ hmn := _root_.Submodule.map_mono (hF.antitone hmn)
  eq_zero_of_forall_mem y hy := by
    have hx : e.symm y = 0 := hF.eq_zero_of_forall_mem (e.symm y) fun n ↦ by
      obtain ⟨x, hx, rfl⟩ := hy n
      simpa using hx
    simpa only [e.apply_symm_apply, map_zero] using congrArg e hx
  exists_limit y hy := by
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ e.symm (y n)) fun n ↦ by
      obtain ⟨u, hu, hu_eq⟩ := hy n
      have hsymm : e.symm (y (n + 1)) - e.symm (y n) = u := by
        rw [← map_sub, ← hu_eq, LinearEquiv.coe_coe, e.symm_apply_apply]
      exact hsymm ▸ hu
    refine ⟨e L, fun n ↦ ⟨L - e.symm (y n), hL n, ?_⟩⟩
    simp only [LinearEquiv.coe_coe, map_sub, e.apply_symm_apply]

/-- Pulling a complete separated filtration back along a linear equivalence yields a complete
separated filtration. -/
theorem comap_equiv {G : ℕ → _root_.Submodule R N} (hG : IsCompleteFiltration G) (e : M ≃ₗ[R] N) :
    IsCompleteFiltration (fun n ↦ (G n).comap (e : M →ₗ[R] N)) := by
  simpa only [_root_.Submodule.comap_equiv_eq_map_symm] using map_equiv hG e.symm

/-- Canonical filtration limits commute with linear equivalences. -/
theorem limit_map_equiv {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    (e : M ≃ₗ[R] N) {x : ℕ → M} (hx : ∀ n, x (n + 1) - x n ∈ F n)
    (hex : ∀ n, e (x (n + 1)) - e (x n) ∈ (F n).map (e : M →ₗ[R] N)) :
    limit (map_equiv hF e) (fun n ↦ e (x n)) hex = e (limit hF x hx) := by
  refine limit_eq_of_forall_sub_mem (map_equiv hF e) hex fun n ↦ ?_
  rw [← map_sub]
  exact ⟨limit hF x hx - x n, limit_sub_mem hF x hx n, rfl⟩

/-- Binary product of two complete separated filtrations. -/
theorem prod {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {G : ℕ → _root_.Submodule R N} (hG : IsCompleteFiltration G) :
    IsCompleteFiltration (fun n ↦ (F n).prod (G n)) where
  antitone _ _ hmn := _root_.Submodule.prod_mono (hF.antitone hmn) (hG.antitone hmn)
  eq_zero_of_forall_mem x hx := Prod.ext
    (hF.eq_zero_of_forall_mem x.1 fun n ↦ (hx n).1)
    (hG.eq_zero_of_forall_mem x.2 fun n ↦ (hx n).2)
  exists_limit x hx := by
    obtain ⟨L₁, hL₁⟩ := hF.exists_limit (fun n ↦ (x n).1) fun n ↦ (hx n).1
    obtain ⟨L₂, hL₂⟩ := hG.exists_limit (fun n ↦ (x n).2) fun n ↦ (hx n).2
    exact ⟨(L₁, L₂), fun n ↦ ⟨hL₁ n, hL₂ n⟩⟩

/-- Indexed product of complete separated filtrations over an arbitrary family of modules. -/
theorem pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    {P : ∀ i, ℕ → _root_.Submodule R (E i)} (hP : ∀ i, IsCompleteFiltration (P i)) :
    IsCompleteFiltration (fun n ↦ _root_.Submodule.pi Set.univ fun i ↦ P i n) where
  antitone _ _ hmn _ hx i _ := (hP i).antitone hmn (hx i trivial)
  eq_zero_of_forall_mem x hx := funext fun i ↦
    (hP i).eq_zero_of_forall_mem (x i) fun n ↦ hx n i trivial
  exists_limit x hx := by
    have hlim : ∀ i, ∃ L : E i, ∀ n, L - x n i ∈ P i n :=
      fun i ↦ (hP i).exists_limit (fun n ↦ x n i) fun n ↦ hx n i trivial
    exact ⟨fun i ↦ (hlim i).choose, fun n i _ ↦ (hlim i).choose_spec n⟩

/-- The induced trace filtration `(F n).submoduleOf S` on a submodule `S ≤ M` is complete and
separated if and only if `S` is filtration-closed with respect to `F`. -/
theorem isCompleteFiltration_submoduleOf_iff {F : ℕ → _root_.Submodule R M}
    (hF : IsCompleteFiltration F) (S : _root_.Submodule R M) :
    IsCompleteFiltration (fun n ↦ (F n).submoduleOf S) ↔ Submodule.IsFiltrationClosed S F := by
  constructor
  · intro hFS x hx
    have hpair : ∀ n, ∃ s : S, x - (s : M) ∈ F n := fun n ↦ by
      obtain ⟨s, hs, f, hf, rfl⟩ := _root_.Submodule.mem_sup.mp (hx n)
      exact ⟨⟨s, hs⟩, by simpa only [add_sub_cancel_left] using hf⟩
    let sSeq : ℕ → S := fun n ↦ (hpair n).choose
    have hsSeq : ∀ n, sSeq (n + 1) - sSeq n ∈ (F n).submoduleOf S := fun n ↦ by
      rw [_root_.Submodule.submoduleOf, _root_.Submodule.mem_comap,
        _root_.Submodule.coe_subtype, _root_.Submodule.coe_sub]
      have h1 : x - (sSeq n : M) ∈ F n := (hpair n).choose_spec
      have h2 : x - (sSeq (n + 1) : M) ∈ F n :=
        hF.antitone (Nat.le_succ n) (hpair (n + 1)).choose_spec
      simpa only [sub_sub_sub_cancel_left] using (F n).sub_mem h1 h2
    obtain ⟨sLim, hsLim⟩ := hFS.exists_limit sSeq hsSeq
    have hxeq : x = (sLim : M) :=
      eq_of_forall_sub_mem hF (fun n ↦ (hpair n).choose_spec)
        (fun n ↦ by
          simpa only [_root_.Submodule.submoduleOf, _root_.Submodule.mem_comap,
            _root_.Submodule.coe_subtype, _root_.Submodule.coe_sub] using hsLim n)
    exact hxeq ▸ sLim.2
  · intro hclosed
    refine ⟨fun _ _ hmn _ hs ↦ hF.antitone hmn hs, fun s hs ↦ Subtype.ext
      (hF.eq_zero_of_forall_mem s.1 hs), fun s hs ↦ ?_⟩
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n ↦ (s n : M)) hs
    have hLS : L ∈ S := hclosed fun n ↦ by
      rw [show L = (s n : M) + (L - (s n : M)) from (add_sub_cancel _ _).symm]
      exact _root_.Submodule.add_mem_sup (s n).2 (hL n)
    exact ⟨⟨L, hLS⟩, fun n ↦ hL n⟩

/-- The induced trace filtration on a direct summand `S` admitting a filtration-compatible
complement `T` is complete and separated. -/
theorem submoduleOf_of_isCompl {F : ℕ → _root_.Submodule R M} (hF : IsCompleteFiltration F)
    {S T : _root_.Submodule R M} (hST : IsCompl S T)
    (hcompat : ∀ n, F n ≤ (S ⊓ F n) ⊔ (T ⊓ F n)) :
    IsCompleteFiltration (fun n ↦ (F n).submoduleOf S) :=
  (isCompleteFiltration_submoduleOf_iff hF S).mpr
    (Submodule.isFiltrationClosed_of_isCompl hF hST hcompat)

/-- Any descending filtration `F : ℕ → Submodule R M` that reaches `⊥` at some finite step `N₀`
is complete and separated. -/
theorem isCompleteFiltration_of_eq_bot {F : ℕ → _root_.Submodule R M} (hanti : Antitone F)
    {N₀ : ℕ} (hbot : F N₀ = ⊥) : IsCompleteFiltration F where
  antitone := hanti
  eq_zero_of_forall_mem x hx := (_root_.Submodule.mem_bot R).mp (hbot ▸ hx N₀)
  exists_limit x hx := by
    -- Step 1: telescope finite increments `x (n + d) - x n` into `F n`.
    have hstep : ∀ d n, x (n + d) - x n ∈ F n := by
      intro d
      induction d with
      | zero =>
        intro n
        simp only [Nat.add_zero, sub_self, zero_mem]
      | succ d ih =>
        intro n
        have h1 : x (n + d + 1) - x (n + d) ∈ F n :=
          hanti (Nat.le_add_right n d) (hx (n + d))
        rw [← add_assoc]
        simpa only [sub_add_sub_cancel] using (F n).add_mem h1 (ih n)
    -- Step 2: show the sequence stabilizes once `N₀ ≤ n`.
    have hconst : ∀ n, N₀ ≤ n → x n = x N₀ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hmem : x (k + 1) - x k ∈ (⊥ : _root_.Submodule R M) :=
          hbot ▸ hanti hk (hx k)
        rw [sub_eq_zero.mp ((_root_.Submodule.mem_bot R).mp hmem), ih]
    refine ⟨x N₀, fun n ↦ ?_⟩
    rcases le_or_gt N₀ n with hn | hn
    · rw [hconst n hn, sub_self]
      exact (F n).zero_mem
    · have heq : N₀ = n + (N₀ - n) := (Nat.add_sub_of_le hn.le).symm
      rw [heq]
      exact hstep (N₀ - n) n

/-- The constant zero filtration `fun _ ↦ ⊥` is complete and separated. -/
@[scoped simp]
theorem isCompleteFiltration_const_bot :
    IsCompleteFiltration (fun _ : ℕ ↦ (⊥ : _root_.Submodule R M)) :=
  isCompleteFiltration_of_eq_bot antitone_const (N₀ := 0) rfl

/-- Mapping a family of submodules along a linear equivalence preserves and reflects being a
complete separated filtration. -/
@[scoped simp]
theorem isCompleteFiltration_map_equiv_iff (F : ℕ → _root_.Submodule R M) (e : M ≃ₗ[R] N) :
    IsCompleteFiltration (fun n ↦ (F n).map (e : M →ₗ[R] N)) ↔ IsCompleteFiltration F := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_equiv h e⟩
  have heq : F = fun n ↦ ((F n).map (e : M →ₗ[R] N)).map (e.symm : N →ₗ[R] M) := by
    funext n
    ext x
    simp
  exact heq ▸ map_equiv h e.symm

/-- Pulling back a family of submodules along a linear equivalence preserves and reflects being a
complete separated filtration. -/
@[scoped simp]
theorem isCompleteFiltration_comap_equiv_iff (G : ℕ → _root_.Submodule R N) (e : M ≃ₗ[R] N) :
    IsCompleteFiltration (fun n ↦ (G n).comap (e : M →ₗ[R] N)) ↔ IsCompleteFiltration G := by
  simp only [_root_.Submodule.comap_equiv_eq_map_symm, isCompleteFiltration_map_equiv_iff]

private lemma isCompleteFiltration_fst_of_prod {F : ℕ → _root_.Submodule R M}
    {G : ℕ → _root_.Submodule R N} (h : IsCompleteFiltration (fun n ↦ (F n).prod (G n))) :
    IsCompleteFiltration F where
  antitone _ _ hmn x hx :=
    (_root_.Submodule.mem_prod.mp (h.antitone hmn
      (_root_.Submodule.mem_prod.mpr ⟨hx, (G _).zero_mem⟩ : (x, (0 : N)) ∈ _))).1
  eq_zero_of_forall_mem x hx := congrArg Prod.fst
    (h.eq_zero_of_forall_mem (x, 0) fun n ↦
      _root_.Submodule.mem_prod.mpr ⟨hx n, (G n).zero_mem⟩)
  exists_limit x hx := by
    obtain ⟨L, hL⟩ := h.exists_limit (fun n ↦ (x n, (0 : N))) fun n ↦
      _root_.Submodule.mem_prod.mpr
        ⟨hx n, by simpa only [Prod.snd_sub, sub_self] using (G n).zero_mem⟩
    exact ⟨L.1, fun n ↦ (_root_.Submodule.mem_prod.mp (hL n)).1⟩

private lemma isCompleteFiltration_snd_of_prod {F : ℕ → _root_.Submodule R M}
    {G : ℕ → _root_.Submodule R N} (h : IsCompleteFiltration (fun n ↦ (F n).prod (G n))) :
    IsCompleteFiltration G := by
  have heq : (fun n ↦ (G n).prod (F n)) =
      (fun n ↦ ((F n).prod (G n)).map
        (LinearEquiv.prodComm R M N : M × N →ₗ[R] N × M)) := by
    funext n
    ext ⟨y, x⟩
    simp [and_comm]
  exact isCompleteFiltration_fst_of_prod (heq ▸ map_equiv h (LinearEquiv.prodComm R M N))

/-- Binary product of two submodule families is a complete separated filtration if and only if
both factors are complete separated filtrations. -/
theorem isCompleteFiltration_prod_iff {F : ℕ → _root_.Submodule R M}
    {G : ℕ → _root_.Submodule R N} :
    IsCompleteFiltration (fun n ↦ (F n).prod (G n)) ↔
      IsCompleteFiltration F ∧ IsCompleteFiltration G :=
  ⟨fun h ↦ ⟨isCompleteFiltration_fst_of_prod h, isCompleteFiltration_snd_of_prod h⟩,
    fun ⟨hF, hG⟩ ↦ prod hF hG⟩

section Witnesses

open TauCeti (isCompleteFiltration_pi)

private def natIntTailFiltration (n : ℕ) : _root_.Submodule ℤ (ℕ → ℤ) where
  carrier := {x | ∀ i < n, x i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [hx i hi]

private lemma isCompleteFiltration_natIntTailFiltration :
    IsCompleteFiltration natIntTailFiltration :=
  isCompleteFiltration_pi id natIntTailFiltration fun _ _ ↦ Iff.rfl

private def natIntEventuallyZero : _root_.Submodule ℤ (ℕ → ℤ) where
  carrier := {x | ∃ N : ℕ, ∀ i, N ≤ i → x i = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun i hi ↦ by
      simp [hN₁ i ((le_max_left _ _).trans hi), hN₂ i ((le_max_right _ _).trans hi)]⟩
  smul_mem' := by
    rintro c x ⟨N, hN⟩
    exact ⟨N, fun i hi ↦ by simp [hN i hi]⟩

-- Positive non-vacuity witness on `ℕ → ℤ`: `natIntTailFiltration 1` is a proper
-- filtration-closed submodule with respect to `natIntTailFiltration`.
private theorem exists_isFiltrationClosed_nat_int :
    ∃ (F : ℕ → _root_.Submodule ℤ (ℕ → ℤ)) (S : _root_.Submodule ℤ (ℕ → ℤ)),
      IsCompleteFiltration F ∧ S ≠ ⊤ ∧ Submodule.IsFiltrationClosed S F := by
  refine ⟨natIntTailFiltration, natIntTailFiltration 1,
    isCompleteFiltration_natIntTailFiltration, ?_, ?_⟩
  · intro htop
    have h1 : (fun _ : ℕ ↦ (1 : ℤ)) ∈ natIntTailFiltration 1 :=
      htop.symm ▸ _root_.Submodule.mem_top
    exact one_ne_zero (h1 0 Nat.zero_lt_one)
  · intro x hx i hi
    obtain ⟨s, hs, f, hf, rfl⟩ := _root_.Submodule.mem_sup.mp (hx 1)
    simp [hs i hi, hf i hi]

-- Negative non-tautology witness on `ℕ → ℤ`: `natIntEventuallyZero` is dense with respect to
-- `natIntTailFiltration`, hence neither filtration-closed nor complete in the trace filtration.
private theorem exists_not_isFiltrationClosed_nat_int :
    ∃ (F : ℕ → _root_.Submodule ℤ (ℕ → ℤ)) (S : _root_.Submodule ℤ (ℕ → ℤ)),
      IsCompleteFiltration F ∧ ¬ Submodule.IsFiltrationClosed S F ∧
        ¬ IsCompleteFiltration (fun n ↦ (F n).submoduleOf S) := by
  have hnot : ¬ Submodule.IsFiltrationClosed natIntEventuallyZero natIntTailFiltration := by
    intro hclosed
    have hall : ∀ n, (fun _ : ℕ ↦ (1 : ℤ)) ∈
        natIntEventuallyZero ⊔ natIntTailFiltration n := by
      intro n
      refine _root_.Submodule.mem_sup.mpr ⟨fun i ↦ if i < n then 1 else 0,
        ⟨n, fun i hi ↦ by simp [Nat.not_lt.mpr hi]⟩,
        fun i ↦ if i < n then 0 else 1,
        fun i hi ↦ by simp [hi], ?_⟩
      funext i
      by_cases hi : i < n <;> simp [hi]
    obtain ⟨N, hN⟩ := hclosed hall
    exact one_ne_zero (hN N le_rfl)
  exact ⟨natIntTailFiltration, natIntEventuallyZero, isCompleteFiltration_natIntTailFiltration,
    hnot, fun h ↦ hnot
      ((isCompleteFiltration_submoduleOf_iff isCompleteFiltration_natIntTailFiltration _).mp h)⟩

end Witnesses

end IsCompleteFiltration

end PaperLib
