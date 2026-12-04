/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.SetTheory.Ultrafilter.NormalUltrafilter

import PaperLib.SetTheory.Cardinal.UlamMatrix

/-!
# Rudin–Keisler Order, Principal/Countably Complete Ultrafilters, Selectivity, and Normality

This module develops the Rudin–Keisler order on ultrafilters, principal ultrafilter minimality,
Katětov rigidity and antisymmetry, strict ascent of Fubini products, $\kappa$-completeness and
countably complete ultrafilters on small cardinals via Ulam matrices, general selectivity on
arbitrary types, Kunen's characterization of selective ultrafilters via normal ultrafilters,
uniqueness of normal ultrafilters per Rudin–Keisler equivalence class, and Rowbottom's
two-coloring and finite-coloring Ramsey properties. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerLE`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerEquiv`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerLT`: Rudin–Keisler preorder,
  equivalence, and strict order on ultrafilters.
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.IsPrincipalUltrafilter`: predicate characterizing
  principal ultrafilters `U = pure a`.
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.IsSelectiveUltrafilter`: general selectivity
  (Ramsey property) for ultrafilters on arbitrary types.

## Main results

* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerLE_of_isPrincipal`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isPrincipal_of_rudinKeislerLE_principal`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerEquiv_of_isPrincipal`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerLT_of_isPrincipal_of_isNonprincipal`:
  minimality, downward closure, and mutual equivalence of principal ultrafilters.
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.ultrafilter_rigidity_map_eq_self`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeisler_equiv_bijection_on_member`:
  Katětov rigidity and bijection-on-a-member antisymmetry characterization.
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.rudinKeislerLT_fubiniProd_left`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.exists_strictly_ascending_rudinKeisler_chain`:
  strict ascent of Fubini products and an explicit strictly ascending chain on `ℕ`.
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isKappaComplete_of_rudinKeislerLE`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isPrincipal_of_countableInterFilter_of_countable`:
  completeness preservation and Ulam-matrix principality on cardinals `≤ ℵ₁` (also
  `isPrincipal_of_countableInterFilter_of_card_le_aleph_one`).
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isSelectiveUltrafilter_iff_rkMinimal`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isSelectiveUltrafilter_iff_partition_selector`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isSelectiveUltrafilter_nat_iff_isSelective`:
  Rudin–Keisler minimality, partition selectors, and bridge to `Ultrafilter.IsSelective`.
* `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isSelectiveUltrafilter_of_isNormal`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.exists_normal_rudinKeislerLE_of_isKappaComplete`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.isSelectiveUltrafilter_iff_exists_normal_rkEquiv`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.eq_of_isNormal_of_rudinKeislerEquiv`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.exists_homogeneous_finite_of_isNormal`,
  `PaperLib.SetTheory.Ultrafilter.RudinKeisler.exists_homogeneous_of_isNormal`:
  normal ultrafilters, Kunen's theorem, uniqueness up to equality in an equivalence class, and
  Rowbottom's partition theorem.

## References

* K. Kunen, *Set Theory: An Introduction to Independence Proofs* (1980), North-Holland, Amsterdam,
  Ultrafilters, Rudin–Keisler Order, and Selective Ultrafilters, ISBN 978-0-444-85401-8.
* T. Jech, *Set Theory* (2003), Springer-Verlag, Berlin, Ch. 7 (Filters and Ultrafilters) & Ch. 10
  (Measurable Cardinals), ISBN 978-3-540-44085-7.

## Tags

ultrafilter, Rudin-Keisler order, principal ultrafilter, countable completeness, selective
ultrafilter, normal ultrafilter, Rowbottom theorem, Ulam matrix
-/

public section

open Cardinal Ordinal

universe u v

namespace PaperLib.SetTheory.Ultrafilter.RudinKeisler

/-! ### Section 1: Rudin–Keisler Order, Principal Minimality, Rigidity, and Antisymmetry -/

section RudinKeislerAndPrincipal

variable {α β γ : Type*}

/-- The Rudin–Keisler preorder $U \le_{\mathrm{RK}} V$ on ultrafilters: there exists a map
$\pi : \beta \to \alpha$ with `Ultrafilter.map π V = U`. -/
public abbrev rudinKeislerLE (U : Ultrafilter α) (V : Ultrafilter β) : Prop :=
  U.RudinKeislerLe V

/-- Unfolding equation for `rudinKeislerLE`. -/
theorem rudinKeislerLE_def (U : Ultrafilter α) (V : Ultrafilter β) :
    rudinKeislerLE U V = (∃ π : β → α, Ultrafilter.map π V = U) :=
  rfl

/-- Logical equivalence unfolding `rudinKeislerLE`. -/
@[grind =]
theorem rudinKeislerLE_iff {U : Ultrafilter α} {V : Ultrafilter β} :
    rudinKeislerLE U V ↔ ∃ π : β → α, Ultrafilter.map π V = U :=
  Iff.rfl

/-- Rudin–Keisler equivalence $U \equiv_{\mathrm{RK}} V$ on ultrafilters. -/
public abbrev rudinKeislerEquiv (U : Ultrafilter α) (V : Ultrafilter β) : Prop :=
  U.RudinKeislerEquiv V

/-- Unfolding equation for `rudinKeislerEquiv`. -/
theorem rudinKeislerEquiv_def (U : Ultrafilter α) (V : Ultrafilter β) :
    rudinKeislerEquiv U V =
      (∃ f : β → α, ∃ Y ∈ V, Set.InjOn f Y ∧ Ultrafilter.map f V = U) :=
  rfl

/-- Logical equivalence unfolding `rudinKeislerEquiv`. -/
@[grind =]
theorem rudinKeislerEquiv_iff {U : Ultrafilter α} {V : Ultrafilter β} :
    rudinKeislerEquiv U V ↔
      ∃ f : β → α, ∃ Y ∈ V, Set.InjOn f Y ∧ Ultrafilter.map f V = U :=
  Iff.rfl

/-- Strict Rudin–Keisler inequality $U <_{\mathrm{RK}} V$ on ultrafilters. -/
public abbrev rudinKeislerLT (U : Ultrafilter α) (V : Ultrafilter β) : Prop :=
  U.RudinKeislerLt V

/-- Unfolding equation for `rudinKeislerLT`. -/
theorem rudinKeislerLT_def (U : Ultrafilter α) (V : Ultrafilter β) :
    rudinKeislerLT U V = (rudinKeislerLE U V ∧ ¬ rudinKeislerLE V U) :=
  rfl

/-- Logical equivalence unfolding `rudinKeislerLT`. -/
@[grind =]
theorem rudinKeislerLT_iff {U : Ultrafilter α} {V : Ultrafilter β} :
    rudinKeislerLT U V ↔ rudinKeislerLE U V ∧ ¬ rudinKeislerLE V U :=
  Iff.rfl

/-- Reflexivity of `rudinKeislerLE`. -/
theorem rudinKeislerLE_refl (U : Ultrafilter α) : rudinKeislerLE U U :=
  Ultrafilter.rudinKeislerLe_refl U

/-- Transitivity of `rudinKeislerLE`. -/
theorem rudinKeislerLE_trans {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : rudinKeislerLE U V) (hVW : rudinKeislerLE V W) :
    rudinKeislerLE U W :=
  hUV.trans hVW

/-- Reflexivity of `rudinKeislerEquiv`. -/
theorem rudinKeislerEquiv_refl (U : Ultrafilter α) : rudinKeislerEquiv U U :=
  Ultrafilter.rudinKeislerEquiv_refl U

/-- Symmetry of `rudinKeislerEquiv`. -/
theorem rudinKeislerEquiv_symm {U : Ultrafilter α} {V : Ultrafilter β}
    (h : rudinKeislerEquiv U V) : rudinKeislerEquiv V U :=
  h.symm

/-- Transitivity of `rudinKeislerEquiv`. -/
theorem rudinKeislerEquiv_trans {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : rudinKeislerEquiv U V) (hVW : rudinKeislerEquiv V W) :
    rudinKeislerEquiv U W :=
  hUV.trans hVW

/-- Every global equivalence $e : \beta \simeq \alpha$ gives `rudinKeislerEquiv (V.map e) V`. -/
theorem rudinKeislerEquiv_map_equiv (e : β ≃ α) (V : Ultrafilter β) :
    rudinKeislerEquiv (Ultrafilter.map e V) V :=
  Ultrafilter.RudinKeislerEquiv.of_equiv e V

/-- Characterization of `rudinKeislerLT` as `rudinKeislerLE` and non-equivalence. -/
theorem rudinKeislerLT_iff_le_and_not_equiv {U : Ultrafilter α} {V : Ultrafilter β} :
    rudinKeislerLT U V ↔ rudinKeislerLE U V ∧ ¬ rudinKeislerEquiv U V :=
  Ultrafilter.rudinKeislerLt_iff_le_and_not_equiv

/-- Irreflexivity of `rudinKeislerLT`. -/
theorem rudinKeislerLT_irrefl (U : Ultrafilter α) : ¬ rudinKeislerLT U U :=
  Ultrafilter.rudinKeislerLt_irrefl U

/-- Asymmetry of `rudinKeislerLT`. -/
theorem rudinKeislerLT_asymm {U : Ultrafilter α} {V : Ultrafilter β}
    (h : rudinKeislerLT U V) : ¬ rudinKeislerLT V U :=
  h.asymm

/-- Transitivity of `rudinKeislerLT`. -/
theorem rudinKeislerLT_trans {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : rudinKeislerLT U V) (hVW : rudinKeislerLT V W) :
    rudinKeislerLT U W :=
  hUV.trans hVW

/-- An ultrafilter `U` on `α` is *principal* if `U = pure a` for some `a : α`. -/
@[expose]
def IsPrincipalUltrafilter (U : Ultrafilter α) : Prop :=
  ∃ a : α, U = pure a

/-- Unfolding equation for `IsPrincipalUltrafilter`. -/
theorem isPrincipalUltrafilter_def (U : Ultrafilter α) :
    IsPrincipalUltrafilter U = (∃ a : α, U = pure a) :=
  rfl

/-- Logical equivalence unfolding `IsPrincipalUltrafilter`. -/
@[grind =]
theorem isPrincipalUltrafilter_iff {U : Ultrafilter α} :
    IsPrincipalUltrafilter U ↔ ∃ a : α, U = pure a :=
  Iff.rfl

/-- Every point-mass ultrafilter `pure a` is principal. -/
@[simp]
theorem isPrincipalUltrafilter_pure (a : α) : IsPrincipalUltrafilter (pure a : Ultrafilter α) :=
  ⟨a, rfl⟩

/-- An ultrafilter `U` is principal if and only if some singleton belongs to `U`. -/
theorem isPrincipalUltrafilter_iff_exists_singleton_mem {U : Ultrafilter α} :
    IsPrincipalUltrafilter U ↔ ∃ a : α, ({a} : Set α) ∈ U := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, Ultrafilter.mem_pure.mpr rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, Ultrafilter.coe_injective ?_⟩
    exact (U.neBot.eq_pure_iff).mpr (Ultrafilter.mem_coe.mpr ha)

/-- An ultrafilter `U` is principal if and only if its underlying filter is not nonprincipal. -/
theorem isPrincipalUltrafilter_iff_not_isNonprincipal {U : Ultrafilter α} :
    IsPrincipalUltrafilter U ↔ ¬ (U : Filter α).IsNonprincipal := by
  rw [isPrincipalUltrafilter_iff_exists_singleton_mem, Filter.isNonprincipal_iff]
  push Not
  refine exists_congr fun a ↦ ?_
  rw [Ultrafilter.mem_coe, Ultrafilter.compl_notMem_iff]

/-- An ultrafilter `U` is nonprincipal if and only if it is not principal. -/
theorem isNonprincipal_iff_not_isPrincipalUltrafilter {U : Ultrafilter α} :
    (U : Filter α).IsNonprincipal ↔ ¬ IsPrincipalUltrafilter U := by
  rw [isPrincipalUltrafilter_iff_not_isNonprincipal, not_not]

/-- Every ultrafilter `U` is either principal or nonprincipal. -/
theorem isPrincipalUltrafilter_or_isNonprincipal (U : Ultrafilter α) :
    IsPrincipalUltrafilter U ∨ (U : Filter α).IsNonprincipal := by
  rw [isPrincipalUltrafilter_iff_not_isNonprincipal]
  exact em' _

/-- Pushing a principal ultrafilter forward along any map preserves principality. -/
theorem IsPrincipalUltrafilter.map {U : Ultrafilter α} (hU : IsPrincipalUltrafilter U)
    (f : α → β) : IsPrincipalUltrafilter (Ultrafilter.map f U) := by
  rcases hU with ⟨a, rfl⟩
  exact ⟨f a, Ultrafilter.map_pure f a⟩

/-- Every principal ultrafilter is Rudin–Keisler below every ultrafilter. -/
theorem rudinKeislerLE_of_isPrincipal {U : Ultrafilter α} (hU : IsPrincipalUltrafilter U)
    (V : Ultrafilter β) : rudinKeislerLE U V := by
  rcases hU with ⟨a, rfl⟩
  exact Ultrafilter.rudinKeislerLe_pure a V

/-- Downward closure of principality under `rudinKeislerLE`: if `U ≤_{RK} V` and `V` is
principal, then `U` is principal. -/
theorem isPrincipal_of_rudinKeislerLE_principal {U : Ultrafilter α} {V : Ultrafilter β}
    (hUV : rudinKeislerLE U V) (hV : IsPrincipalUltrafilter V) :
    IsPrincipalUltrafilter U := by
  rcases hUV with ⟨π, rfl⟩
  exact hV.map π

/-- No nonprincipal ultrafilter is Rudin–Keisler below a principal ultrafilter. -/
theorem not_rudinKeislerLE_of_isNonprincipal_of_isPrincipal {U : Ultrafilter α}
    (hU : (U : Filter α).IsNonprincipal) {V : Ultrafilter β} (hV : IsPrincipalUltrafilter V) :
    ¬ rudinKeislerLE U V := fun hUV ↦
  (isPrincipalUltrafilter_iff_not_isNonprincipal.mp
    (isPrincipal_of_rudinKeislerLE_principal hUV hV)) hU

/-- Mutual Rudin–Keisler equivalence of all principal ultrafilters (even across types). -/
theorem rudinKeislerEquiv_of_isPrincipal {U : Ultrafilter α} {V : Ultrafilter β}
    (hU : IsPrincipalUltrafilter U) (hV : IsPrincipalUltrafilter V) :
    rudinKeislerEquiv U V :=
  Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.mp
    ⟨rudinKeislerLE_of_isPrincipal hU V, rudinKeislerLE_of_isPrincipal hV U⟩

/-- Every principal ultrafilter is strictly Rudin–Keisler below every nonprincipal ultrafilter. -/
theorem rudinKeislerLT_of_isPrincipal_of_isNonprincipal {U : Ultrafilter α}
    (hU : IsPrincipalUltrafilter U) {V : Ultrafilter β} (hV : (V : Filter β).IsNonprincipal) :
    rudinKeislerLT U V :=
  ⟨rudinKeislerLE_of_isPrincipal hU V,
    not_rudinKeislerLE_of_isNonprincipal_of_isPrincipal hV hU⟩

/-- **Katětov's Functional-Graph $3$-Coloring Partition**: for every map $h : \alpha \to \alpha$,
the non-fixed points $\{x \in \alpha \mid h(x) \neq x\}$ split into three pairwise disjoint sets
$A_0, A_1, A_2$ with $A_i \cap h^{-1}(A_i) = \emptyset$. -/
theorem katetov_three_coloring_partition (h : α → α) :
    ∃ A₀ A₁ A₂ : Set α,
      A₀ ∪ A₁ ∪ A₂ = {x : α | h x ≠ x} ∧
      Disjoint A₀ A₁ ∧ Disjoint A₀ A₂ ∧ Disjoint A₁ A₂ ∧
      A₀ ∩ h ⁻¹' A₀ = ∅ ∧ A₁ ∩ h ⁻¹' A₁ = ∅ ∧ A₂ ∩ h ⁻¹' A₂ = ∅ :=
  Ultrafilter.exists_three_disjoint_preimage_cover h

/-- **Katětov's Rigidity Lemma**: an endomorphism $f : \alpha \to \alpha$ pushes an ultrafilter
$U$ to itself if and only if $f$ fixes a member of $U$ pointwise. -/
theorem ultrafilter_rigidity_map_eq_self (f : α → α) (U : Ultrafilter α) :
    Ultrafilter.map f U = U ↔ {x : α | f x = x} ∈ U :=
  (Ultrafilter.fixedPoints_mem_iff_map_eq_self f U).symm

/-- Corollary of Katětov rigidity: if $f(x) \neq x$ on a set in $U$, then
`Ultrafilter.map f U ≠ U`. -/
theorem not_map_eq_self_of_forall_ne {f : α → α} {U : Ultrafilter α} {S : Set α}
    (hSU : S ∈ U) (hne : ∀ x ∈ S, f x ≠ x) :
    Ultrafilter.map f U ≠ U := by
  intro hmap
  have hfix : {x : α | f x = x} ∈ U := (ultrafilter_rigidity_map_eq_self f U).mp hmap
  obtain ⟨x, hxS, hfx⟩ := U.nonempty_of_mem (Filter.inter_mem hSU hfix)
  exact hne x hxS hfx

/-- **Katětov–Rudin–Keisler Antisymmetry and Bijection-on-a-Member Theorem**: mutual
Rudin–Keisler reducibility $U \le_{\mathrm{RK}} V \wedge V \le_{\mathrm{RK}} U$ is equivalent
to the existence of $X \in U$, $Y \in V$, and a bijection $e : Y \simeq X$ inducing
$S \in U \iff \{y \in Y \mid e(y) \in S\} \in V$ for all $S \subseteq \alpha$. -/
theorem rudinKeisler_equiv_bijection_on_member {U : Ultrafilter α} {V : Ultrafilter β} :
    (rudinKeislerLE U V ∧ rudinKeislerLE V U) ↔
      ∃ X ∈ U, ∃ Y ∈ V, ∃ e : Y ≃ X,
        ∀ S : Set α, S ∈ U ↔ {y : β | ∃ hy : y ∈ Y, (e ⟨y, hy⟩ : α) ∈ S} ∈ V :=
  Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.trans
    Ultrafilter.rudinKeislerEquiv_iff_exists_equiv

/-- Mutual Rudin–Keisler reducibility coincides with `rudinKeislerEquiv`. -/
theorem rudinKeislerLE_and_symm_iff_rudinKeislerEquiv {U : Ultrafilter α} {V : Ultrafilter β} :
    (rudinKeislerLE U V ∧ rudinKeislerLE V U) ↔ rudinKeislerEquiv U V :=
  Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv

/-- Rudin–Keisler equivalence coincides with bijection on a member. -/
theorem rudinKeislerEquiv_iff_bijection_on_member {U : Ultrafilter α} {V : Ultrafilter β} :
    rudinKeislerEquiv U V ↔
      ∃ X ∈ U, ∃ Y ∈ V, ∃ e : Y ≃ X,
        ∀ S : Set α, S ∈ U ↔ {y : β | ∃ hy : y ∈ Y, (e ⟨y, hy⟩ : α) ∈ S} ∈ V :=
  Ultrafilter.rudinKeislerEquiv_iff_exists_equiv

end RudinKeislerAndPrincipal

/-! ### Section 2: Fubini Products Strictly Ascend in the Rudin–Keisler Order -/

section FubiniProductAscent

variable {α β : Type*}

/-- The left factor `U` is Rudin–Keisler below `U.fubiniProd V`. -/
theorem rudinKeislerLE_fubiniProd_left (U : Ultrafilter α) (V : Ultrafilter β) :
    rudinKeislerLE U (U.fubiniProd V) :=
  Ultrafilter.rudinKeislerLe_fubiniProd_left U V

/-- The right factor `V` is Rudin–Keisler below `U.fubiniProd V`. -/
theorem rudinKeislerLE_fubiniProd_right (U : Ultrafilter α) (V : Ultrafilter β) :
    rudinKeislerLE V (U.fubiniProd V) :=
  Ultrafilter.rudinKeislerLe_fubiniProd_right U V

/-- When `V` is nonprincipal, the first projection `Prod.fst` is not injective on any member
of `U.fubiniProd V`. -/
theorem not_isInjMod_fubiniProd_fst (U : Ultrafilter α) {V : Ultrafilter β}
    (hV : (V : Filter β).IsNonprincipal) :
    ¬ ((U.fubiniProd V : Ultrafilter (α × β)) : Filter (α × β)).IsInjMod Prod.fst := by
  rw [Filter.isInjMod_iff]
  rintro ⟨A, hA, hinj⟩
  rw [Ultrafilter.mem_coe, Ultrafilter.mem_fubiniProd_iff] at hA
  obtain ⟨x, hx⟩ := U.nonempty_of_mem hA
  obtain ⟨y₁, hy₁⟩ := V.nonempty_of_mem hx
  obtain ⟨y₂, hy₂, hyne⟩ := V.nonempty_of_mem (Filter.inter_mem hx (hV y₁))
  have hEq : (x, y₁) = (x, y₂) := hinj hy₁ hy₂ rfl
  exact hyne (congrArg Prod.snd hEq).symm

/-- When `V` is nonprincipal, `U` is strictly Rudin–Keisler below `U.fubiniProd V`. -/
theorem rudinKeislerLT_fubiniProd_left (U : Ultrafilter α) {V : Ultrafilter β}
    (hV : (V : Filter β).IsNonprincipal) :
    rudinKeislerLT U (U.fubiniProd V) := by
  have hlt :
      (Ultrafilter.map Prod.fst (U.fubiniProd V)).RudinKeislerLt (U.fubiniProd V) :=
    (Ultrafilter.rudinKeislerLt_map_iff_not_isInjMod Prod.fst (U.fubiniProd V)).mpr
      (not_isInjMod_fubiniProd_fst U hV)
  rwa [Ultrafilter.map_fst_fubiniProd] at hlt

/-- When `U` is nonprincipal, `V` is strictly Rudin–Keisler below `U.fubiniProd V`. -/
theorem rudinKeislerLT_fubiniProd_right {U : Ultrafilter α}
    (hU : (U : Filter α).IsNonprincipal) (V : Ultrafilter β) :
    rudinKeislerLT V (U.fubiniProd V) :=
  Ultrafilter.rudinKeislerLt_fubiniProd_right (PaperLib.Filter.IsNonprincipal.le_cofinite hU) V

private noncomputable def rkNatChain : ℕ → Ultrafilter ℕ
  | 0 => Filter.hyperfilter ℕ
  | n + 1 => Ultrafilter.map Nat.pairEquiv ((rkNatChain n).fubiniProd (Filter.hyperfilter ℕ))

private lemma isNonprincipal_hyperfilter_nat :
    (Filter.hyperfilter ℕ : Filter ℕ).IsNonprincipal :=
  PaperLib.Filter.isNonprincipal_iff_le_cofinite.mpr Filter.hyperfilter_le_cofinite

private lemma rkNatChain_step (n : ℕ) :
    rudinKeislerLT (rkNatChain n) (rkNatChain (n + 1)) := by
  have hlt : rudinKeislerLT (rkNatChain n) ((rkNatChain n).fubiniProd (Filter.hyperfilter ℕ)) :=
    rudinKeislerLT_fubiniProd_left (rkNatChain n) isNonprincipal_hyperfilter_nat
  have heq :
      rudinKeislerEquiv ((rkNatChain n).fubiniProd (Filter.hyperfilter ℕ))
        (rkNatChain (n + 1)) :=
    (rudinKeislerEquiv_map_equiv Nat.pairEquiv
      ((rkNatChain n).fubiniProd (Filter.hyperfilter ℕ))).symm
  exact hlt.trans_le heq.rudinKeislerLe

/-- Iterating `U ↦ map Nat.pairEquiv (U.fubiniProd (Filter.hyperfilter ℕ))` on $\mathbb{N}$
produces a strictly ascending chain in the Rudin–Keisler order. -/
theorem exists_strictly_ascending_rudinKeisler_chain :
    ∃ U : ℕ → Ultrafilter ℕ, ∀ m n : ℕ, m < n → rudinKeislerLT (U m) (U n) := by
  refine ⟨rkNatChain, fun m n hmn ↦ ?_⟩
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hmk | rfl
    · exact (ih hmk).trans (rkNatChain_step k)
    · exact rkNatChain_step m

end FubiniProductAscent

/-! ### Section 3: Countable Completeness & $\kappa$-Completeness under Rudin–Keisler -/

section CompletenessUnderRudinKeisler

/-- Downward preservation of $\kappa$-completeness under `rudinKeislerLE`: if
$U \le_{\mathrm{RK}} V$ and $V$ is $\kappa$-complete, then $U$ is $\kappa$-complete. -/
theorem isKappaComplete_of_rudinKeislerLE {κ : Cardinal.{u}} {α β : Type u}
    {U : Ultrafilter α} {V : Ultrafilter β} (hUV : rudinKeislerLE U V)
    (hV : (V : Filter β).IsKappaComplete κ) :
    (U : Filter α).IsKappaComplete κ := by
  rcases hUV with ⟨π, rfl⟩
  rw [Ultrafilter.coe_map]
  exact PaperLib.Filter.IsKappaComplete.map hV π

/-- Downward preservation of countable completeness (`CountableInterFilter`) under
`rudinKeislerLE`. -/
theorem countableInterFilter_of_rudinKeislerLE {α β : Type*}
    {U : Ultrafilter α} {V : Ultrafilter β} (hUV : rudinKeislerLE U V)
    (hV : CountableInterFilter (V : Filter β)) :
    CountableInterFilter (U : Filter α) := by
  rcases hUV with ⟨π, rfl⟩
  rw [Ultrafilter.coe_map]
  exact inferInstance

/-- Every countably complete ultrafilter on a countable type `α` is principal. -/
theorem isPrincipal_of_countableInterFilter_of_countable {α : Type*} [Countable α]
    (U : Ultrafilter α) (hU : CountableInterFilter (U : Filter α)) :
    IsPrincipalUltrafilter U := by
  by_contra hnot
  have hnp : (U : Filter α).IsNonprincipal :=
    isNonprincipal_iff_not_isPrincipalUltrafilter.mpr hnot
  have hinter : (⋂ x : α, ({x} : Set α)ᶜ) ∈ (U : Filter α) :=
    countable_iInter_mem.mpr fun x ↦ hnp x
  have hempty : (⋂ x : α, ({x} : Set α)ᶜ) = ∅ := by
    ext y
    simp
  rw [hempty] at hinter
  exact U.empty_notMem hinter

/-- Every countably complete ultrafilter on a type `α` of cardinality `#α ≤ ℵ₁` is principal
(Ulam's theorem via `Ultrafilter.not_countableInterFilter_of_card_le_aleph_one`). -/
theorem isPrincipal_of_countableInterFilter_of_card_le_aleph_one {α : Type u}
    (hcard : #α ≤ ℵ₁) (U : Ultrafilter α) (hU : CountableInterFilter (U : Filter α)) :
    IsPrincipalUltrafilter U := by
  by_contra hnot
  have hnp : (U : Filter α).IsNonprincipal :=
    isNonprincipal_iff_not_isPrincipalUltrafilter.mpr hnot
  exact Ultrafilter.not_countableInterFilter_of_card_le_aleph_one hcard U
    (fun x ↦ Ultrafilter.mem_coe.mp (hnp x)) hU

end CompletenessUnderRudinKeisler

/-! ### Section 4: General Selectivity (Ramsey / RK-Minimality) on Arbitrary Types -/

section GeneralSelectivity

/-- An ultrafilter `U` on an arbitrary type `α` is *selective* (or *Ramsey*) if `U` is
nonprincipal and every map $f : \alpha \to \alpha$ is either constant on a member of `U` or
injective on a member of `U`. -/
@[expose]
def IsSelectiveUltrafilter {α : Type*} (U : Ultrafilter α) : Prop :=
  (U : Filter α).IsNonprincipal ∧
    ∀ f : α → α, (∃ a : α, f ⁻¹' {a} ∈ U) ∨ (∃ X ∈ U, Set.InjOn f X)

/-- Unfolding equation for `IsSelectiveUltrafilter`. -/
theorem isSelectiveUltrafilter_def {α : Type*} (U : Ultrafilter α) :
    IsSelectiveUltrafilter U =
      ((U : Filter α).IsNonprincipal ∧
        ∀ f : α → α, (∃ a : α, f ⁻¹' {a} ∈ U) ∨ (∃ X ∈ U, Set.InjOn f X)) :=
  rfl

/-- Logical equivalence unfolding `IsSelectiveUltrafilter`. -/
@[grind =]
theorem isSelectiveUltrafilter_iff {α : Type*} {U : Ultrafilter α} :
    IsSelectiveUltrafilter U ↔
      (U : Filter α).IsNonprincipal ∧
        ∀ f : α → α, (∃ a : α, f ⁻¹' {a} ∈ U) ∨ (∃ X ∈ U, Set.InjOn f X) :=
  Iff.rfl

/-- Every selective ultrafilter is nonprincipal. -/
theorem IsSelectiveUltrafilter.isNonprincipal {α : Type*} {U : Ultrafilter α}
    (hU : IsSelectiveUltrafilter U) : (U : Filter α).IsNonprincipal :=
  hU.1

/-- No principal ultrafilter is selective. -/
theorem not_isSelectiveUltrafilter_of_isPrincipal {α : Type*} {U : Ultrafilter α}
    (hU : IsPrincipalUltrafilter U) : ¬ IsSelectiveUltrafilter U :=
  fun hsel ↦ (isPrincipalUltrafilter_iff_not_isNonprincipal.mp hU) hsel.isNonprincipal

/-- Arbitrary-codomain dichotomization for selective ultrafilters: if `U : Ultrafilter α` is
selective and `f : α → β` is any map into any type `β`, then `f` is constant on a member of `U`
or injective on a member of `U`. -/
theorem IsSelectiveUltrafilter.exists_preimage_mem_or_injOn {α : Type u} {β : Type v}
    {U : Ultrafilter α} (hU : IsSelectiveUltrafilter U) (f : α → β) :
    (∃ b : β, f ⁻¹' {b} ∈ U) ∨ (∃ X ∈ U, Set.InjOn f X) := by
  classical
  let sec : Set.range f → α := fun y ↦ y.2.choose
  have hsec : ∀ y : Set.range f, f (sec y) = y.1 := fun y ↦ y.2.choose_spec
  let g : α → α := fun x ↦ sec ⟨f x, x, rfl⟩
  have hfg : ∀ x : α, f (g x) = f x := fun x ↦ hsec ⟨f x, x, rfl⟩
  rcases hU.2 g with ⟨a, ha⟩ | ⟨X, hXU, hinj⟩
  · refine Or.inl ⟨f a, Filter.mem_of_superset ha fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [← hfg x, hx]
  · refine Or.inr ⟨X, hXU, fun x₁ hx₁ x₂ hx₂ hEq ↦ hinj hx₁ hx₂ ?_⟩
    have hsub : (⟨f x₁, x₁, rfl⟩ : Set.range f) = ⟨f x₂, x₂, rfl⟩ := Subtype.ext hEq
    exact congrArg sec hsub

/-- Arbitrary-codomain characterization of `IsSelectiveUltrafilter` over codomains in the same
universe `Type u`. -/
theorem isSelectiveUltrafilter_iff_forall_codomain {α : Type u} {U : Ultrafilter α} :
    IsSelectiveUltrafilter U ↔
      (U : Filter α).IsNonprincipal ∧
        ∀ {β : Type u} (f : α → β),
          (∃ b : β, f ⁻¹' {b} ∈ U) ∨ (∃ X ∈ U, Set.InjOn f X) :=
  ⟨fun hU ↦ ⟨hU.1, fun f ↦ hU.exists_preimage_mem_or_injOn f⟩,
    fun ⟨hnp, hall⟩ ↦ ⟨hnp, fun f ↦ hall f⟩⟩

/-- Rudin–Keisler minimality of selective ultrafilters among all nonprincipal ultrafilters
(even across distinct universes). -/
theorem IsSelectiveUltrafilter.rkMinimal {α : Type u} {β : Type v}
    {U : Ultrafilter α} {V : Ultrafilter β} (hU : IsSelectiveUltrafilter U)
    (hV : (V : Filter β).IsNonprincipal) (hVU : rudinKeislerLE V U) :
    rudinKeislerEquiv V U := by
  rcases hVU with ⟨π, rfl⟩
  rcases hU.exists_preimage_mem_or_injOn π with ⟨b, hb⟩ | ⟨X, hXU, hinj⟩
  · exfalso
    exact hV.not_singleton_mem b (Ultrafilter.mem_coe.mpr (Ultrafilter.mem_map.mpr hb))
  · exact ⟨π, X, hXU, hinj, rfl⟩

/-- **Rudin–Keisler Minimality Characterization of Selectivity**: an ultrafilter `U` is
selective if and only if `U` is nonprincipal and every nonprincipal ultrafilter `V` with
$V \le_{\mathrm{RK}} U$ satisfies $V \equiv_{\mathrm{RK}} U$. -/
theorem isSelectiveUltrafilter_iff_rkMinimal {α : Type u} {U : Ultrafilter α} :
    IsSelectiveUltrafilter U ↔
      (U : Filter α).IsNonprincipal ∧
        ∀ V : Ultrafilter α, (V : Filter α).IsNonprincipal →
          rudinKeislerLE V U → rudinKeislerEquiv V U := by
  refine ⟨fun hU ↦ ⟨hU.1, fun V hV hVU ↦ hU.rkMinimal hV hVU⟩, fun ⟨hnp, hmin⟩ ↦ ⟨hnp, fun f ↦ ?_⟩⟩
  rcases isPrincipalUltrafilter_or_isNonprincipal (Ultrafilter.map f U) with ⟨a, ha⟩ | hVnp
  · refine Or.inl ⟨a, ?_⟩
    rw [← Ultrafilter.mem_map (m := f) (f := U), ha]
    exact Ultrafilter.mem_pure.mpr rfl
  · obtain ⟨X, hXU, hinj⟩ :=
      (Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod f U).mp
        (hmin (Ultrafilter.map f U) hVnp ⟨f, rfl⟩)
    exact Or.inr ⟨X, hXU, hinj⟩

/-- Heterogeneous-type Rudin–Keisler minimality characterization of `IsSelectiveUltrafilter`. -/
theorem isSelectiveUltrafilter_iff_rkMinimal_forall_type {α : Type u} {U : Ultrafilter α} :
    IsSelectiveUltrafilter U ↔
      (U : Filter α).IsNonprincipal ∧
        ∀ {β : Type u} (V : Ultrafilter β), (V : Filter β).IsNonprincipal →
          rudinKeislerLE V U → rudinKeislerEquiv V U := by
  refine ⟨fun hU ↦ ⟨hU.1, fun V hV hVU ↦ hU.rkMinimal hV hVU⟩, fun ⟨hnp, hmin⟩ ↦ ?_⟩
  exact isSelectiveUltrafilter_iff_rkMinimal.mpr ⟨hnp, fun V hV hVU ↦ hmin V hV hVU⟩

/-- Partition selector property for selective ultrafilters over any index type `ι : Type v`. -/
theorem IsSelectiveUltrafilter.partition_selector {α : Type u} {ι : Type v}
    {U : Ultrafilter α} (hU : IsSelectiveUltrafilter U) (P : ι → Set α)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : (⋃ i, P i) = Set.univ) :
    (∃ i : ι, P i ∈ U) ∨ (∃ X ∈ U, ∀ i : ι, (X ∩ P i).Subsingleton) := by
  classical
  have hex : ∀ x : α, ∃ i : ι, x ∈ P i := fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  let f : α → ι := fun x ↦ (hex x).choose
  have hf_mem : ∀ x : α, x ∈ P (f x) := fun x ↦ (hex x).choose_spec
  have hpre : ∀ i : ι, f ⁻¹' {i} = P i := fun i ↦ by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hfx ↦ hfx ▸ hf_mem x, fun hxi ↦ Classical.byContradiction fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (hdisj hne) (hf_mem x) hxi
  rcases hU.exists_preimage_mem_or_injOn f with ⟨i, hi⟩ | ⟨X, hXU, hinj⟩
  · exact Or.inl ⟨i, hpre i ▸ hi⟩
  · refine Or.inr ⟨X, hXU, fun i x₁ hx₁ x₂ hx₂ ↦ hinj hx₁.1 hx₂.1 ?_⟩
    have h1 : f x₁ = i := by
      rw [← Set.mem_singleton_iff, ← Set.mem_preimage, hpre i]
      exact hx₁.2
    have h2 : f x₂ = i := by
      rw [← Set.mem_singleton_iff, ← Set.mem_preimage, hpre i]
      exact hx₂.2
    exact h1.trans h2.symm

/-- **Partition Selector Characterization of Selectivity**: an ultrafilter `U` on `α` is
selective if and only if `U` is nonprincipal and every indexed partition of `Set.univ` either
has a piece in `U` or admits a selector set `X ∈ U` meeting each piece in at most one point. -/
theorem isSelectiveUltrafilter_iff_partition_selector {α : Type u} {U : Ultrafilter α} :
    IsSelectiveUltrafilter U ↔
      (U : Filter α).IsNonprincipal ∧
        ∀ {ι : Type u} (P : ι → Set α),
          Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
          (⋃ i, P i) = Set.univ →
          (∃ i : ι, P i ∈ U) ∨ (∃ X ∈ U, ∀ i : ι, (X ∩ P i).Subsingleton) := by
  refine ⟨fun hU ↦ ⟨hU.1, fun P hdisj hcov ↦ hU.partition_selector P hdisj hcov⟩,
    fun ⟨hnp, hpart⟩ ↦ ⟨hnp, fun f ↦ ?_⟩⟩
  let P : α → Set α := fun a ↦ f ⁻¹' {a}
  have hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b) := fun a b hab ↦
    Set.disjoint_left.mpr fun x hxa hxb ↦ hab (hxa.symm.trans hxb)
  have hcov : (⋃ a, P a) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩
  rcases hpart P hdisj hcov with ⟨a, ha⟩ | ⟨X, hXU, hsub⟩
  · exact Or.inl ⟨a, ha⟩
  · exact Or.inr ⟨X, hXU, fun x₁ hx₁ x₂ hx₂ hEq ↦ hsub (f x₁) ⟨hx₁, rfl⟩ ⟨hx₂, hEq.symm⟩⟩

private lemma isNonprincipal_map_of_rudinKeislerEquiv {α : Type u} {β : Type v}
    {U : Ultrafilter α} {V : Ultrafilter β} (hUV : rudinKeislerEquiv U V)
    (hV : (V : Filter β).IsNonprincipal) : (U : Filter α).IsNonprincipal := by
  rcases hUV with ⟨π, Y, hYV, hinj, rfl⟩
  rw [Filter.isNonprincipal_iff]
  intro a
  rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
  by_cases ha : ∃ y₀ ∈ Y, π y₀ = a
  · rcases ha with ⟨y₀, hy₀Y, rfl⟩
    refine Filter.mem_of_superset (Filter.inter_mem hYV (hV y₀)) fun y ⟨hyY, hyne⟩ hEq ↦ ?_
    exact hyne (hinj hyY hy₀Y hEq)
  · refine Filter.mem_of_superset hYV fun y hyY hEq ↦ ha ⟨y, hyY, hEq⟩

private lemma isSelectiveUltrafilter_of_rudinKeislerEquiv_left {α : Type u} {β : Type v}
    {U : Ultrafilter α} {V : Ultrafilter β} (hUV : rudinKeislerEquiv U V)
    (hV : IsSelectiveUltrafilter V) : IsSelectiveUltrafilter U := by
  refine ⟨isNonprincipal_map_of_rudinKeislerEquiv hUV hV.1, fun f ↦ ?_⟩
  rcases hUV with ⟨π, Y, hYV, hinjπ, rfl⟩
  rcases hV.exists_preimage_mem_or_injOn (f ∘ π) with ⟨a, ha⟩ | ⟨Z, hZV, hinjfπ⟩
  · exact Or.inl ⟨a, ha⟩
  · refine Or.inr ⟨π '' (Z ∩ Y), Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset (Filter.inter_mem hZV hYV) (Set.subset_preimage_image π _)), ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hEq
    exact congrArg π (hinjfπ hy₁.1 hy₂.1 hEq)

/-- Rudin–Keisler equivalence invariance of `IsSelectiveUltrafilter` (even across distinct
universes). -/
theorem isSelectiveUltrafilter_iff_of_rudinKeislerEquiv {α : Type u} {β : Type v}
    {U : Ultrafilter α} {V : Ultrafilter β} (hUV : rudinKeislerEquiv U V) :
    IsSelectiveUltrafilter U ↔ IsSelectiveUltrafilter V :=
  ⟨fun hU ↦ isSelectiveUltrafilter_of_rudinKeislerEquiv_left hUV.symm hU,
    fun hV ↦ isSelectiveUltrafilter_of_rudinKeislerEquiv_left hUV hV⟩

/-- Bridge between general selectivity `IsSelectiveUltrafilter` on $\mathbb{N}$ and
`Ultrafilter.IsSelective`. -/
theorem isSelectiveUltrafilter_nat_iff_isSelective (U : Ultrafilter ℕ) :
    IsSelectiveUltrafilter U ↔ U.IsSelective := by
  rw [isSelectiveUltrafilter_iff, Ultrafilter.isSelective_iff,
    PaperLib.Filter.isNonprincipal_iff_le_cofinite]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ or_congr ?_ Iff.rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact Filter.isBoundedMod_iff.mpr ⟨a, Filter.mem_of_superset ha fun x hx ↦ le_of_eq hx⟩
  · intro hb
    rcases Filter.isBoundedMod_iff.mp hb with ⟨c, hc⟩
    have hsub : {x : ℕ | g x ≤ c} ⊆ ⋃ a ∈ Finset.range (c + 1), g ⁻¹' {a} := by
      intro x hx
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)) rfl
    have hunion : (⋃ a ∈ Finset.range (c + 1), g ⁻¹' {a}) ∈ U :=
      Filter.mem_of_superset hc hsub
    obtain ⟨a, -, ha⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff (Finset.range (c + 1)).finite_toSet).mp hunion
    exact ⟨a, ha⟩

end GeneralSelectivity

/-! ### Section 5: Normal & $\kappa$-Complete Ultrafilters — Kunen & Rowbottom -/

section NormalUltrafilters

/-- Every normal nonprincipal ultrafilter `U` on a well-ordered type `α` is selective. -/
theorem isSelectiveUltrafilter_of_isNormal {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {U : Ultrafilter α} (hnorm : (U : Filter α).IsNormal)
    (hnp : (U : Filter α).IsNonprincipal) :
    IsSelectiveUltrafilter U := by
  refine ⟨hnp, fun f ↦ ?_⟩
  let g : α → α := fun x ↦ WellFounded.min wellFounded_lt {y : α | f y = f x} ⟨x, rfl⟩
  have hg_mem : ∀ x : α, f (g x) = f x :=
    fun x ↦ WellFounded.min_mem wellFounded_lt {y : α | f y = f x} ⟨x, rfl⟩
  have hg_le : ∀ x : α, g x ≤ x :=
    fun x ↦ not_lt.mp (WellFounded.not_lt_min wellFounded_lt {y : α | f y = f x} rfl)
  have hg_eq : ∀ {x₁ x₂ : α}, f x₁ = f x₂ → g x₁ = g x₂ := fun {x₁ x₂} hEq ↦ by
    have h12 : g x₁ ≤ g x₂ := not_lt.mp
      (WellFounded.not_lt_min wellFounded_lt {y : α | f y = f x₁} ((hg_mem x₂).trans hEq.symm))
    have h21 : g x₂ ≤ g x₁ := not_lt.mp
      (WellFounded.not_lt_min wellFounded_lt {y : α | f y = f x₂} ((hg_mem x₁).trans hEq))
    exact le_antisymm h12 h21
  let A : Set α := {x : α | g x < x}
  rcases U.mem_or_compl_mem A with hA | hAc
  · obtain ⟨y₀, hy₀⟩ := U.exists_mem_of_isNormal hnorm hA (fun _ hx ↦ hx)
    refine Or.inl ⟨f y₀, Filter.mem_of_superset hy₀ fun x ⟨_, hgx⟩ ↦ ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← hg_mem x, hgx]
  · refine Or.inr ⟨Aᶜ, hAc, fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_⟩
    have h1 : g x₁ = x₁ := le_antisymm (hg_le x₁) (not_lt.mp hx₁)
    have h2 : g x₂ = x₂ := le_antisymm (hg_le x₂) (not_lt.mp hx₂)
    exact h1.symm.trans ((hg_eq hEq).trans h2)

/-- Every normal nonprincipal ultrafilter on a well-ordered type `α` is Rudin–Keisler minimal
among all nonprincipal ultrafilters. -/
theorem rkMinimal_of_isNormal {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v}
    {U : Ultrafilter α} {V : Ultrafilter β} (hnorm : (U : Filter α).IsNormal)
    (hUnp : (U : Filter α).IsNonprincipal) (hVnp : (V : Filter β).IsNonprincipal)
    (hVU : rudinKeislerLE V U) :
    rudinKeislerEquiv V U :=
  (isSelectiveUltrafilter_of_isNormal hnorm hUnp).rkMinimal hVnp hVU

/-- Every $\kappa$-complete nonprincipal ultrafilter `V` on `κ.ord.ToType`
(with $\aleph_0 < \kappa$) lies Rudin–Keisler above a normal $\kappa$-complete nonprincipal
ultrafilter `U` on `κ.ord.ToType`. -/
theorem exists_normal_rudinKeislerLE_of_isKappaComplete {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (V : Ultrafilter κ.ord.ToType) (hVcomp : (V : Filter κ.ord.ToType).IsKappaComplete κ)
    (hVnp : (V : Filter κ.ord.ToType).IsNonprincipal) :
    ∃ U : Ultrafilter κ.ord.ToType,
      (U : Filter κ.ord.ToType).IsNormal ∧
        (U : Filter κ.ord.ToType).IsKappaComplete κ ∧
        (U : Filter κ.ord.ToType).IsNonprincipal ∧
        rudinKeislerLE U V := by
  -- Step 1: Select a `<_V`-minimal non-constant function `f₀` on `κ.ord.ToType`
  have : CountableInterFilter (V : Filter κ.ord.ToType) :=
    PaperLib.Filter.IsKappaComplete.countableInterFilter hVcomp hκ
  let ltModV (g f : κ.ord.ToType → κ.ord.ToType) : Prop :=
    {x : κ.ord.ToType | g x < f x} ∈ V
  have hwf : WellFounded ltModV := PaperLib.Filter.wellFounded_ltMod (V : Filter κ.ord.ToType)
  let nonConst : Set (κ.ord.ToType → κ.ord.ToType) :=
    {f | ∀ c : κ.ord.ToType, {x : κ.ord.ToType | f x = c} ∉ V}
  have hid : (id : κ.ord.ToType → κ.ord.ToType) ∈ nonConst := fun c hmem ↦
    hVnp.not_singleton_mem c
      (Ultrafilter.mem_coe.mpr (by simpa only [id_eq, Set.ofPred_eq_eq_singleton] using hmem))
  let f₀ : κ.ord.ToType → κ.ord.ToType := hwf.min nonConst ⟨id, hid⟩
  have hf₀_mem : f₀ ∈ nonConst := hwf.min_mem nonConst ⟨id, hid⟩
  -- Step 2: Push `V` forward along `f₀` and verify normality, `κ`-completeness, and nonprincipality
  let U : Ultrafilter κ.ord.ToType := V.map f₀
  refine ⟨U, ?_, ?_, ?_, ⟨f₀, rfl⟩⟩
  · rw [Ultrafilter.isNormal_iff]
    intro A hA h hh
    have hlt : ltModV (h ∘ f₀) f₀ :=
      Filter.mem_of_superset (Ultrafilter.mem_map.mp hA) fun x hx ↦
        Set.isRegressiveOn_iff.mp hh (f₀ x) hx
    have hnot : ¬ ∀ c : κ.ord.ToType, {x : κ.ord.ToType | h (f₀ x) = c} ∉ V :=
      fun hmem ↦ hwf.not_lt_min nonConst hmem hlt
    push Not at hnot
    obtain ⟨c, hc⟩ := hnot
    have hcU : {y : κ.ord.ToType | h y = c} ∈ U := hc
    exact ⟨c, Filter.inter_mem hA hcU⟩
  · rw [Ultrafilter.coe_map]
    exact PaperLib.Filter.IsKappaComplete.map hVcomp f₀
  · rw [Filter.isNonprincipal_iff]
    intro c
    rw [Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem, Ultrafilter.mem_map]
    exact hf₀_mem c

/-- **Kunen's Characterization of Selective $\kappa$-Complete Ultrafilters**:
for $\aleph_0 < \kappa$, a $\kappa$-complete nonprincipal ultrafilter `U` on `κ.ord.ToType`
is selective (equivalently Rudin–Keisler minimal among nonprincipal ultrafilters) if and only
if `U` is Rudin–Keisler equivalent to a normal $\kappa$-complete nonprincipal ultrafilter. -/
theorem isSelectiveUltrafilter_iff_exists_normal_rkEquiv {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {U : Ultrafilter κ.ord.ToType} (hUcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hUnp : (U : Filter κ.ord.ToType).IsNonprincipal) :
    IsSelectiveUltrafilter U ↔
      ∃ N : Ultrafilter κ.ord.ToType,
        (N : Filter κ.ord.ToType).IsNormal ∧
          (N : Filter κ.ord.ToType).IsKappaComplete κ ∧
          (N : Filter κ.ord.ToType).IsNonprincipal ∧
          rudinKeislerEquiv U N := by
  refine ⟨fun hUsel ↦ ?_, ?_⟩
  · obtain ⟨N, hNnorm, hNcomp, hNnp, hNU⟩ :=
      exists_normal_rudinKeislerLE_of_isKappaComplete hκ U hUcomp hUnp
    exact ⟨N, hNnorm, hNcomp, hNnp, (hUsel.rkMinimal hNnp hNU).symm⟩
  · rintro ⟨N, hNnorm, -, hNnp, hUN⟩
    exact (isSelectiveUltrafilter_iff_of_rudinKeislerEquiv hUN).mpr
      (isSelectiveUltrafilter_of_isNormal hNnorm hNnp)

private lemma not_lt_mem_of_isNormal_of_map_eq {α : Type*} [LT α] {W W' : Ultrafilter α}
    (hWnorm : (W : Filter α).IsNormal) (hW'np : (W' : Filter α).IsNonprincipal)
    {h : α → α} (hmap : Ultrafilter.map h W = W') :
    {x : α | h x < x} ∉ W := by
  intro hlt
  obtain ⟨c, hc⟩ := W.exists_mem_of_isNormal hWnorm hlt (fun _ hx ↦ hx)
  have hpre : h ⁻¹' {c} ∈ W := Filter.mem_of_superset hc fun _ hx ↦ hx.2
  have hsing : ({c} : Set α) ∈ W' := hmap ▸ Ultrafilter.mem_map.mpr hpre
  exact hW'np.not_singleton_mem c hsing

/-- **Uniqueness of Normal Ultrafilters per Rudin–Keisler Class**: if `U` and `V` are normal
nonprincipal ultrafilters on a linearly ordered type `α` (in particular on `κ.ord.ToType`) with
$U \equiv_{\mathrm{RK}} V$, then `U = V`. -/
theorem eq_of_isNormal_of_rudinKeislerEquiv {α : Type*} [LinearOrder α]
    {U V : Ultrafilter α} (hUnorm : (U : Filter α).IsNormal)
    (hUnp : (U : Filter α).IsNonprincipal)
    (hVnorm : (V : Filter α).IsNormal)
    (hVnp : (V : Filter α).IsNonprincipal)
    (hUV : rudinKeislerEquiv U V) :
    U = V := by
  obtain ⟨⟨f, hmapf⟩, ⟨g, hmapg⟩⟩ := rudinKeislerLE_and_symm_iff_rudinKeislerEquiv.mpr hUV
  have hle1 : {x : α | x ≤ f x} ∈ V := by
    have hnot : {x : α | f x < x} ∉ V := not_lt_mem_of_isNormal_of_map_eq hVnorm hUnp hmapf
    simpa only [Set.compl_ofPred, not_lt] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hle2 : {x : α | f x ≤ g (f x)} ∈ V := by
    have hnot : {y : α | g y < y} ∉ U := not_lt_mem_of_isNormal_of_map_eq hUnorm hVnp hmapg
    have hUmem : {y : α | y ≤ g y} ∈ U := by
      simpa only [Set.compl_ofPred, not_lt] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
    rwa [← hmapf, Ultrafilter.mem_map] at hUmem
  have hfix_gf : {x : α | (g ∘ f) x = x} ∈ V := by
    rw [← ultrafilter_rigidity_map_eq_self (g ∘ f) V, ← V.map_map f g, hmapf, hmapg]
  have hfix_f : {x : α | f x = x} ∈ V := by
    filter_upwards [hle1, hle2, hfix_gf] with x hx1 hx2 hx3
    exact le_antisymm (hx2.trans_eq hx3) hx1
  exact hmapf.symm.trans ((ultrafilter_rigidity_map_eq_self f V).mpr hfix_f)

/-- Finite-color generalization of Rowbottom's theorem: for any normal ultrafilter `U` on `(α, <)`
and any coloring $c : \alpha \to \alpha \to \gamma$ with `[Finite γ]`, there
exist $H \in U$ and $b : \gamma$ with $c(x, y) = b$ for all $x < y$ in $H$. -/
theorem exists_homogeneous_finite_of_isNormal {α γ : Type*} [LT α] [Finite γ]
    {U : Ultrafilter α} (hUnorm : (U : Filter α).IsNormal) (c : α → α → γ) :
    ∃ H ∈ U, ∃ b : γ, ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = b := by
  classical
  have hrow : ∀ x : α, ∃ bx : γ, {y : α | c x y = bx} ∈ U := fun x ↦ by
    have hev : ∀ᶠ y in (U : Filter α), ∃ bx : γ, c x y = bx :=
      Filter.Eventually.of_forall fun y ↦ ⟨c x y, rfl⟩
    exact U.eventually_exists_iff.mp hev
  let bOf : α → γ := fun x ↦ (hrow x).choose
  let A : α → Set α := fun x ↦ {y : α | c x y = bOf x}
  have hA : ∀ x : α, A x ∈ U := fun x ↦ (hrow x).choose_spec
  have hcol : ∃ b : γ, {x : α | bOf x = b} ∈ U :=
    U.eventually_exists_iff.mp (Filter.Eventually.of_forall fun x ↦ ⟨bOf x, rfl⟩)
  obtain ⟨b, hB⟩ := hcol
  refine ⟨{x : α | bOf x = b} ∩ Set.diagInter A,
    Filter.inter_mem hB (hUnorm.diagInter_mem hA), b, ?_⟩
  rintro x ⟨hxb, -⟩ y ⟨-, hydiag⟩ hxy
  exact (Set.mem_diagInter_iff.mp hydiag x hxy).trans hxb

/-- **Rowbottom / Ramsey Two-Coloring Theorem**: for any normal ultrafilter `U` on `(α, <)`
(in particular any normal $\kappa$-complete nonprincipal ultrafilter on `κ.ord.ToType`) and any
two-coloring $c : \alpha \to \alpha \to \mathrm{Bool}$, there exist a homogeneous set $H \in U$
and a color $b : \mathrm{Bool}$ such that $c(x, y) = b$ for all $x, y \in H$ with $x < y$. -/
theorem exists_homogeneous_of_isNormal {α : Type*} [LT α] {U : Ultrafilter α}
    (hUnorm : (U : Filter α).IsNormal) (c : α → α → Bool) :
    ∃ H ∈ U, ∃ b : Bool, ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = b :=
  exists_homogeneous_finite_of_isNormal hUnorm c

end NormalUltrafilters

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Examples on $\mathbb{N}$ -/

section Examples

-- Positive check: `pure 0 : Ultrafilter ℕ` is a principal ultrafilter.
example : IsPrincipalUltrafilter (pure 0 : Ultrafilter ℕ) :=
  isPrincipalUltrafilter_pure 0

-- Negative check: `Filter.hyperfilter ℕ` is not a principal ultrafilter.
example : ¬ IsPrincipalUltrafilter (Filter.hyperfilter ℕ) :=
  fun hp ↦ (isPrincipalUltrafilter_iff_not_isNonprincipal.mp hp) isNonprincipal_hyperfilter_nat

-- Strict Rudin–Keisler separation: `pure 0 <_{RK} Filter.hyperfilter ℕ`.
example : rudinKeislerLT (pure 0 : Ultrafilter ℕ) (Filter.hyperfilter ℕ) :=
  rudinKeislerLT_of_isPrincipal_of_isNonprincipal
    (isPrincipalUltrafilter_pure 0) isNonprincipal_hyperfilter_nat

-- Strict Fubini-product separation:
-- `Filter.hyperfilter ℕ <_{RK} (Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)`.
example :
    rudinKeislerLT (Filter.hyperfilter ℕ)
      ((Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)) :=
  rudinKeislerLT_fubiniProd_left (Filter.hyperfilter ℕ) isNonprincipal_hyperfilter_nat

-- Negative selectivity check: `pure 0 : Ultrafilter ℕ` is not selective.
example : ¬ IsSelectiveUltrafilter (pure 0 : Ultrafilter ℕ) :=
  not_isSelectiveUltrafilter_of_isPrincipal (isPrincipalUltrafilter_pure 0)

-- Negative selectivity check:
-- `(Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)` is nonprincipal and non-selective.
example :
    ¬ IsSelectiveUltrafilter
      ((Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)) := by
  intro hsel
  rcases hsel.exists_preimage_mem_or_injOn Prod.fst with ⟨a, ha⟩ | ⟨X, hX, hinj⟩
  · have hmem : ({a} : Set ℕ) ∈ Filter.hyperfilter ℕ := by
      simpa only [Ultrafilter.map_fst_fubiniProd] using (Ultrafilter.mem_map.mpr ha)
    exact isNonprincipal_hyperfilter_nat.not_singleton_mem a hmem
  · exact not_isInjMod_fubiniProd_fst (Filter.hyperfilter ℕ) isNonprincipal_hyperfilter_nat
      ⟨X, hX, hinj⟩

end Examples

end PaperLib.SetTheory.Ultrafilter.RudinKeisler
