module

public import PaperLib.Order.Filter.FubiniSum
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Ordinal.Family

/-!
# Filter Positivity, Almost Injectivity, and Puritz Skies Modulo Filters

This module develops $F$-positive sets (`Filter.IsPositiveSet`), boundedness and non-constancy
modulo a filter (`Filter.IsBoundedMod`, `Filter.IsNonconstantMod`), almost injective
(finite-to-one) maps modulo a filter (`Filter.IsAlmostInjMod`), and Puritz's strict sky inequality,
weak sky dominance, and sky equivalence (`Filter.PuritzSkyLt`, `Filter.PuritzSkyGe`,
`Filter.PuritzSkyEquiv`) together with their Fubini-sum lifting properties, infinite-fiber
characterizations on $\mathbb{N}$, and Zorn ultrafilter-extension theorems.

## Main declarations

- `Filter.IsPositiveSet`, `Filter.IsBoundedMod`, `Filter.IsNonconstantMod`,
  `Filter.IsAlmostInjMod`: filter positivity $X \in F^+$, boundedness and non-constancy modulo $F$,
  and finite-to-one maps modulo $F$.
- `Filter.PuritzSkyLt`, `Filter.PuritzSkyGe`, `Filter.PuritzSkyEquiv`: Puritz strict sky inequality,
  weak sky dominance, and sky equivalence modulo $F$, with transitivity under monotone majorants,
  on locally finite join-semilattices with bottom, on $\mathbb{N}$, and on `Ordinal`.
- `Filter.puritzSkyGe_iff_exists_mem_forall_image_finite`,
  `Filter.puritzSkyLt_iff_forall_isPositiveSet_exists_infinite_const_and_image`,
  `Filter.puritzSkyGe_id_iff_isAlmostInjMod`, `Filter.puritzSkyEquiv_id_iff_isAlmostInjMod`:
  infinite-fiber characterizations of Puritz skies for $\mathbb{N}$-valued maps.
- `Filter.exists_ultrafilter_le_of_split_and_sInf`,
  `Filter.exists_ultrafilter_le_not_isAlmostInjMod`,
  `Filter.exists_ultrafilter_le_puritzSkyLt`: Zorn ultrafilter-extension theorems preserving
  failure of almost injectivity and strict Puritz sky separation.

## Source correspondence

- `def:filter_positive_and_mod_relations`: `Filter.IsPositiveSet`, `Filter.IsBoundedMod`,
  `Filter.IsNonconstantMod`, `Filter.IsAlmostInjMod`.
- `lem:filter_positive_and_mod_properties`: `Filter.isPositiveSet_iff_inf_principal_neBot`,
  `Filter.isPositiveSet_iff_forall_mem_inter_nonempty`, `Filter.IsPositiveSet.nonempty`,
  `Filter.IsPositiveSet.neBot`, `Filter.IsPositiveSet.inter_or_inter_compl`,
  `Filter.isPositiveSet_inf_principal_iff`, `Filter.isPositiveSet_cofinite_iff`,
  `Filter.isPositiveSet_cofinite_range_two_mul`, `Filter.not_isPositiveSet_cofinite_singleton`,
  `Ultrafilter.isPositiveSet_coe_iff`, `Filter.IsBoundedMod.mono_filter`,
  `Filter.IsBoundedMod.congr`, `Filter.isBoundedMod_congr`, `Filter.isBoundedMod_map_iff`,
  `Filter.isBoundedMod_cofinite_mod_two`, `Filter.not_isBoundedMod_cofinite_id`,
  `Filter.IsNonconstantMod.mono_filter`, `Filter.IsNonconstantMod.congr`,
  `Filter.isNonconstantMod_congr`, `Filter.isNonconstantMod_map_iff`,
  `Ultrafilter.not_isBoundedMod_iff_isNonconstantMod`,
  `Ultrafilter.not_isNonconstantMod_iff_exists_eventuallyEq_const`,
  `Filter.isNonconstantMod_cofinite_id`, `Filter.not_isNonconstantMod_cofinite_const`,
  `Ultrafilter.eventually_lt_iff_not_eventuallyLE`, `Filter.IsInjMod.isAlmostInjMod`,
  `Filter.IsAlmostInjMod.mono_filter`, `Filter.IsAlmostInjMod.congr`, `Filter.isAlmostInjMod_congr`,
  `Filter.IsAlmostInjMod.comp`, `Filter.IsAlmostInjMod.of_comp`,
  `Filter.isAlmostInjMod_comp_iff_of_forall_fiber_finite`, `Filter.not_isAlmostInjMod_iff`,
  `Filter.isAlmostInjMod_cofinite_div_two`, `Filter.not_isAlmostInjMod_cofinite_mod_two`.
- `def:puritz_skies`: `Filter.PuritzSkyLt`, `Filter.PuritzSkyGe`, `Filter.PuritzSkyEquiv`.
- `thm:puritz_skies_and_zorn_extension`: `Filter.puritzSkyGe_refl`,
  `Filter.PuritzSkyGe.trans_of_exists_monotone`, `Filter.PuritzSkyLt.trans_of_exists_monotone`,
  `Filter.PuritzSkyGe.trans_of_locallyFiniteOrderBot`,
  `Filter.PuritzSkyLt.trans_of_locallyFiniteOrderBot`, `Filter.PuritzSkyGe.trans`,
  `Filter.PuritzSkyLt.trans`, `Filter.PuritzSkyGe.trans_ordinal`,
  `Filter.PuritzSkyLt.trans_ordinal`, `Filter.PuritzSkyEquiv.refl`, `Filter.PuritzSkyEquiv.symm`,
  `Filter.PuritzSkyEquiv.trans_of_exists_monotone`,
  `Filter.PuritzSkyEquiv.trans_of_locallyFiniteOrderBot`, `Filter.PuritzSkyEquiv.trans`,
  `Filter.PuritzSkyEquiv.trans_ordinal`, `Filter.puritzSkyGe_const_right_of_isBoundedMod`,
  `Filter.puritzSkyGe_const`, `Filter.puritzSkyEquiv_const_iff_isBoundedMod`,
  `Filter.puritzSkyGe_id_left`, `Ultrafilter.puritzSkyLt_dfubiniSum_of_eventually`,
  `Ultrafilter.puritzSkyLt_fubiniSum_of_eventually`, `Filter.PuritzSkyLt.not_puritzSkyGe`,
  `Ultrafilter.puritzSkyLt_iff_not_puritzSkyGe`, `Filter.not_puritzSkyGe_iff_forall_isPositiveSet`,
  `Filter.puritzSkyGe_iff_exists_mem_forall_image_finite`,
  `Filter.not_puritzSkyGe_iff_forall_mem_exists_image_infinite`,
  `Filter.not_puritzSkyGe_iff_forall_mem_exists_infinite_const_and_image`,
  `Filter.puritzSkyLt_iff_forall_isPositiveSet_exists_infinite_const_and_image`,
  `Filter.not_isAlmostInjMod_of_not_puritzSkyGe`, `Filter.puritzSkyGe_id_iff_isAlmostInjMod`,
  `Filter.puritzSkyEquiv_id_iff_isAlmostInjMod`,
  `Filter.not_puritzSkyGe_id_iff_forall_mem_exists_infinite_const`,
  `Filter.puritzSkyLt_id_iff_forall_isPositiveSet_exists_infinite_const`,
  `Ultrafilter.puritzSkyLt_id_iff_not_isAlmostInjMod`, `Filter.puritzSkyLt_cofinite_const_zero_id`,
  `Filter.not_puritzSkyLt_cofinite_id`, `Filter.puritzSkyGe_cofinite_div_two_id`,
  `Filter.not_puritzSkyGe_cofinite_mod_two_id`, `Filter.puritzSkyEquiv_cofinite_div_two_id`,
  `Filter.not_puritzSkyEquiv_cofinite_mod_two_id`,
  `Filter.not_isAlmostInjMod_inf_principal_or_compl`, `Filter.not_isAlmostInjMod_sInf_of_isChain`,
  `Filter.exists_ultrafilter_le_of_split_and_sInf`,
  `Filter.exists_ultrafilter_le_not_isAlmostInjMod`,
  `Filter.neBot_inf_principal_lt_of_not_puritzSkyGe`, `Filter.not_puritzSkyGe_inf_principal_lt`,
  `Filter.not_puritzSkyGe_inf_principal_or_compl`, `Filter.not_puritzSkyGe_sInf_of_isChain`,
  `Filter.exists_ultrafilter_le_puritzSkyLt`.
-/

@[expose] public section

section FilterPositivity

namespace Filter

variable {α β γ : Type*}

/-- A subset $X \subseteq \alpha$ is *$F$-positive* ($X \in F^+$) if its complement $X^c$ does not
belong to the filter $F$. -/
def IsPositiveSet (F : Filter α) (X : Set α) : Prop := Xᶜ ∉ F

/-- Definitional unfolding of `Filter.IsPositiveSet`. -/
lemma isPositiveSet_def (F : Filter α) (X : Set α) : F.IsPositiveSet X = (Xᶜ ∉ F) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsPositiveSet`. -/
@[simp, grind =] lemma isPositiveSet_iff {F : Filter α} {X : Set α} : F.IsPositiveSet X ↔ Xᶜ ∉ F :=
  Iff.rfl

/-- A subset $X \subseteq \alpha$ is $F$-positive if and only if $x \in X$ holds frequently along
$F$. -/
lemma isPositiveSet_iff_frequently {F : Filter α} {X : Set α} :
    F.IsPositiveSet X ↔ ∃ᶠ x in F, x ∈ X := Iff.rfl

/-- A subset $X \subseteq \alpha$ is $F$-positive if and only if the restricted filter
`F ⊓ Filter.principal X` is proper (`Filter.NeBot`). -/
lemma isPositiveSet_iff_inf_principal_neBot {F : Filter α} {X : Set α} :
    F.IsPositiveSet X ↔ (F ⊓ Filter.principal X).NeBot := by
  rw [isPositiveSet_iff_frequently, Filter.frequently_iff_neBot]
  rfl

/-- A subset $X \subseteq \alpha$ is $F$-positive if and only if $A \cap X$ is nonempty for every
$A \in F$. -/
lemma isPositiveSet_iff_forall_mem_inter_nonempty {F : Filter α} {X : Set α} :
    F.IsPositiveSet X ↔ ∀ A ∈ F, (A ∩ X).Nonempty := by
  rw [isPositiveSet_iff_frequently, Filter.frequently_iff]
  exact ⟨fun h A hA ↦ let ⟨x, hxA, hxX⟩ := h hA; ⟨x, hxA, hxX⟩,
    fun h A hA ↦ let ⟨x, hxA, hxX⟩ := h A hA; ⟨x, hxA, hxX⟩⟩

/-- Every $F$-positive set $X \subseteq \alpha$ is nonempty. -/
lemma IsPositiveSet.nonempty {F : Filter α} {X : Set α} (hX : F.IsPositiveSet X) : X.Nonempty := by
  obtain ⟨x, -, hx⟩ := isPositiveSet_iff_forall_mem_inter_nonempty.mp hX Set.univ Filter.univ_mem
  exact ⟨x, hx⟩

/-- If $F$ admits an $F$-positive set, then $F$ is proper (`Filter.NeBot`). -/
lemma IsPositiveSet.neBot {F : Filter α} {X : Set α} (hX : F.IsPositiveSet X) : F.NeBot :=
  ⟨fun hF ↦ hX (hF ▸ Filter.mem_bot)⟩

/-- Upward set-monotonicity of `Filter.IsPositiveSet`: supersets of $F$-positive sets are
$F$-positive. -/
lemma IsPositiveSet.mono {F : Filter α} {X Y : Set α} (hX : F.IsPositiveSet X) (hXY : X ⊆ Y) :
    F.IsPositiveSet Y := fun hYc ↦ hX (Filter.mem_of_superset hYc (Set.compl_subset_compl.mpr hXY))

/-- Filter-monotonicity of `Filter.IsPositiveSet`: an $F$-positive set is $G$-positive for every
coarser filter $G \ge F$. -/
lemma IsPositiveSet.of_le {F G : Filter α} {X : Set α} (hFG : F ≤ G) (hX : F.IsPositiveSet X) :
    G.IsPositiveSet X := fun hXc ↦ hX (hFG hXc)

/-- Every member of a proper (`Filter.NeBot`) filter $F$ is $F$-positive. -/
lemma IsPositiveSet.of_mem {F : Filter α} [F.NeBot] {X : Set α} (hX : X ∈ F) : F.IsPositiveSet X :=
  fun hXc ↦ Filter.empty_notMem F (Set.inter_compl_self X ▸ Filter.inter_mem hX hXc)

/-- Intersecting an $F$-positive set $X$ with a member $A \in F$ preserves $F$-positivity. -/
lemma IsPositiveSet.inter_mem {F : Filter α} {X A : Set α} (hX : F.IsPositiveSet X) (hA : A ∈ F) :
    F.IsPositiveSet (X ∩ A) := by
  rw [isPositiveSet_iff_forall_mem_inter_nonempty] at hX ⊢
  intro B hB
  obtain ⟨x, hxBA, hxX⟩ := hX (B ∩ A) (Filter.inter_mem hB hA); exact ⟨x, hxBA.1, hxX, hxBA.2⟩

/-- Filter-positive splitting lemma: if $X \in F^+$, then for every subset $Y \subseteq \alpha$,
either $X \cap Y \in F^+$ or $X \cap Y^c \in F^+$. -/
theorem IsPositiveSet.inter_or_inter_compl {F : Filter α} {X : Set α}
    (hX : F.IsPositiveSet X) (Y : Set α) :
    F.IsPositiveSet (X ∩ Y) ∨ F.IsPositiveSet (X ∩ Yᶜ) := by
  by_contra! h
  rcases h with ⟨h₁, h₂⟩
  rw [isPositiveSet_iff, not_not] at h₁ h₂
  refine hX (Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun x ⟨hx₁, hx₂⟩ hxX ↦ ?_)
  by_cases hxY : x ∈ Y
  · exact hx₁ ⟨hxX, hxY⟩
  · exact hx₂ ⟨hxX, hxY⟩

/-- A set $X$ is positive modulo `F ⊓ Filter.principal Y` if and only if $X \cap Y$ is positive
modulo $F$. -/
lemma isPositiveSet_inf_principal_iff {F : Filter α} {Y X : Set α} :
    (F ⊓ Filter.principal Y).IsPositiveSet X ↔ F.IsPositiveSet (X ∩ Y) := by
  rw [isPositiveSet_iff_inf_principal_neBot, isPositiveSet_iff_inf_principal_neBot,
    inf_assoc, Filter.inf_principal, Set.inter_comm]

/-- A subset $X \subseteq \alpha$ is positive modulo `Filter.cofinite` if and only if $X$ is
infinite. -/
lemma isPositiveSet_cofinite_iff {X : Set α} :
    (Filter.cofinite : Filter α).IsPositiveSet X ↔ X.Infinite := by
  rw [isPositiveSet_iff_inf_principal_neBot, Filter.cofinite_inf_principal_neBot_iff]

/-- The empty set is never $F$-positive for any filter $F$. -/
lemma not_isPositiveSet_empty (F : Filter α) : ¬ F.IsPositiveSet (∅ : Set α) := by
  simp

/-- The whole carrier `Set.univ` is $F$-positive for every proper (`Filter.NeBot`) filter $F$. -/
lemma isPositiveSet_univ (F : Filter α) [F.NeBot] : F.IsPositiveSet (Set.univ : Set α) :=
  IsPositiveSet.of_mem Filter.univ_mem

/-- Positive non-vacuity witness for `Filter.IsPositiveSet`: the set of even natural numbers is
positive with respect to `Filter.cofinite` on $\mathbb{N}$. -/
theorem isPositiveSet_cofinite_range_two_mul :
    (Filter.cofinite : Filter ℕ).IsPositiveSet (Set.range fun k : ℕ ↦ 2 * k) :=
  isPositiveSet_cofinite_iff.mpr (Set.infinite_range_of_injective fun _ _ hij ↦ by omega)

/-- Negative non-tautology witness for `Filter.IsPositiveSet`: a singleton $\{n\}$ is not positive
with respect to `Filter.cofinite` on $\mathbb{N}$. -/
theorem not_isPositiveSet_cofinite_singleton (n : ℕ) :
    ¬ (Filter.cofinite : Filter ℕ).IsPositiveSet ({n} : Set ℕ) :=
  isPositiveSet_cofinite_iff.not.mpr (Set.not_infinite.mpr (Set.finite_singleton n))

/-- Ultrafilter positivity dichotomy: for an ultrafilter $U$, a subset $X \subseteq \alpha$ is
$U$-positive if and only if $X \in U$. -/
theorem _root_.Ultrafilter.isPositiveSet_coe_iff (U : Ultrafilter α) (X : Set α) :
    Filter.IsPositiveSet (U : Filter α) X ↔ X ∈ U := by
  rw [isPositiveSet_iff, Ultrafilter.mem_coe, Ultrafilter.compl_notMem_iff]

/-- A map $f : \alpha \to \beta$ into a type equipped with `≤` is *bounded modulo* $F$ if there
exists $c \in \beta$ such that $f(x) \le c$ eventually along $F$. -/
def IsBoundedMod [LE β] (F : Filter α) (f : α → β) : Prop := ∃ c : β, ∀ᶠ x in F, f x ≤ c

/-- Definitional unfolding of `Filter.IsBoundedMod`. -/
lemma isBoundedMod_def [LE β] (F : Filter α) (f : α → β) :
    F.IsBoundedMod f = ∃ c : β, ∀ᶠ x in F, f x ≤ c := rfl

/-- Logical equivalence unfolding `Filter.IsBoundedMod`. -/
@[simp, grind =] lemma isBoundedMod_iff [LE β] {F : Filter α} {f : α → β} :
    F.IsBoundedMod f ↔ ∃ c : β, ∀ᶠ x in F, f x ≤ c := Iff.rfl

/-- `F.IsBoundedMod f` is equivalent to Mathlib's `F.IsBoundedUnder (· ≤ ·) f`. -/
lemma isBoundedMod_iff_isBoundedUnder [LE β] {F : Filter α} {f : α → β} :
    F.IsBoundedMod f ↔ F.IsBoundedUnder (· ≤ ·) f := by
  simp only [isBoundedMod_iff, Filter.IsBoundedUnder, Filter.IsBounded, Filter.eventually_map]

/-- Every constant map into a preordered type $\beta$ is bounded modulo any filter $F$. -/
lemma IsBoundedMod.const [Preorder β] (F : Filter α) (c : β) : F.IsBoundedMod (fun _ : α ↦ c) :=
  ⟨c, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Boundedness modulo a filter is preserved when passing to a finer filter $F \le G$. -/
lemma IsBoundedMod.mono_filter [LE β] {F G : Filter α} {f : α → β}
    (hFG : F ≤ G) (hf : G.IsBoundedMod f) :
    F.IsBoundedMod f := let ⟨c, hc⟩ := hf; ⟨c, hc.filter_mono hFG⟩

/-- Boundedness modulo $F$ into a preorder $\beta$ is preserved under eventual equality
$f =_F g$. -/
lemma IsBoundedMod.congr [Preorder β] {F : Filter α} {f g : α → β}
    (hfg : f =ᶠ[F] g) (hf : F.IsBoundedMod f) :
    F.IsBoundedMod g := let ⟨c, hc⟩ := hf; ⟨c, hfg.symm.le.trans hc⟩

/-- Eventual equality $f =_F g$ preserves boundedness modulo $F$ into a preorder $\beta$ as an
equivalence. -/
lemma isBoundedMod_congr [Preorder β] {F : Filter α} {f g : α → β} (hfg : f =ᶠ[F] g) :
    F.IsBoundedMod f ↔ F.IsBoundedMod g := ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Downward monotonicity of `Filter.IsBoundedMod`: if $g \le_F f$ and $f$ is bounded modulo $F$,
then $g$ is bounded modulo $F$. -/
lemma IsBoundedMod.of_eventuallyLE [Preorder β] {F : Filter α} {f g : α → β}
    (hfg : g ≤ᶠ[F] f) (hf : F.IsBoundedMod f) :
    F.IsBoundedMod g := let ⟨c, hc⟩ := hf; ⟨c, hfg.trans hc⟩

/-- Pullback equivalence for boundedness modulo a pushforward filter `Filter.map π F`. -/
lemma isBoundedMod_map_iff [LE β] {F : Filter γ} {π : γ → α} {f : α → β} :
    (Filter.map π F).IsBoundedMod f ↔ F.IsBoundedMod (f ∘ π) := by
  simp only [isBoundedMod_iff, Filter.eventually_map, Function.comp_apply]

/-- Positive non-vacuity witness for `Filter.IsBoundedMod`: the parity map $n \mapsto n \bmod 2$ is
bounded modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem isBoundedMod_cofinite_mod_two :
    (Filter.cofinite : Filter ℕ).IsBoundedMod (fun n : ℕ ↦ n % 2) :=
  ⟨1, Filter.Eventually.of_forall fun n ↦ Nat.le_of_lt_succ (Nat.mod_lt n (by omega))⟩

/-- Negative non-tautology witness for `Filter.IsBoundedMod`: the identity map on $\mathbb{N}$ is
not bounded modulo `Filter.cofinite`. -/
theorem not_isBoundedMod_cofinite_id :
    ¬ (Filter.cofinite : Filter ℕ).IsBoundedMod (id : ℕ → ℕ) := by
  rintro ⟨c, hc⟩
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  have h₁ : max N (c + 1) ≤ c := hN (max N (c + 1)) (le_max_left _ _)
  have h₂ : c + 1 ≤ max N (c + 1) := le_max_right _ _
  omega

/-- A map $f : \alpha \to \beta$ is *non-constant modulo* $F$ if for every $c \in \beta$,
$f(x) \neq c$ eventually along $F$. -/
def IsNonconstantMod (F : Filter α) (f : α → β) : Prop := ∀ c : β, ∀ᶠ x in F, f x ≠ c

/-- Definitional unfolding of `Filter.IsNonconstantMod`. -/
lemma isNonconstantMod_def (F : Filter α) (f : α → β) :
    F.IsNonconstantMod f = ∀ c : β, ∀ᶠ x in F, f x ≠ c := rfl

/-- Logical equivalence unfolding `Filter.IsNonconstantMod`. -/
@[simp, grind =] lemma isNonconstantMod_iff {F : Filter α} {f : α → β} :
    F.IsNonconstantMod f ↔ ∀ c : β, ∀ᶠ x in F, f x ≠ c := Iff.rfl

/-- Non-constancy modulo a filter is preserved when passing to a finer filter $F \le G$. -/
lemma IsNonconstantMod.mono_filter {F G : Filter α} {f : α → β}
    (hFG : F ≤ G) (hf : G.IsNonconstantMod f) :
    F.IsNonconstantMod f := fun c ↦ (hf c).filter_mono hFG

/-- Non-constancy modulo $F$ is preserved under eventual equality $f =_F g$. -/
lemma IsNonconstantMod.congr {F : Filter α} {f g : α → β}
    (hfg : f =ᶠ[F] g) (hf : F.IsNonconstantMod f) :
    F.IsNonconstantMod g := by
  intro c
  filter_upwards [hfg, hf c] with x hx hne using hx ▸ hne

/-- Eventual equality $f =_F g$ preserves non-constancy modulo $F$ as an equivalence. -/
lemma isNonconstantMod_congr {F : Filter α} {f g : α → β} (hfg : f =ᶠ[F] g) :
    F.IsNonconstantMod f ↔ F.IsNonconstantMod g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Pullback equivalence for non-constancy modulo a pushforward filter `Filter.map π F`. -/
lemma isNonconstantMod_map_iff {F : Filter γ} {π : γ → α} {f : α → β} :
    (Filter.map π F).IsNonconstantMod f ↔ F.IsNonconstantMod (f ∘ π) := by
  simp only [isNonconstantMod_iff, Filter.eventually_map, Function.comp_apply]

/-- Along an ultrafilter $U$, a map $f : \alpha \to \mathbb{N}$ is not bounded modulo $U$ if and
only if $f$ is non-constant modulo $U$. -/
theorem _root_.Ultrafilter.not_isBoundedMod_iff_isNonconstantMod (U : Ultrafilter α) (f : α → ℕ) :
    ¬ (U : Filter α).IsBoundedMod f ↔ (U : Filter α).IsNonconstantMod f := by
  refine ⟨fun hunb c ↦ ?_, fun hnon ⟨c, hc⟩ ↦ ?_⟩
  · rcases U.em (fun x ↦ f x = c) with heq | hne
    · exact (hunb ⟨c, heq.mono fun _ hx ↦ hx.le⟩).elim
    · exact hne
  · have hmem : (⋃ k ∈ Finset.range (c + 1), {x : α | f x = k}) ∈ U := by
      refine Filter.mem_of_superset hc fun x hx ↦ ?_
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨f x, Nat.lt_succ_of_le hx, rfl⟩
    obtain ⟨k, -, hk⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hmem
    have hk' : {x : α | f x = k} ∈ (U : Filter α) := hk
    obtain ⟨x, hxk, hxne⟩ := Filter.nonempty_of_mem (Filter.inter_mem hk' (hnon k))
    exact hxne hxk

/-- Along an ultrafilter $U$, a map $f : \alpha \to \beta$ fails to be non-constant modulo $U$ if
and only if $f$ is eventually equal along $U$ to a constant. -/
theorem _root_.Ultrafilter.not_isNonconstantMod_iff_exists_eventuallyEq_const
    (U : Ultrafilter α) (f : α → β) :
    ¬ (U : Filter α).IsNonconstantMod f ↔ ∃ c : β, f =ᶠ[(U : Filter α)] fun _ ↦ c := by
  rw [isNonconstantMod_iff, not_forall]
  refine exists_congr fun c ↦ ?_
  rcases U.em (fun x ↦ f x = c) with heq | hne
  · refine ⟨fun _ ↦ heq, fun _ hne' ↦ ?_⟩
    obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem heq hne')
    exact hx₂ hx₁
  · refine ⟨fun h ↦ (h hne).elim, fun heq ↦ ?_⟩
    obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem heq hne)
    exact (hx₂ hx₁).elim

/-- Positive non-vacuity witness for `Filter.IsNonconstantMod`: the identity map on $\mathbb{N}$ is
non-constant modulo `Filter.cofinite`. -/
theorem isNonconstantMod_cofinite_id :
    (Filter.cofinite : Filter ℕ).IsNonconstantMod (id : ℕ → ℕ) := by
  intro c
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  exact ⟨c + 1, fun _ hn ↦ Nat.ne_of_gt (Nat.lt_of_succ_le hn)⟩

/-- Negative non-tautology witness for `Filter.IsNonconstantMod`: no constant map on $\mathbb{N}$
is non-constant modulo `Filter.cofinite`. -/
theorem not_isNonconstantMod_cofinite_const (c : ℕ) :
    ¬ (Filter.cofinite : Filter ℕ).IsNonconstantMod (fun _ : ℕ ↦ c) := by
  intro h
  have hc := h c
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc; exact hN N le_rfl rfl

/-- Along an ultrafilter $U$ and into a linear order $\beta$, eventual strict inequality
`∀ᶠ x in U, g x < f x` holds if and only if eventual weak inequality `f ≤ᶠ[U] g` fails. -/
theorem _root_.Ultrafilter.eventually_lt_iff_not_eventuallyLE [LinearOrder β]
    (U : Ultrafilter α) (f g : α → β) :
    (∀ᶠ x in (U : Filter α), g x < f x) ↔ ¬ (f ≤ᶠ[(U : Filter α)] g) := by
  rw [Filter.EventuallyLE]
  rcases U.em (fun x ↦ f x ≤ g x) with hle | hgt
  · refine ⟨fun hlt _ ↦ ?_, fun h ↦ (h hle).elim⟩
    obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hle hlt)
    exact not_lt_of_ge hx₁ hx₂
  · have hlt : ∀ᶠ x in (U : Filter α), g x < f x := hgt.mono fun _ ↦ lt_of_not_ge
    refine ⟨fun _ hle' ↦ ?_, fun _ ↦ hlt⟩
    obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hle' hlt)
    exact not_lt_of_ge hx₁ hx₂

/-- A map $\pi : \alpha \to \beta$ is *almost one-to-one* (or *finite-to-one*) *modulo* a filter
$F$ if there exists $X \in F$ such that every restricted fiber $X \cap \pi^{-1}(\{y\})$ is
finite. -/
def IsAlmostInjMod (F : Filter α) (π : α → β) : Prop := ∃ X ∈ F, ∀ y : β, (X ∩ π ⁻¹' {y}).Finite

/-- Definitional unfolding of `Filter.IsAlmostInjMod`. -/
lemma isAlmostInjMod_def (F : Filter α) (π : α → β) :
    F.IsAlmostInjMod π = ∃ X ∈ F, ∀ y : β, (X ∩ π ⁻¹' {y}).Finite := rfl

/-- Logical equivalence unfolding `Filter.IsAlmostInjMod`. -/
@[simp, grind =] lemma isAlmostInjMod_iff {F : Filter α} {π : α → β} :
    F.IsAlmostInjMod π ↔ ∃ X ∈ F, ∀ y : β, (X ∩ π ⁻¹' {y}).Finite := Iff.rfl

/-- Every map $\pi : \alpha \to \beta$ that is injective modulo $F$ is almost injective modulo
$F$. -/
lemma IsInjMod.isAlmostInjMod {F : Filter α} {π : α → β} (h : F.IsInjMod π) :
    F.IsAlmostInjMod π := by
  rcases isInjMod_iff.mp h with ⟨X, hXF, hinj⟩
  exact ⟨X, hXF, fun y ↦ Set.Subsingleton.finite fun _ hx₁ _ hx₂ ↦
    hinj hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)⟩

/-- Almost injectivity modulo a filter is preserved when passing to a finer filter $F \le G$. -/
lemma IsAlmostInjMod.mono_filter {F G : Filter α} {π : α → β}
    (hFG : F ≤ G) (h : G.IsAlmostInjMod π) :
    F.IsAlmostInjMod π := let ⟨X, hXG, hfin⟩ := h; ⟨X, hFG hXG, hfin⟩

/-- Almost injectivity modulo $F$ is preserved under eventual equality $f =_F g$. -/
lemma IsAlmostInjMod.congr {F : Filter α} {f g : α → β}
    (hfg : f =ᶠ[F] g) (hf : F.IsAlmostInjMod f) :
    F.IsAlmostInjMod g := by
  rcases hf with ⟨X, hXF, hfin⟩
  refine ⟨X ∩ {x : α | f x = g x}, Filter.inter_mem hXF hfg, fun y ↦ (hfin y).subset ?_⟩
  rintro x ⟨⟨hxX, hxeq⟩, hgx⟩
  exact ⟨hxX, hxeq.trans hgx⟩

/-- Eventual equality $f =_F g$ preserves almost injectivity modulo $F$ as an equivalence. -/
lemma isAlmostInjMod_congr {F : Filter α} {f g : α → β} (hfg : f =ᶠ[F] g) :
    F.IsAlmostInjMod f ↔ F.IsAlmostInjMod g := ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Every globally injective map $\pi : \alpha \to \beta$ is almost injective modulo any filter
$F$. -/
lemma isAlmostInjMod_of_injective (F : Filter α) {π : α → β} (hπ : Function.Injective π) :
    F.IsAlmostInjMod π := (isInjMod_of_injective F hπ).isAlmostInjMod

/-- The identity map on $\alpha$ is almost injective modulo every filter $F$ on $\alpha$. -/
lemma isAlmostInjMod_id (F : Filter α) : F.IsAlmostInjMod (id : α → α) :=
  isAlmostInjMod_of_injective F Function.injective_id

/-- Every map $\pi : \alpha \to \beta$ is almost injective modulo the improper filter $\bot$. -/
lemma isAlmostInjMod_bot (π : α → β) : (⊥ : Filter α).IsAlmostInjMod π :=
  (isInjMod_bot π).isAlmostInjMod

/-- Composition closure of `Filter.IsAlmostInjMod`: if $f : \alpha \to \beta$ is almost injective
modulo $F$ and $g : \beta \to \gamma$ is almost injective modulo `Filter.map f F`, then $g \circ f$
is almost injective modulo $F$. -/
theorem IsAlmostInjMod.comp {F : Filter α} {f : α → β} {g : β → γ}
    (hg : (Filter.map f F).IsAlmostInjMod g) (hf : F.IsAlmostInjMod f) :
    F.IsAlmostInjMod (g ∘ f) := by
  rcases hf with ⟨X, hXF, hfinX⟩
  rcases hg with ⟨Y, hYF, hfinY⟩
  refine ⟨X ∩ f ⁻¹' Y, Filter.inter_mem hXF (Filter.mem_map.mp hYF), fun z ↦ ?_⟩
  refine ((hfinY z).biUnion fun y _ ↦ hfinX y).subset ?_
  rintro x ⟨⟨hxX, hfxY⟩, hgfz⟩
  exact Set.mem_biUnion ⟨hfxY, hgfz⟩ ⟨hxX, rfl⟩

/-- Left cancellation for `Filter.IsAlmostInjMod`: if $g \circ f$ is almost injective modulo $F$,
then $f$ is almost injective modulo $F$. -/
lemma IsAlmostInjMod.of_comp {F : Filter α} {f : α → β} {g : β → γ}
    (hgf : F.IsAlmostInjMod (g ∘ f)) :
    F.IsAlmostInjMod f := by
  rcases hgf with ⟨X, hXF, hfin⟩
  exact ⟨X, hXF, fun y ↦ (hfin (g y)).subset fun _ ⟨hxX, hfx⟩ ↦ ⟨hxX, congrArg g (hfx : f _ = y)⟩⟩

/-- Equivalence of `Filter.IsAlmostInjMod` under postcomposition with a globally finite-to-one map:
if every fiber $g^{-1}(\{z\})$ is finite, then $g \circ f$ is almost injective modulo $F$ if and
only if $f$ is almost injective modulo $F$. -/
theorem isAlmostInjMod_comp_iff_of_forall_fiber_finite {F : Filter α} {f : α → β} {g : β → γ}
    (hg : ∀ z : γ, (g ⁻¹' {z}).Finite) :
    F.IsAlmostInjMod (g ∘ f) ↔ F.IsAlmostInjMod f :=
  ⟨fun h ↦ h.of_comp, fun hf ↦ IsAlmostInjMod.comp
    ⟨Set.univ, Filter.univ_mem, fun z ↦ by simpa only [Set.univ_inter] using hg z⟩ hf⟩

/-- Negation characterization of `Filter.IsAlmostInjMod`: $\pi : \alpha \to \beta$ fails to be
almost injective modulo $F$ if and only if every $X \in F$ has an infinite restricted fiber
$X \cap \pi^{-1}(\{y\})$. -/
theorem not_isAlmostInjMod_iff {F : Filter α} {π : α → β} :
    ¬ F.IsAlmostInjMod π ↔ ∀ X ∈ F, ∃ y : β, (X ∩ π ⁻¹' {y}).Infinite := by
  simp only [isAlmostInjMod_iff, not_exists, not_and, not_forall, Set.Infinite]

/-- Positive non-vacuity witness for `Filter.IsAlmostInjMod`: $n \mapsto n / 2$ on $\mathbb{N}$ is
$2$-to-$1$ everywhere, hence almost injective modulo `Filter.cofinite`. -/
theorem isAlmostInjMod_cofinite_div_two :
    (Filter.cofinite : Filter ℕ).IsAlmostInjMod (fun n : ℕ ↦ n / 2) := by
  refine ⟨Set.univ, Filter.univ_mem, fun y ↦ (Set.finite_le_nat (2 * y + 1)).subset fun n hn ↦ ?_⟩
  have hy : n / 2 = y := hn.2
  exact show n ≤ 2 * y + 1 by omega

/-- Negative non-tautology witness for `Filter.IsAlmostInjMod`: $n \mapsto n \bmod 2$ has infinite
fibers on every cofinite subset of $\mathbb{N}$. -/
theorem not_isAlmostInjMod_cofinite_mod_two :
    ¬ (Filter.cofinite : Filter ℕ).IsAlmostInjMod (fun n : ℕ ↦ n % 2) := by
  rw [not_isAlmostInjMod_iff]
  intro X hX
  rw [Filter.mem_cofinite] at hX
  have heven : (Set.range fun k : ℕ ↦ 2 * k).Infinite :=
    Set.infinite_range_of_injective fun _ _ hij ↦ by omega
  refine ⟨0, (heven.sdiff hX).mono ?_⟩
  rintro _ ⟨⟨k, rfl⟩, hnX⟩
  exact ⟨not_not.mp hnX, Nat.mul_mod_right 2 k⟩

end Filter

end FilterPositivity

section PuritzSky

namespace Filter

variable {α β γ : Type*}

private lemma exists_monotone_ge_of_locallyFiniteOrderBot [SemilatticeSup β] [OrderBot β]
    [LocallyFiniteOrderBot β] (h : β → β) :
    ∃ H : β → β, Monotone H ∧ ∀ b, h b ≤ H b := ⟨fun b ↦ (Finset.Iic b).sup h,
    fun _ _ h₁₂ ↦ Finset.sup_mono fun _ hx ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hx).trans h₁₂),
    fun _ ↦ Finset.le_sup (f := h) (Finset.mem_Iic.mpr le_rfl)⟩

private lemma exists_monotone_ge_ordinal.{u} (h : Ordinal.{u} → Ordinal.{u}) :
    ∃ H : Ordinal.{u} → Ordinal.{u}, Monotone H ∧ ∀ b, h b ≤ H b := ⟨fun b ↦ sSup (h '' Set.Iic b),
    fun b₁ _ h₁₂ ↦ csSup_le_csSup (Ordinal.bddAbove_image.{u, u} bddAbove_Iic h)
      ⟨h b₁, ⟨b₁, Set.mem_Iic.mpr le_rfl, rfl⟩⟩ (Set.image_mono (Set.Iic_subset_Iic.mpr h₁₂)),
    fun b ↦ le_csSup (Ordinal.bddAbove_image.{u, u} bddAbove_Iic h)
      ⟨b, Set.mem_Iic.mpr le_rfl, rfl⟩⟩

/-- Puritz strict sky inequality $\mathrm{sky}_F(g) < \mathrm{sky}_F(f)$ for maps
$g, f : \alpha \to \beta$ into a type equipped with `<` modulo a filter $F$: for every
$h : \beta \to \beta$, $h(g(x)) < f(x)$ eventually along $F$. -/
def PuritzSkyLt [LT β] (F : Filter α) (g f : α → β) : Prop := ∀ h : β → β, ∀ᶠ x in F, h (g x) < f x

/-- Definitional unfolding of `Filter.PuritzSkyLt`. -/
lemma puritzSkyLt_def [LT β] (F : Filter α) (g f : α → β) :
    F.PuritzSkyLt g f = ∀ h : β → β, ∀ᶠ x in F, h (g x) < f x := rfl

/-- Logical equivalence unfolding `Filter.PuritzSkyLt`. -/
@[simp, grind =] lemma puritzSkyLt_iff [LT β] {F : Filter α} {g f : α → β} :
    F.PuritzSkyLt g f ↔ ∀ h : β → β, ∀ᶠ x in F, h (g x) < f x := Iff.rfl

/-- Puritz weak sky dominance $\mathrm{sky}_F(g) \ge \mathrm{sky}_F(f)$ for maps
$g, f : \alpha \to \beta$ into a type equipped with `≤` modulo a filter $F$: there exists
$h : \beta \to \beta$ such that $f(x) \le h(g(x))$ eventually along $F$. -/
def PuritzSkyGe [LE β] (F : Filter α) (g f : α → β) : Prop := ∃ h : β → β, ∀ᶠ x in F, f x ≤ h (g x)

/-- Definitional unfolding of `Filter.PuritzSkyGe`. -/
lemma puritzSkyGe_def [LE β] (F : Filter α) (g f : α → β) :
    F.PuritzSkyGe g f = ∃ h : β → β, ∀ᶠ x in F, f x ≤ h (g x) := rfl

/-- Logical equivalence unfolding `Filter.PuritzSkyGe`. -/
@[simp, grind =] lemma puritzSkyGe_iff [LE β] {F : Filter α} {g f : α → β} :
    F.PuritzSkyGe g f ↔ ∃ h : β → β, ∀ᶠ x in F, f x ≤ h (g x) := Iff.rfl

/-- Puritz sky equivalence $\mathrm{sky}_F(g) = \mathrm{sky}_F(f)$ for maps
$g, f : \alpha \to \beta$ into a type equipped with `≤` modulo a filter $F$: mutual weak sky
dominance $\mathrm{sky}_F(g) \ge \mathrm{sky}_F(f)$ and
$\mathrm{sky}_F(f) \ge \mathrm{sky}_F(g)$. -/
def PuritzSkyEquiv [LE β] (F : Filter α) (g f : α → β) : Prop :=
  F.PuritzSkyGe g f ∧ F.PuritzSkyGe f g

/-- Definitional unfolding of `Filter.PuritzSkyEquiv`. -/
lemma puritzSkyEquiv_def [LE β] (F : Filter α) (g f : α → β) :
    F.PuritzSkyEquiv g f = (F.PuritzSkyGe g f ∧ F.PuritzSkyGe f g) := rfl

/-- Logical equivalence unfolding `Filter.PuritzSkyEquiv`. -/
@[simp, grind =] lemma puritzSkyEquiv_iff [LE β] {F : Filter α} {g f : α → β} :
    F.PuritzSkyEquiv g f ↔ F.PuritzSkyGe g f ∧ F.PuritzSkyGe f g := Iff.rfl

/-- Reflexivity of weak Puritz sky dominance on maps into any preordered type $\beta$. -/
lemma puritzSkyGe_refl [Preorder β] (F : Filter α) (f : α → β) : F.PuritzSkyGe f f :=
  ⟨id, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Transitivity of weak Puritz sky dominance into a preorder $\beta$ whenever every map
$h : \beta \to \beta$ admits a pointwise monotone majorant $H : \beta \to \beta$. -/
lemma PuritzSkyGe.trans_of_exists_monotone [Preorder β] {F : Filter α} {f₁ f₂ f₃ : α → β}
    (h₁₂ : F.PuritzSkyGe f₁ f₂) (h₂₃ : F.PuritzSkyGe f₂ f₃)
    (hmaj : ∀ h : β → β, ∃ H : β → β, Monotone H ∧ ∀ b, h b ≤ H b) :
    F.PuritzSkyGe f₁ f₃ := by
  rcases h₁₂ with ⟨h₁, hh₁⟩
  rcases h₂₃ with ⟨h₂, hh₂⟩
  obtain ⟨H, hHmono, hHle⟩ := hmaj h₂
  refine ⟨H ∘ h₁, ?_⟩
  filter_upwards [hh₁, hh₂] with x hx₁ hx₂ using hx₂.trans ((hHle (f₂ x)).trans (hHmono hx₁))

/-- Transitivity of strict Puritz sky inequality into a preorder $\beta$ whenever every map
$h : \beta \to \beta$ admits a pointwise monotone majorant $H : \beta \to \beta$. -/
lemma PuritzSkyLt.trans_of_exists_monotone [Preorder β] {F : Filter α} {f₁ f₂ f₃ : α → β}
    (h₁₂ : F.PuritzSkyLt f₁ f₂) (h₂₃ : F.PuritzSkyLt f₂ f₃)
    (hmaj : ∀ h : β → β, ∃ H : β → β, Monotone H ∧ ∀ b, h b ≤ H b) :
    F.PuritzSkyLt f₁ f₃ := by
  intro h
  obtain ⟨H, hHmono, hHle⟩ := hmaj h
  filter_upwards [h₁₂ id, h₂₃ H] with x hx₁ hx₂
  exact (hHle (f₁ x)).trans_lt ((hHmono (le_of_lt hx₁)).trans_lt hx₂)

/-- Transitivity of weak Puritz sky dominance into a locally finite join-semilattice $\beta$ with
bottom element. -/
lemma PuritzSkyGe.trans_of_locallyFiniteOrderBot [SemilatticeSup β] [OrderBot β]
    [LocallyFiniteOrderBot β] {F : Filter α} {f₁ f₂ f₃ : α → β}
    (h₁₂ : F.PuritzSkyGe f₁ f₂) (h₂₃ : F.PuritzSkyGe f₂ f₃) :
    F.PuritzSkyGe f₁ f₃ :=
  h₁₂.trans_of_exists_monotone h₂₃ exists_monotone_ge_of_locallyFiniteOrderBot

/-- Transitivity of strict Puritz sky inequality into a locally finite join-semilattice $\beta$
with bottom element. -/
lemma PuritzSkyLt.trans_of_locallyFiniteOrderBot [SemilatticeSup β] [OrderBot β]
    [LocallyFiniteOrderBot β] {F : Filter α} {f₁ f₂ f₃ : α → β}
    (h₁₂ : F.PuritzSkyLt f₁ f₂) (h₂₃ : F.PuritzSkyLt f₂ f₃) :
    F.PuritzSkyLt f₁ f₃ :=
  h₁₂.trans_of_exists_monotone h₂₃ exists_monotone_ge_of_locallyFiniteOrderBot

/-- Transitivity of weak Puritz sky dominance for $\mathbb{N}$-valued maps modulo $F$. -/
lemma PuritzSkyGe.trans {F : Filter α} {f₁ f₂ f₃ : α → ℕ}
    (h₁₂ : F.PuritzSkyGe f₁ f₂) (h₂₃ : F.PuritzSkyGe f₂ f₃) :
    F.PuritzSkyGe f₁ f₃ := h₁₂.trans_of_locallyFiniteOrderBot h₂₃

/-- Transitivity of strict Puritz sky inequality for $\mathbb{N}$-valued maps modulo $F$. -/
lemma PuritzSkyLt.trans {F : Filter α} {f₁ f₂ f₃ : α → ℕ}
    (h₁₂ : F.PuritzSkyLt f₁ f₂) (h₂₃ : F.PuritzSkyLt f₂ f₃) :
    F.PuritzSkyLt f₁ f₃ := h₁₂.trans_of_locallyFiniteOrderBot h₂₃

/-- Transitivity of weak Puritz sky dominance for `Ordinal.{u}`-valued maps modulo $F$. -/
lemma PuritzSkyGe.trans_ordinal.{u} {F : Filter α} {f₁ f₂ f₃ : α → Ordinal.{u}}
    (h₁₂ : F.PuritzSkyGe f₁ f₂) (h₂₃ : F.PuritzSkyGe f₂ f₃) :
    F.PuritzSkyGe f₁ f₃ := h₁₂.trans_of_exists_monotone h₂₃ exists_monotone_ge_ordinal

/-- Transitivity of strict Puritz sky inequality for `Ordinal.{u}`-valued maps modulo $F$. -/
lemma PuritzSkyLt.trans_ordinal.{u} {F : Filter α} {f₁ f₂ f₃ : α → Ordinal.{u}}
    (h₁₂ : F.PuritzSkyLt f₁ f₂) (h₂₃ : F.PuritzSkyLt f₂ f₃) :
    F.PuritzSkyLt f₁ f₃ := h₁₂.trans_of_exists_monotone h₂₃ exists_monotone_ge_ordinal

/-- Reflexivity of Puritz sky equivalence on maps into any preordered type $\beta$. -/
lemma PuritzSkyEquiv.refl [Preorder β] (F : Filter α) (f : α → β) : F.PuritzSkyEquiv f f :=
  ⟨puritzSkyGe_refl F f, puritzSkyGe_refl F f⟩

/-- Symmetry of Puritz sky equivalence on maps into any type $\beta$ equipped with `≤`. -/
lemma PuritzSkyEquiv.symm [LE β] {F : Filter α} {g f : α → β} (h : F.PuritzSkyEquiv g f) :
    F.PuritzSkyEquiv f g := ⟨h.2, h.1⟩

/-- Transitivity of Puritz sky equivalence into a preorder $\beta$ whenever every map
$h : \beta \to \beta$ admits a pointwise monotone majorant $H : \beta \to \beta$. -/
lemma PuritzSkyEquiv.trans_of_exists_monotone [Preorder β] {F : Filter α} {f₁ f₂ f₃ : α → β}
    (h₁₂ : F.PuritzSkyEquiv f₁ f₂) (h₂₃ : F.PuritzSkyEquiv f₂ f₃)
    (hmaj : ∀ h : β → β, ∃ H : β → β, Monotone H ∧ ∀ b, h b ≤ H b) :
    F.PuritzSkyEquiv f₁ f₃ :=
  ⟨h₁₂.1.trans_of_exists_monotone h₂₃.1 hmaj, h₂₃.2.trans_of_exists_monotone h₁₂.2 hmaj⟩

/-- Transitivity of Puritz sky equivalence into a locally finite join-semilattice $\beta$ with
bottom element. -/
lemma PuritzSkyEquiv.trans_of_locallyFiniteOrderBot [SemilatticeSup β] [OrderBot β]
    [LocallyFiniteOrderBot β] {F : Filter α} {f₁ f₂ f₃ : α → β}
    (h₁₂ : F.PuritzSkyEquiv f₁ f₂) (h₂₃ : F.PuritzSkyEquiv f₂ f₃) :
    F.PuritzSkyEquiv f₁ f₃ :=
  h₁₂.trans_of_exists_monotone h₂₃ exists_monotone_ge_of_locallyFiniteOrderBot

/-- Transitivity of Puritz sky equivalence for $\mathbb{N}$-valued maps modulo $F$. -/
lemma PuritzSkyEquiv.trans {F : Filter α} {f₁ f₂ f₃ : α → ℕ}
    (h₁₂ : F.PuritzSkyEquiv f₁ f₂) (h₂₃ : F.PuritzSkyEquiv f₂ f₃) :
    F.PuritzSkyEquiv f₁ f₃ := h₁₂.trans_of_locallyFiniteOrderBot h₂₃

/-- Transitivity of Puritz sky equivalence for `Ordinal.{u}`-valued maps modulo $F$. -/
lemma PuritzSkyEquiv.trans_ordinal.{u} {F : Filter α} {f₁ f₂ f₃ : α → Ordinal.{u}}
    (h₁₂ : F.PuritzSkyEquiv f₁ f₂) (h₂₃ : F.PuritzSkyEquiv f₂ f₃) :
    F.PuritzSkyEquiv f₁ f₃ := ⟨h₁₂.1.trans_ordinal h₂₃.1, h₂₃.2.trans_ordinal h₁₂.2⟩

/-- Any map $f : \alpha \to \beta$ bounded modulo $F$ is weakly sky-dominated by every map
$g : \alpha \to \beta$. -/
theorem puritzSkyGe_const_right_of_isBoundedMod [LE β] {F : Filter α} (g : α → β) {f : α → β}
    (hf : F.IsBoundedMod f) :
    F.PuritzSkyGe g f := let ⟨c, hc⟩ := hf; ⟨fun _ ↦ c, hc⟩

/-- Every constant map into a preordered type $\beta$ is weakly sky-dominated modulo $F$ by every
map $g : \alpha \to \beta$. -/
theorem puritzSkyGe_const [Preorder β] (F : Filter α) (g : α → β) (c : β) :
    F.PuritzSkyGe g (fun _ ↦ c) :=
  puritzSkyGe_const_right_of_isBoundedMod g (IsBoundedMod.const F c)

/-- A map $f : \alpha \to \beta$ into a preordered type $\beta$ is Puritz sky-equivalent modulo $F$
to the constant map $x \mapsto c$ if and only if $f$ is bounded modulo $F$. -/
theorem puritzSkyEquiv_const_iff_isBoundedMod [Preorder β] {F : Filter α} {f : α → β} (c : β) :
    F.PuritzSkyEquiv f (fun _ ↦ c) ↔ F.IsBoundedMod f := ⟨fun ⟨_, h, hh⟩ ↦ ⟨h c, hh⟩,
    fun hf ↦ ⟨puritzSkyGe_const F f c, puritzSkyGe_const_right_of_isBoundedMod _ hf⟩⟩

/-- On any preordered type $\beta$, the identity map $\mathrm{id}$ weakly sky-dominates every map
$f : \beta \to \beta$ modulo every filter $F$. -/
theorem puritzSkyGe_id_left [Preorder β] (F : Filter β) (f : β → β) : F.PuritzSkyGe id f :=
  ⟨f, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Strict Puritz sky inequality is preserved when passing to a finer filter $F \le G$. -/
lemma PuritzSkyLt.mono_filter [LT β] {F G : Filter α} {g f : α → β}
    (hFG : F ≤ G) (h : G.PuritzSkyLt g f) :
    F.PuritzSkyLt g f := fun k ↦ (h k).filter_mono hFG

/-- Weak Puritz sky dominance is preserved when passing to a finer filter $F \le G$. -/
lemma PuritzSkyGe.mono_filter [LE β] {F G : Filter α} {g f : α → β}
    (hFG : F ≤ G) (h : G.PuritzSkyGe g f) :
    F.PuritzSkyGe g f := let ⟨k, hk⟩ := h; ⟨k, hk.filter_mono hFG⟩

/-- Pullback equivalence for strict Puritz sky inequality modulo a pushforward filter
`Filter.map π F`. -/
lemma puritzSkyLt_map_iff [LT β] {F : Filter γ} {π : γ → α} {g f : α → β} :
    (Filter.map π F).PuritzSkyLt g f ↔ F.PuritzSkyLt (g ∘ π) (f ∘ π) := by
  simp only [puritzSkyLt_iff, Filter.eventually_map, Function.comp_apply]

/-- Pullback equivalence for weak Puritz sky dominance modulo a pushforward filter
`Filter.map π F`. -/
lemma puritzSkyGe_map_iff [LE β] {F : Filter γ} {π : γ → α} {g f : α → β} :
    (Filter.map π F).PuritzSkyGe g f ↔ F.PuritzSkyGe (g ∘ π) (f ∘ π) := by
  simp only [puritzSkyGe_iff, Filter.eventually_map, Function.comp_apply]

/-- Fiberwise strict Puritz sky inequality along $U$-most fibers of a dependent Fubini sum lifts
to strict Puritz sky inequality modulo `U.dfubiniSum V`. -/
theorem _root_.Ultrafilter.puritzSkyLt_dfubiniSum_of_eventually [LT β] {Y : α → Type*}
    {U : Ultrafilter α} {V : ∀ a, Ultrafilter (Y a)} {π f : (Σ a, Y a) → β}
    (h : ∀ᶠ a in (U : Filter α),
      (V a : Filter (Y a)).PuritzSkyLt (fun y ↦ π ⟨a, y⟩) (fun y ↦ f ⟨a, y⟩)) :
    (U.dfubiniSum V : Filter (Σ a, Y a)).PuritzSkyLt π f :=
  fun k ↦ Ultrafilter.eventually_dfubiniSum.mpr (h.mono fun _ ha ↦ ha k)

/-- Fiberwise strict Puritz sky inequality along $U$-most fibers of a Cartesian Fubini sum lifts
to strict Puritz sky inequality modulo `U.fubiniSum V`. -/
theorem _root_.Ultrafilter.puritzSkyLt_fubiniSum_of_eventually [LT β]
    {U : Ultrafilter α} {V : α → Ultrafilter γ} {π f : α × γ → β}
    (h : ∀ᶠ a in (U : Filter α),
      (V a : Filter γ).PuritzSkyLt (fun y ↦ π (a, y)) (fun y ↦ f (a, y))) :
    (U.fubiniSum V : Filter (α × γ)).PuritzSkyLt π f :=
  fun k ↦ Ultrafilter.eventually_fubiniSum.mpr (h.mono fun _ ha ↦ ha k)

/-- Any pair of maps $g, f : \alpha \to \beta$ satisfies weak Puritz sky dominance modulo the
improper filter $\bot$. -/
lemma puritzSkyGe_bot [LE β] (g f : α → β) : (⊥ : Filter α).PuritzSkyGe g f := ⟨id, Filter.mem_bot⟩

/-- Along any proper filter $F$ (`Filter.NeBot`) and into a preorder $\beta$, strict Puritz sky
inequality $\mathrm{sky}_F(g) < \mathrm{sky}_F(f)$ excludes weak sky dominance
$\mathrm{sky}_F(g) \ge \mathrm{sky}_F(f)$. -/
lemma PuritzSkyLt.not_puritzSkyGe [Preorder β] {F : Filter α} [F.NeBot] {g f : α → β}
    (hlt : F.PuritzSkyLt g f) :
    ¬ F.PuritzSkyGe g f := by
  rintro ⟨h, hh⟩
  obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hh (hlt h))
  exact not_lt_of_ge hx₁ hx₂

/-- Along an ultrafilter $U$ into a linear order $\beta$, $\mathrm{sky}_U(g) < \mathrm{sky}_U(f)$
holds if and only if $\mathrm{sky}_U(g) \ge \mathrm{sky}_U(f)$ fails. -/
theorem _root_.Ultrafilter.puritzSkyLt_iff_not_puritzSkyGe [LinearOrder β]
    (U : Ultrafilter α) (g f : α → β) :
    (U : Filter α).PuritzSkyLt g f ↔ ¬ (U : Filter α).PuritzSkyGe g f :=
  ⟨fun hlt ↦ hlt.not_puritzSkyGe, fun hnot h ↦
    (Ultrafilter.eventually_lt_iff_not_eventuallyLE U f (h ∘ g)).mpr fun hle ↦ hnot ⟨h, hle⟩⟩

/-- Positive-set characterization of `¬ PuritzSkyGe` into a linear order $\beta$:
$\mathrm{sky}_F(g) \not\ge \mathrm{sky}_F(f)$ holds if and only if for every $h : \beta \to \beta$,
the set $\{x \in \alpha \mid h(g(x)) < f(x)\}$ is $F$-positive. -/
theorem not_puritzSkyGe_iff_forall_isPositiveSet [LinearOrder β] {F : Filter α} {g f : α → β} :
    ¬ F.PuritzSkyGe g f ↔ ∀ h : β → β, F.IsPositiveSet {x : α | h (g x) < f x} := by
  simp only [puritzSkyGe_iff, not_exists, isPositiveSet_iff, Filter.Eventually]
  refine forall_congr' fun h ↦ ?_
  have hEq : {x : α | h (g x) < f x}ᶜ = {x : α | f x ≤ h (g x)} := by ext x; simp
  rw [hEq]

/-- Fiber-image finiteness characterization of `Filter.PuritzSkyGe` for $\mathbb{N}$-valued maps
$g, f : \alpha \to \mathbb{N}$: $\mathrm{sky}_F(g) \ge \mathrm{sky}_F(f)$ holds if and only if
there exists $X \in F$ such that $f(X \cap g^{-1}(\{n\}))$ is finite for all $n \in \mathbb{N}$. -/
theorem puritzSkyGe_iff_exists_mem_forall_image_finite {F : Filter α} {g f : α → ℕ} :
    F.PuritzSkyGe g f ↔ ∃ X ∈ F, ∀ n : ℕ, (f '' (X ∩ g ⁻¹' {n})).Finite := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    refine ⟨{x : α | f x ≤ h (g x)}, hh, fun n ↦ (Set.finite_le_nat (h n)).subset ?_⟩
    rintro _ ⟨x, ⟨hx, hgx⟩, rfl⟩
    have hgn : g x = n := hgx
    exact hgn ▸ hx
  · rintro ⟨X, hXF, hfin⟩
    refine ⟨fun n ↦ ((hfin n).toFinset).sup id, ?_⟩
    filter_upwards [hXF] with x hxX
    exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hfin (g x))).mpr ⟨x, ⟨hxX, rfl⟩, rfl⟩)

/-- Negation characterization of `Filter.PuritzSkyGe` for $\mathbb{N}$-valued maps
$g, f : \alpha \to \mathbb{N}$ via infinite fiber images:
$\mathrm{sky}_F(g) \not\ge \mathrm{sky}_F(f)$ holds if and only if for every $X \in F$
there exists $n \in \mathbb{N}$ such that $f(X \cap g^{-1}(\{n\}))$ is infinite. -/
theorem not_puritzSkyGe_iff_forall_mem_exists_image_infinite {F : Filter α} {g f : α → ℕ} :
    ¬ F.PuritzSkyGe g f ↔ ∀ X ∈ F, ∃ n : ℕ, (f '' (X ∩ g ⁻¹' {n})).Infinite := by
  rw [puritzSkyGe_iff_exists_mem_forall_image_finite]
  simp only [not_exists, not_and, not_forall, Set.Infinite]

/-- Infinite-subset characterization of `¬ PuritzSkyGe` for $\mathbb{N}$-valued maps
$g, f : \alpha \to \mathbb{N}$: $\mathrm{sky}_F(g) \not\ge \mathrm{sky}_F(f)$ holds if and only if
for every $X \in F$ there exists an infinite subset $Y \subseteq X$ on which $g$ is constant while
$f(Y)$ is infinite. -/
theorem not_puritzSkyGe_iff_forall_mem_exists_infinite_const_and_image
    {F : Filter α} {g f : α → ℕ} :
    ¬ F.PuritzSkyGe g f ↔
      ∀ X ∈ F, ∃ Y ⊆ X, Y.Infinite ∧ (∃ n : ℕ, ∀ y ∈ Y, g y = n) ∧ (f '' Y).Infinite := by
  rw [not_puritzSkyGe_iff_forall_mem_exists_image_infinite]
  refine forall₂_congr fun X _ ↦ ⟨fun ⟨n, hinf⟩ ↦ ?_, fun ⟨Y, hYX, _, ⟨n, hgn⟩, hinf⟩ ↦ ?_⟩
  · exact ⟨X ∩ g ⁻¹' {n}, Set.inter_subset_left, fun hfin ↦ hinf (hfin.image f),
      ⟨n, fun _ hy ↦ hy.2⟩, hinf⟩
  · exact ⟨n, hinf.mono (Set.image_mono fun y hy ↦ ⟨hYX hy, hgn y hy⟩)⟩

/-- Positive-set infinite-subset characterization of `Filter.PuritzSkyLt` for $\mathbb{N}$-valued
maps $g, f : \alpha \to \mathbb{N}$: $\mathrm{sky}_F(g) < \mathrm{sky}_F(f)$ holds if and only if
for every $F$-positive set $X \in F^+$ there exists an infinite subset $Y \subseteq X$ on which $g$
is constant while $f(Y)$ is infinite. -/
theorem puritzSkyLt_iff_forall_isPositiveSet_exists_infinite_const_and_image
    {F : Filter α} {g f : α → ℕ} :
    F.PuritzSkyLt g f ↔
      ∀ X : Set α, F.IsPositiveSet X →
        ∃ Y ⊆ X, Y.Infinite ∧ (∃ n : ℕ, ∀ y ∈ Y, g y = n) ∧ (f '' Y).Infinite := by
  classical
  refine ⟨fun hlt X hXpos ↦ ?_, fun h H ↦ ?_⟩
  · have : (F ⊓ Filter.principal X).NeBot := isPositiveSet_iff_inf_principal_neBot.mp hXpos
    have hnot : ¬ (F ⊓ Filter.principal X).PuritzSkyGe g f :=
      (hlt.mono_filter inf_le_left).not_puritzSkyGe
    rw [not_puritzSkyGe_iff_forall_mem_exists_infinite_const_and_image] at hnot
    exact hnot X (Filter.mem_inf_of_right (Filter.mem_principal_self X))
  · by_contra hnotmem
    have hpos : F.IsPositiveSet {x : α | f x ≤ H (g x)} := fun hmem ↦
      hnotmem (Filter.Eventually.mono hmem fun _ hx ↦ lt_of_not_ge hx)
    obtain ⟨Y, hYX, _, ⟨n, hgn⟩, hinf⟩ := h {x : α | f x ≤ H (g x)} hpos
    refine hinf ((Set.finite_le_nat (H n)).subset ?_)
    rintro _ ⟨y, hyY, rfl⟩
    have hle : f y ≤ H (g y) := hYX hyY
    rwa [hgn y hyY] at hle

/-- For $\mathbb{N}$-valued maps $\pi, f : \alpha \to \mathbb{N}$, if
$\mathrm{sky}_F(\pi) \not\ge \mathrm{sky}_F(f)$, then $\pi$ is not almost injective modulo $F$. -/
theorem not_isAlmostInjMod_of_not_puritzSkyGe {F : Filter α} {π f : α → ℕ}
    (h : ¬ F.PuritzSkyGe π f) :
    ¬ F.IsAlmostInjMod π := by
  rw [not_isAlmostInjMod_iff]
  rw [not_puritzSkyGe_iff_forall_mem_exists_image_infinite] at h
  intro X hXF
  obtain ⟨n, hinf⟩ := h X hXF; exact ⟨n, fun hfin ↦ hinf (hfin.image f)⟩

/-- Top-sky identity characterization on $\mathbb{N}$: for any filter $F$ on $\mathbb{N}$ and any
map $g : \mathbb{N} \to \mathbb{N}$, $\mathrm{sky}_F(g) \ge \mathrm{sky}_F(\mathrm{id})$ holds if
and only if $g$ is almost injective modulo $F$. -/
theorem puritzSkyGe_id_iff_isAlmostInjMod {F : Filter ℕ} {g : ℕ → ℕ} :
    F.PuritzSkyGe g id ↔ F.IsAlmostInjMod g := by
  rw [puritzSkyGe_iff_exists_mem_forall_image_finite, isAlmostInjMod_iff]
  simp only [Set.image_id]

/-- For any filter $F$ on $\mathbb{N}$ and map $g : \mathbb{N} \to \mathbb{N}$,
$\mathrm{sky}_F(g) = \mathrm{sky}_F(\mathrm{id})$ holds if and only if $g$ is almost injective
modulo $F$. -/
theorem puritzSkyEquiv_id_iff_isAlmostInjMod {F : Filter ℕ} {g : ℕ → ℕ} :
    F.PuritzSkyEquiv g id ↔ F.IsAlmostInjMod g := ⟨fun h ↦ puritzSkyGe_id_iff_isAlmostInjMod.mp h.1,
    fun h ↦ ⟨puritzSkyGe_id_iff_isAlmostInjMod.mpr h, puritzSkyGe_id_left F g⟩⟩

/-- Infinite-constant-subset characterization of
$\mathrm{sky}_F(g) \not\ge \mathrm{sky}_F(\mathrm{id})$ on $\mathbb{N}$: every $X \in F$
contains an infinite subset $Y \subseteq X$ on which $g$ is constant. -/
theorem not_puritzSkyGe_id_iff_forall_mem_exists_infinite_const {F : Filter ℕ} {g : ℕ → ℕ} :
    ¬ F.PuritzSkyGe g id ↔
      ∀ X ∈ F, ∃ Y ⊆ X, Y.Infinite ∧ ∃ c : ℕ, ∀ y ∈ Y, g y = c := by
  rw [puritzSkyGe_id_iff_isAlmostInjMod, not_isAlmostInjMod_iff]; exact forall₂_congr fun X _ ↦
    ⟨fun ⟨c, hinf⟩ ↦ ⟨X ∩ g ⁻¹' {c}, Set.inter_subset_left, hinf, c, fun _ hy ↦ hy.2⟩,
      fun ⟨Y, hYX, hinf, c, hgc⟩ ↦ ⟨c, hinf.mono fun y hy ↦ ⟨hYX hy, hgc y hy⟩⟩⟩

/-- Positive-set characterization of $\mathrm{sky}_F(g) < \mathrm{sky}_F(\mathrm{id})$ on
$\mathbb{N}$: every $F$-positive set $X \in F^+$ contains an infinite subset $Y \subseteq X$ on
which $g$ is constant. -/
theorem puritzSkyLt_id_iff_forall_isPositiveSet_exists_infinite_const {F : Filter ℕ} {g : ℕ → ℕ} :
    F.PuritzSkyLt g id ↔
      ∀ X : Set ℕ, F.IsPositiveSet X →
        ∃ Y ⊆ X, Y.Infinite ∧ ∃ c : ℕ, ∀ y ∈ Y, g y = c := by
  rw [puritzSkyLt_iff_forall_isPositiveSet_exists_infinite_const_and_image]
  refine forall₂_congr fun _ _ ↦ exists_congr fun Y ↦ and_congr_right fun _ ↦ ?_
  simp only [Set.image_id]
  exact ⟨fun ⟨hinf, hc, _⟩ ↦ ⟨hinf, hc⟩, fun ⟨hinf, hc⟩ ↦ ⟨hinf, hc, hinf⟩⟩

/-- Along an ultrafilter $U$ on $\mathbb{N}$, $\mathrm{sky}_U(g) < \mathrm{sky}_U(\mathrm{id})$
holds if and only if $g$ is not almost injective modulo $U$. -/
theorem _root_.Ultrafilter.puritzSkyLt_id_iff_not_isAlmostInjMod (U : Ultrafilter ℕ) (g : ℕ → ℕ) :
    (U : Filter ℕ).PuritzSkyLt g id ↔ ¬ (U : Filter ℕ).IsAlmostInjMod g := by
  rw [Ultrafilter.puritzSkyLt_iff_not_puritzSkyGe, puritzSkyGe_id_iff_isAlmostInjMod]

/-- Positive non-vacuity witness for `Filter.PuritzSkyLt`: the constant-zero map lies strictly
below $\mathrm{id}$ modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem puritzSkyLt_cofinite_const_zero_id :
    (Filter.cofinite : Filter ℕ).PuritzSkyLt (fun _ : ℕ ↦ 0) id := by
  intro h
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  exact ⟨h 0 + 1, fun _ hn ↦ Nat.lt_of_succ_le hn⟩

/-- Negative non-tautology witness for `Filter.PuritzSkyLt`: $\mathrm{id}$ does not lie strictly
below itself modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem not_puritzSkyLt_cofinite_id : ¬ (Filter.cofinite : Filter ℕ).PuritzSkyLt id id :=
  fun h ↦ h.not_puritzSkyGe (puritzSkyGe_refl Filter.cofinite id)

/-- Positive non-vacuity witness for `Filter.PuritzSkyGe`: $n \mapsto n / 2$ weakly sky-dominates
$\mathrm{id}$ modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem puritzSkyGe_cofinite_div_two_id :
    (Filter.cofinite : Filter ℕ).PuritzSkyGe (fun n : ℕ ↦ n / 2) id :=
  puritzSkyGe_id_iff_isAlmostInjMod.mpr isAlmostInjMod_cofinite_div_two

/-- Negative non-tautology witness for `Filter.PuritzSkyGe`: $n \mapsto n \bmod 2$ does not weakly
sky-dominate $\mathrm{id}$ modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem not_puritzSkyGe_cofinite_mod_two_id :
    ¬ (Filter.cofinite : Filter ℕ).PuritzSkyGe (fun n : ℕ ↦ n % 2) id :=
  puritzSkyGe_id_iff_isAlmostInjMod.not.mpr not_isAlmostInjMod_cofinite_mod_two

/-- Positive non-vacuity witness for `Filter.PuritzSkyEquiv`: $n \mapsto n / 2$ and $\mathrm{id}$
are Puritz sky-equivalent modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem puritzSkyEquiv_cofinite_div_two_id :
    (Filter.cofinite : Filter ℕ).PuritzSkyEquiv (fun n : ℕ ↦ n / 2) id :=
  ⟨puritzSkyGe_cofinite_div_two_id, puritzSkyGe_id_left Filter.cofinite _⟩

/-- Negative non-tautology witness for `Filter.PuritzSkyEquiv`: $n \mapsto n \bmod 2$ and
$\mathrm{id}$ are not Puritz sky-equivalent modulo `Filter.cofinite` on $\mathbb{N}$. -/
theorem not_puritzSkyEquiv_cofinite_mod_two_id :
    ¬ (Filter.cofinite : Filter ℕ).PuritzSkyEquiv (fun n : ℕ ↦ n % 2) id :=
  fun h ↦ not_puritzSkyGe_cofinite_mod_two_id h.1

/-- Binary filter-splitting preservation of `¬ IsAlmostInjMod`: if $\pi : \alpha \to \beta$ is not
almost injective modulo $F$, then for every $Y \subseteq \alpha$, $\pi$ remains not almost
injective modulo either `F ⊓ Filter.principal Y` or `F ⊓ Filter.principal Yᶜ`. -/
theorem not_isAlmostInjMod_inf_principal_or_compl {F : Filter α} {π : α → β}
    (hF : ¬ F.IsAlmostInjMod π) (Y : Set α) :
    ¬ (F ⊓ Filter.principal Y).IsAlmostInjMod π ∨
      ¬ (F ⊓ Filter.principal Yᶜ).IsAlmostInjMod π := by
  by_contra! h
  rcases h with ⟨⟨X₁, hX₁, hfin₁⟩, ⟨X₂, hX₂, hfin₂⟩⟩
  rw [Filter.mem_inf_principal] at hX₁ hX₂
  refine hF ⟨{x : α | x ∈ Y → x ∈ X₁} ∩ {x : α | x ∈ Yᶜ → x ∈ X₂},
    Filter.inter_mem hX₁ hX₂, fun y ↦ ((hfin₁ y).union (hfin₂ y)).subset ?_⟩
  rintro x ⟨⟨hx₁, hx₂⟩, hxy⟩
  by_cases hxY : x ∈ Y
  · exact Or.inl ⟨hx₁ hxY, hxy⟩
  · exact Or.inr ⟨hx₂ hxY, hxy⟩

private lemma mem_sInf_of_isChain {c : Set (Filter α)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) {s : Set α} :
    s ∈ sInf c ↔ ∃ G ∈ c, s ∈ G := by
  have hd : DirectedOn ((fun x : Filter α ↦ x) ⁻¹'o (· ≥ ·)) c := fun x hx y hy ↦ by
    rcases eq_or_ne x y with rfl | hne'
    · exact ⟨x, hx, le_rfl, le_rfl⟩
    · rcases hc hx hy hne' with hxy | hyx
      · exact ⟨x, hx, le_rfl, hxy⟩
      · exact ⟨y, hy, hyx, le_rfl⟩
  simpa only [sInf_eq_iInf] using Filter.mem_biInf_of_directed hd hne

/-- Chain-infimum preservation of `¬ IsAlmostInjMod`: along any nonempty chain `c` of filters on
$\alpha$, if $\pi : \alpha \to \beta$ is not almost injective modulo each $G \in c$, then $\pi$ is
not almost injective modulo `sInf c`. -/
theorem not_isAlmostInjMod_sInf_of_isChain {c : Set (Filter α)} {π : α → β}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (h : ∀ G ∈ c, ¬ G.IsAlmostInjMod π) :
    ¬ (sInf c).IsAlmostInjMod π := by
  rintro ⟨X, hX, hfin⟩
  obtain ⟨G, hGc, hXG⟩ := (mem_sInf_of_isChain hc hne).mp hX; exact h G hGc ⟨X, hXG, hfin⟩

/-- General Zorn ultrafilter-extension principle for filter properties refuted by $\bot$, preserved
on at least one branch of every binary principal split, and preserved under nonempty chain
infima. -/
theorem exists_ultrafilter_le_of_split_and_sInf (P : Filter α → Prop) (hbot : ¬ P ⊥)
    (hsplit : ∀ (G : Filter α) (Y : Set α), P G →
      P (G ⊓ Filter.principal Y) ∨ P (G ⊓ Filter.principal Yᶜ))
    (hchain : ∀ (c : Set (Filter α)), IsChain (· ≤ ·) c → c.Nonempty →
      (∀ G ∈ c, P G) → P (sInf c)) {F : Filter α} (hF : P F) :
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ P (U : Filter α) := by
  obtain ⟨M, hMF, hmin⟩ := zorn_ge_nonempty₀ {G : Filter α | P G}
    (fun c hcS hch y hy ↦ ⟨sInf c, hchain c hch.symm ⟨y, hy⟩ hcS, fun z hz ↦ sInf_le hz⟩) F hF
  have hne : M.NeBot := ⟨fun hM0 ↦ hbot (hM0 ▸ hmin.prop)⟩
  let U : Ultrafilter α := Ultrafilter.ofComplNotMemIff M fun Y ↦ by
    refine ⟨fun hYc ↦ ?_, fun hY hYc ↦
      hne.ne (Filter.empty_mem_iff_bot.mp (Set.inter_compl_self Y ▸ Filter.inter_mem hY hYc))⟩
    rcases hsplit M Y hmin.prop with hMY | hMYc
    · exact Filter.le_principal_iff.mp ((hmin.2 hMY inf_le_left).trans inf_le_right)
    · exact (hYc (Filter.le_principal_iff.mp
        ((hmin.2 hMYc inf_le_left).trans inf_le_right))).elim
  exact ⟨U, hMF, hmin.prop⟩

/-- Zorn ultrafilter extension for `¬ IsAlmostInjMod`: if $\pi : \alpha \to \beta$ is not almost
injective modulo a filter $F$, there exists an ultrafilter $U \le F$ modulo which $\pi$ remains not
almost injective. -/
theorem exists_ultrafilter_le_not_isAlmostInjMod {F : Filter α} {π : α → β}
    (hF : ¬ F.IsAlmostInjMod π) :
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ ¬ (U : Filter α).IsAlmostInjMod π :=
  exists_ultrafilter_le_of_split_and_sInf (fun G ↦ ¬ G.IsAlmostInjMod π)
    (not_not.mpr (isAlmostInjMod_bot π))
    (fun _ Y hG ↦ not_isAlmostInjMod_inf_principal_or_compl hG Y)
    (fun _ hc hne hG ↦ not_isAlmostInjMod_sInf_of_isChain hc hne hG)
    hF

/-- Properness (`Filter.NeBot`) of the single-step extension
`F ⊓ Filter.principal {x : α | h (π x) < f x}` into a linear order $\beta$ whenever
`¬ F.PuritzSkyGe π f`. -/
theorem neBot_inf_principal_lt_of_not_puritzSkyGe [LinearOrder β] {F : Filter α} {π f : α → β}
    (hF : ¬ F.PuritzSkyGe π f) (h : β → β) :
    (F ⊓ Filter.principal {x : α | h (π x) < f x}).NeBot :=
  isPositiveSet_iff_inf_principal_neBot.mp (not_puritzSkyGe_iff_forall_isPositiveSet.mp hF h)

/-- Single-step extension lemma for `¬ PuritzSkyGe` into a linear order $\beta$: if
`¬ F.PuritzSkyGe π f`, then for every $h : \beta \to \beta$, the restricted filter
`F ⊓ Filter.principal {x : α | h (π x) < f x}` still satisfies `¬ PuritzSkyGe π f`. -/
theorem not_puritzSkyGe_inf_principal_lt [LinearOrder β] {F : Filter α} {π f : α → β}
    (hF : ¬ F.PuritzSkyGe π f) (h : β → β) :
    ¬ (F ⊓ Filter.principal {x : α | h (π x) < f x}).PuritzSkyGe π f := by
  have hpos_all := not_puritzSkyGe_iff_forall_isPositiveSet.mp hF
  rw [not_puritzSkyGe_iff_forall_isPositiveSet]
  intro k
  rw [isPositiveSet_inf_principal_iff]
  have hEq : {x : α | k (π x) < f x} ∩ {x : α | h (π x) < f x} =
      {x : α | max (k (π x)) (h (π x)) < f x} := by ext x; simp [max_lt_iff]
  rw [hEq]; exact hpos_all fun b ↦ max (k b) (h b)

/-- Binary filter-splitting preservation of `¬ PuritzSkyGe` into a join-semilattice $\beta$: if
`¬ F.PuritzSkyGe π f`, then for every $Y \subseteq \alpha$, either `F ⊓ Filter.principal Y` or
`F ⊓ Filter.principal Yᶜ` satisfies `¬ PuritzSkyGe π f`. -/
theorem not_puritzSkyGe_inf_principal_or_compl [SemilatticeSup β] {F : Filter α} {π f : α → β}
    (hF : ¬ F.PuritzSkyGe π f) (Y : Set α) :
    ¬ (F ⊓ Filter.principal Y).PuritzSkyGe π f ∨
      ¬ (F ⊓ Filter.principal Yᶜ).PuritzSkyGe π f := by
  by_contra! h
  rcases h with ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩
  rw [Filter.Eventually, Filter.mem_inf_principal] at hh₁ hh₂
  refine hF ⟨fun b ↦ h₁ b ⊔ h₂ b, ?_⟩
  filter_upwards [hh₁, hh₂] with x hx₁ hx₂
  by_cases hxY : x ∈ Y
  · exact (hx₁ hxY).trans le_sup_left
  · exact (hx₂ hxY).trans le_sup_right

/-- Chain-infimum preservation of `¬ PuritzSkyGe`: along any nonempty chain `c` of filters on
$\alpha$, if `¬ G.PuritzSkyGe π f` holds for all $G \in c$, then `¬ (sInf c).PuritzSkyGe π f`. -/
theorem not_puritzSkyGe_sInf_of_isChain [LE β] {c : Set (Filter α)} {π f : α → β}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (h : ∀ G ∈ c, ¬ G.PuritzSkyGe π f) :
    ¬ (sInf c).PuritzSkyGe π f := by
  rintro ⟨k, hk⟩
  obtain ⟨G, hGc, hkG⟩ := (mem_sInf_of_isChain hc hne).mp hk; exact h G hGc ⟨k, hkG⟩

/-- Zorn ultrafilter extension for Puritz skies into a linear order $\beta$: if
`¬ F.PuritzSkyGe π f`, then there exists an ultrafilter $U \le F$ satisfying
`(U : Filter α).PuritzSkyLt π f`. -/
theorem exists_ultrafilter_le_puritzSkyLt [LinearOrder β] {F : Filter α} {π f : α → β}
    (hF : ¬ F.PuritzSkyGe π f) :
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ (U : Filter α).PuritzSkyLt π f := by
  obtain ⟨U, hUF, hnot⟩ := exists_ultrafilter_le_of_split_and_sInf
    (fun G ↦ ¬ G.PuritzSkyGe π f)
    (not_not.mpr (puritzSkyGe_bot π f))
    (fun _ Y hG ↦ not_puritzSkyGe_inf_principal_or_compl hG Y)
    (fun _ hc hne hG ↦ not_puritzSkyGe_sInf_of_isChain hc hne hG)
    hF
  exact ⟨U, hUF, (Ultrafilter.puritzSkyLt_iff_not_puritzSkyGe U π f).mpr hnot⟩

end Filter

end PuritzSky
