module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import PaperLib.SetTheory.Cardinal.PseudoPower

import PaperLib.SetTheory.Cardinal.NormalIdeal
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Small.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Univ

/-!
# Shelah PCF Theory: True Cofinality, `pcf(A)`, and the Bounded Ideals `J_{<λ}`

This module develops Shelah's theory of possible cofinalities (`pcf`) under standard Lean axioms:
ideal and ultrafilter reduced product orders, exact scales and true cofinality, the `pcf` spectrum
`pcfSpectrum`, the bounded ideals `shelahBoundedIdeal` ($J_{<\lambda}$), and Shelah's generator,
compactness, cardinality ($|\mathrm{pcf}(A)| \le 2^{|A|}$), and $\mathrm{cf}(\prod A) =
\max\mathrm{pcf}(A)$ theorems for every strongly progressive set $A$ of regular cardinals.
-/

public section

open Function Set
open scoped Cardinal Ordinal

universe u v

namespace SetTheory.FodorPcfProper

/-! ### Section 1: Ideal/Ultrafilter Reduced Product Orders and Progressive Sets -/

section IdealOrders

variable {ι : Type*} {α : ι → Type*}

/-- Weak reduced product order $f \le_I g$ modulo an ideal $I$ on `Set ι`. -/
def IdealLeMod [∀ i, LE (α i)] (I : Order.Ideal (Set ι)) (f g : ∀ i, α i) : Prop := I.IdealLe f g

/-- Definitional unfolding of `IdealLeMod`. -/
theorem idealLeMod_def [∀ i, LE (α i)] (I : Order.Ideal (Set ι)) (f g : ∀ i, α i) :
    IdealLeMod I f g = I.IdealLe f g := by rfl

/-- Membership characterization of `IdealLeMod`. -/
@[simp, grind =]
theorem idealLeMod_iff [∀ i, LE (α i)] {I : Order.Ideal (Set ι)} {f g : ∀ i, α i} :
    IdealLeMod I f g ↔ {i : ι | ¬ f i ≤ g i} ∈ I := by rfl

/-- Strict reduced product order $f <_I g$ modulo an ideal $I$ on `Set ι`. -/
def IdealLtMod [∀ i, LT (α i)] (I : Order.Ideal (Set ι)) (f g : ∀ i, α i) : Prop := I.IdealLt f g

/-- Definitional unfolding of `IdealLtMod`. -/
theorem idealLtMod_def [∀ i, LT (α i)] (I : Order.Ideal (Set ι)) (f g : ∀ i, α i) :
    IdealLtMod I f g = I.IdealLt f g := by rfl

/-- Membership characterization of `IdealLtMod`. -/
@[simp, grind =]
theorem idealLtMod_iff [∀ i, LT (α i)] {I : Order.Ideal (Set ι)} {f g : ∀ i, α i} :
    IdealLtMod I f g ↔ {i : ι | ¬ f i < g i} ∈ I := by rfl

/-- Reflexivity of `IdealLeMod` on products of preorders. -/
theorem idealLeMod_refl [∀ i, Preorder (α i)] (I : Order.Ideal (Set ι)) (f : ∀ i, α i) :
    IdealLeMod I f f := I.idealLe_refl f

/-- Transitivity of `IdealLeMod` on products of preorders. -/
theorem IdealLeMod.trans [∀ i, Preorder (α i)] {I : Order.Ideal (Set ι)} {f g h : ∀ i, α i}
    (hfg : IdealLeMod I f g) (hgh : IdealLeMod I g h) : IdealLeMod I f h :=
  Order.Ideal.IdealLe.trans hfg hgh

/-- Transitivity of `IdealLtMod` on products of preorders. -/
theorem IdealLtMod.trans [∀ i, Preorder (α i)] {I : Order.Ideal (Set ι)} {f g h : ∀ i, α i}
    (hfg : IdealLtMod I f g) (hgh : IdealLtMod I g h) : IdealLtMod I f h :=
  Order.Ideal.IdealLt.trans hfg hgh

/-- Irreflexivity of `IdealLtMod` modulo any proper ideal. -/
theorem IdealLtMod.irrefl [∀ i, Preorder (α i)] {I : Order.Ideal (Set ι)} (hI : I.IsProper)
    (f : ∀ i, α i) : ¬ IdealLtMod I f f := Order.Ideal.IdealLt.irrefl hI f

/-- Asymmetry of `IdealLtMod` modulo any proper ideal. -/
theorem IdealLtMod.asymm [∀ i, Preorder (α i)] {I : Order.Ideal (Set ι)} (hI : I.IsProper)
    {f g : ∀ i, α i} (h : IdealLtMod I f g) : ¬ IdealLtMod I g f := Order.Ideal.IdealLt.asymm hI h

/-- Restriction of an ideal $I$ to $B \subseteq \iota$: $X \in I \restriction B$ iff
$B \cap X \in I$. -/
def restrictIdeal (I : Order.Ideal (Set ι)) (B : Set ι) : Order.Ideal (Set ι) where
  carrier := {X : Set ι | B ∩ X ∈ I}
  lower' := fun {_ _} hXY hY ↦ I.lower (Set.inter_subset_inter_right B hXY) hY
  nonempty' := ⟨∅, by change B ∩ ∅ ∈ I; rw [Set.inter_empty]; exact I.bot_mem⟩
  directed' := fun X hX Y hY ↦ ⟨X ∪ Y, by
    change B ∩ (X ∪ Y) ∈ I; rw [Set.inter_union_distrib_left]; exact I.sup_mem hX hY,
    Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier of `restrictIdeal`. -/
theorem restrictIdeal_def (I : Order.Ideal (Set ι)) (B : Set ι) :
    (restrictIdeal I B : Set (Set ι)) = {X : Set ι | B ∩ X ∈ I} := by rfl

/-- Membership characterization of `restrictIdeal`. -/
@[simp, grind =]
theorem mem_restrictIdeal_iff {I : Order.Ideal (Set ι)} {B X : Set ι} :
    X ∈ restrictIdeal I B ↔ B ∩ X ∈ I := by rfl

/-- The restriction `restrictIdeal I B` equals `I ⊔ Order.Ideal.principal Bᶜ`. -/
theorem restrictIdeal_eq_sup_principal (I : Order.Ideal (Set ι)) (B : Set ι) :
    restrictIdeal I B = I ⊔ Order.Ideal.principal Bᶜ := by
  classical
  ext X; change X ∈ restrictIdeal I B ↔ X ∈ I ⊔ Order.Ideal.principal Bᶜ
  rw [mem_restrictIdeal_iff, Order.Ideal.mem_sup]
  exact ⟨fun hBX ↦ ⟨B ∩ X, hBX, Bᶜ, Order.Ideal.mem_principal.mpr subset_rfl,
      fun x hx ↦ if hxB : x ∈ B then Or.inl ⟨hxB, hx⟩ else Or.inr hxB⟩,
    fun ⟨_, ha, _, hb, hsub⟩ ↦ I.lower (fun _ ⟨hxB, hxX⟩ ↦
      (hsub hxX).elim id fun hxb ↦ False.elim (Order.Ideal.mem_principal.mp hb hxb hxB)) ha⟩

/-- Every ideal is below its restriction to any subset. -/
theorem le_restrictIdeal (I : Order.Ideal (Set ι)) (B : Set ι) : I ≤ restrictIdeal I B :=
  fun _ hX ↦ I.lower Set.inter_subset_right hX

/-- Antitonicity of `restrictIdeal` in the restricting subset. -/
theorem restrictIdeal_anti {I : Order.Ideal (Set ι)} {B₁ B₂ : Set ι} (h : B₁ ⊆ B₂) :
    restrictIdeal I B₂ ≤ restrictIdeal I B₁ :=
  fun _ hX ↦ I.lower (Set.inter_subset_inter_left _ h) hX

/-- Iterated restriction intersects the restricting subsets. -/
theorem restrictIdeal_restrictIdeal (I : Order.Ideal (Set ι)) (B₁ B₂ : Set ι) :
    restrictIdeal (restrictIdeal I B₁) B₂ = restrictIdeal I (B₁ ∩ B₂) := by
  ext X; change B₁ ∩ (B₂ ∩ X) ∈ I ↔ (B₁ ∩ B₂) ∩ X ∈ I; rw [Set.inter_assoc]

/-- Restricting to `Set.univ` leaves an ideal unchanged. -/
@[simp]
theorem restrictIdeal_univ (I : Order.Ideal (Set ι)) : restrictIdeal I Set.univ = I := by
  ext X; change Set.univ ∩ X ∈ I ↔ X ∈ I; rw [Set.univ_inter]

/-- `restrictIdeal I B` is proper iff `B ∉ I`. -/
@[simp, grind =]
theorem restrictIdeal_isProper_iff {I : Order.Ideal (Set ι)} {B : Set ι} :
    (restrictIdeal I B).IsProper ↔ B ∉ I := by
  rw [Order.Ideal.isProper_iff_top_notMem]; change B ∩ Set.univ ∉ I ↔ B ∉ I; rw [Set.inter_univ]

/-- The dual ideal `{s | sᶜ ∈ D}` associated to an ultrafilter `D : Ultrafilter ι`. -/
def ultrafilterIdeal (D : Ultrafilter ι) : Order.Ideal (Set ι) where
  carrier := {s : Set ι | sᶜ ∈ D}
  lower' := fun {_ _} hab hb ↦ Filter.mem_of_superset hb (Set.compl_subset_compl.mpr hab)
  nonempty' := ⟨∅, by change (∅ : Set ι)ᶜ ∈ D; rw [Set.compl_empty]; exact D.univ_sets⟩
  directed' := fun a ha b hb ↦ ⟨a ∪ b, by
    change (a ∪ b)ᶜ ∈ D; rw [Set.compl_union]; exact Filter.inter_mem ha hb,
    Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier of `ultrafilterIdeal`. -/
theorem ultrafilterIdeal_def (D : Ultrafilter ι) :
    (ultrafilterIdeal D : Set (Set ι)) = {s : Set ι | sᶜ ∈ D} := by rfl

/-- Membership characterization of `ultrafilterIdeal`. -/
@[simp, grind =]
theorem mem_ultrafilterIdeal_iff {D : Ultrafilter ι} {s : Set ι} :
    s ∈ ultrafilterIdeal D ↔ sᶜ ∈ D := by rfl

/-- Complement membership characterization of `ultrafilterIdeal`. -/
theorem compl_mem_ultrafilterIdeal_iff {D : Ultrafilter ι} {s : Set ι} :
    sᶜ ∈ ultrafilterIdeal D ↔ s ∈ D := by rw [mem_ultrafilterIdeal_iff, compl_compl]

/-- Every ultrafilter ideal is proper. -/
theorem ultrafilterIdeal_isProper (D : Ultrafilter ι) : (ultrafilterIdeal D).IsProper :=
  Order.Ideal.isProper_iff_top_notMem.mpr <| by
    change (Set.univ : Set ι)ᶜ ∉ D; rw [Set.compl_univ]; exact Ultrafilter.empty_notMem

/-- Every ultrafilter ideal is maximal in `Order.Ideal (Set ι)`. -/
theorem ultrafilterIdeal_isMaximal (D : Ultrafilter ι) : (ultrafilterIdeal D).IsMaximal := by
  have : (ultrafilterIdeal D).IsProper := ultrafilterIdeal_isProper D
  refine { maximal_proper := fun J hJ ↦ ?_ }
  obtain ⟨s, hsJ, hsnot⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hJ)
  have hsc : sᶜ ∈ J := hJ.le <|
    compl_mem_ultrafilterIdeal_iff.mpr ((Ultrafilter.mem_or_compl_mem D s).resolve_right hsnot)
  have huniv : (Set.univ : Set ι) ∈ J := by
    simpa only [Set.union_compl_self] using J.sup_mem hsJ hsc
  exact Set.eq_univ_of_forall fun t ↦ J.lower (Set.subset_univ t) huniv

/-- Converse duality: every maximal ideal on `Set ι` is `ultrafilterIdeal D` for some `D`. -/
theorem isMaximal_exists_ultrafilter {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal) :
    ∃ D : Ultrafilter ι, ultrafilterIdeal D = J := by
  classical
  refine ⟨Ultrafilter.ofComplNotMemIff J.dualFilter fun s ↦ by
    rw [Order.Ideal.compl_mem_dualFilter_iff, Order.Ideal.mem_dualFilter_iff]
    refine ⟨fun hs ↦ (hJ.idealLe_or_idealLt (fun i ↦ if i ∈ s then (1 : ℕ) else 0)
      (fun _ ↦ 0)).elim (fun h ↦ False.elim <| hs <| by
        rw [Order.Ideal.idealLe_iff] at h; convert h using 1; ext i; by_cases hi : i ∈ s <;>
          simp [hi])
      fun h ↦ by
        rw [Order.Ideal.idealLt_iff] at h; convert h using 1; ext i; by_cases hi : i ∈ s <;>
          simp [hi],
      fun hsc hs ↦ hJ.toIsProper.top_notMem
        (Set.union_compl_self s ▸ J.sup_mem hs hsc : (Set.univ : Set ι) ∈ J)⟩, ?_⟩
  ext s; change sᶜ ∈ J.dualFilter ↔ s ∈ J; rw [Order.Ideal.compl_mem_dualFilter_iff]

private theorem exists_ultrafilter_of_notMem {I : Order.Ideal (Set ι)} {B : Set ι} (hB : B ∉ I) :
    ∃ D : Ultrafilter ι, B ∈ D ∧ I ≤ ultrafilterIdeal D := by
  have : (I.restrict B).dualFilter.NeBot := by
    rw [Order.Ideal.dualFilter_neBot_iff, Order.Ideal.restrict_ne_top_iff]; exact hB
  let D : Ultrafilter ι := Ultrafilter.of (I.restrict B).dualFilter
  have hDle : (D : Filter ι) ≤ (I.restrict B).dualFilter := Ultrafilter.of_le _
  refine ⟨D, hDle (Order.Ideal.self_mem_dualFilter_restrict I B), fun X hX ↦ hDle ?_⟩
  rw [Order.Ideal.mem_dualFilter_iff, compl_compl, Order.Ideal.mem_restrict_iff]
  exact I.lower Set.inter_subset_right hX

private theorem restrictIdeal_le_ultrafilterIdeal {I : Order.Ideal (Set ι)} {B : Set ι}
    {D : Ultrafilter ι} (hID : I ≤ ultrafilterIdeal D) (hBD : B ∈ D) :
    restrictIdeal I B ≤ ultrafilterIdeal D := fun _ hX ↦
  Filter.mem_of_superset (Filter.inter_mem hBD (hID hX)) fun _ ⟨haB, haBX⟩ haX ↦ haBX ⟨haB, haX⟩

end IdealOrders

section ProgressiveSets

/-- A set $A$ of cardinals is *progressive* if every $a \in A$ is regular and $|A| < a$. -/
def IsProgressiveCardinalSet (A : Set Cardinal.{u}) : Prop :=
  (∀ a ∈ A, a.IsRegular) ∧ ∀ a ∈ A, #A < Cardinal.lift.{u + 1} a

/-- Definitional unfolding of `IsProgressiveCardinalSet`. -/
theorem isProgressiveCardinalSet_def (A : Set Cardinal.{u}) :
    IsProgressiveCardinalSet A =
      ((∀ a ∈ A, a.IsRegular) ∧ ∀ a ∈ A, #A < Cardinal.lift.{u + 1} a) := by rfl

/-- Characterization of `IsProgressiveCardinalSet`. -/
@[simp, grind =]
theorem isProgressiveCardinalSet_iff {A : Set Cardinal.{u}} :
    IsProgressiveCardinalSet A ↔
      (∀ a ∈ A, a.IsRegular) ∧ ∀ a ∈ A, #A < Cardinal.lift.{u + 1} a := by rfl

/-- Subsets of progressive cardinal sets are progressive. -/
theorem IsProgressiveCardinalSet.mono {A B : Set Cardinal.{u}} (hA : IsProgressiveCardinalSet A)
    (hBA : B ⊆ A) : IsProgressiveCardinalSet B :=
  ⟨fun a ha ↦ hA.1 a (hBA ha), fun a ha ↦
    (Cardinal.mk_le_mk_of_subset hBA).trans_lt (hA.2 a (hBA ha))⟩

private lemma small_of_mk_le_lift {α : Type (u + 1)} {c : Cardinal.{u}}
    (h : #α ≤ Cardinal.lift.{u + 1} c) : Small.{u} α := by
  rw [Cardinal.small_iff_exists_lift_mk_le_lift]; exact ⟨c, by rwa [Cardinal.lift_id'.{u, u + 1}]⟩

/-- Every progressive cardinal set in `Cardinal.{u}` is `Small.{u}`. -/
theorem IsProgressiveCardinalSet.small {A : Set Cardinal.{u}} (hA : IsProgressiveCardinalSet A) :
    Small.{u} A :=
  A.eq_empty_or_nonempty.elim (fun h ↦ h ▸ inferInstance) fun ⟨a, ha⟩ ↦
    small_of_mk_le_lift (hA.2 a ha).le

/-- A set $A$ of cardinals is *strongly progressive* if every $a \in A$ is regular and
$2^{|A|} < a$. -/
def IsStronglyProgressiveCardinalSet (A : Set Cardinal.{u}) : Prop :=
  (∀ a ∈ A, a.IsRegular) ∧ ∀ a ∈ A, (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} a

/-- Definitional unfolding of `IsStronglyProgressiveCardinalSet`. -/
theorem isStronglyProgressiveCardinalSet_def (A : Set Cardinal.{u}) :
    IsStronglyProgressiveCardinalSet A = ((∀ a ∈ A, a.IsRegular) ∧
      ∀ a ∈ A, (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} a) := by rfl

/-- Characterization of `IsStronglyProgressiveCardinalSet`. -/
@[simp, grind =]
theorem isStronglyProgressiveCardinalSet_iff {A : Set Cardinal.{u}} :
    IsStronglyProgressiveCardinalSet A ↔ (∀ a ∈ A, a.IsRegular) ∧
      ∀ a ∈ A, (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} a := by rfl

/-- Every strongly progressive cardinal set is progressive. -/
theorem IsStronglyProgressiveCardinalSet.isProgressive {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) : IsProgressiveCardinalSet A :=
  ⟨hA.1, fun a ha ↦ (Cardinal.cantor #A).trans (hA.2 a ha)⟩

/-- Every strongly progressive cardinal set is `Small.{u}`. -/
theorem IsStronglyProgressiveCardinalSet.small {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) : Small.{u} A := hA.isProgressive.small

/-- Subsets of strongly progressive cardinal sets are strongly progressive. -/
theorem IsStronglyProgressiveCardinalSet.mono {A B : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) (hBA : B ⊆ A) :
    IsStronglyProgressiveCardinalSet B :=
  ⟨fun a ha ↦ hA.1 a (hBA ha), fun a ha ↦
    (Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_mk_of_subset hBA)).trans_lt
      (hA.2 a (hBA ha))⟩

/-- Every finite set of regular cardinals is strongly progressive. -/
theorem isStronglyProgressive_of_finite {A : Set Cardinal.{u}} (hfin : A.Finite)
    (hreg : ∀ a ∈ A, a.IsRegular) : IsStronglyProgressiveCardinalSet A :=
  ⟨hreg, fun a ha ↦ (Cardinal.power_lt_aleph0
      (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2))
      (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)).trans_le
    (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr (hreg a ha).aleph0_le)⟩

end ProgressiveSets

/-! ### Section 2: Exact Scales and True Cofinality (`trueCofinality_reducedOrdProd`) -/

section ScalesAndTrueCofinality

/-- A sequence $f : \kappa \to \prod_{a \in A} a$ is an exact scale modulo $I$ if $I$ is proper,
$\kappa$ is regular, $f$ is strictly $<_I$-increasing, and $f$ is $<_I$-cofinal. -/
def IsScaleOnSet (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) (κ : Cardinal.{u})
    (f : κ.ord.ToType → ∀ a : A, a.1.ord.ToType) : Prop :=
  I.IsProper ∧ κ.IsRegular ∧ (∀ ⦃x y : κ.ord.ToType⦄, x < y → I.IdealLt (f x) (f y)) ∧
    ∀ g : ∀ a : A, a.1.ord.ToType, ∃ x : κ.ord.ToType, I.IdealLt g (f x)

/-- Definitional unfolding of `IsScaleOnSet`. -/
theorem isScaleOnSet_def (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) (κ : Cardinal.{u})
    (f : κ.ord.ToType → ∀ a : A, a.1.ord.ToType) :
    IsScaleOnSet A I κ f =
      (I.IsProper ∧ κ.IsRegular ∧ (∀ ⦃x y : κ.ord.ToType⦄, x < y → I.IdealLt (f x) (f y)) ∧
        ∀ g : ∀ a : A, a.1.ord.ToType, ∃ x : κ.ord.ToType, I.IdealLt g (f x)) := by rfl

/-- Characterization of `IsScaleOnSet`. -/
@[simp, grind =]
theorem isScaleOnSet_iff {A : Set Cardinal.{u}} {I : Order.Ideal (Set A)} {κ : Cardinal.{u}}
    {f : κ.ord.ToType → ∀ a : A, a.1.ord.ToType} :
    IsScaleOnSet A I κ f ↔
      I.IsProper ∧ κ.IsRegular ∧ (∀ ⦃x y : κ.ord.ToType⦄, x < y → I.IdealLt (f x) (f y)) ∧
        ∀ g : ∀ a : A, a.1.ord.ToType, ∃ x : κ.ord.ToType, I.IdealLt g (f x) := by rfl

/-- `HasTrueCofinalityOn A I κ` asserts that $\kappa$ is the true cofinality of
$(\prod_{a \in A} a, <_I)$. -/
def HasTrueCofinalityOn (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) (κ : Cardinal.{u}) :
    Prop := Cardinal.IsTrueCofinality I (fun a : A ↦ a.1.ord.ToType) κ

/-- Definitional unfolding of `HasTrueCofinalityOn`. -/
theorem hasTrueCofinalityOn_def (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) (κ : Cardinal.{u})
    :
    HasTrueCofinalityOn A I κ = Cardinal.IsTrueCofinality I (fun a : A ↦ a.1.ord.ToType) κ := by rfl

/-- `HasTrueCofinalityOn` is equivalent to the existence of an exact scale. -/
theorem hasTrueCofinalityOn_iff_exists_scale {A : Set Cardinal.{u}} {I : Order.Ideal (Set A)}
    {κ : Cardinal.{u}} :
    HasTrueCofinalityOn A I κ ↔ ∃ f : κ.ord.ToType →
      ∀ a : A, a.1.ord.ToType, IsScaleOnSet A I κ f :=
  ⟨fun ⟨hI, hκ, f, hinc, hcof⟩ ↦ ⟨f, hI, hκ, hinc, hcof⟩,
   fun ⟨f, hI, hκ, hinc, hcof⟩ ↦ ⟨hI, hκ, f, hinc, hcof⟩⟩

/-- Any true cofinality on `(A, I)` is a regular cardinal. -/
theorem HasTrueCofinalityOn.isRegular {A : Set Cardinal.{u}} {I : Order.Ideal (Set A)}
    {κ : Cardinal.{u}} (h : HasTrueCofinalityOn A I κ) : κ.IsRegular := h.2.1

/-- Any true cofinality on `(A, I)` witnesses that `I` is proper. -/
theorem HasTrueCofinalityOn.isProper {A : Set Cardinal.{u}} {I : Order.Ideal (Set A)}
    {κ : Cardinal.{u}} (h : HasTrueCofinalityOn A I κ) : I.IsProper := h.1

/-- True cofinality on `(A, I)` is unique. -/
theorem HasTrueCofinalityOn.unique {A : Set Cardinal.{u}} {I : Order.Ideal (Set A)}
    {κ₁ κ₂ : Cardinal.{u}} (h₁ : HasTrueCofinalityOn A I κ₁)
    (h₂ : HasTrueCofinalityOn A I κ₂) : κ₁ = κ₂ := Cardinal.IsTrueCofinality.eq h₁ h₂

/-- Monotonicity of `HasTrueCofinalityOn` under enlargement to a proper ideal. -/
theorem HasTrueCofinalityOn.mono {A : Set Cardinal.{u}} {I J : Order.Ideal (Set A)}
    {κ : Cardinal.{u}} (h : HasTrueCofinalityOn A I κ) (hIJ : I ≤ J) (hJ : J.IsProper) :
    HasTrueCofinalityOn A J κ :=
  let ⟨_, hκ, f, hinc, hcof⟩ := h
  ⟨hJ, hκ, f, fun _ _ hxy ↦ (hinc hxy).mono hIJ, fun g ↦ let ⟨x, hx⟩ := hcof g; ⟨x, hx.mono hIJ⟩⟩

/-- True cofinality $\mathrm{tcf}(\prod_{a \in A} a, <_I)$. -/
@[nolint defsWithUnderscore]
noncomputable def trueCofinality_reducedOrdProd (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) :
    Cardinal.{u} := sInf {κ : Cardinal.{u} | HasTrueCofinalityOn A I κ}

/-- Definitional unfolding of `trueCofinality_reducedOrdProd`. -/
theorem trueCofinality_reducedOrdProd_def (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) :
    trueCofinality_reducedOrdProd A I = sInf {κ : Cardinal.{u} | HasTrueCofinalityOn A I κ} := by
      rfl

/-- Whenever `HasTrueCofinalityOn A I κ`, `trueCofinality_reducedOrdProd A I` equals `κ`. -/
theorem HasTrueCofinalityOn.eq_trueCofinality_reducedOrdProd {A : Set Cardinal.{u}}
    {I : Order.Ideal (Set A)} {κ : Cardinal.{u}} (h : HasTrueCofinalityOn A I κ) :
    trueCofinality_reducedOrdProd A I = κ := by
  rw [trueCofinality_reducedOrdProd_def,
    show {μ : Cardinal.{u} | HasTrueCofinalityOn A I μ} = {κ} from
      Set.ext fun _ ↦ ⟨fun hμ ↦ hμ.unique h, fun hμ ↦ hμ ▸ h⟩, csInf_singleton]

private lemma noMaxOrder_ord_toType_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit

private lemma nonempty_ord_toType_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    Nonempty κ.ord.ToType := ⟨Ordinal.ToType.mk ⟨0, hκ.ord_pos⟩⟩

private noncomputable def ultraproductRel {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    (J : Order.Ideal (Set ι)) : Setoid (∀ i, α i) where
  r f g := J.IdealLe f g ∧ J.IdealLe g f
  iseqv := ⟨fun f ↦ ⟨J.idealLe_refl f, J.idealLe_refl f⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
    fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, h4.trans h2⟩⟩

private lemma exists_gt_of_card_lt_cof {Q : Type u} [LinearOrder Q] {B : Set Q}
    (hB : #B < Order.cof Q) : ∃ u : Q, ∀ z ∈ B, z < u := by
  have hnc : ¬ IsCofinal B := fun hc ↦ hB.not_ge (Order.cof_le hc)
  rw [IsCofinal, not_forall] at hnc; obtain ⟨u, hu⟩ := hnc
  exact ⟨u, fun z hz ↦ lt_of_not_ge fun hle ↦ hu ⟨z, hz, hle⟩⟩

private lemma exists_strictMono_cofinal_regular_of_linearOrder {Q : Type u}
    [LinearOrder Q] [Nonempty Q] [NoMaxOrder Q] :
    ∃ (κ : Cardinal.{u}) (q : κ.ord.ToType → Q),
      κ.IsRegular ∧ StrictMono q ∧ IsCofinal (Set.range q) := by
  let κ := Order.cof Q; obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq Q
  obtain ⟨e⟩ := Cardinal.eq.mp (show #κ.ord.ToType = #S by rw [Cardinal.mk_ord_toType, hScard])
  have hIio : ∀ x : κ.ord.ToType, #(Set.Iio x) < Order.cof Q := fun x ↦
    (Cardinal.mk_Iio_lt x (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType κ)
  let step : ∀ x : κ.ord.ToType, (∀ y < x, Q) → Q := fun x ih ↦
    let hex := exists_gt_of_card_lt_cof (Cardinal.mk_range_le.trans_lt (hIio x) :
      #(Set.range fun y : Set.Iio x ↦ ih y.1 y.2) < Order.cof Q)
    Classical.choose (exists_gt (max (Classical.choose hex) (e x).1))
  let q : κ.ord.ToType → Q := WellFounded.fix wellFounded_lt step
  have hq_spec : ∀ x : κ.ord.ToType, (∀ y < x, q y < q x) ∧ (e x).1 < q x := fun x ↦ by
    let hex := exists_gt_of_card_lt_cof (Cardinal.mk_range_le.trans_lt (hIio x) :
      #(Set.range fun y : Set.Iio x ↦ q y.1) < Order.cof Q)
    have hgt := Classical.choose_spec (exists_gt (max (Classical.choose hex) (e x).1))
    rw [show Classical.choose (exists_gt (max (Classical.choose hex) (e x).1)) =
      step x (fun y _ ↦ q y) from rfl, ← WellFounded.fix_eq wellFounded_lt step x] at hgt
    exact ⟨fun y hyx ↦ ((Classical.choose_spec hex) (q y) ⟨⟨y, hyx⟩, rfl⟩).trans
      ((le_max_left _ _).trans_lt hgt), (le_max_right _ _).trans_lt hgt⟩
  have hq_mono : StrictMono q := fun _ _ h ↦ (hq_spec _).1 _ h
  have hq_cof : IsCofinal (Set.range q) := fun z ↦ by
    obtain ⟨s, hs, hzs⟩ := hScof z; let x := e.symm ⟨s, hs⟩
    exact ⟨q x, Set.mem_range_self x, hzs.trans ((by simp [x] : (e x).1 = s) ▸ (hq_spec x).2.le)⟩
  refine ⟨κ, q, ⟨Order.aleph0_le_cof, ?_⟩, hq_mono, hq_cof⟩
  have hc := Order.cof_congr_of_strictMono hq_mono hq_cof
  rw [Ordinal.cof_toType] at hc; exact hc.ge

private lemma small_pi_of_small {ι : Type v} [Small.{u} ι] (α : ι → Type u) :
    Small.{u} (∀ i, α i) :=
  small_of_injective (f := fun (f : ∀ i, α i) (j : Shrink.{u} ι) ↦ f ((equivShrink ι).symm j))
    fun f g hfg ↦ funext fun i ↦ by
      have hi : f ((equivShrink ι).symm (equivShrink ι i)) =
          g ((equivShrink ι).symm (equivShrink ι i)) := congr_fun hfg (equivShrink ι i)
      rwa [Equiv.symm_apply_apply] at hi

private lemma exists_isTrueCofinality_of_isMaximal_small {ι : Type v} [Small.{u} ι]
    {α : ι → Type u} [∀ i, LinearOrder (α i)] [∀ i, NoMaxOrder (α i)] [∀ i, Nonempty (α i)]
    {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal) :
    ∃ κ : Cardinal.{u}, Cardinal.IsTrueCofinality J α κ := by
  classical
  let rel := ultraproductRel (α := α) J; let Q₀ := Quotient rel
  let leQ₀ : Q₀ → Q₀ → Prop := Quotient.lift₂ (fun x y ↦ J.IdealLe x y)
    fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ propext ⟨fun h ↦ h2.trans (h.trans h3),
      fun h ↦ h1.trans (h.trans h4)⟩
  let linQ₀ : LinearOrder Q₀ :=
    { le := leQ₀, le_refl := fun q ↦ Quotient.inductionOn q fun f ↦ J.idealLe_refl f
      le_trans := fun q₁ q₂ q₃ ↦ Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h1 h2 ↦ Quotient.sound ⟨h1, h2⟩
      le_total := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun f g ↦
        (hJ.idealLe_or_idealLt f g).elim Or.inl fun h ↦ Or.inr h.idealLe
      toDecidableLE := Classical.decRel _ }
  have : Small.{u} (∀ i, α i) := small_pi_of_small α
  have : Small.{u} Q₀ := small_of_surjective Quotient.exists_rep
  let Q := Shrink.{u} Q₀; let eqQ : Q₀ ≃ Q := equivShrink Q₀
  let linQ : LinearOrder Q := @LinearOrder.lift' Q Q₀ linQ₀ eqQ.symm eqQ.symm.injective
  have hneQ : Nonempty Q := ⟨eqQ (Quotient.mk rel fun i ↦ Classical.arbitrary (α i))⟩
  have hnomaxQ : @NoMaxOrder Q linQ.toLT := ⟨fun q ↦ by
    obtain ⟨f, hf⟩ := Quotient.exists_rep (eqQ.symm q)
    choose g hg using fun i ↦ exists_gt (f i)
    refine ⟨eqQ (Quotient.mk rel g), ?_⟩
    change leQ₀ (eqQ.symm q) (eqQ.symm (eqQ (Quotient.mk rel g))) ∧
      ¬ leQ₀ (eqQ.symm (eqQ (Quotient.mk rel g))) (eqQ.symm q)
    rw [Equiv.symm_apply_apply, ← hf]
    exact ⟨(J.idealLt_of_lt hg).idealLe, (J.idealLt_of_lt hg).not_idealLe hJ.toIsProper⟩⟩
  obtain ⟨κ, q, hκ_reg, hq_mono, hq_cof⟩ :=
    @exists_strictMono_cofinal_regular_of_linearOrder Q linQ hneQ hnomaxQ
  let f : κ.ord.ToType → ∀ i, α i := fun x ↦ Quotient.out (eqQ.symm (q x))
  refine ⟨κ, hJ.toIsProper, hκ_reg, f, fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · refine (hJ.idealLe_or_idealLt (f y) (f x)).resolve_left fun hle ↦
      @not_le_of_gt Q linQ.toPreorder _ _ (hq_mono hxy) ?_
    change leQ₀ (eqQ.symm (q y)) (eqQ.symm (q x))
    rw [← Quotient.out_eq (eqQ.symm (q y)), ← Quotient.out_eq (eqQ.symm (q x))]; exact hle
  · obtain ⟨_, ⟨x, rfl⟩, hzx⟩ := hq_cof (eqQ (Quotient.mk rel g))
    obtain ⟨y, hxy⟩ := @exists_gt _ _ (noMaxOrder_ord_toType_of_isRegular hκ_reg) x
    have hqy : @LT.lt Q linQ.toLT (eqQ (Quotient.mk rel g)) (q y) :=
      @lt_of_le_of_lt Q linQ.toPreorder _ _ _ hzx (hq_mono hxy)
    refine ⟨y, (hJ.idealLe_or_idealLt (f y) g).resolve_left fun hle ↦
      @not_le_of_gt Q linQ.toPreorder _ _ hqy ?_⟩
    change leQ₀ (eqQ.symm (q y)) (eqQ.symm (eqQ (Quotient.mk rel g)))
    rw [Equiv.symm_apply_apply, ← Quotient.out_eq (eqQ.symm (q y))]; exact hle

/-- Every ultraproduct $\prod_{a \in A} a / D$ over a small set `A` of regular cardinals has a
unique regular true cofinality in `Cardinal.{u}`. -/
theorem exists_hasTrueCofinalityOn_ultrafilter {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) (D : Ultrafilter A) :
    ∃ κ : Cardinal.{u}, HasTrueCofinalityOn A (ultrafilterIdeal D) κ := by
  have : ∀ a : A, NoMaxOrder a.1.ord.ToType := fun a ↦ noMaxOrder_ord_toType_of_isRegular (hA _ a.2)
  have : ∀ a : A, Nonempty a.1.ord.ToType := fun a ↦ nonempty_ord_toType_of_isRegular (hA _ a.2)
  exact exists_isTrueCofinality_of_isMaximal_small (ultrafilterIdeal_isMaximal D)

/-- Over an ultrafilter `D` on a small regular `A`, `trueCofinality_reducedOrdProd` witnesses
`HasTrueCofinalityOn`. -/
theorem hasTrueCofinalityOn_ultrafilter_trueCofinality {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) (D : Ultrafilter A) :
    HasTrueCofinalityOn A (ultrafilterIdeal D)
      (trueCofinality_reducedOrdProd A (ultrafilterIdeal D)) := by
  obtain ⟨κ, hκ⟩ := exists_hasTrueCofinalityOn_ultrafilter hA D
  rwa [hκ.eq_trueCofinality_reducedOrdProd]

/-- Over an ultrafilter `D` on a small regular `A`, `trueCofinality_reducedOrdProd` is regular. -/
theorem isRegular_trueCofinality_reducedOrdProd_ultrafilter {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) (D : Ultrafilter A) :
    (trueCofinality_reducedOrdProd A (ultrafilterIdeal D)).IsRegular :=
  (hasTrueCofinalityOn_ultrafilter_trueCofinality hA D).isRegular

/-- For a principal ultrafilter `pure a`, the true cofinality of $\prod A / \mathrm{pure}(a)$ is
`a.1`. -/
theorem hasTrueCofinalityOn_pure {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular) (a : A) :
    HasTrueCofinalityOn A (ultrafilterIdeal (pure a)) a.1 := by
  classical
  refine ⟨ultrafilterIdeal_isProper (pure a), hA a.1 a.2,
    fun x b ↦ if h : b = a then h ▸ x else Ordinal.ToType.mk ⟨0, (hA b.1 b.2).ord_pos⟩,
    fun _ _ hxy ↦ ?_, fun g ↦ ?_⟩
  · rw [Order.Ideal.idealLt_iff, mem_ultrafilterIdeal_iff, Ultrafilter.mem_pure]
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, ↓reduceDIte] using hxy
  · obtain ⟨x, hx⟩ := @exists_gt _ _ (noMaxOrder_ord_toType_of_isRegular (hA a.1 a.2)) (g a)
    refine ⟨x, ?_⟩; rw [Order.Ideal.idealLt_iff, mem_ultrafilterIdeal_iff, Ultrafilter.mem_pure]
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, ↓reduceDIte] using hx

/-- Over a principal ultrafilter `pure a`, `trueCofinality_reducedOrdProd` equals `a.1`. -/
theorem trueCofinality_reducedOrdProd_pure {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular)
    (a : A) : trueCofinality_reducedOrdProd A (ultrafilterIdeal (pure a)) = a.1 :=
  (hasTrueCofinalityOn_pure hA a).eq_trueCofinality_reducedOrdProd

/-- Any lower bound `θ` on `A` is a lower bound on every true cofinality of $(\prod A, <_I)$. -/
theorem le_of_hasTrueCofinalityOn {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular)
    {I : Order.Ideal (Set A)} {κ θ : Cardinal.{u}} (h : HasTrueCofinalityOn A I κ)
    (hθ : ∀ a ∈ A, θ ≤ a) : θ ≤ κ := by
  by_contra! hκθ; obtain ⟨hI, _, f, _, hf_cof⟩ := h
  choose g hg using fun a : A ↦ show ∃ u : a.1.ord.ToType, ∀ x : κ.ord.ToType, f x a < u by
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt_cof (B := Set.range fun x : κ.ord.ToType ↦ f x a) <| by
      rw [Ordinal.cof_toType, (hA a.1 a.2).cof_ord]
      exact (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)).trans_lt
        (hκθ.trans_le (hθ a.1 a.2))
    exact ⟨u, fun x ↦ hu (f x a) (Set.mem_range_self x)⟩
  obtain ⟨x, hx⟩ := hf_cof g; exact (I.idealLt_of_lt fun a ↦ hg a x).asymm hI hx

/-- Lower bound for `trueCofinality_reducedOrdProd` modulo an ultrafilter. -/
theorem le_trueCofinality_reducedOrdProd_ultrafilter {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) {θ : Cardinal.{u}} (hθ : ∀ a ∈ A, θ ≤ a) (D : Ultrafilter A) :
    θ ≤ trueCofinality_reducedOrdProd A (ultrafilterIdeal D) :=
  le_of_hasTrueCofinalityOn hA (hasTrueCofinalityOn_ultrafilter_trueCofinality hA D) hθ

end ScalesAndTrueCofinality

/-! ### Section 3: Shelah's PCF Spectrum (`pcfSpectrum`) and Bounded Ideals -/

section PcfSpectrumAndBoundedIdeal

/-- Shelah's PCF spectrum $\mathrm{pcf}(A)$ of all ultraproduct true cofinalities. -/
def pcfSpectrum (A : Set Cardinal.{u}) : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | ∃ D : Ultrafilter A, HasTrueCofinalityOn A (ultrafilterIdeal D) κ}

/-- Definitional unfolding of `pcfSpectrum`. -/
theorem pcfSpectrum_def (A : Set Cardinal.{u}) : pcfSpectrum A =
    {κ : Cardinal.{u} | ∃ D : Ultrafilter A, HasTrueCofinalityOn A (ultrafilterIdeal D) κ} := by rfl

/-- Membership characterization of `pcfSpectrum`. -/
@[simp, grind =]
theorem mem_pcfSpectrum_iff {A : Set Cardinal.{u}} {κ : Cardinal.{u}} :
    κ ∈ pcfSpectrum A ↔ ∃ D : Ultrafilter A, HasTrueCofinalityOn A (ultrafilterIdeal D) κ := by rfl

/-- Every element of `pcfSpectrum A` is a regular cardinal. -/
theorem isRegular_of_mem_pcfSpectrum {A : Set Cardinal.{u}} {κ : Cardinal.{u}}
    (hκ : κ ∈ pcfSpectrum A) : κ.IsRegular := let ⟨_, h⟩ := hκ; h.isRegular

/-- Every regular cardinal in `A` belongs to `pcfSpectrum A`. -/
theorem subset_pcfSpectrum {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular) :
    A ⊆ pcfSpectrum A := fun a ha ↦ ⟨pure ⟨a, ha⟩, hasTrueCofinalityOn_pure hA ⟨a, ha⟩⟩

/-- Every lower bound on `A` is a lower bound on `pcfSpectrum A`. -/
theorem le_of_mem_pcfSpectrum {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular)
    {θ : Cardinal.{u}} (hθ : ∀ a ∈ A, θ ≤ a) {lam : Cardinal.{u}} (hlam : lam ∈ pcfSpectrum A) :
    θ ≤ lam := let ⟨_, h⟩ := hlam; le_of_hasTrueCofinalityOn hA h hθ

private theorem hasTrueCofinalityOn_map_inclusion {A B : Set Cardinal.{u}} (hBA : B ⊆ A)
    (hA : ∀ a ∈ A, a.IsRegular) {D : Ultrafilter B} {κ : Cardinal.{u}}
    (h : HasTrueCofinalityOn B (ultrafilterIdeal D) κ) :
    HasTrueCofinalityOn A (ultrafilterIdeal (D.map (Set.inclusion hBA))) κ := by
  classical
  obtain ⟨_, hκ, f, hinc, hcof⟩ := h
  let f' : κ.ord.ToType → ∀ a : A, a.1.ord.ToType := fun x a ↦
    if ha : a.1 ∈ B then f x ⟨a.1, ha⟩ else Ordinal.ToType.mk ⟨0, (hA a.1 a.2).ord_pos⟩
  refine ⟨ultrafilterIdeal_isProper _, hκ, f', fun _ _ hxy ↦
    Filter.mem_of_superset (hinc hxy) fun b hb ↦ by
      simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, f',
        Set.inclusion, b.2, ↓reduceDIte] using hb, fun g ↦
    let ⟨x, hx⟩ := hcof fun b : B ↦ g (Set.inclusion hBA b)
    ⟨x, Filter.mem_of_superset hx fun b hb ↦ by
      simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, f',
        Set.inclusion, b.2, ↓reduceDIte] using hb⟩⟩

private theorem exists_comap_ultrafilter_of_mem {A B : Set Cardinal.{u}} (hBA : B ⊆ A)
    {D : Ultrafilter A} (hmem : {a : A | a.1 ∈ B} ∈ D) :
    ∃ D' : Ultrafilter B, D'.map (Set.inclusion hBA) = D := by
  let ι : B → A := Set.inclusion hBA
  have hrange : Set.range ι = {a : A | a.1 ∈ B} := Set.ext fun ⟨a, _⟩ ↦
    ⟨fun ⟨⟨b, hb⟩, h⟩ ↦ (show b = a from congrArg Subtype.val h) ▸ hb, fun hb ↦ ⟨⟨a, hb⟩, rfl⟩⟩
  have hrmem : Set.range ι ∈ D := hrange.symm ▸ hmem
  let F : Filter B := Filter.comap ι D
  have himg : ∀ t : Set B, t ∈ F ↔ ι '' t ∈ D := fun t ↦
    ⟨fun ⟨u, huD, hut⟩ ↦ Filter.mem_of_superset (Filter.inter_mem huD hrmem) <| by
        rintro a ⟨hua, ⟨b, rfl⟩⟩; exact ⟨b, hut hua, rfl⟩,
     fun hD ↦ ⟨ι '' t, hD, fun _ ⟨_, hb', heq⟩ ↦ (Set.inclusion_injective hBA heq) ▸ hb'⟩⟩
  refine ⟨Ultrafilter.ofComplNotMemIff F fun s ↦ by
    rw [himg sᶜ, himg s]
    have hdisj : (ι '' sᶜ) ∩ (ι '' s) = ∅ := Set.eq_empty_of_forall_notMem
      fun _ ⟨⟨_, hb₁, h1⟩, ⟨_, hb₂, h2⟩⟩ ↦
        hb₁ (Set.inclusion_injective hBA (h1.trans h2.symm) ▸ hb₂)
    have hunion : (ι '' sᶜ) ∪ (ι '' s) = Set.range ι := by
      rw [← Set.image_union, Set.compl_union_self, Set.image_univ]
    exact ⟨fun hnot ↦ (Ultrafilter.union_mem_iff.mp (hunion.symm ▸ hrmem)).resolve_left hnot,
      fun hsD hscD ↦ Filter.empty_notMem (D : Filter A) (hdisj ▸ Filter.inter_mem hscD hsD)⟩, ?_⟩
  ext t; change ι ⁻¹' t ∈ F ↔ t ∈ D
  exact ⟨fun ⟨u, huD, hut⟩ ↦ Filter.mem_of_superset (Filter.inter_mem huD hrmem) <| by
    rintro a ⟨hua, ⟨_, rfl⟩⟩; exact hut hua, fun htD ↦ ⟨t, htD, subset_rfl⟩⟩

private theorem hasTrueCofinalityOn_of_map_inclusion {A B : Set Cardinal.{u}} (hBA : B ⊆ A)
    {D' : Ultrafilter B} {κ : Cardinal.{u}}
    (h : HasTrueCofinalityOn A (ultrafilterIdeal (D'.map (Set.inclusion hBA))) κ) :
    HasTrueCofinalityOn B (ultrafilterIdeal D') κ := by
  classical
  obtain ⟨_, hκ, f, hinc, hcof⟩ := h
  have : ∀ a : A, Nonempty a.1.ord.ToType := fun a ↦ ⟨f (Ordinal.ToType.mk ⟨0, hκ.ord_pos⟩) a⟩
  refine ⟨ultrafilterIdeal_isProper D', hκ, fun x b ↦ f x (Set.inclusion hBA b),
    fun _ _ hxy ↦ hinc hxy, fun g ↦ ?_⟩
  obtain ⟨x, hx⟩ := hcof fun a : A ↦
    if ha : a.1 ∈ B then g ⟨a.1, ha⟩ else Classical.arbitrary a.1.ord.ToType
  exact ⟨x, Filter.mem_of_superset hx fun b hb ↦ by
    simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.inclusion, b.2,
      ↓reduceDIte] using hb⟩

/-- Monotonicity of `pcfSpectrum` under inclusion of sets of regular cardinals. -/
theorem pcfSpectrum_mono {A B : Set Cardinal.{u}} (hBA : B ⊆ A) (hA : ∀ a ∈ A, a.IsRegular) :
    pcfSpectrum B ⊆ pcfSpectrum A :=
  fun _ ⟨D, hD⟩ ↦ ⟨D.map (Set.inclusion hBA), hasTrueCofinalityOn_map_inclusion hBA hA hD⟩

/-- `pcfSpectrum` commutes with binary unions of sets of regular cardinals. -/
theorem pcfSpectrum_union {A B : Set Cardinal.{u}} (hAB : ∀ a ∈ A ∪ B, a.IsRegular) :
    pcfSpectrum (A ∪ B) = pcfSpectrum A ∪ pcfSpectrum B := by
  refine Set.Subset.antisymm (fun κ ⟨D, hD⟩ ↦ ?_) (Set.union_subset
    (pcfSpectrum_mono Set.subset_union_left hAB) (pcfSpectrum_mono Set.subset_union_right hAB))
  have hunion : {x : ↥(A ∪ B) | x.1 ∈ A} ∪ {x : ↥(A ∪ B) | x.1 ∈ B} = Set.univ :=
    Set.eq_univ_of_forall fun ⟨_, hx⟩ ↦ hx
  rcases Ultrafilter.union_mem_iff.mp (hunion.symm ▸ D.univ_sets) with hA_mem | hB_mem
  · obtain ⟨D', rfl⟩ := exists_comap_ultrafilter_of_mem Set.subset_union_left hA_mem
    exact Or.inl ⟨D', hasTrueCofinalityOn_of_map_inclusion Set.subset_union_left hD⟩
  · obtain ⟨D', rfl⟩ := exists_comap_ultrafilter_of_mem Set.subset_union_right hB_mem
    exact Or.inr ⟨D', hasTrueCofinalityOn_of_map_inclusion Set.subset_union_right hD⟩

/-- For any finite set `A` of regular cardinals, `pcfSpectrum A = A`. -/
theorem pcfSpectrum_eq_self_of_finite {A : Set Cardinal.{u}} (hfin : A.Finite)
    (hA : ∀ a ∈ A, a.IsRegular) : pcfSpectrum A = A := by
  refine Set.Subset.antisymm (fun κ ⟨D, hD⟩ ↦ ?_) (subset_pcfSpectrum hA)
  have : Finite A := hfin.to_subtype; obtain ⟨a, rfl⟩ := Ultrafilter.eq_pure_of_finite D
  rw [hD.unique (hasTrueCofinalityOn_pure hA a)]; exact a.2

/-- Shelah's bounded ideal $J_{<\lambda}[A]$ of subsets $B \subseteq A$ with
$\mathrm{tcf}(\prod A / D) < \lambda$ for all ultrafilters $D \ni B$. -/
def shelahBoundedIdeal (A : Set Cardinal.{u}) (lam : Cardinal.{u}) : Order.Ideal (Set A) where
  carrier := {B : Set A |
    ∀ D : Ultrafilter A, B ∈ D → trueCofinality_reducedOrdProd A (ultrafilterIdeal D) < lam}
  lower' := fun {_ _} hsub hB D hD ↦ hB D (Filter.mem_of_superset hD hsub)
  nonempty' := ⟨∅, fun _ hD ↦ False.elim (Ultrafilter.empty_notMem hD)⟩
  directed' := fun B₁ h₁ B₂ h₂ ↦
    ⟨B₁ ∪ B₂, fun D hD ↦ (Ultrafilter.union_mem_iff.mp hD).elim (h₁ D) (h₂ D),
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier of `shelahBoundedIdeal`. -/
theorem shelahBoundedIdeal_def (A : Set Cardinal.{u}) (lam : Cardinal.{u}) :
    (shelahBoundedIdeal A lam : Set (Set A)) = {B : Set A | ∀ D : Ultrafilter A, B ∈ D →
      trueCofinality_reducedOrdProd A (ultrafilterIdeal D) < lam} := by rfl

/-- Membership characterization of `shelahBoundedIdeal`. -/
@[simp, grind =]
theorem mem_shelahBoundedIdeal_iff {A : Set Cardinal.{u}} {lam : Cardinal.{u}} {B : Set A} :
    B ∈ shelahBoundedIdeal A lam ↔ ∀ D : Ultrafilter A, B ∈ D →
      trueCofinality_reducedOrdProd A (ultrafilterIdeal D) < lam := by rfl

/-- Monotonicity of `shelahBoundedIdeal` in the cardinal threshold `lam`. -/
theorem shelahBoundedIdeal_mono (A : Set Cardinal.{u}) {lam₁ lam₂ : Cardinal.{u}}
    (h : lam₁ ≤ lam₂) : shelahBoundedIdeal A lam₁ ≤ shelahBoundedIdeal A lam₂ :=
  fun _ hB D hD ↦ (hB D hD).trans_le h

/-- A subset `B : Set A` lies in $J_{<\lambda}[A]$ iff $\mathrm{pcf}(B) \subseteq [0, \lambda)$. -/
theorem mem_shelahBoundedIdeal_iff_pcfSpectrum_subset {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) {lam : Cardinal.{u}} {B : Set A} :
    B ∈ shelahBoundedIdeal A lam ↔ pcfSpectrum (Subtype.val '' B) ⊆ Set.Iio lam := by
  have hsub : Subtype.val '' B ⊆ A := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
  have hpre : {a : A | a.1 ∈ Subtype.val '' B} = B := Set.ext fun a ↦
    ⟨fun ⟨_, haB, h⟩ ↦ Subtype.ext h ▸ haB, fun haB ↦ ⟨a, haB, rfl⟩⟩
  refine ⟨fun hB κ ⟨D', hD'⟩ ↦ ?_, fun hspec D hBD ↦ ?_⟩
  · rw [← (hasTrueCofinalityOn_map_inclusion hsub hA hD').eq_trueCofinality_reducedOrdProd]
    exact hB _ (show Set.inclusion hsub ⁻¹' B ∈ D' from
      Filter.mem_of_superset D'.univ_sets fun ⟨_, _, haB, rfl⟩ _ ↦ haB)
  · obtain ⟨D', rfl⟩ := exists_comap_ultrafilter_of_mem hsub (hpre.symm ▸ hBD)
    exact hspec ⟨D', hasTrueCofinalityOn_of_map_inclusion hsub
      (hasTrueCofinalityOn_ultrafilter_trueCofinality hA _)⟩

/-- Membership characterization of the restriction of `shelahBoundedIdeal A lam` to a subset `B`. -/
theorem shelahBoundedIdeal_restrict_eq (A : Set Cardinal.{u}) (lam : Cardinal.{u}) (B X : Set A) :
    X ∈ restrictIdeal (shelahBoundedIdeal A lam) B ↔
      ∀ D : Ultrafilter A, B ∈ D → X ∈ D →
        trueCofinality_reducedOrdProd A (ultrafilterIdeal D) < lam := by
  rw [mem_restrictIdeal_iff, mem_shelahBoundedIdeal_iff]
  exact ⟨fun h D hBD hXD ↦ h D (Filter.inter_mem hBD hXD),
    fun h D hBXD ↦ h D (Filter.mem_of_superset hBXD Set.inter_subset_left)
      (Filter.mem_of_superset hBXD Set.inter_subset_right)⟩

/-- `Set.univ ∉ shelahBoundedIdeal A lam` iff some `μ ∈ pcfSpectrum A` satisfies `lam ≤ μ`. -/
theorem univ_notMem_shelahBoundedIdeal_iff {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) {lam : Cardinal.{u}} :
    (Set.univ : Set A) ∉ shelahBoundedIdeal A lam ↔ ∃ μ ∈ pcfSpectrum A, lam ≤ μ := by
  rw [mem_shelahBoundedIdeal_iff]; push Not
  exact ⟨fun ⟨D, _, hle⟩ ↦ ⟨trueCofinality_reducedOrdProd A (ultrafilterIdeal D),
      ⟨D, hasTrueCofinalityOn_ultrafilter_trueCofinality hA D⟩, hle⟩,
    fun ⟨_, ⟨D, hD⟩, hle⟩ ↦ ⟨D, D.univ_sets, by rwa [hD.eq_trueCofinality_reducedOrdProd]⟩⟩

/-- Any ultrafilter `D` with `lam ≤ tcf(∏ A / D)` extends `shelahBoundedIdeal A lam`. -/
theorem shelahBoundedIdeal_le_of_min_ultrafilter {A : Set Cardinal.{u}} {lam : Cardinal.{u}}
    {D : Ultrafilter A} (h : lam ≤ trueCofinality_reducedOrdProd A (ultrafilterIdeal D)) :
    shelahBoundedIdeal A lam ≤ ultrafilterIdeal D := fun B hB ↦
  (Ultrafilter.mem_or_compl_mem D B).resolve_left fun hBD ↦ h.not_gt (hB D hBD)

end PcfSpectrumAndBoundedIdeal

/-! ### Section 4: Generators, Compactness, `|pcf(A)| ≤ 2^{|A|}`, and `max pcf` -/

section ShelahGeneratorTheory

private def IsBoundedOn (A : Set Cardinal.{u}) (I : Order.Ideal (Set A)) (B : Set A)
    (F : Set (∀ a : A, a.1.ord.ToType)) : Prop :=
  ∃ g : ∀ a : A, a.1.ord.ToType, ∀ f ∈ F, (restrictIdeal I B).IdealLt f g

private lemma mk_range_le_lift_u {α : Type u} {β : Type (u + 1)} (f : α → β) :
    #(Set.range f) ≤ Cardinal.lift.{u + 1} #α := by
  have h := Cardinal.mk_range_le_lift (f := f); rwa [Cardinal.lift_id'.{u, u + 1}] at h

private lemma exists_pointwise_gt_of_card_lt {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular)
    {F : Set (∀ a : A, a.1.ord.ToType)} (hF : ∀ a ∈ A, #F < Cardinal.lift.{u + 1} a) :
    ∃ g : ∀ a : A, a.1.ord.ToType, ∀ f ∈ F, ∀ a : A, f a < g a := by
  choose g hg using fun a : A ↦ show ∃ u : a.1.ord.ToType, ∀ f ∈ F, f a < u by
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt_cof (B := Set.range fun f : F ↦ f.1 a) <| by
      rw [Ordinal.cof_toType, (hA a.1 a.2).cof_ord]
      have h := Cardinal.mk_range_le_lift (f := fun f : F ↦ f.1 a)
      rw [Cardinal.lift_id'.{u, u + 1}] at h; exact Cardinal.lift_lt.mp (h.trans_lt (hF a.1 a.2))
    exact ⟨u, fun f hf ↦ hu (f a) ⟨⟨f, hf⟩, rfl⟩⟩
  exact ⟨g, fun f hf a ↦ hg a f hf⟩

private lemma exists_pointwise_gt_single {A : Set Cardinal.{u}} (hA : ∀ a ∈ A, a.IsRegular)
    (h : ∀ a : A, a.1.ord.ToType) : ∃ h' : ∀ a : A, a.1.ord.ToType, ∀ a : A, h a < h' a :=
  Classical.axiomOfChoice fun a ↦
    @exists_gt _ _ (noMaxOrder_ord_toType_of_isRegular (hA a.1 a.2)) (h a)

private lemma exists_cofinal_fiber_of_card_lt {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    {β : Type v} (hβ : Cardinal.lift.{u} #β < Cardinal.lift.{v} μ) (φ : μ.ord.ToType → β) :
    ∃ b : β, IsCofinal {x : μ.ord.ToType | φ x = b} := by
  by_contra! hnot
  choose u hu using fun b : β ↦ show ∃ u : μ.ord.ToType, ∀ x, φ x = b → x < u by
    have hnb := hnot b; rw [IsCofinal, not_forall] at hnb
    obtain ⟨u, hu⟩ := hnb; exact ⟨u, fun x hx ↦ lt_of_not_ge fun hle ↦ hu ⟨x, hx, hle⟩⟩
  have hnc : ¬ IsCofinal (Set.range u) := fun hcof ↦ by
    have hle := Cardinal.lift_le.{v}.mpr (Order.cof_le hcof)
    rw [Ordinal.cof_toType,
      hμ.cof_ord] at hle; exact (hle.trans Cardinal.mk_range_le_lift).not_gt hβ
  rw [IsCofinal, not_forall] at hnc; obtain ⟨x₀, hx₀⟩ := hnc
  exact hx₀ ⟨u (φ x₀), Set.mem_range_self _, (hu (φ x₀) x₀ rfl).le⟩

private lemma exists_increasing_dominating_seq {A : Set Cardinal.{u}} {I : Order.Ideal (Set A)}
    {B : Set A} {μ : Cardinal.{u}} (hale : ℵ₀ ≤ μ)
    (hbdd : ∀ F : Set (∀ a : A, a.1.ord.ToType), #F < Cardinal.lift.{u + 1} μ → IsBoundedOn A I B F)
    (targets : μ.ord.ToType → Set (∀ a : A, a.1.ord.ToType))
    (htarg : ∀ x : μ.ord.ToType, #(targets x) < Cardinal.lift.{u + 1} μ) :
    ∃ f : μ.ord.ToType → ∀ a : A, a.1.ord.ToType,
      (∀ ⦃y x : μ.ord.ToType⦄, y < x → (restrictIdeal I B).IdealLt (f y) (f x)) ∧
      ∀ (x : μ.ord.ToType), ∀ t ∈ targets x, (restrictIdeal I B).IdealLt t (f x) := by
  let P := ∀ a : A, a.1.ord.ToType
  have hprev_lt : ∀ (x : μ.ord.ToType) (g : Set.Iio x → P),
      #((Set.range g ∪ targets x : Set P)) < Cardinal.lift.{u + 1} μ := fun x g ↦
    (Cardinal.mk_union_le (Set.range g) (targets x)).trans_lt <|
      Cardinal.add_lt_of_lt (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hale)
        ((mk_range_le_lift_u g).trans_lt (Cardinal.lift_lt.mpr <| by
          simpa only [Cardinal.mk_ord_toType] using
            Cardinal.mk_Iio_lt x (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType]))) (htarg x)
  let step : ∀ x : μ.ord.ToType, (∀ y < x, P) → P := fun x ih ↦
    Classical.choose (hbdd _ (hprev_lt x fun y : Set.Iio x ↦ ih y.1 y.2))
  let f : μ.ord.ToType → P := WellFounded.fix wellFounded_lt step
  have hspec : ∀ x : μ.ord.ToType, ∀ h ∈ Set.range (fun z : Set.Iio x ↦ f z.1) ∪ targets x,
      (restrictIdeal I B).IdealLt h (f x) := fun x ↦ by
    have hs := Classical.choose_spec (hbdd _ (hprev_lt x fun z : Set.Iio x ↦ f z.1))
    rwa [show Classical.choose (hbdd _ (hprev_lt x fun z : Set.Iio x ↦ f z.1)) =
      step x (fun z _ ↦ f z) from rfl, ← WellFounded.fix_eq wellFounded_lt step x] at hs
  exact ⟨f, fun _ x hyx ↦ hspec x _ (Or.inl ⟨⟨_, hyx⟩, rfl⟩), fun x t ht ↦ hspec x t (Or.inr ht)⟩

private lemma isCofinal_restrict_of_bound_all_bounded {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {I : Order.Ideal (Set A)} {B₀ C : Set A}
    {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    (hpow : (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} μ)
    {f : μ.ord.ToType → ∀ a : A, a.1.ord.ToType}
    (hf_inc : ∀ ⦃x y : μ.ord.ToType⦄, x < y → (restrictIdeal I B₀).IdealLt (f x) (f y))
    {gstar : ∀ a : A, a.1.ord.ToType}
    (hgstar : ∀ Y : Set A, Y ⊆ B₀ → IsBoundedOn A I Y (Set.range f) →
      ∀ x : μ.ord.ToType, (restrictIdeal I Y).IdealLt (f x) gstar)
    {x₀ : μ.ord.ToType} (hCB₀ : C ⊆ B₀) (hC_ge : ∀ a ∈ C, ¬ f x₀ a < gstar a) :
    ∀ h : ∀ a : A, a.1.ord.ToType, ∃ x : μ.ord.ToType, (restrictIdeal I C).IdealLt h (f x) := by
  intro h; by_contra! hnot
  let φ : μ.ord.ToType → Set A := fun x ↦ C ∩ {a : A | ¬ h a < f x a}
  obtain ⟨Y, hYcof⟩ := exists_cofinal_fiber_of_card_lt hμ
    (by rw [Cardinal.lift_id'.{u, u + 1}, Cardinal.mk_set]; exact hpow) φ
  have : Nonempty μ.ord.ToType := nonempty_ord_toType_of_isRegular hμ
  have : NoMaxOrder μ.ord.ToType := noMaxOrder_ord_toType_of_isRegular hμ
  obtain ⟨x₁, hx₁, _⟩ := hYcof (Classical.arbitrary μ.ord.ToType)
  have hY_subC : Y ⊆ C := by rw [← hx₁]; exact Set.inter_subset_left
  obtain ⟨h', hh'⟩ := exists_pointwise_gt_single hA.1 h
  have hY_bdd : IsBoundedOn A I Y (Set.range f) := ⟨h', by
    rintro _ ⟨y, rfl⟩; obtain ⟨y', hyy'⟩ := exists_gt y; obtain ⟨x, hx, hy'x⟩ := hYcof y'
    refine ((hf_inc (hyy'.trans_le hy'x)).mono (restrictIdeal_anti (hY_subC.trans hCB₀))).trans ?_
    rw [Order.Ideal.idealLt_iff, mem_restrictIdeal_iff]
    have hempty : Y ∩ {a : A | ¬ f x a < h' a} = ∅ := Set.eq_empty_of_forall_notMem
      fun a ⟨haY, hanot⟩ ↦ hanot <| (not_lt.mp (show a ∈ φ x from hx.symm ▸ haY).2).trans_lt (hh' a)
    rw [hempty]; exact I.bot_mem⟩
  have hcontra := hgstar Y (hY_subC.trans hCB₀) hY_bdd x₀
  rw [Order.Ideal.idealLt_iff, mem_restrictIdeal_iff,
    Set.inter_eq_left.mpr fun a haY ↦ hC_ge a (hY_subC haY)] at hcontra
  exact (show φ x₁ ∉ I from hnot x₁) (hx₁.symm ▸ hcontra)

private lemma exists_bound_all_bounded {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) (I : Order.Ideal (Set A)) (B₀ : Set A)
    {μ : Cardinal.{u}} (f : μ.ord.ToType → ∀ a : A, a.1.ord.ToType) :
    ∃ gstar : ∀ a : A, a.1.ord.ToType,
      ∀ Y : Set A, Y ⊆ B₀ → IsBoundedOn A I Y (Set.range f) →
        ∀ x : μ.ord.ToType, (restrictIdeal I Y).IdealLt (f x) gstar := by
  let Jset : Set (Set A) := {Y : Set A | Y ⊆ B₀ ∧ IsBoundedOn A I Y (Set.range f)}
  choose gJ hgJ using fun Y : Jset ↦
    let ⟨g, hg⟩ := Y.2.2; (⟨g, fun x ↦ hg (f x) (Set.mem_range_self x)⟩ :
      ∃ g : ∀ a : A, a.1.ord.ToType, ∀ x : μ.ord.ToType, (restrictIdeal I Y.1).IdealLt (f x) g)
  obtain ⟨gstar, hgstar⟩ := exists_pointwise_gt_of_card_lt hA.1 fun a ha ↦
    (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _)).trans_lt
      (by rw [Cardinal.mk_set]; exact hA.2 a ha)
  exact ⟨gstar, fun Y hYB₀ hYbdd x ↦ (hgJ ⟨Y, hYB₀, hYbdd⟩ x).trans
    ((restrictIdeal I Y).idealLt_of_lt (hgstar (gJ ⟨Y, hYB₀, hYbdd⟩) (Set.mem_range_self _)))⟩

private lemma mk_eq_lift_shrink {α : Type (u + 1)} [Small.{u} α] :
    #α = Cardinal.lift.{u + 1} #(Shrink.{u} α) := by
  have h := (Cardinal.lift_mk_eq'.mpr ⟨(equivShrink α).symm⟩).symm
  rwa [Cardinal.lift_id'.{u, u + 1}] at h

private lemma exists_tcf_restrict_core {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {I : Order.Ideal (Set A)} (hI : I.IsProper) :
    ∃ (μ : Cardinal.{u}) (C : Set A),
      (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} μ ∧ μ.IsRegular ∧ C ∉ I ∧
      (∀ (B : Set A) (F : Set (∀ a : A, a.1.ord.ToType)),
        #F < Cardinal.lift.{u + 1} μ → IsBoundedOn A I B F) ∧
      HasTrueCofinalityOn A (restrictIdeal I C) μ ∧
      μ = sInf {κ : Cardinal.{u} |
        ∃ D : Ultrafilter A, I ≤ ultrafilterIdeal D ∧
          trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = κ} := by
  classical
  have : Small.{u} A := hA.small
  have : Small.{u} (∀ a : A, a.1.ord.ToType) := small_pi_of_small (fun a : A ↦ a.1.ord.ToType)
  let P := ∀ a : A, a.1.ord.ToType
  let S : Set Cardinal.{u} := {κ : Cardinal.{u} |
    ∃ (B : Set A), B ∉ I ∧ ∃ F : Set P, #F = Cardinal.lift.{u + 1} κ ∧ ¬ IsBoundedOn A I B F}
  have hSne : S.Nonempty := ⟨#(Shrink.{u} P), Set.univ, hI.top_notMem, Set.univ,
    by rw [Cardinal.mk_univ]; exact mk_eq_lift_shrink, fun ⟨g, hg⟩ ↦ by
      obtain ⟨h', hh'⟩ := exists_pointwise_gt_single hA.1 g
      exact (hg h' (Set.mem_univ _)).asymm (restrictIdeal_isProper_iff.mpr hI.top_notMem)
        ((restrictIdeal I Set.univ).idealLt_of_lt hh')⟩
  let μ : Cardinal.{u} := sInf S
  obtain ⟨B₀, hB₀, F₀, hF₀_card, hF₀_unbdd⟩ := csInf_mem hSne
  have hlt_bdd : ∀ (B : Set A) (F : Set P), #F < Cardinal.lift.{u + 1} μ → IsBoundedOn A I B F :=
    fun B F hF_lt ↦ by
    by_cases hB : B ∈ I
    · have : ∀ a : A, Nonempty a.1.ord.ToType := fun a ↦
        nonempty_ord_toType_of_isRegular (hA.1 a.1 a.2)
      exact ⟨fun a ↦ Classical.arbitrary a.1.ord.ToType, fun _ _ ↦ I.lower Set.inter_subset_left hB⟩
    · by_contra hunbdd
      have : Small.{u} F := small_of_mk_le_lift hF_lt.le
      have hκ_eq : #F = Cardinal.lift.{u + 1} #(Shrink.{u} F) := mk_eq_lift_shrink
      have hmem : #(Shrink.{u} F) ∈ S := ⟨B, hB, F, hκ_eq, hunbdd⟩
      rw [hκ_eq] at hF_lt; exact hF_lt.not_ge (Cardinal.lift_le.mpr (csInf_le' hmem))
  have hpow_lt : (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} μ := by
    by_contra! hle
    obtain ⟨g, hg⟩ := exists_pointwise_gt_of_card_lt hA.1 fun a ha ↦
      (hF₀_card.trans_le hle).trans_lt (hA.2 a ha)
    exact hF₀_unbdd ⟨g, fun f hf ↦ (restrictIdeal I B₀).idealLt_of_lt (hg f hf)⟩
  have hale_μ : ℵ₀ ≤ μ := by
    by_contra! hfin
    obtain ⟨g, hg⟩ := exists_pointwise_gt_of_card_lt hA.1 fun a ha ↦ by
      rw [hF₀_card]; exact Cardinal.lift_lt.mpr (hfin.trans_le (hA.1 a ha).aleph0_le)
    exact hF₀_unbdd ⟨g, fun f hf ↦ (restrictIdeal I B₀).idealLt_of_lt (hg f hf)⟩
  obtain ⟨eF⟩ := Cardinal.eq.mp
    (show #(ULift.{u + 1} μ.ord.ToType) = #F₀ by
      rw [Cardinal.mk_uLift, Cardinal.mk_ord_toType, hF₀_card])
  have hμ_reg : μ.IsRegular := ⟨hale_μ, by
    by_contra! hcof_lt; obtain ⟨C, hCcof, hCcard⟩ := Order.exists_cof_eq μ.ord.ToType
    have : NoMaxOrder μ.ord.ToType := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (Cardinal.isSuccLimit_ord hale_μ).isSuccPrelimit
    let G : C → Set P := fun c ↦
      Set.range fun y : Set.Iio (Classical.choose (exists_gt c.1)) ↦ (eF ⟨y.1⟩).1
    choose g hg using fun c : C ↦ hlt_bdd B₀ (G c) <| (mk_range_le_lift_u _).trans_lt <|
      Cardinal.lift_lt.mpr <| by
        simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt
          (Classical.choose (exists_gt c.1)) (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    obtain ⟨gstar, hgstar⟩ := hlt_bdd B₀ (Set.range g) <| (mk_range_le_lift_u g).trans_lt
      (by rw [hCcard, Ordinal.cof_toType]; exact Cardinal.lift_lt.mpr hcof_lt)
    refine hF₀_unbdd ⟨gstar, fun f hf ↦ ?_⟩
    obtain ⟨c, hc, hxc⟩ := hCcof (eF.symm ⟨f, hf⟩).down
    have hfG : f ∈ G ⟨c, hc⟩ := ⟨⟨(eF.symm ⟨f, hf⟩).down,
      hxc.trans_lt (Classical.choose_spec (exists_gt c))⟩, by
      change (eF (eF.symm ⟨f, hf⟩)).1 = f; rw [Equiv.apply_symm_apply]⟩
    exact (hg ⟨c, hc⟩ f hfG).trans (hgstar (g ⟨c, hc⟩) (Set.mem_range_self _))⟩
  obtain ⟨f, hf_inc, hf_dom⟩ := exists_increasing_dominating_seq hale_μ (hlt_bdd B₀)
    (fun x ↦ {(eF ⟨x⟩).1}) fun _ ↦ by
      rw [Cardinal.mk_singleton]; simpa only [Cardinal.lift_one] using
        Cardinal.lift_lt.mpr (Cardinal.one_lt_aleph0.trans_le hale_μ)
  have hf_unbdd : ¬ IsBoundedOn A I B₀ (Set.range f) := fun ⟨g, hg⟩ ↦
    hF₀_unbdd ⟨g, fun h hh ↦ by
      let x := (eF.symm ⟨h, hh⟩).down
      have hx : (eF ⟨x⟩).1 = h := by
        change (eF (eF.symm ⟨h, hh⟩)).1 = h; rw [Equiv.apply_symm_apply]
      exact (hx ▸ hf_dom x _ (Set.mem_singleton _)).trans (hg (f x) (Set.mem_range_self x))⟩
  obtain ⟨gstar, hgstar⟩ := exists_bound_all_bounded hA I B₀ f
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : μ.ord.ToType, ¬ (restrictIdeal I B₀).IdealLt (f x₀) gstar := by
    by_contra! hall; exact hf_unbdd ⟨gstar, fun _ ⟨x, hx⟩ ↦ hx ▸ hall x⟩
  let C : Set A := B₀ ∩ {a : A | ¬ f x₀ a < gstar a}
  have htcfC : HasTrueCofinalityOn A (restrictIdeal I C) μ :=
    ⟨restrictIdeal_isProper_iff.mpr hx₀, hμ_reg, f,
      fun _ _ hxy ↦ (hf_inc hxy).mono (restrictIdeal_anti Set.inter_subset_left),
      isCofinal_restrict_of_bound_all_bounded (C := C) (x₀ := x₀) hA hμ_reg hpow_lt hf_inc hgstar
        Set.inter_subset_left fun _ ha ↦ ha.2⟩
  obtain ⟨D₀, hCD₀, hID₀⟩ := exists_ultrafilter_of_notMem (I := I) hx₀
  have hD₀_eq := (htcfC.mono (restrictIdeal_le_ultrafilterIdeal hID₀ hCD₀)
    (ultrafilterIdeal_isProper D₀)).eq_trueCofinality_reducedOrdProd
  refine ⟨μ, C, hpow_lt, hμ_reg, hx₀, hlt_bdd, htcfC, le_antisymm ?_
    (csInf_le' ⟨D₀, hID₀, hD₀_eq⟩)⟩
  refine le_csInf ⟨μ, D₀, hID₀, hD₀_eq⟩ fun _ ⟨D, hID, hκ⟩ ↦ ?_
  subst hκ; obtain ⟨_, _, fD, _, hfD_cof⟩ := hasTrueCofinalityOn_ultrafilter_trueCofinality hA.1 D
  by_contra! hlt
  obtain ⟨g, hg⟩ := hlt_bdd Set.univ (Set.range fD) <| (mk_range_le_lift_u fD).trans_lt <| by
    rw [Cardinal.mk_ord_toType]; exact Cardinal.lift_lt.mpr hlt
  obtain ⟨x, hx⟩ := hfD_cof g
  have hfx := hg (fD x) (Set.mem_range_self x); rw [restrictIdeal_univ] at hfx
  exact (hfx.mono hID).asymm (ultrafilterIdeal_isProper D) hx

/-- **Core True-Cofinality Existence Lemma (Shelah)**: for strongly progressive `A` and proper `I`,
there exist regular `μ` (`2 ^ #A < lift μ`) and `C ∉ I` with `HasTrueCofinalityOn A (I ↾ C) μ` and
`μ = sInf {tcf(∏ A / D) | I ≤ ultrafilterIdeal D}`. -/
theorem exists_tcf_restrict_of_isProper {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {I : Order.Ideal (Set A)} (hI : I.IsProper) :
    ∃ (μ : Cardinal.{u}) (C : Set A),
      (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} μ ∧ μ.IsRegular ∧ C ∉ I ∧
      HasTrueCofinalityOn A (restrictIdeal I C) μ ∧
      μ = sInf {κ : Cardinal.{u} |
        ∃ D : Ultrafilter A, I ≤ ultrafilterIdeal D ∧
          trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = κ} :=
  let ⟨μ, C, hpow, hreg, hC, _, htcf, heq⟩ := exists_tcf_restrict_core hA hI
  ⟨μ, C, hpow, hreg, hC, htcf, heq⟩

private lemma exists_generator_step {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {lam : Cardinal.{u}} (hlam : lam ∈ pcfSpectrum A)
    (ih : ∀ κ < lam, κ ∈ pcfSpectrum A →
      ∃ B : Set A, B ∈ shelahBoundedIdeal A (Order.succ κ) ∧
        ∀ D : Ultrafilter A, trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = κ → B ∈ D) :
    ∃ B_lam : Set A,
      B_lam ∈ shelahBoundedIdeal A (Order.succ lam) ∧ B_lam ∉ shelahBoundedIdeal A lam ∧
      (∀ X ∈ shelahBoundedIdeal A (Order.succ lam), X \ B_lam ∈ shelahBoundedIdeal A lam) ∧
      HasTrueCofinalityOn A (restrictIdeal (shelahBoundedIdeal A lam) B_lam) lam ∧
      (∀ D : Ultrafilter A,
        trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = lam → B_lam ∈ D) := by
  classical
  have : Small.{u} A := hA.small
  let I := shelahBoundedIdeal A lam; let P := ∀ a : A, a.1.ord.ToType
  have hI_ext : ∀ D : Ultrafilter A,
      I ≤ ultrafilterIdeal D ↔ lam ≤ trueCofinality_reducedOrdProd A (ultrafilterIdeal D) :=
    fun D ↦ ⟨fun hID ↦ by
      by_contra! hlt
      obtain ⟨Bκ, hBκ_ideal, hBκ_D⟩ :=
        ih _ hlt ⟨D, hasTrueCofinalityOn_ultrafilter_trueCofinality hA.1 D⟩
      have hnotD : Bκᶜ ∈ D := hID (shelahBoundedIdeal_mono A (Order.succ_le_of_lt hlt) hBκ_ideal)
      exact Filter.empty_notMem (D : Filter A)
        (by simpa only [Set.inter_compl_self] using Filter.inter_mem (hBκ_D D rfl) hnotD),
      shelahBoundedIdeal_le_of_min_ultrafilter⟩
  obtain ⟨D₀, hD₀⟩ := hlam; have hD₀_eq := hD₀.eq_trueCofinality_reducedOrdProd
  have hI_prop : I.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]; change (Set.univ : Set A) ∉ I
    rw [univ_notMem_shelahBoundedIdeal_iff hA.1]; exact ⟨lam, ⟨D₀, hD₀⟩, le_rfl⟩
  obtain ⟨μ, _, hpow_μ, hμ_reg, _, hlt_bdd_μ, _, hμ_eq⟩ := exists_tcf_restrict_core hA hI_prop
  have hμ_eq_lam : μ = lam := hμ_eq.trans <| le_antisymm
    (csInf_le' ⟨D₀, (hI_ext D₀).mpr hD₀_eq.ge, hD₀_eq⟩)
    (le_csInf ⟨lam, D₀, (hI_ext D₀).mpr hD₀_eq.ge, hD₀_eq⟩ fun _ ⟨D, hID, hκ⟩ ↦
      hκ ▸ (hI_ext D).mp hID)
  subst hμ_eq_lam
  let 𝒮 : Set (Set A) := {X : Set A | HasTrueCofinalityOn A (restrictIdeal I X) μ}
  choose fS hfS using fun X : 𝒮 ↦
    let ⟨_, _, f, hinc, hcof⟩ := X.2; (⟨f, hinc, hcof⟩ : ∃ f : μ.ord.ToType → P,
      (∀ ⦃x y : μ.ord.ToType⦄, x < y → (restrictIdeal I X.1).IdealLt (f x) (f y)) ∧
      ∀ g : P, ∃ x : μ.ord.ToType, (restrictIdeal I X.1).IdealLt g (f x))
  obtain ⟨fstar, hfstar_inc, hfstar_dom⟩ := exists_increasing_dominating_seq hμ_reg.aleph0_le
    (hlt_bdd_μ Set.univ) (fun x ↦ Set.range fun X : 𝒮 ↦ fS X x) fun x ↦
      (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _)).trans_lt
        (by rw [Cardinal.mk_set]; exact hpow_μ)
  obtain ⟨gstar, hgstar⟩ := exists_bound_all_bounded hA I Set.univ fstar
  let Bx : μ.ord.ToType → Set A := fun x ↦ {a : A | ¬ fstar x a < gstar a}
  obtain ⟨B_lam, hTcof⟩ := exists_cofinal_fiber_of_card_lt hμ_reg
    (by rw [Cardinal.lift_id'.{u, u + 1}, Cardinal.mk_set]; exact hpow_μ) Bx
  have : Nonempty μ.ord.ToType := nonempty_ord_toType_of_isRegular hμ_reg
  have : NoMaxOrder μ.ord.ToType := noMaxOrder_ord_toType_of_isRegular hμ_reg
  obtain ⟨x₀, hx₀, _⟩ := hTcof (Classical.arbitrary μ.ord.ToType)
  have hprop5 : ∀ D : Ultrafilter A,
      trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = μ → B_lam ∈ D := fun D hD_eq ↦ by
    by_contra hnotD
    have hcomplD : B_lamᶜ ∈ D := (Ultrafilter.mem_or_compl_mem D B_lam).resolve_left hnotD
    let I' := restrictIdeal I B_lamᶜ
    have hI'D : I' ≤ ultrafilterIdeal D :=
      restrictIdeal_le_ultrafilterIdeal ((hI_ext D).mpr hD_eq.ge) hcomplD
    have hI'_prop : I'.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦
      (ultrafilterIdeal_isProper D).top_notMem (hI'D htop)
    obtain ⟨μ', C', _, _, _, htcfC', hμ'_eq⟩ := exists_tcf_restrict_of_isProper hA hI'_prop
    have hμ'_eq_μ : μ' = μ := hμ'_eq.trans <| le_antisymm (csInf_le' ⟨D, hI'D, hD_eq⟩)
      (le_csInf ⟨μ, D, hI'D, hD_eq⟩ fun _ ⟨D', hI'D', hκ⟩ ↦
        hκ ▸ (hI_ext D').mp ((le_restrictIdeal I B_lamᶜ).trans hI'D'))
    let C := B_lamᶜ ∩ C'
    have hC_mem_S : C ∈ 𝒮 := by
      change HasTrueCofinalityOn A (restrictIdeal I C) μ
      rw [← restrictIdeal_restrictIdeal I B_lamᶜ C', ← hμ'_eq_μ]; exact htcfC'
    have hfstar_bdd_C : ∀ y : μ.ord.ToType, (restrictIdeal I C).IdealLt (fstar y) gstar :=
      fun y ↦ by
      obtain ⟨y', hyy'⟩ := exists_gt y; obtain ⟨x, hx, hy'x⟩ := hTcof y'
      refine ((hfstar_inc (hyy'.trans_le hy'x)).mono
        (restrictIdeal_anti (Set.subset_univ C))).trans ?_
      rw [Order.Ideal.idealLt_iff, mem_restrictIdeal_iff]
      have hempty : C ∩ {a : A | ¬ fstar x a < gstar a} = ∅ :=
        Set.eq_empty_of_forall_notMem fun a ⟨haC, hanot⟩ ↦ haC.1 (hx ▸ hanot)
      rw [hempty]; exact I.bot_mem
    obtain ⟨y, hy⟩ := (hfS ⟨C, hC_mem_S⟩).2 gstar
    exact (hy.trans ((hfstar_dom y _ (Set.mem_range_self ⟨C, hC_mem_S⟩)).mono
      (restrictIdeal_anti (Set.subset_univ C)))).asymm hC_mem_S.isProper (hfstar_bdd_C y)
  have hprop2 : B_lam ∉ I := fun hmem ↦ (hD₀_eq ▸ hmem D₀ (hprop5 D₀ hD₀_eq)).false
  have hprop4 : HasTrueCofinalityOn A (restrictIdeal I B_lam) μ :=
    ⟨restrictIdeal_isProper_iff.mpr hprop2, hμ_reg, fstar,
      fun _ _ hxy ↦ (hfstar_inc hxy).mono (restrictIdeal_anti (Set.subset_univ B_lam)),
      isCofinal_restrict_of_bound_all_bounded (C := B_lam) (x₀ := x₀) hA hμ_reg hpow_μ
        hfstar_inc hgstar (Set.subset_univ B_lam) fun a ha ↦ (hx₀.symm ▸ ha : a ∈ Bx x₀)⟩
  have hprop1 : B_lam ∈ shelahBoundedIdeal A (Order.succ μ) := fun D hBD ↦ by
    rw [Order.lt_succ_iff]; by_contra! hgt
    have htcfD := hprop4.mono (restrictIdeal_le_ultrafilterIdeal ((hI_ext D).mpr hgt.le) hBD)
      (ultrafilterIdeal_isProper D)
    rw [htcfD.eq_trueCofinality_reducedOrdProd] at hgt; exact hgt.false
  have hprop3 : ∀ X ∈ shelahBoundedIdeal A (Order.succ μ), X \ B_lam ∈ I := fun X hX D hD ↦
    lt_of_le_of_ne (Order.lt_succ_iff.mp (hX D (Filter.mem_of_superset hD Set.sdiff_subset)))
      fun heq ↦ Filter.empty_notMem (D : Filter A) (by
        have h2 : B_lamᶜ ∈ D := Filter.mem_of_superset hD fun _ h ↦ h.2
        simpa only [Set.inter_compl_self] using Filter.inter_mem (hprop5 D heq) h2)
  exact ⟨B_lam, hprop1, hprop2, hprop3, hprop4, hprop5⟩

/-- **Shelah's PCF Generator Theorem**: for every strongly progressive set `A` of regular
cardinals and every `lam ∈ pcfSpectrum A`, there exists a generator set `B_lam : Set A` in
`J_{≤lam}[A] \ J_{<lam}[A]` generating `J_{≤lam}[A]` over `J_{<lam}[A]`, witnessing
`tcf(∏ A / (J_{<lam}[A] ↾ B_lam)) = lam`, and lying in every ultrafilter `D` with `tcf = lam`. -/
theorem shelahBoundedIdeal_tcf_generator {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {lam : Cardinal.{u}} (hlam : lam ∈ pcfSpectrum A) :
    ∃ B_lam : Set A,
      B_lam ∈ shelahBoundedIdeal A (Order.succ lam) ∧ B_lam ∉ shelahBoundedIdeal A lam ∧
      (∀ X ∈ shelahBoundedIdeal A (Order.succ lam), X \ B_lam ∈ shelahBoundedIdeal A lam) ∧
      HasTrueCofinalityOn A (restrictIdeal (shelahBoundedIdeal A lam) B_lam) lam ∧
      (∀ D : Ultrafilter A,
        trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = lam → B_lam ∈ D) := by
  induction lam using WellFoundedLT.induction with
  | ind lam ih =>
    exact exists_generator_step hA hlam fun κ hκlt hκmem ↦
      let ⟨B, h1, _, _, _, h5⟩ := ih κ hκlt hκmem; ⟨B, h1, h5⟩

/-- **Compactness of `shelahBoundedIdeal`**: given ultrafilter-capturing generators `B`, every
`X ∈ shelahBoundedIdeal A lam` is covered by finitely many `B μ` (`μ ∈ pcfSpectrum A ∩ Iio lam`). -/
theorem shelahBoundedIdeal_compact {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) {B : Cardinal.{u} → Set A}
    (hB : ∀ μ ∈ pcfSpectrum A, ∀ D : Ultrafilter A,
      trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = μ → B μ ∈ D)
    {lam : Cardinal.{u}} {X : Set A} (hX : X ∈ shelahBoundedIdeal A lam) :
    ∃ F : Set Cardinal.{u}, F.Finite ∧ F ⊆ pcfSpectrum A ∩ Set.Iio lam ∧ X ⊆ ⋃ μ ∈ F, B μ := by
  let S : Set Cardinal.{u} := pcfSpectrum A ∩ Set.Iio lam
  let J : Order.Ideal (Set A) :=
    { carrier := {Y : Set A | ∃ F : Set Cardinal.{u}, F.Finite ∧ F ⊆ S ∧ Y ⊆ ⋃ μ ∈ F, B μ}
      lower' := fun {_ _} hsub ⟨F, hFfin, hFS, hcov⟩ ↦ ⟨F, hFfin, hFS, hsub.trans hcov⟩
      nonempty' := ⟨∅, ∅, Set.finite_empty, Set.empty_subset S, Set.empty_subset _⟩
      directed' := fun Y₁ ⟨F₁, hF₁fin, hF₁S, h₁⟩ Y₂ ⟨F₂, hF₂fin, hF₂S, h₂⟩ ↦
        ⟨Y₁ ∪ Y₂, ⟨F₁ ∪ F₂, hF₁fin.union hF₂fin, Set.union_subset hF₁S hF₂S, by
          rw [Set.biUnion_union]; exact Set.union_subset_union h₁ h₂⟩,
          Set.subset_union_left, Set.subset_union_right⟩ }
  by_contra hnot
  obtain ⟨D, hXD, hJD⟩ := exists_ultrafilter_of_notMem (I := J) hnot
  let κ := trueCofinality_reducedOrdProd A (ultrafilterIdeal D)
  have hκ_mem : κ ∈ pcfSpectrum A := ⟨D, hasTrueCofinalityOn_ultrafilter_trueCofinality hA D⟩
  have hBκ_compl : (B κ)ᶜ ∈ D := hJD ⟨{κ}, Set.finite_singleton κ,
    Set.singleton_subset_iff.mpr ⟨hκ_mem, hX D hXD⟩, by
      simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, subset_rfl]⟩
  exact Filter.empty_notMem (D : Filter A)
    (by simpa only [Set.inter_compl_self] using Filter.inter_mem (hB κ hκ_mem D rfl) hBκ_compl)

/-- **Shelah's Cardinality Bound**: for every strongly progressive `A`,
`#(pcfSpectrum A) ≤ 2 ^ #A`. -/
theorem mk_pcfSpectrum_le_two_power {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) : #(pcfSpectrum A) ≤ (2 : Cardinal.{u + 1}) ^ #A := by
  choose B hB using fun lam : pcfSpectrum A ↦
    let ⟨B, h1, h2, _⟩ := shelahBoundedIdeal_tcf_generator hA lam.2
    (⟨B, h1, h2⟩ : ∃ B : Set A,
      B ∈ shelahBoundedIdeal A (Order.succ lam.1) ∧ B ∉ shelahBoundedIdeal A lam.1)
  have hinj : Injective B := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · exact (hB y).2 (hxy ▸ shelahBoundedIdeal_mono A (Order.succ_le_of_lt hlt) (hB x).1)
    · exact (hB x).2 (hxy.symm ▸ shelahBoundedIdeal_mono A (Order.succ_le_of_lt hgt) (hB y).1)
  exact (Cardinal.mk_le_of_injective hinj).trans_eq Cardinal.mk_set

private lemma exists_mem_of_finset_biUnion_mem {α β : Type*} {D : Ultrafilter α} {B : β → Set α}
    (S : Finset β) (h : (⋃ μ ∈ S, B μ) ∈ D) : ∃ μ ∈ S, B μ ∈ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
             exact False.elim (Ultrafilter.empty_notMem h)
  | @insert μ₀ s _ ih =>
    rw [Finset.set_biUnion_insert] at h
    exact (Ultrafilter.union_mem_iff.mp h).elim (fun hμ₀ ↦ ⟨μ₀, Finset.mem_insert_self μ₀ s, hμ₀⟩)
      fun hs ↦ let ⟨μ, hμs, hBμ⟩ := ih hs; ⟨μ, Finset.mem_insert_of_mem hμs, hBμ⟩

private lemma exists_pcfGenerator_family {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) :
    ∃ B : Cardinal.{u} → Set A, ∀ μ ∈ pcfSpectrum A,
      B μ ∈ shelahBoundedIdeal A (Order.succ μ) ∧
      HasTrueCofinalityOn A (restrictIdeal (shelahBoundedIdeal A μ) (B μ)) μ ∧
      ∀ D : Ultrafilter A, trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = μ → B μ ∈ D := by
  classical
  refine ⟨fun μ ↦ if h : μ ∈ pcfSpectrum A then
    Classical.choose (shelahBoundedIdeal_tcf_generator hA h) else ∅, fun μ hμ ↦ ?_⟩
  have hspec := Classical.choose_spec (shelahBoundedIdeal_tcf_generator hA hμ)
  simpa only [hμ, ↓reduceDIte] using ⟨hspec.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

/-- **Existence of `max pcf(A)`**: for every nonempty strongly progressive set `A` of regular
cardinals, `pcfSpectrum A` has a greatest element. -/
theorem exists_max_pcfSpectrum {A : Set Cardinal.{u}} (hA : IsStronglyProgressiveCardinalSet A)
    (hAne : A.Nonempty) : ∃ lam ∈ pcfSpectrum A, ∀ μ ∈ pcfSpectrum A, μ ≤ lam := by
  classical
  have : Small.{u} A := hA.small; obtain ⟨a₀, ha₀⟩ := hAne
  have : Small.{u} (pcfSpectrum A) :=
    small_of_mk_le_lift ((mk_pcfSpectrum_le_two_power hA).trans (hA.2 a₀ ha₀).le)
  let θ : Cardinal.{u} := sSup (pcfSpectrum A)
  have hle_θ : ∀ μ ∈ pcfSpectrum A, μ ≤ θ := fun _ hμ ↦ le_csSup Cardinal.bddAbove_of_small hμ
  refine ⟨θ, ?_, hle_θ⟩; by_contra hθ_notMem
  have huniv_mem : (Set.univ : Set A) ∈ shelahBoundedIdeal A θ := fun D _ ↦
    let hD_mem : trueCofinality_reducedOrdProd A (ultrafilterIdeal D) ∈ pcfSpectrum A :=
      ⟨D, hasTrueCofinalityOn_ultrafilter_trueCofinality hA.1 D⟩
    lt_of_le_of_ne (hle_θ _ hD_mem) fun heq ↦ hθ_notMem (heq ▸ hD_mem)
  obtain ⟨B, hB⟩ := exists_pcfGenerator_family hA
  obtain ⟨F, hFfin, hFsub, hFcov⟩ :=
    shelahBoundedIdeal_compact hA.1 (fun μ hμ ↦ (hB μ hμ).2.2) huniv_mem
  let Ffin : Finset Cardinal.{u} := hFfin.toFinset
  have hFfin_ne : Ffin.Nonempty :=
    let ⟨μ, hμF, _⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ (⟨a₀, ha₀⟩ : A)))
    ⟨μ, hFfin.mem_toFinset.mpr hμF⟩
  have hall_le : ∀ ν ∈ pcfSpectrum A, ν ≤ Ffin.max' hFfin_ne := fun ν ⟨D, hD⟩ ↦ by
    have hunion : (⋃ μ ∈ Ffin, B μ) ∈ D := Filter.mem_of_superset D.univ_sets fun a _ ↦
      let ⟨μ, hμF, haB⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ a))
      Set.mem_iUnion₂.mpr ⟨μ, hFfin.mem_toFinset.mpr hμF, haB⟩
    obtain ⟨μ, hμFfin, hBμD⟩ := exists_mem_of_finset_biUnion_mem Ffin hunion
    have hle_μ := Order.lt_succ_iff.mp ((hB μ (hFsub (hFfin.mem_toFinset.mp hμFfin)).1).1 D hBμD)
    rw [hD.eq_trueCofinality_reducedOrdProd] at hle_μ
    exact hle_μ.trans (Finset.le_max' Ffin μ hμFfin)
  exact (csSup_le ⟨a₀, subset_pcfSpectrum hA.1 ha₀⟩ hall_le).not_gt
    (hFsub (hFfin.mem_toFinset.mp (Finset.max'_mem Ffin hFfin_ne))).2

/-- **Exact Cofinality of $\prod A$**: for every nonempty strongly progressive `A` with maximum
`lam_max` of `pcfSpectrum A`, `Order.cof (∏ A) = Cardinal.lift.{u + 1} lam_max`. -/
theorem cof_pi_eq_max_pcfSpectrum {A : Set Cardinal.{u}} (hA : IsStronglyProgressiveCardinalSet A)
    (hAne : A.Nonempty) {lam_max : Cardinal.{u}} (hlam : lam_max ∈ pcfSpectrum A)
    (hmax : ∀ μ ∈ pcfSpectrum A, μ ≤ lam_max) :
    Order.cof (∀ a : A, a.1.ord.ToType) = Cardinal.lift.{u + 1} lam_max := by
  classical
  have : Small.{u} A := hA.small; let P := ∀ a : A, a.1.ord.ToType
  have hlam_reg : lam_max.IsRegular := isRegular_of_mem_pcfSpectrum hlam
  have hale_lift : (ℵ₀ : Cardinal.{u + 1}) ≤ Cardinal.lift.{u + 1} lam_max := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hlam_reg.aleph0_le
  obtain ⟨a₀, ha₀⟩ := hAne
  have hpow_lt_lam : (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} lam_max :=
    (hA.2 a₀ ha₀).trans_le (Cardinal.lift_le.mpr (hmax a₀ (subset_pcfSpectrum hA.1 ha₀)))
  apply le_antisymm
  · obtain ⟨B, hB⟩ := exists_pcfGenerator_family hA
    have hclaim : ∀ θ : Cardinal.{u}, ∀ X ∈ shelahBoundedIdeal A θ,
        ∃ 𝒞 : Set P, #𝒞 ≤ Cardinal.lift.{u + 1} lam_max ∧
          ∀ h : P, ∃ g ∈ 𝒞, ∀ a ∈ X, h a ≤ g a := fun θ ↦ by
      induction θ using WellFoundedLT.induction with
      | ind θ ih =>
        intro X hX
        obtain ⟨F, hFfin, hFsub, hFcov⟩ :=
          shelahBoundedIdeal_compact hA.1 (fun μ hμ ↦ (hB μ hμ).2.2) hX
        have hsingle : ∀ μ ∈ F, ∃ 𝒞 : Set P, #𝒞 ≤ Cardinal.lift.{u + 1} lam_max ∧
            ∀ h : P, ∃ g ∈ 𝒞, ∀ a ∈ B μ, h a ≤ g a := fun μ hμF ↦ by
          obtain ⟨_, _, fμ, _, hfμ_cof⟩ := (hB μ (hFsub hμF).1).2.1
          choose 𝒟 h𝒟_card h𝒟_dom using fun Y : shelahBoundedIdeal A μ ↦
            ih μ (hFsub hμF).2 Y.1 Y.2
          let idx := (x : ULift.{u + 1} μ.ord.ToType) × (Y : shelahBoundedIdeal A μ) × 𝒟 Y
          let φ : idx → P := fun ⟨⟨x⟩, _, ⟨g, _⟩⟩ a ↦ max (fμ x a) (g a)
          refine ⟨Set.range φ, ?_, fun h ↦ ?_⟩
          · refine Cardinal.mk_range_le.trans ?_
            simp only [idx, Cardinal.mk_sigma, Cardinal.sum_const, Cardinal.lift_id,
              Cardinal.mk_uLift, Cardinal.mk_ord_toType]
            refine (mul_le_mul' (Cardinal.lift_le.mpr (hmax μ (hFsub hμF).1))
              ((Cardinal.sum_le_sum _ _ h𝒟_card).trans <| by
                simp only [Cardinal.sum_const, Cardinal.lift_id]
                exact mul_le_mul' (((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_set).trans
                  hpow_lt_lam.le) le_rfl)).trans_eq ?_
            rw [Cardinal.mul_eq_self hale_lift, Cardinal.mul_eq_self hale_lift]
          · obtain ⟨x, hx⟩ := hfμ_cof h
            let Y : Set A := B μ ∩ {a : A | ¬ h a < fμ x a}
            obtain ⟨g, hg𝒟, hg_dom⟩ := h𝒟_dom ⟨Y, hx⟩ h
            let k : idx := ⟨⟨x⟩, ⟨Y, hx⟩, ⟨g, hg𝒟⟩⟩
            exact ⟨φ k, Set.mem_range_self k, fun a haB ↦
              if hlt : h a < fμ x a then hlt.le.trans (le_max_left _ _)
              else (hg_dom a ⟨haB, hlt⟩).trans (le_max_right _ _)⟩
        let Ffin : Finset Cardinal.{u} := hFfin.toFinset
        have hFfin_dom : ∀ S : Finset Cardinal.{u}, (∀ μ ∈ S, μ ∈ F) →
            ∃ 𝒞 : Set P, #𝒞 ≤ Cardinal.lift.{u + 1} lam_max ∧
              ∀ h : P, ∃ g ∈ 𝒞, ∀ a ∈ ⋃ μ ∈ S, B μ, h a ≤ g a := fun S ↦ by
          induction S using Finset.induction_on with
          | empty =>
            intro _; let z : P := fun a ↦ Ordinal.ToType.mk ⟨0, (hA.1 a.1 a.2).ord_pos⟩
            exact ⟨{z}, by rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hale_lift,
              fun _ ↦ ⟨z, Set.mem_singleton z, fun _ ha ↦ by simp at ha⟩⟩
          | @insert μ₀ s _ ihS =>
            intro hsub
            obtain ⟨𝒞₁, h𝒞₁_card, h𝒞₁_dom⟩ := hsingle μ₀ (hsub μ₀ (Finset.mem_insert_self μ₀ s))
            obtain ⟨𝒞₂, h𝒞₂_card, h𝒞₂_dom⟩ := ihS fun μ hμ ↦ hsub μ (Finset.mem_insert_of_mem hμ)
            let ψ : 𝒞₁ × 𝒞₂ → P := fun ⟨g₁, g₂⟩ a ↦ max (g₁.1 a) (g₂.1 a)
            refine ⟨Set.range ψ, Cardinal.mk_range_le.trans <| by
              rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
              exact (mul_le_mul' h𝒞₁_card h𝒞₂_card).trans_eq (Cardinal.mul_eq_self hale_lift),
              fun h ↦ ?_⟩
            obtain ⟨g₁, hg₁, hdom₁⟩ := h𝒞₁_dom h; obtain ⟨g₂, hg₂, hdom₂⟩ := h𝒞₂_dom h
            let p : 𝒞₁ × 𝒞₂ := (⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩)
            refine ⟨ψ p, Set.mem_range_self p, fun a ha ↦ ?_⟩
            rw [Finset.set_biUnion_insert] at ha
            exact ha.elim (fun h1 ↦ (hdom₁ a h1).trans (le_max_left _ _))
              (fun h2 ↦ (hdom₂ a h2).trans (le_max_right _ _))
        obtain ⟨𝒞, h𝒞_card, h𝒞_dom⟩ := hFfin_dom Ffin fun μ hμ ↦ hFfin.mem_toFinset.mp hμ
        exact ⟨𝒞, h𝒞_card, fun h ↦ let ⟨g, hg, hdom⟩ := h𝒞_dom h
          ⟨g, hg, fun a haX ↦ hdom a <| let ⟨μ, hμF, haB⟩ := Set.mem_iUnion₂.mp (hFcov haX)
            Set.mem_iUnion₂.mpr ⟨μ, hFfin.mem_toFinset.mpr hμF, haB⟩⟩⟩
    obtain ⟨𝒞, h𝒞_card, h𝒞_dom⟩ := hclaim (Order.succ lam_max) Set.univ fun D _ ↦
      Order.lt_succ_iff.mpr (hmax _ ⟨D, hasTrueCofinalityOn_ultrafilter_trueCofinality hA.1 D⟩)
    exact (Order.cof_le fun h ↦ let ⟨g, hg, hdom⟩ := h𝒞_dom h
      ⟨g, hg, fun a ↦ hdom a (Set.mem_univ a)⟩).trans h𝒞_card
  · obtain ⟨D, _, _, f, hf_inc, hf_cof⟩ := hlam
    obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq P; rw [← hScard]; by_contra! hS_lt
    choose x hx using fun s : S ↦ hf_cof s.1
    have hnc : ¬ IsCofinal (Set.range x) := fun hcof ↦ by
      have hle := Cardinal.lift_le.{u + 1}.mpr (Order.cof_le hcof)
      rw [Ordinal.cof_toType, hlam_reg.cof_ord] at hle
      have hrng := Cardinal.mk_range_le_lift (f := x); rw [Cardinal.lift_id'.{u, u + 1}] at hrng
      exact (hle.trans hrng).not_gt hS_lt
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨x₀, hx₀⟩ := hnc; obtain ⟨s₀, hs₀, hle₀⟩ := hScof (f x₀)
    have hbound : x ⟨s₀, hs₀⟩ < x₀ :=
      lt_of_not_ge fun hle ↦ hx₀ ⟨x ⟨s₀, hs₀⟩, Set.mem_range_self _, hle⟩
    exact ((((ultrafilterIdeal D).idealLe_of_le hle₀).trans_idealLt (hx ⟨s₀, hs₀⟩)).trans
      (hf_inc hbound)).irrefl (ultrafilterIdeal_isProper D) (f x₀)

end ShelahGeneratorTheory

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Countably infinite strongly progressive set
$\{\aleph_{\mathrm{succ}((2^{\aleph_0}).\mathrm{ord}) + n} \mid n \in \mathbb{N}\}$. -/
noncomputable def infiniteStronglyProgressiveSet : Set Cardinal.{u} :=
  Set.range fun n : ℕ ↦ Cardinal.aleph (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord + n)

/-- Definitional unfolding of `infiniteStronglyProgressiveSet`. -/
theorem infiniteStronglyProgressiveSet_def :
    infiniteStronglyProgressiveSet.{u} =
      Set.range fun n : ℕ ↦ Cardinal.aleph (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord + n) := by rfl

/-- `infiniteStronglyProgressiveSet` is nonempty. -/
theorem infiniteStronglyProgressiveSet_nonempty : infiniteStronglyProgressiveSet.{u}.Nonempty :=
  ⟨Cardinal.aleph (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord + (0 : ℕ)), 0, rfl⟩

/-- `infiniteStronglyProgressiveSet` has cardinality `ℵ₀`. -/
theorem mk_infiniteStronglyProgressiveSet : #(infiniteStronglyProgressiveSet.{u}) = ℵ₀ := by
  let f : ℕ → Cardinal.{u} := fun n ↦
    Cardinal.aleph (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord + (n : Ordinal.{u}))
  have hmono : StrictMono f := fun _ _ hmn ↦
    Cardinal.aleph.strictMono (add_lt_add_right (Nat.cast_lt.mpr hmn) _)
  rw [infiniteStronglyProgressiveSet_def]; change #(Set.range f) = ℵ₀
  simpa only [Cardinal.lift_id'.{0, u + 1}, Cardinal.mk_nat, Cardinal.lift_aleph0] using
    (Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofInjective f hmono.injective⟩).symm

/-- `infiniteStronglyProgressiveSet` is infinite. -/
theorem infiniteStronglyProgressiveSet_infinite : infiniteStronglyProgressiveSet.{u}.Infinite := by
  rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff, mk_infiniteStronglyProgressiveSet]

/-- `infiniteStronglyProgressiveSet` is a strongly progressive set of regular cardinals. -/
theorem isStronglyProgressive_infiniteStronglyProgressiveSet :
    IsStronglyProgressiveCardinalSet infiniteStronglyProgressiveSet.{u} := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      dsimp only; rw [Nat.cast_zero, add_zero, Order.succ_eq_add_one, ← Cardinal.succ_aleph]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph _)
    | succ k =>
      dsimp only; rw [Nat.cast_succ, ← add_assoc, ← Cardinal.succ_aleph]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph _)
  · rintro _ ⟨n, rfl⟩
    rw [mk_infiniteStronglyProgressiveSet, show (2 : Cardinal.{u + 1}) ^ (ℵ₀ : Cardinal.{u + 1}) =
        Cardinal.lift.{u + 1} ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})) by
      simp only [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0], Cardinal.lift_lt]
    exact (Cardinal.le_aleph_ord _).trans_lt
      ((Cardinal.aleph.strictMono (Order.lt_succ _)).trans_le (Cardinal.aleph.monotone le_self_add))

/-- Non-vacuity witness instantiating the PCF bounds and generators on
`infiniteStronglyProgressiveSet`. -/
theorem infiniteStronglyProgressiveSet_pcf_witness :
    #(pcfSpectrum infiniteStronglyProgressiveSet.{u}) ≤
        (2 : Cardinal.{u + 1}) ^ #(infiniteStronglyProgressiveSet.{u}) ∧
      ∃ lam ∈ pcfSpectrum infiniteStronglyProgressiveSet.{u},
        (∀ μ ∈ pcfSpectrum infiniteStronglyProgressiveSet.{u}, μ ≤ lam) ∧
        Order.cof (∀ a : infiniteStronglyProgressiveSet.{u}, a.1.ord.ToType) =
          Cardinal.lift.{u + 1} lam ∧
        ∃ B_lam : Set infiniteStronglyProgressiveSet.{u},
          B_lam ∈ shelahBoundedIdeal infiniteStronglyProgressiveSet.{u} (Order.succ lam) ∧
          B_lam ∉ shelahBoundedIdeal infiniteStronglyProgressiveSet.{u} lam := by
  have hA := isStronglyProgressive_infiniteStronglyProgressiveSet.{u}
  have hne := infiniteStronglyProgressiveSet_nonempty.{u}
  obtain ⟨lam, hlam, hmax⟩ := exists_max_pcfSpectrum hA hne
  obtain ⟨B_lam, hB1, hB2, _⟩ := shelahBoundedIdeal_tcf_generator hA hlam
  exact ⟨mk_pcfSpectrum_le_two_power hA, lam, hlam, hmax,
    cof_pi_eq_max_pcfSpectrum hA hne hlam hmax, B_lam, hB1, hB2⟩

private lemma isRegular_pair_aleph_one_two :
    ∀ a ∈ ({(ℵ₁ : Cardinal.{u}), Cardinal.aleph 2} : Set Cardinal.{u}), a.IsRegular := by
  rintro a (rfl | rfl)
  · rw [← Cardinal.succ_aleph0]; exact Cardinal.isRegular_succ le_rfl
  · rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, ← Cardinal.succ_aleph]
    exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph _)

/-- Positive finite witness: `pcfSpectrum {ℵ₁, ℵ₂} = {ℵ₁, ℵ₂}`. -/
theorem pcfSpectrum_pair_aleph_one_two :
    pcfSpectrum ({(ℵ₁ : Cardinal.{u}), Cardinal.aleph 2} : Set Cardinal.{u}) =
      {(ℵ₁ : Cardinal.{u}), Cardinal.aleph 2} :=
  pcfSpectrum_eq_self_of_finite (Set.toFinite _) isRegular_pair_aleph_one_two

/-- Positive finite witness: `Order.cof (∏ {ℵ₁, ℵ₂}) = lift ℵ₂`. -/
theorem cof_pi_pair_aleph_one_two :
    Order.cof (∀ a : ({(ℵ₁ : Cardinal.{u}), Cardinal.aleph 2} : Set Cardinal.{u}),
      a.1.ord.ToType) = Cardinal.lift.{u + 1} (Cardinal.aleph (2 : Ordinal.{u})) := by
  refine cof_pi_eq_max_pcfSpectrum
    (isStronglyProgressive_of_finite (Set.toFinite _) isRegular_pair_aleph_one_two.{u})
    ⟨ℵ₁, Set.mem_insert _ _⟩
    (by rw [pcfSpectrum_pair_aleph_one_two]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)) ?_
  rw [pcfSpectrum_pair_aleph_one_two]; rintro μ (rfl | rfl)
  · rw [← Cardinal.succ_aleph0, ← Cardinal.aleph_zero, Cardinal.succ_aleph]
    exact Cardinal.aleph.monotone (by norm_num)
  · exact le_rfl

/-- Negative sharpness witness: `{0}` is not a progressive cardinal set. -/
theorem not_isProgressiveCardinalSet_singleton_zero :
    ¬ IsProgressiveCardinalSet ({(0 : Cardinal.{u})} : Set Cardinal.{u}) :=
  fun h ↦ (h.1 0 (Set.mem_singleton 0)).ne_zero rfl

/-- Negative sharpness witness: `Set.univ : Set Cardinal.{u}` is not progressive. -/
theorem not_isProgressiveCardinalSet_univ :
    ¬ IsProgressiveCardinalSet (Set.univ : Set Cardinal.{u}) :=
  fun h ↦ (h.1 0 (Set.mem_univ 0)).ne_zero rfl

/-- Negative sharpness witness: no cardinal is a true cofinality modulo the top ideal `⊤`. -/
theorem not_hasTrueCofinalityOn_top (A : Set Cardinal.{u}) (κ : Cardinal.{u}) :
    ¬ HasTrueCofinalityOn A (⊤ : Order.Ideal (Set A)) κ := fun h ↦ h.isProper.ne_top rfl

end Witnesses

end SetTheory.FodorPcfProper
