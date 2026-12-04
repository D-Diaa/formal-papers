module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Order.CompletePartialOrder

/-!
# Heckmann's Three-Point Chain and $\mathbf{A}$-Valuations

This module develops Heckmann's three-valued valuation domain $\mathbf{A} = \{0 < m < 1\}$
(`TopologicalSpace.ThreePointChain`), the space of normalized Scott-continuous
$\mathbf{A}$-valuations (`TopologicalSpace.AValuation X`), Dirac $\mathbf{A}$-valuations
(`TopologicalSpace.AValuation.dirac`), the weak Vietoris topology with its specialization order
and $T_0$ separation, continuous pushforward along continuous maps, the resulting endofunctor
`TopCat.aValuationFunctor`, and positive and negative non-degenerate witnesses.

## Main declarations

- `TopologicalSpace.ThreePointChain`: the linear bounded order $\{0 < m < 1\}$ together with its
  strictly monotone embedding `ThreePointChain.toENNReal` into `ENNReal`.
- `TopologicalSpace.AValuation`: strict ($\alpha(\emptyset) = 0$), normalized ($\alpha(X) = 1$),
  Scott-continuous maps $\alpha : \mathcal{O}(X) \to \mathbf{A}$ satisfying the zero-union and
  unit-intersection laws, equipped with `DFunLike`, pointwise `PartialOrder`, and
  `AValuation.dirac`.
- `TopologicalSpace.AValuation.box`, `TopologicalSpace.AValuation.diamond`,
  `TopologicalSpace.AValuation.instTopologicalSpace`,
  `TopologicalSpace.AValuation.specializes_iff_le`, `TopologicalSpace.AValuation.instT0Space`,
  `TopologicalSpace.AValuation.continuous_dirac`: the weak Vietoris topology on `AValuation X`,
  coincidence of specialization with reverse pointwise order, $T_0$ separation, and continuity of
  the Dirac map.
- `TopologicalSpace.AValuation.map`, `TopologicalSpace.AValuation.map_id`,
  `TopologicalSpace.AValuation.map_comp`, `TopologicalSpace.AValuation.map_dirac`,
  `TopCat.aValuationFunctor`: pushforward along continuous maps and the $\mathbf{A}$-valuation
  endofunctor on `TopCat.{u}`.
- `TopologicalSpace.AValuation.nontrivial_bool`,
  `TopologicalSpace.AValuation.not_exists_top_eq_zero`,
  `TopologicalSpace.AValuation.exists_scottContinuous_not_map_sup_of_eq_zero_bool`,
  `TopologicalSpace.AValuation.exists_monotone_not_scottContinuous_nat`: positive and negative
  witnesses.
-/

public section

open CategoryTheory Set Topology

universe u

namespace TopologicalSpace

/-! ### 1. Heckmann's Three-Point Chain -/

section ThreePointChain

/-- Heckmann's three-point valuation domain $\mathbf{A} = \{0 < m < 1\}$. -/
inductive ThreePointChain : Type
  | zero
  | mid
  | one
  deriving DecidableEq, Inhabited

namespace ThreePointChain

instance instFintype : Fintype ThreePointChain where
  elems := {.zero, .mid, .one}
  complete a := by cases a <;> decide

instance instLinearOrder : LinearOrder ThreePointChain :=
  LinearOrder.lift' (fun a : ThreePointChain ↦ match a with | zero => 0 | mid => 1 | one => 2)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

instance instBoundedOrder : BoundedOrder ThreePointChain where
  top := one
  le_top a := by cases a <;> decide
  bot := zero
  bot_le a := by cases a <;> decide

instance instNontrivial : Nontrivial ThreePointChain :=
  ⟨⟨zero, one, by decide⟩⟩

/-- The bottom element of `ThreePointChain` is `zero`. -/
@[simp, grind =]
theorem bot_eq_zero : (⊥ : ThreePointChain) = zero :=
  rfl

/-- The top element of `ThreePointChain` is `one`. -/
@[simp, grind =]
theorem top_eq_one : (⊤ : ThreePointChain) = one :=
  rfl

/-- Strict order `zero < mid` in `ThreePointChain`. -/
@[simp]
theorem zero_lt_mid : zero < mid := by
  decide

/-- Strict order `mid < one` in `ThreePointChain`. -/
@[simp]
theorem mid_lt_one : mid < one := by
  decide

/-- Strict order `zero < one` in `ThreePointChain`. -/
@[simp]
theorem zero_lt_one : zero < one := by
  decide

/-- Order-preserving embedding of `ThreePointChain` into `ENNReal` sending
`zero ↦ 0`, `mid ↦ 1`, and `one ↦ ⊤`. -/
@[expose] def toENNReal : ThreePointChain → ENNReal
  | zero => 0
  | mid => 1
  | one => ⊤

/-- Definitional unfolding of `ThreePointChain.toENNReal`. -/
theorem toENNReal_def (a : ThreePointChain) :
    toENNReal a = match a with | zero => 0 | mid => 1 | one => ⊤ :=
  rfl

/-- `ThreePointChain.toENNReal` sends `zero` to `0`. -/
@[simp, grind =]
theorem toENNReal_zero : toENNReal zero = 0 :=
  rfl

/-- `ThreePointChain.toENNReal` sends `mid` to `1`. -/
@[simp, grind =]
theorem toENNReal_mid : toENNReal mid = 1 :=
  rfl

/-- `ThreePointChain.toENNReal` sends `one` to `⊤`. -/
@[simp, grind =]
theorem toENNReal_one : toENNReal one = ⊤ :=
  rfl

/-- `ThreePointChain.toENNReal` is strictly monotone. -/
theorem strictMono_toENNReal : StrictMono toENNReal := by
  intro a b hab
  cases a <;> cases b <;>
    first | exact absurd hab (by decide) | simp

/-- `ThreePointChain.toENNReal` is injective. -/
theorem toENNReal_injective : Function.Injective toENNReal :=
  strictMono_toENNReal.injective

end ThreePointChain

end ThreePointChain

/-! ### 2. Heckmann's $\mathbf{A}$-Valuations and the Weak Vietoris Topology -/

/-- Heckmann's $\mathbf{A}$-valuation on a topological space $X$: a Scott-continuous map
$\alpha : \mathcal{O}(X) \to \mathbf{A}$ satisfying $\alpha(\emptyset) = 0$, $\alpha(X) = 1$,
$\alpha(U) = 0 \implies \alpha(U \cup V) = \alpha(V)$, and
$\alpha(U) = 1 \implies \alpha(U \cap V) = \alpha(V)$. -/
structure AValuation (X : Type*) [TopologicalSpace X] where
  /-- Underlying assignment on open subsets of `X`. -/
  toFun : Opens X → ThreePointChain
  /-- Strictness: the empty open set has value `zero`. -/
  map_bot' : toFun ⊥ = .zero
  /-- Normalization: the whole space has value `one`. -/
  map_top' : toFun ⊤ = .one
  /-- Scott continuity on the open-set lattice `Opens X`. -/
  scottContinuous' : ScottContinuous toFun
  /-- Zero-union law: if `toFun U = .zero`, then `toFun (U ⊔ V) = toFun V`. -/
  map_sup_of_eq_zero' : ∀ {U V : Opens X}, toFun U = .zero → toFun (U ⊔ V) = toFun V
  /-- Unit-intersection law: if `toFun U = .one`, then `toFun (U ⊓ V) = toFun V`. -/
  map_inf_of_eq_one' : ∀ {U V : Opens X}, toFun U = .one → toFun (U ⊓ V) = toFun V

namespace AValuation

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLike : DFunLike (AValuation X) (Opens X) (fun _ ↦ ThreePointChain) where
  coe α := α.toFun
  coe_injective α₁ α₂ h := by
    cases α₁
    cases α₂
    congr

/-- Coercion of an `AValuation` constructor reduces to its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : Opens X → ThreePointChain) (hbot : f ⊥ = .zero) (htop : f ⊤ = .one)
    (hscott : ScottContinuous f)
    (hsup : ∀ {U V : Opens X}, f U = .zero → f (U ⊔ V) = f V)
    (hinf : ∀ {U V : Opens X}, f U = .one → f (U ⊓ V) = f V) (U : Opens X) :
    (⟨f, hbot, htop, hscott, hsup, hinf⟩ : AValuation X) U = f U :=
  rfl

/-- Two $\mathbf{A}$-valuations are equal if they agree on all open subsets. -/
@[ext]
theorem ext {α₁ α₂ : AValuation X} (h : ∀ U : Opens X, α₁ U = α₂ U) : α₁ = α₂ :=
  DFunLike.ext α₁ α₂ h

/-- Every $\mathbf{A}$-valuation maps `⊥` to `.zero`. -/
@[simp, grind =]
theorem map_bot (α : AValuation X) : α ⊥ = .zero :=
  α.map_bot'

/-- Every $\mathbf{A}$-valuation maps `⊤` to `.one`. -/
@[simp, grind =]
theorem map_top (α : AValuation X) : α ⊤ = .one :=
  α.map_top'

/-- Every $\mathbf{A}$-valuation is Scott-continuous on `Opens X`. -/
theorem scottContinuous (α : AValuation X) : ScottContinuous α :=
  α.scottContinuous'

/-- Every $\mathbf{A}$-valuation is monotone on `Opens X`. -/
theorem monotone (α : AValuation X) : Monotone α :=
  α.scottContinuous.monotone

/-- Monotonicity of an $\mathbf{A}$-valuation applied to `U ≤ V`. -/
theorem mono (α : AValuation X) {U V : Opens X} (h : U ≤ V) : α U ≤ α V :=
  α.monotone h

/-- If `α U = .zero`, then `α (U ⊔ V) = α V`. -/
theorem map_sup_of_eq_zero (α : AValuation X) {U V : Opens X} (hU : α U = .zero) :
    α (U ⊔ V) = α V :=
  α.map_sup_of_eq_zero' hU

/-- If `α U = .one`, then `α (U ⊓ V) = α V`. -/
theorem map_inf_of_eq_one (α : AValuation X) {U V : Opens X} (hU : α U = .one) :
    α (U ⊓ V) = α V :=
  α.map_inf_of_eq_one' hU

/-- Pointwise partial order on `AValuation X`. -/
instance instPartialOrder : PartialOrder (AValuation X) where
  le α₁ α₂ := ∀ U : Opens X, α₁ U ≤ α₂ U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ U := (h₁ U).trans (h₂ U)
  le_antisymm _ _ h₁ h₂ := ext fun U ↦ le_antisymm (h₁ U) (h₂ U)

/-- Definitional unfolding of the pointwise order on `AValuation X`. -/
theorem le_def (α₁ α₂ : AValuation X) : (α₁ ≤ α₂) = (∀ U : Opens X, α₁ U ≤ α₂ U) :=
  rfl

/-- Pointwise characterization of `≤` on `AValuation X`. -/
@[simp, grind =]
theorem le_iff {α₁ α₂ : AValuation X} : α₁ ≤ α₂ ↔ ∀ U : Opens X, α₁ U ≤ α₂ U :=
  Iff.rfl

/-- The Dirac $\mathbf{A}$-valuation concentrated at a point $x \in X$, sending $U \mapsto 1$ if
$x \in U$ and $U \mapsto 0$ otherwise. -/
@[expose] noncomputable def dirac (x : X) : AValuation X where
  toFun U := by
    classical
    exact if x ∈ U then .one else .zero
  map_bot' := by
    classical
    simp
  map_top' := by
    classical
    simp
  scottContinuous' := by
    intro d _ _ W hW
    classical
    have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUd, rfl⟩
      dsimp only
      by_cases hxU : x ∈ U
      · have hxW : x ∈ W := hW.1 hUd hxU
        simp [hxU, hxW]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxU)]
        exact bot_le
    · intro b hb
      dsimp only
      by_cases hxW : x ∈ W
      · have hxSup : x ∈ sSup d := hWeq ▸ hxW
        rw [Opens.mem_sSup] at hxSup
        obtain ⟨U, hUd, hxU⟩ := hxSup
        have hmem :
            ThreePointChain.one ∈
              (fun V : Opens X ↦ if x ∈ V then ThreePointChain.one else .zero) '' d :=
          ⟨U, hUd, by simp [hxU]⟩
        simpa [hxW] using hb hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxW)]
        exact bot_le
  map_sup_of_eq_zero' {U V} hU := by
    classical
    have hxU : x ∉ U := by
      intro hx
      simp [hx] at hU
    simp [Opens.mem_sup, hxU]
  map_inf_of_eq_one' {U V} hU := by
    classical
    have hxU : x ∈ U := by
      by_contra hx
      simp [hx] at hU
    simp [Opens.mem_inf, hxU]

/-- Definitional formula for `AValuation.dirac`. -/
theorem dirac_def (x : X) :
    ⇑(dirac x) = fun U : Opens X ↦ by
      classical
      exact if x ∈ U then .one else .zero :=
  rfl

/-- Evaluation of `AValuation.dirac x` on an open set `U`. -/
@[simp, grind =]
theorem dirac_apply (x : X) (U : Opens X) :
    dirac x U = by
      classical
      exact if x ∈ U then .one else .zero :=
  rfl

/-- `AValuation X` is inhabited whenever `X` is inhabited, witnessed by `dirac default`. -/
noncomputable instance instInhabited [Inhabited X] : Inhabited (AValuation X) :=
  ⟨dirac default⟩

/-- The upper subbasic set $\Box U = \{\alpha \mid \exists V \in \mathcal{O}(X),\ V \subseteq U
\wedge \alpha(V) = 1\}$ in `AValuation X`. -/
@[expose] def box (U : Set X) : Set (AValuation X) :=
  {α | ∃ V : Opens X, (V : Set X) ⊆ U ∧ α V = .one}

/-- Definitional unfolding of `AValuation.box`. -/
theorem box_def (U : Set X) :
    box U = {α : AValuation X | ∃ V : Opens X, (V : Set X) ⊆ U ∧ α V = .one} :=
  rfl

/-- Membership characterization for `AValuation.box`. -/
@[simp, grind =]
theorem mem_box_iff {U : Set X} {α : AValuation X} :
    α ∈ box U ↔ ∃ V : Opens X, (V : Set X) ⊆ U ∧ α V = .one :=
  Iff.rfl

/-- Membership in `AValuation.box U` for an open set `U`. -/
theorem mem_box_of_isOpen_iff {U : Set X} (hU : IsOpen U) {α : AValuation X} :
    α ∈ box U ↔ α ⟨U, hU⟩ = .one := by
  refine ⟨?_, fun h ↦ ⟨⟨U, hU⟩, Subset.rfl, h⟩⟩
  rintro ⟨V, hVU, hV⟩
  exact le_antisymm le_top (hV ▸ α.mono hVU)

/-- The lower subbasic set $\Diamond U = \{\alpha \mid \exists V \in \mathcal{O}(X),\ V \subseteq U
\wedge m \le \alpha(V)\}$ in `AValuation X`. -/
@[expose] def diamond (U : Set X) : Set (AValuation X) :=
  {α | ∃ V : Opens X, (V : Set X) ⊆ U ∧ .mid ≤ α V}

/-- Definitional unfolding of `AValuation.diamond`. -/
theorem diamond_def (U : Set X) :
    diamond U = {α : AValuation X | ∃ V : Opens X, (V : Set X) ⊆ U ∧ .mid ≤ α V} :=
  rfl

/-- Membership characterization for `AValuation.diamond`. -/
@[simp, grind =]
theorem mem_diamond_iff {U : Set X} {α : AValuation X} :
    α ∈ diamond U ↔ ∃ V : Opens X, (V : Set X) ⊆ U ∧ .mid ≤ α V :=
  Iff.rfl

/-- Membership in `AValuation.diamond U` for an open set `U`. -/
theorem mem_diamond_of_isOpen_iff {U : Set X} (hU : IsOpen U) {α : AValuation X} :
    α ∈ diamond U ↔ .mid ≤ α ⟨U, hU⟩ := by
  refine ⟨?_, fun h ↦ ⟨⟨U, hU⟩, Subset.rfl, h⟩⟩
  rintro ⟨V, hVU, hV⟩
  exact hV.trans (α.mono hVU)

/-- The Vietoris weak topology on `AValuation X`, generated by `box U` and `diamond U` for open
subsets `U ⊆ X`. -/
instance instTopologicalSpace : TopologicalSpace (AValuation X) :=
  generateFrom {W | ∃ U : Set X, IsOpen U ∧ (W = box U ∨ W = diamond U)}

/-- For every open `U ⊆ X`, `AValuation.box U` is open in `AValuation X`. -/
theorem isOpen_box {U : Set X} (hU : IsOpen U) : IsOpen (box U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, Or.inl rfl⟩

/-- For every open `U ⊆ X`, `AValuation.diamond U` is open in `AValuation X`. -/
theorem isOpen_diamond {U : Set X} (hU : IsOpen U) : IsOpen (diamond U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, Or.inr rfl⟩

private lemma isUpperSet_of_isOpen {W : Set (AValuation X)} (hW : IsOpen W) : IsUpperSet W := by
  induction hW with
  | basic _ hW =>
    rcases hW with ⟨U, hU, rfl | rfl⟩
    · intro α₁ α₂ hle h₁
      rw [mem_box_of_isOpen_iff hU] at h₁ ⊢
      exact le_antisymm le_top (h₁ ▸ hle ⟨U, hU⟩)
    · intro α₁ α₂ hle h₁
      rw [mem_diamond_of_isOpen_iff hU] at h₁ ⊢
      exact h₁.trans (hle ⟨U, hU⟩)
  | univ => exact isUpperSet_univ
  | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sUnion _ _ ih => exact isUpperSet_sUnion ih

/-- Specialization in `AValuation X` coincides with the reverse pointwise order:
`α₁ ⤳ α₂ ↔ α₂ ≤ α₁`. -/
theorem specializes_iff_le {α₁ α₂ : AValuation X} : α₁ ⤳ α₂ ↔ α₂ ≤ α₁ := by
  refine ⟨fun h U ↦ ?_,
    fun h ↦ specializes_iff_forall_open.mpr fun _ hW h₂ ↦ isUpperSet_of_isOpen hW h h₂⟩
  cases hU : α₂ U with
  | zero => exact bot_le
  | mid =>
    have hmem : α₂ ∈ diamond (U : Set X) :=
      (mem_diamond_of_isOpen_iff U.isOpen).mpr (hU ▸ le_rfl)
    exact (mem_diamond_of_isOpen_iff U.isOpen).mp (h.mem_open (isOpen_diamond U.isOpen) hmem)
  | one =>
    have hmem : α₂ ∈ box (U : Set X) :=
      (mem_box_of_isOpen_iff U.isOpen).mpr hU
    exact ((mem_box_of_isOpen_iff U.isOpen).mp (h.mem_open (isOpen_box U.isOpen) hmem)).ge

/-- `AValuation X` is a $T_0$ space for every topological space `X`. -/
instance instT0Space : T0Space (AValuation X) := by
  rw [t0Space_iff_inseparable]
  intro α₁ α₂ h
  rw [inseparable_iff_specializes_and, specializes_iff_le, specializes_iff_le] at h
  exact le_antisymm h.2 h.1

/-- The Dirac embedding `x ↦ AValuation.dirac x` is continuous into the weak Vietoris topology. -/
theorem continuous_dirac : Continuous (dirac : X → AValuation X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl | rfl⟩
  · have hpre : (dirac : X → AValuation X) ⁻¹' box U = U := by
      ext x
      classical
      simp only [mem_preimage, mem_box_of_isOpen_iff hU, dirac_apply]
      by_cases hx : x ∈ U
      · have hx' : x ∈ (⟨U, hU⟩ : Opens X) := hx
        simp [hx, hx']
      · have hx' : x ∉ (⟨U, hU⟩ : Opens X) := hx
        simp [hx, hx']
    rw [hpre]
    exact hU
  · have hpre : (dirac : X → AValuation X) ⁻¹' diamond U = U := by
      ext x
      classical
      simp only [mem_preimage, mem_diamond_of_isOpen_iff hU, dirac_apply]
      by_cases hx : x ∈ U
      · have hx' : x ∈ (⟨U, hU⟩ : Opens X) := hx
        simp [hx, hx', ThreePointChain.mid_lt_one.le]
      · have hx' : x ∉ (⟨U, hU⟩ : Opens X) := hx
        simp [hx, hx']
    rw [hpre]
    exact hU

end Basic

/-! ### 3. Pushforward Along Continuous Maps -/

section Map

/-- Continuous pushforward `C(AValuation X, AValuation Y)` along `f : C(X, Y)`. -/
@[expose] def map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(AValuation X, AValuation Y) where
  toFun α :=
    { toFun := fun V ↦ α (Opens.comap f V)
      map_bot' := α.map_bot
      map_top' := α.map_top
      scottContinuous' :=
        ScottContinuous.comp
          (fun d _ _ W hW ↦
            ⟨fun _ ⟨U, hUd, hEq⟩ ↦
              hEq ▸ (show Opens.comap f U ≤ Opens.comap f W from fun _ hx ↦ hW.1 hUd hx),
             fun _ hV _ hx ↦
               let hfx := hW.unique (isLUB_sSup d) ▸ hx
               let ⟨_, hUd, hfxU⟩ := Opens.mem_sSup.mp hfx
               hV (mem_image_of_mem _ hUd) hfxU⟩)
          α.scottContinuous
      map_sup_of_eq_zero' {U V} hU :=
        (congrArg α (map_sup (Opens.comap f) U V)).trans (α.map_sup_of_eq_zero hU)
      map_inf_of_eq_one' {U V} hU :=
        (congrArg α (map_inf (Opens.comap f) U V)).trans (α.map_inf_of_eq_one hU) }
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl | rfl⟩
    · have hpre : (fun α : AValuation X ↦
          ({ toFun := fun W ↦ α (Opens.comap f W)
             map_bot' := α.map_bot
             map_top' := α.map_top
             scottContinuous' :=
               ScottContinuous.comp
                 (fun d _ _ W hW ↦
                   ⟨fun _ ⟨U, hUd, hEq⟩ ↦
                     hEq ▸ (show Opens.comap f U ≤ Opens.comap f W from fun _ hx ↦ hW.1 hUd hx),
                    fun _ hV' _ hx ↦
                      let hfx := hW.unique (isLUB_sSup d) ▸ hx
                      let ⟨_, hUd, hfxU⟩ := Opens.mem_sSup.mp hfx
                      hV' (mem_image_of_mem _ hUd) hfxU⟩)
                 α.scottContinuous
             map_sup_of_eq_zero' {U W'} hU :=
               (congrArg α (map_sup (Opens.comap f) U W')).trans (α.map_sup_of_eq_zero hU)
             map_inf_of_eq_one' {U W'} hU :=
               (congrArg α (map_inf (Opens.comap f) U W')).trans
                 (α.map_inf_of_eq_one hU) } : AValuation Y)) ⁻¹'
          box V = box (f ⁻¹' V) := by
        ext α
        simp only [mem_preimage, mem_box_of_isOpen_iff hV,
          mem_box_of_isOpen_iff (hV.preimage f.continuous)]
        rfl
      exact hpre ▸ isOpen_box (hV.preimage f.continuous)
    · have hpre : (fun α : AValuation X ↦
          ({ toFun := fun W ↦ α (Opens.comap f W)
             map_bot' := α.map_bot
             map_top' := α.map_top
             scottContinuous' :=
               ScottContinuous.comp
                 (fun d _ _ W hW ↦
                   ⟨fun _ ⟨U, hUd, hEq⟩ ↦
                     hEq ▸ (show Opens.comap f U ≤ Opens.comap f W from fun _ hx ↦ hW.1 hUd hx),
                    fun _ hV' _ hx ↦
                      let hfx := hW.unique (isLUB_sSup d) ▸ hx
                      let ⟨_, hUd, hfxU⟩ := Opens.mem_sSup.mp hfx
                      hV' (mem_image_of_mem _ hUd) hfxU⟩)
                 α.scottContinuous
             map_sup_of_eq_zero' {U W'} hU :=
               (congrArg α (map_sup (Opens.comap f) U W')).trans (α.map_sup_of_eq_zero hU)
             map_inf_of_eq_one' {U W'} hU :=
               (congrArg α (map_inf (Opens.comap f) U W')).trans
                 (α.map_inf_of_eq_one hU) } : AValuation Y)) ⁻¹'
          diamond V = diamond (f ⁻¹' V) := by
        ext α
        simp only [mem_preimage, mem_diamond_of_isOpen_iff hV,
          mem_diamond_of_isOpen_iff (hV.preimage f.continuous)]
        rfl
      exact hpre ▸ isOpen_diamond (hV.preimage f.continuous)

/-- Definitional unfolding of `AValuation.map`. -/
theorem map_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (α : AValuation X) :
    ⇑(map f α) = fun V : Opens Y ↦ α (Opens.comap f V) :=
  rfl

/-- Evaluation of `AValuation.map f α` on an open set `V : Opens Y`. -/
@[simp, grind =]
theorem map_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (α : AValuation X) (V : Opens Y) :
    map f α V = α (Opens.comap f V) :=
  rfl

/-- `AValuation.map` sends the identity continuous map to the identity continuous map. -/
@[simp, grind =]
theorem map_id (X : Type*) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (AValuation X) :=
  ContinuousMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Functoriality of `AValuation.map` under composition of continuous maps. -/
theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Pushforward sends a Dirac $\mathbf{A}$-valuation `dirac x` to `dirac (f x)`. -/
@[simp, grind =]
theorem map_dirac {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) :
    map f (dirac x) = dirac (f x) := by
  ext V
  classical
  simp

end Map

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- `AValuation Bool` is nontrivial, witnessed by `dirac true ≠ dirac false`. -/
theorem nontrivial_bool : Nontrivial (AValuation Bool) := by
  refine ⟨⟨dirac true, dirac false, fun h ↦ ?_⟩⟩
  have heval := congr_arg (fun α : AValuation Bool ↦ α ⟨{true}, isOpen_discrete _⟩) h
  classical
  simp at heval

/-- No $\mathbf{A}$-valuation on `Bool` evaluates to `.zero` on `⊤` (refuting a bottom
constant-zero valuation). -/
theorem not_exists_top_eq_zero : ¬ ∃ α : AValuation Bool, α ⊤ = .zero := by
  rintro ⟨α, hα⟩
  rw [α.map_top] at hα
  exact absurd hα (by decide)

/-- There exists a strict, normalized, Scott-continuous map `Opens Bool → ThreePointChain` that
violates the zero-union law `map_sup_of_eq_zero'`. -/
theorem exists_scottContinuous_not_map_sup_of_eq_zero_bool :
    ∃ f : Opens Bool → ThreePointChain,
      f ⊥ = .zero ∧ f ⊤ = .one ∧ ScottContinuous f ∧
        ¬ (∀ U V : Opens Bool, f U = .zero → f (U ⊔ V) = f V) := by
  classical
  refine ⟨fun U ↦ if U = ⊤ then .one else .zero, ?_, ?_, ?_, ?_⟩
  · have hne : (⊥ : Opens Bool) ≠ ⊤ := by
      intro h
      have hmem : true ∈ (⊥ : Opens Bool) := h ▸ Opens.mem_top true
      exact hmem
    simp [hne]
  · simp
  · intro d _ hdir b hlub
    have hb_eq : b = sSup d := hlub.unique (isLUB_sSup d)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUd, rfl⟩
      dsimp only
      split_ifs with hU hb
      · exact le_rfl
      · exact absurd (le_antisymm le_top (hU ▸ (hb_eq ▸ le_sSup hUd))) hb
      · exact bot_le
      · exact le_rfl
    · intro c hc
      dsimp only
      by_cases hb : b = ⊤
      · have htrue : true ∈ sSup d := by
          rw [← hb_eq, hb]
          exact Opens.mem_top true
        have hfalse : false ∈ sSup d := by
          rw [← hb_eq, hb]
          exact Opens.mem_top false
        rw [Opens.mem_sSup] at htrue hfalse
        obtain ⟨U₁, hU₁d, hU₁t⟩ := htrue
        obtain ⟨U₂, hU₂d, hU₂f⟩ := hfalse
        obtain ⟨U₃, hU₃d, h₁₃, h₂₃⟩ := hdir U₁ hU₁d U₂ hU₂d
        have hU₃top : U₃ = ⊤ := by
          ext x
          cases x
          · exact ⟨fun _ ↦ Opens.mem_top false, fun _ ↦ h₂₃ hU₂f⟩
          · exact ⟨fun _ ↦ Opens.mem_top true, fun _ ↦ h₁₃ hU₁t⟩
        have htop_mem : ⊤ ∈ d := hU₃top ▸ hU₃d
        have hmem :
            ThreePointChain.one ∈
              (fun U : Opens Bool ↦ if U = ⊤ then ThreePointChain.one else .zero) '' d :=
          ⟨⊤, htop_mem, by simp⟩
        simpa [hb] using hc hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
        exact bot_le
  · intro hlaw
    let U : Opens Bool := ⟨{true}, isOpen_discrete _⟩
    let V : Opens Bool := ⟨{false}, isOpen_discrete _⟩
    have hU : U ≠ ⊤ := by
      intro h
      have hmem : false ∈ U := h ▸ Opens.mem_top false
      simp [U] at hmem
    have hV : V ≠ ⊤ := by
      intro h
      have hmem : true ∈ V := h ▸ Opens.mem_top true
      simp [V] at hmem
    have hUV : U ⊔ V = ⊤ := by
      ext x
      cases x <;> simp [U, V]
    have heq := hlaw U V (by simp [hU])
    simp [hUV, hV] at heq

/-- There exists a strict, normalized, monotone map `Opens ℕ → ThreePointChain` that fails to be
Scott-continuous. -/
theorem exists_monotone_not_scottContinuous_nat :
    ∃ g : Opens ℕ → ThreePointChain,
      g ⊥ = .zero ∧ g ⊤ = .one ∧ Monotone g ∧ ¬ ScottContinuous g := by
  classical
  refine ⟨fun U ↦ if U = ⊤ then .one else .zero, ?_, ?_, ?_, ?_⟩
  · have hne : (⊥ : Opens ℕ) ≠ ⊤ := by
      intro h
      have hmem : (0 : ℕ) ∈ (⊥ : Opens ℕ) := h ▸ Opens.mem_top 0
      exact hmem
    simp [hne]
  · simp
  · intro U V hUV
    dsimp only
    split_ifs with hU hV
    · exact le_rfl
    · exact absurd (le_antisymm le_top (hU ▸ hUV)) hV
    · exact bot_le
    · exact le_rfl
  · intro hscott
    let seq : ℕ → Opens ℕ := fun n ↦ ⟨{k : ℕ | k < n}, isOpen_discrete _⟩
    let d : Set (Opens ℕ) := Set.range seq
    have hne : d.Nonempty := ⟨seq 0, 0, rfl⟩
    have hdir : DirectedOn (· ≤ ·) d := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      refine ⟨seq (max m n), ⟨max m n, rfl⟩, ?_, ?_⟩
      · intro k hk
        exact lt_of_lt_of_le hk (le_max_left m n)
      · intro k hk
        exact lt_of_lt_of_le hk (le_max_right m n)
    have hsup : sSup d = ⊤ := by
      rw [SetLike.ext_iff]
      intro k
      simp only [Opens.mem_sSup, Opens.mem_top, iff_true]
      exact ⟨seq (k + 1), ⟨k + 1, rfl⟩, Nat.lt_succ_self k⟩
    have hlub := hscott hne hdir (isLUB_sSup d)
    have hmem_zero :
        ∀ y ∈ (fun U : Opens ℕ ↦ if U = ⊤ then ThreePointChain.one else .zero) '' d,
          y ≤ ThreePointChain.zero := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have hne_top : seq n ≠ ⊤ := by
        intro h
        have hmem : n ∈ seq n := h ▸ Opens.mem_top n
        exact Nat.lt_irrefl n hmem
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_top)]
    have hle := hlub.2 hmem_zero
    dsimp only at hle
    rw [hsup] at hle
    simp only [↓reduceIte] at hle
    exact absurd hle (by decide)

end Witnesses

end AValuation

end TopologicalSpace

namespace TopCat

/-- The $\mathbf{A}$-valuation endofunctor $V_{\mathbf{A}} : \mathbf{Top} \to \mathbf{Top}$
sending $X$ to `TopologicalSpace.AValuation X`. -/
@[expose] def aValuationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.AValuation X)
  map f := TopCat.ofHom (TopologicalSpace.AValuation.map f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.AValuation.map_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.AValuation.map_comp g.hom f.hom)

/-- Object action of `TopCat.aValuationFunctor`. -/
@[grind =]
theorem aValuationFunctor_obj (X : TopCat.{u}) :
    aValuationFunctor.obj X = TopCat.of (TopologicalSpace.AValuation X) :=
  rfl

/-- Morphism action of `TopCat.aValuationFunctor`. -/
@[simp, grind =]
theorem aValuationFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (α : TopologicalSpace.AValuation X) :
    aValuationFunctor.map f α = TopologicalSpace.AValuation.map f.hom α :=
  rfl

end TopCat
