module

public import PaperLib.Order.Domain.Kegelspitze
public import PaperLib.Order.Domain.SubprobValuation
public import PaperLib.Order.Domain.SubprobValuationMonad
public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.Order.DirSupClosed

/-!
# The Commutative Valuation Monad on Dcpos

Develops the tensorial strength, costrength, double-integral product valuations, and
simple-valuation
Fubini theorem for `DcpoSubprobValuation`, and constructs the minimal commutative valuation submonad
`Order.MValuation` (Jia–Mislove–Zamdzhiev 2021) as the smallest directed-supremum-closed subset
containing all simple valuations. Proves the induction principle, the Fubini theorem
(`Order.mValuation_fubini`), closure under Kleisli extension and tensorial strength, and
commutativity of the strong monad `Order.mValuationMonad` (`Order.mValuation_comm`).
All proofs use standard Lean axioms only.

## Main declarations

- `Order.subprobValuationStrength`, `Order.subprobValuationCostrength`,
  `Order.SubprobValuation.prodValuationLeft`, `Order.SubprobValuation.prodValuationRight`,
  `Order.SubprobValuation.prodValuationLeft_eq_prodValuationRight_of_simple`: tensorial strength,
  double integrals, and Fubini for simple valuations.
- `Order.MValuationCarrier`, `Order.MValuation`, `Order.MValuation.induction`,
  `Order.MValuation.instIsDirectedComplete`, `Order.MValuation.instKegelspitze`,
  `Order.MValuation.kleisliExtend`, `Order.mValuationFunctor`, `Order.mValuationMonad`,
  `Order.mValuationStrength`, `Order.mValuationCostrength`, `Order.mValuationDstLeft`,
  `Order.mValuationDstRight`, `Order.mValuation_fubini`, `Order.mValuation_comm`: the commutative
  valuation monad `MValuation` and its Fubini and commutativity theorems.
-/

public section

universe u v

namespace Order

open CategoryTheory TopologicalSpace PaperLib

/-! ### 1. Tensorial Strength, Costrength, Double Integrals, and Simple Fubini -/

section StrengthAndProduct

/-- Vertical slice `{y | (x, y) ∈ U}` of a Scott-open subset `U` of `D × E`. -/
@[expose] def sliceRightOpen {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (U : Opens (Topology.WithScott (D × E))) : Opens (Topology.WithScott E) :=
  SubprobValuation.preimageOpen
    ⟨fun y : E ↦ (x, y), (ScottContinuous.const x).prodMk ScottContinuous.id⟩ U

@[simp, grind =] theorem mem_sliceRightOpen_iff {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (U : Opens (Topology.WithScott (D × E))) (y : Topology.WithScott E) :
    y ∈ sliceRightOpen x U ↔ Topology.WithScott.toScott (x, Topology.WithScott.ofScott y) ∈ U :=
  Iff.rfl

/-- Horizontal slice `{x | (x, y) ∈ U}` of a Scott-open subset `U` of `D × E`. -/
@[expose] def sliceLeftOpen {D E : Type u} [PartialOrder D] [PartialOrder E]
    (y : E) (U : Opens (Topology.WithScott (D × E))) : Opens (Topology.WithScott D) :=
  SubprobValuation.preimageOpen
    ⟨fun x : D ↦ (x, y), ScottContinuous.id.prodMk (ScottContinuous.const y)⟩ U

@[simp, grind =] theorem mem_sliceLeftOpen_iff {D E : Type u} [PartialOrder D] [PartialOrder E]
    (y : E) (U : Opens (Topology.WithScott (D × E))) (x : Topology.WithScott D) :
    x ∈ sliceLeftOpen y U ↔ Topology.WithScott.toScott (Topology.WithScott.ofScott x, y) ∈ U :=
  Iff.rfl

theorem scottContinuous_sliceRightOpen {D E : Type u} [PartialOrder D] [PartialOrder E]
    (U : Opens (Topology.WithScott (D × E))) :
    ScottContinuous (fun x : D ↦ sliceRightOpen x U) := by
  have hU := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).1 U.isOpen
  intro S hSne hSdir u hSu
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hxS, rfl⟩ y hy
    exact hU.1 (show (x, Topology.WithScott.ofScott y) ≤ (u, Topology.WithScott.ofScott y) from
      ⟨hSu.1 hxS, le_rfl⟩) hy
  · intro W hW y hy
    let S' : Set (Topology.WithScott (D × E)) :=
      (fun x : D ↦ Topology.WithScott.toScott (x, Topology.WithScott.ofScott y)) '' S
    have hS'ne : S'.Nonempty := hSne.image _
    have hS'dir : DirectedOn (· ≤ ·) S' :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ ⟨h, le_rfl⟩)
    have hS'lub : IsLUB S' (Topology.WithScott.toScott (u, Topology.WithScott.ofScott y)) :=
      ⟨by rintro _ ⟨x, hxS, rfl⟩; exact ⟨hSu.1 hxS, le_rfl⟩,
       fun ⟨a, b⟩ hab ↦ ⟨hSu.2 fun x hxS ↦ (hab ⟨x, hxS, rfl⟩).1,
         let ⟨x₀, hx₀⟩ := hSne; (hab ⟨x₀, hx₀, rfl⟩).2⟩⟩
    obtain ⟨_, ⟨x, hxS, rfl⟩, hxU⟩ := hU.2 (Set.mem_univ _) hS'ne hS'dir hS'lub hy
    exact hW ⟨x, hxS, rfl⟩ hxU

theorem scottContinuous_sliceLeftOpen {D E : Type u} [PartialOrder D] [PartialOrder E]
    (U : Opens (Topology.WithScott (D × E))) :
    ScottContinuous (fun y : E ↦ sliceLeftOpen y U) := by
  have hU := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).1 U.isOpen
  intro S hSne hSdir u hSu
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hyS, rfl⟩ x hx
    exact hU.1 (show (Topology.WithScott.ofScott x, y) ≤ (Topology.WithScott.ofScott x, u) from
      ⟨le_rfl, hSu.1 hyS⟩) hx
  · intro W hW x hx
    let S' : Set (Topology.WithScott (D × E)) :=
      (fun y : E ↦ Topology.WithScott.toScott (Topology.WithScott.ofScott x, y)) '' S
    have hS'ne : S'.Nonempty := hSne.image _
    have hS'dir : DirectedOn (· ≤ ·) S' :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ ⟨le_rfl, h⟩)
    have hS'lub : IsLUB S' (Topology.WithScott.toScott (Topology.WithScott.ofScott x, u)) :=
      ⟨by rintro _ ⟨y, hyS, rfl⟩; exact ⟨le_rfl, hSu.1 hyS⟩,
       fun ⟨a, b⟩ hab ↦ ⟨let ⟨y₀, hy₀⟩ := hSne; (hab ⟨y₀, hy₀, rfl⟩).1,
         hSu.2 fun y hyS ↦ (hab ⟨y, hyS, rfl⟩).2⟩⟩
    obtain ⟨_, ⟨y, hyS, rfl⟩, hyU⟩ := hU.2 (Set.mem_univ _) hS'ne hS'dir hS'lub hx
    exact hW ⟨y, hyS, rfl⟩ hyU

/-- Tensorial strength `D × V E → V (D × E)` of the subprobability valuation monad. -/
noncomputable def subprobValuationStrength (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (D × DcpoSubprobValuation E) (DcpoSubprobValuation (D × E)) where
  toFun p := SubprobValuation.map
    ⟨fun y : E ↦ (p.1, y), (ScottContinuous.const p.1).prodMk ScottContinuous.id⟩ p.2
  scottContinuous' := by
    rw [scottContinuous_prod_iff]
    refine ⟨fun ν ↦ ?_, fun x ↦ ?_⟩
    · intro S hSne hSdir u hSu
      have hpw : ∀ U : Opens (Topology.WithScott (D × E)),
          IsLUB ((fun x : D ↦ ν (sliceRightOpen x U)) '' S) (ν (sliceRightOpen u U)) :=
        fun U ↦ ((scottContinuous_sliceRightOpen U).comp ν.scottContinuous) hSne hSdir hSu
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hxS, rfl⟩ U
        dsimp only
        rw [SubprobValuation.map_apply, SubprobValuation.map_apply]
        exact (hpw U).1 ⟨x, hxS, rfl⟩
      · intro b hb U
        dsimp only
        rw [SubprobValuation.map_apply]
        exact (hpw U).2 (by
          rintro _ ⟨x, hxS, rfl⟩
          have hbx := hb ⟨x, hxS, rfl⟩ U
          dsimp only at hbx
          rwa [SubprobValuation.map_apply] at hbx)
    · exact (SubprobValuation.map
        ⟨fun y : E ↦ (x, y), (ScottContinuous.const x).prodMk ScottContinuous.id⟩).scottContinuous

theorem subprobValuationStrength_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (ν : DcpoSubprobValuation E) :
    subprobValuationStrength D E (x, ν) = SubprobValuation.map
      ⟨fun y : E ↦ (x, y), (ScottContinuous.const x).prodMk ScottContinuous.id⟩ ν := by rfl

@[simp, grind =] theorem subprobValuationStrength_apply {D E : Type u} [PartialOrder D]
    [PartialOrder E] (x : D) (ν : DcpoSubprobValuation E)
    (U : Opens (Topology.WithScott (D × E))) :
    subprobValuationStrength D E (x, ν) U = ν (sliceRightOpen x U) :=
  SubprobValuation.map_apply _ ν U

/-- Tensorial strength expressed directly as a Choquet integral of the slice indicator. -/
theorem subprobValuationStrength_eq_choquetIntegral {D E : Type u} [PartialOrder D]
    [PartialOrder E] (x : D) (ν : DcpoSubprobValuation E)
    (U : Opens (Topology.WithScott (D × E))) :
    subprobValuationStrength D E (x, ν) U =
      SubprobValuation.choquetIntegral ν (SubprobValuation.indicatorOpen (sliceRightOpen x U))
        (SubprobValuation.isOpen_superlevel_indicatorOpen (sliceRightOpen x U)) := by
  rw [subprobValuationStrength_apply, SubprobValuation.choquetIntegral_indicatorOpen]

/-- Symmetric costrength `V D × E → V (D × E)` of the subprobability valuation monad. -/
noncomputable def subprobValuationCostrength (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (DcpoSubprobValuation D × E) (DcpoSubprobValuation (D × E)) where
  toFun p := SubprobValuation.map
    ⟨fun x : D ↦ (x, p.2), ScottContinuous.id.prodMk (ScottContinuous.const p.2)⟩ p.1
  scottContinuous' := by
    rw [scottContinuous_prod_iff]
    refine ⟨fun y ↦ ?_, fun ν ↦ ?_⟩
    · exact (SubprobValuation.map
        ⟨fun x : D ↦ (x, y), ScottContinuous.id.prodMk (ScottContinuous.const y)⟩).scottContinuous
    · intro S hSne hSdir u hSu
      have hpw : ∀ U : Opens (Topology.WithScott (D × E)),
          IsLUB ((fun y : E ↦ ν (sliceLeftOpen y U)) '' S) (ν (sliceLeftOpen u U)) :=
        fun U ↦ ((scottContinuous_sliceLeftOpen U).comp ν.scottContinuous) hSne hSdir hSu
      refine ⟨?_, ?_⟩
      · rintro _ ⟨y, hyS, rfl⟩ U
        dsimp only
        rw [SubprobValuation.map_apply, SubprobValuation.map_apply]
        exact (hpw U).1 ⟨y, hyS, rfl⟩
      · intro b hb U
        dsimp only
        rw [SubprobValuation.map_apply]
        exact (hpw U).2 (by
          rintro _ ⟨y, hyS, rfl⟩
          have hby := hb ⟨y, hyS, rfl⟩ U
          dsimp only at hby
          rwa [SubprobValuation.map_apply] at hby)

theorem subprobValuationCostrength_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : DcpoSubprobValuation D) (y : E) :
    subprobValuationCostrength D E (ν, y) = SubprobValuation.map
      ⟨fun x : D ↦ (x, y), ScottContinuous.id.prodMk (ScottContinuous.const y)⟩ ν := by rfl

@[simp, grind =] theorem subprobValuationCostrength_apply {D E : Type u} [PartialOrder D]
    [PartialOrder E] (ν : DcpoSubprobValuation D) (y : E)
    (U : Opens (Topology.WithScott (D × E))) :
    subprobValuationCostrength D E (ν, y) U = ν (sliceLeftOpen y U) :=
  SubprobValuation.map_apply _ ν U

/-- Strength naturality axiom for `subprobValuationStrength`. -/
theorem subprobValuationStrength_naturality {D D' E E' : Type u} [PartialOrder D] [PartialOrder D']
    [PartialOrder E] [PartialOrder E'] (f : ScottContinuousHom D D') (g : ScottContinuousHom E E')
    (x : D) (ν : DcpoSubprobValuation E) :
    SubprobValuation.map
        ⟨fun p : D × E ↦ (f p.1, g p.2),
         (ScottContinuous.fst.comp f.scottContinuous).prodMk
           (ScottContinuous.snd.comp g.scottContinuous)⟩
        (subprobValuationStrength D E (x, ν)) =
      subprobValuationStrength D' E' (f x, SubprobValuation.map g ν) := by
  apply SubprobValuation.ext; intro U
  simp only [SubprobValuation.map_apply, subprobValuationStrength_apply]
  congr 1

/-- Strength unit axiom: `t (x, δ_y) = δ_{(x, y)}`. -/
@[simp, grind =] theorem subprobValuationStrength_dirac {D E : Type u} [PartialOrder D]
    [PartialOrder E] (x : D) (y : E) :
    subprobValuationStrength D E (x, SubprobValuation.dirac (Topology.WithScott.toScott y)) =
      SubprobValuation.dirac (Topology.WithScott.toScott (x, y)) :=
  SubprobValuation.map_dirac _ y

/-- Strength left-unitor axiom: `V(snd) (t ((), ν)) = ν`. -/
theorem subprobValuationStrength_left_unitor {E : Type u} [PartialOrder E]
    (ν : DcpoSubprobValuation E) :
    SubprobValuation.map ⟨Prod.snd, ScottContinuous.snd⟩
        (subprobValuationStrength PUnit.{u + 1} E (PUnit.unit, ν)) = ν := by
  apply SubprobValuation.ext; intro U
  simp only [SubprobValuation.map_apply, subprobValuationStrength_apply]
  congr 1

/-- Strength associativity axiom. -/
theorem subprobValuationStrength_assoc {D E F : Type u} [PartialOrder D] [PartialOrder E]
    [PartialOrder F] (x : D) (y : E) (ν : DcpoSubprobValuation F) :
    SubprobValuation.map
        ⟨fun p : (D × E) × F ↦ (p.1.1, (p.1.2, p.2)),
         (ScottContinuous.fst.comp ScottContinuous.fst).prodMk
           ((ScottContinuous.fst.comp ScottContinuous.snd).prodMk ScottContinuous.snd)⟩
        (subprobValuationStrength (D × E) F ((x, y), ν)) =
      subprobValuationStrength D (E × F) (x, subprobValuationStrength E F (y, ν)) := by
  apply SubprobValuation.ext; intro U
  simp only [SubprobValuation.map_apply, subprobValuationStrength_apply]
  congr 1

/-- Strength multiplication axiom: `μ (V(t) (t (x, Ξ))) = t (x, μ Ξ)`. -/
theorem subprobValuationStrength_join {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (Ξ : DcpoSubprobValuation (DcpoSubprobValuation E)) :
    SubprobValuation.join (D × E)
        (SubprobValuation.map (subprobValuationStrength D E)
          (subprobValuationStrength D (DcpoSubprobValuation E) (x, Ξ))) =
      subprobValuationStrength D E (x, SubprobValuation.join E Ξ) := by
  apply SubprobValuation.ext; intro U
  have hmap : SubprobValuation.map (subprobValuationStrength D E)
      (subprobValuationStrength D (DcpoSubprobValuation E) (x, Ξ)) =
      SubprobValuation.map
        ⟨fun ν : DcpoSubprobValuation E ↦ subprobValuationStrength D E (x, ν),
         ((ScottContinuous.const x).prodMk ScottContinuous.id).comp
           (subprobValuationStrength D E).scottContinuous⟩ Ξ := by
    apply SubprobValuation.ext; intro W
    simp only [SubprobValuation.map_apply, subprobValuationStrength_apply]
    congr 1
  rw [hmap, SubprobValuation.join_apply, SubprobValuation.map_def,
    SubprobValuation.choquetIntegralScott_kleisliExtend, subprobValuationStrength_apply,
    SubprobValuation.join_apply, SubprobValuation.choquetIntegralScott_def,
    SubprobValuation.choquetIntegralScott_def]
  refine SubprobValuation.choquetIntegral_congr Ξ _ _ fun ν ↦ ?_
  change SubprobValuation.choquetIntegralScott
      (SubprobValuation.diracHom _ (subprobValuationStrength D E (x, Topology.WithScott.ofScott ν)))
      (SubprobValuation.evalOpenHom (ScottContinuousHom.id _) U) =
    (Topology.WithScott.ofScott ν) (sliceRightOpen x U)
  rw [SubprobValuation.diracHom_apply, SubprobValuation.choquetIntegralScott_dirac,
    SubprobValuation.evalOpenHom_apply, ScottContinuousHom.id_apply,
    subprobValuationStrength_apply]

namespace SubprobValuation

private lemma scottContinuous_prodValuationLeft_right (D E : Type u) [PartialOrder D]
    [PartialOrder E] (ν : DcpoSubprobValuation D) :
    ScottContinuous (fun ξ : DcpoSubprobValuation E ↦
      kleisliExtend
        ⟨fun x : D ↦ subprobValuationStrength D E (x, ξ),
         (ScottContinuous.id.prodMk (ScottContinuous.const ξ)).comp
           (subprobValuationStrength D E).scottContinuous⟩ ν) := by
  intro S hSne hSdir u hSu
  have hpw : ∀ U : Opens (Topology.WithScott (D × E)),
      IsLUB ((fun ξ : DcpoSubprobValuation E ↦
        choquetIntegralScott ν
          ⟨fun x : D ↦ ξ (sliceRightOpen x U),
           (scottContinuous_sliceRightOpen U).comp ξ.scottContinuous⟩) '' S)
        (choquetIntegralScott ν
          ⟨fun x : D ↦ u (sliceRightOpen x U),
           (scottContinuous_sliceRightOpen U).comp u.scottContinuous⟩) := by
    intro U
    let Φ : DcpoSubprobValuation E → ScottContinuousHom D (Set.Icc (0 : ℝ) 1) :=
      fun ξ ↦ ⟨fun x : D ↦ ξ (sliceRightOpen x U),
        (scottContinuous_sliceRightOpen U).comp ξ.scottContinuous⟩
    have hΦsc : ScottContinuous Φ := by
      intro T hTne hTdir w hTw
      refine ⟨?_, ?_⟩
      · rintro _ ⟨ξ, hξT, rfl⟩ x; exact hTw.1 hξT (sliceRightOpen x U)
      · intro b hb x
        exact (isLUB_apply_of_directed hTne hTdir hTw (sliceRightOpen x U)).2 (by
          rintro _ ⟨ξ, hξT, rfl⟩; exact hb ⟨ξ, hξT, rfl⟩ x)
    exact (hΦsc.comp (scottContinuous_choquetIntegralScott_right ν)) hSne hSdir hSu
  have heq : ∀ (ξ : DcpoSubprobValuation E) (U : Opens (Topology.WithScott (D × E))),
      kleisliExtend
        ⟨fun x : D ↦ subprobValuationStrength D E (x, ξ),
         (ScottContinuous.id.prodMk (ScottContinuous.const ξ)).comp
           (subprobValuationStrength D E).scottContinuous⟩ ν U =
      choquetIntegralScott ν
        ⟨fun x : D ↦ ξ (sliceRightOpen x U),
         (scottContinuous_sliceRightOpen U).comp ξ.scottContinuous⟩ := by
    intro ξ U
    rw [kleisliExtend_apply, choquetIntegralScott_def, choquetIntegralScott_def]
    exact choquetIntegral_congr ν _ _ fun x ↦ subprobValuationStrength_apply _ ξ U
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ξ, hξS, rfl⟩ U
    dsimp only
    rw [heq ξ U, heq u U]
    exact (hpw U).1 ⟨ξ, hξS, rfl⟩
  · intro b hb U
    dsimp only
    rw [heq u U]
    exact (hpw U).2 (by
      rintro _ ⟨ξ, hξS, rfl⟩
      dsimp only
      rw [← heq ξ U]
      exact hb ⟨ξ, hξS, rfl⟩ U)

/-- Left double-integral product valuation `(ν, ξ) ↦ (U ↦ ∫ x, ξ({y | (x, y) ∈ U}) dν)`. -/
noncomputable def prodValuationLeft (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (DcpoSubprobValuation D × DcpoSubprobValuation E)
      (DcpoSubprobValuation (D × E)) where
  toFun p := kleisliExtend
    ⟨fun x : D ↦ subprobValuationStrength D E (x, p.2),
     (ScottContinuous.id.prodMk (ScottContinuous.const p.2)).comp
       (subprobValuationStrength D E).scottContinuous⟩ p.1
  scottContinuous' := by
    rw [scottContinuous_prod_iff]
    refine ⟨fun ξ ↦ ?_, fun ν ↦ ?_⟩
    · exact (kleisliExtend
        ⟨fun x : D ↦ subprobValuationStrength D E (x, ξ),
         (ScottContinuous.id.prodMk (ScottContinuous.const ξ)).comp
           (subprobValuationStrength D E).scottContinuous⟩).scottContinuous
    · exact scottContinuous_prodValuationLeft_right D E ν

theorem prodValuationLeft_def (D E : Type u) [PartialOrder D] [PartialOrder E]
    (ν : DcpoSubprobValuation D) (ξ : DcpoSubprobValuation E) :
    prodValuationLeft D E (ν, ξ) = kleisliExtend
      ⟨fun x : D ↦ subprobValuationStrength D E (x, ξ),
       (ScottContinuous.id.prodMk (ScottContinuous.const ξ)).comp
         (subprobValuationStrength D E).scottContinuous⟩ ν := by rfl

@[simp, grind =] theorem prodValuationLeft_apply {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : DcpoSubprobValuation D) (ξ : DcpoSubprobValuation E)
    (U : Opens (Topology.WithScott (D × E))) :
    prodValuationLeft D E (ν, ξ) U =
      choquetIntegralScott ν
        ⟨fun x : D ↦ ξ (sliceRightOpen x U),
         (scottContinuous_sliceRightOpen U).comp ξ.scottContinuous⟩ := by
  rw [prodValuationLeft_def, kleisliExtend_apply, choquetIntegralScott_def,
    choquetIntegralScott_def]
  exact choquetIntegral_congr ν _ _ fun x ↦ subprobValuationStrength_apply _ ξ U

private lemma scottContinuous_prodValuationRight_left (D E : Type u) [PartialOrder D]
    [PartialOrder E] (ξ : DcpoSubprobValuation E) :
    ScottContinuous (fun ν : DcpoSubprobValuation D ↦
      kleisliExtend
        ⟨fun y : E ↦ subprobValuationCostrength D E (ν, y),
         ((ScottContinuous.const ν).prodMk ScottContinuous.id).comp
           (subprobValuationCostrength D E).scottContinuous⟩ ξ) := by
  intro S hSne hSdir u hSu
  have hpw : ∀ U : Opens (Topology.WithScott (D × E)),
      IsLUB ((fun ν : DcpoSubprobValuation D ↦
        choquetIntegralScott ξ
          ⟨fun y : E ↦ ν (sliceLeftOpen y U),
           (scottContinuous_sliceLeftOpen U).comp ν.scottContinuous⟩) '' S)
        (choquetIntegralScott ξ
          ⟨fun y : E ↦ u (sliceLeftOpen y U),
           (scottContinuous_sliceLeftOpen U).comp u.scottContinuous⟩) := by
    intro U
    let Ψ : DcpoSubprobValuation D → ScottContinuousHom E (Set.Icc (0 : ℝ) 1) :=
      fun ν ↦ ⟨fun y : E ↦ ν (sliceLeftOpen y U),
        (scottContinuous_sliceLeftOpen U).comp ν.scottContinuous⟩
    have hΨsc : ScottContinuous Ψ := by
      intro T hTne hTdir w hTw
      refine ⟨?_, ?_⟩
      · rintro _ ⟨ν, hνT, rfl⟩ y; exact hTw.1 hνT (sliceLeftOpen y U)
      · intro b hb y
        exact (isLUB_apply_of_directed hTne hTdir hTw (sliceLeftOpen y U)).2 (by
          rintro _ ⟨ν, hνT, rfl⟩; exact hb ⟨ν, hνT, rfl⟩ y)
    exact (hΨsc.comp (scottContinuous_choquetIntegralScott_right ξ)) hSne hSdir hSu
  have heq : ∀ (ν : DcpoSubprobValuation D) (U : Opens (Topology.WithScott (D × E))),
      kleisliExtend
        ⟨fun y : E ↦ subprobValuationCostrength D E (ν, y),
         ((ScottContinuous.const ν).prodMk ScottContinuous.id).comp
           (subprobValuationCostrength D E).scottContinuous⟩ ξ U =
      choquetIntegralScott ξ
        ⟨fun y : E ↦ ν (sliceLeftOpen y U),
         (scottContinuous_sliceLeftOpen U).comp ν.scottContinuous⟩ := by
    intro ν U
    rw [kleisliExtend_apply, choquetIntegralScott_def, choquetIntegralScott_def]
    exact choquetIntegral_congr ξ _ _ fun y ↦ subprobValuationCostrength_apply ν _ U
  refine ⟨?_, ?_⟩
  · rintro _ ⟨ν, hνS, rfl⟩ U
    dsimp only
    rw [heq ν U, heq u U]
    exact (hpw U).1 ⟨ν, hνS, rfl⟩
  · intro b hb U
    dsimp only
    rw [heq u U]
    exact (hpw U).2 (by
      rintro _ ⟨ν, hνS, rfl⟩
      dsimp only
      rw [← heq ν U]
      exact hb ⟨ν, hνS, rfl⟩ U)

/-- Right double-integral product valuation `(ν, ξ) ↦ (U ↦ ∫ y, ν({x | (x, y) ∈ U}) dξ)`. -/
noncomputable def prodValuationRight (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (DcpoSubprobValuation D × DcpoSubprobValuation E)
      (DcpoSubprobValuation (D × E)) where
  toFun p := kleisliExtend
    ⟨fun y : E ↦ subprobValuationCostrength D E (p.1, y),
     ((ScottContinuous.const p.1).prodMk ScottContinuous.id).comp
       (subprobValuationCostrength D E).scottContinuous⟩ p.2
  scottContinuous' := by
    rw [scottContinuous_prod_iff]
    refine ⟨fun ξ ↦ ?_, fun ν ↦ ?_⟩
    · exact scottContinuous_prodValuationRight_left D E ξ
    · exact (kleisliExtend
        ⟨fun y : E ↦ subprobValuationCostrength D E (ν, y),
         ((ScottContinuous.const ν).prodMk ScottContinuous.id).comp
           (subprobValuationCostrength D E).scottContinuous⟩).scottContinuous

theorem prodValuationRight_def (D E : Type u) [PartialOrder D] [PartialOrder E]
    (ν : DcpoSubprobValuation D) (ξ : DcpoSubprobValuation E) :
    prodValuationRight D E (ν, ξ) = kleisliExtend
      ⟨fun y : E ↦ subprobValuationCostrength D E (ν, y),
       ((ScottContinuous.const ν).prodMk ScottContinuous.id).comp
         (subprobValuationCostrength D E).scottContinuous⟩ ξ := by rfl

@[simp, grind =] theorem prodValuationRight_apply {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : DcpoSubprobValuation D) (ξ : DcpoSubprobValuation E)
    (U : Opens (Topology.WithScott (D × E))) :
    prodValuationRight D E (ν, ξ) U =
      choquetIntegralScott ξ
        ⟨fun y : E ↦ ν (sliceLeftOpen y U),
         (scottContinuous_sliceLeftOpen U).comp ν.scottContinuous⟩ := by
  rw [prodValuationRight_def, kleisliExtend_apply, choquetIntegralScott_def,
    choquetIntegralScott_def]
  exact choquetIntegral_congr ξ _ _ fun y ↦ subprobValuationCostrength_apply ν _ U

/-- Fubini theorem for simple subprobability valuations: the two iterated integrals agree. -/
theorem prodValuationLeft_eq_prodValuationRight_of_simple {D E : Type u} [PartialOrder D]
    [PartialOrder E] {ν : DcpoSubprobValuation D} {ξ : DcpoSubprobValuation E}
    (hν : ν.IsSimpleValuation) (hξ : ξ.IsSimpleValuation) :
    prodValuationLeft D E (ν, ξ) = prodValuationRight D E (ν, ξ) := by
  rcases hν with ⟨n, w₁, hw₁, x, rfl⟩
  rcases hξ with ⟨m, w₂, hw₂, y, rfl⟩
  ext U
  rw [prodValuationLeft_apply, prodValuationRight_apply,
    choquetIntegralScott_finSum, choquetIntegralScott_finSum]
  have hL : ∑ i : Fin n, (w₁ i : ℝ) *
        (choquetIntegralScott (dirac (x i))
          ⟨fun d : D ↦ finSum Finset.univ w₂ hw₂ (fun j ↦ dirac (y j)) (sliceRightOpen d U),
           (scottContinuous_sliceRightOpen U).comp
             (finSum Finset.univ w₂ hw₂ fun j ↦ dirac (y j)).scottContinuous⟩ : ℝ) =
      ∑ i : Fin n, ∑ j : Fin m, (w₁ i : ℝ) * (w₂ j : ℝ) *
        (dirac (Topology.WithScott.toScott
          (Topology.WithScott.ofScott (x i), Topology.WithScott.ofScott (y j))) U : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : choquetIntegralScott (dirac (x i))
        ⟨fun d : D ↦ finSum Finset.univ w₂ hw₂ (fun j ↦ dirac (y j)) (sliceRightOpen d U),
         (scottContinuous_sliceRightOpen U).comp
           (finSum Finset.univ w₂ hw₂ fun j ↦ dirac (y j)).scottContinuous⟩ =
        finSum Finset.univ w₂ hw₂ (fun j ↦ dirac (y j))
          (sliceRightOpen (Topology.WithScott.ofScott (x i)) U) :=
      choquetIntegralScott_dirac (Topology.WithScott.ofScott (x i)) _
    rw [hd, coe_finSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
    congr 2
  have hR : ∑ j : Fin m, (w₂ j : ℝ) *
        (choquetIntegralScott (dirac (y j))
          ⟨fun e : E ↦ finSum Finset.univ w₁ hw₁ (fun i ↦ dirac (x i)) (sliceLeftOpen e U),
           (scottContinuous_sliceLeftOpen U).comp
             (finSum Finset.univ w₁ hw₁ fun i ↦ dirac (x i)).scottContinuous⟩ : ℝ) =
      ∑ j : Fin m, ∑ i : Fin n, (w₂ j : ℝ) * (w₁ i : ℝ) *
        (dirac (Topology.WithScott.toScott
          (Topology.WithScott.ofScott (x i), Topology.WithScott.ofScott (y j))) U : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : choquetIntegralScott (dirac (y j))
        ⟨fun e : E ↦ finSum Finset.univ w₁ hw₁ (fun i ↦ dirac (x i)) (sliceLeftOpen e U),
         (scottContinuous_sliceLeftOpen U).comp
           (finSum Finset.univ w₁ hw₁ fun i ↦ dirac (x i)).scottContinuous⟩ =
        finSum Finset.univ w₁ hw₁ (fun i ↦ dirac (x i))
          (sliceLeftOpen (Topology.WithScott.ofScott (y j)) U) :=
      choquetIntegralScott_dirac (Topology.WithScott.ofScott (y j)) _
    rw [hd, coe_finSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc]
    congr 2
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end SubprobValuation

end StrengthAndProduct

/-! ### 2. The Commutative Valuation Monad `MValuation` (Jia–Mislove–Zamdzhiev 2021) -/

/-- The carrier set of the minimal commutative valuation monad `MValuation`: the smallest
directed-supremum-closed subset of `DcpoSubprobValuation D` containing all simple valuations. -/
@[expose] def MValuationCarrier (D : Type u) [PartialOrder D] : Set (DcpoSubprobValuation D) :=
  ⋂₀ {S : Set (DcpoSubprobValuation D) |
    DirSupClosed S ∧ ∀ ν : DcpoSubprobValuation D, ν.IsSimpleValuation → ν ∈ S}

theorem mValuationCarrier_def (D : Type u) [PartialOrder D] :
    MValuationCarrier D =
      ⋂₀ {S : Set (DcpoSubprobValuation D) |
        DirSupClosed S ∧ ∀ ν : DcpoSubprobValuation D, ν.IsSimpleValuation → ν ∈ S} := by rfl

theorem dirSupClosed_mValuationCarrier (D : Type u) [PartialOrder D] :
    DirSupClosed (MValuationCarrier D) :=
  DirSupClosed.sInter fun _ hS ↦ hS.1

theorem isSimpleValuation_mem_mValuationCarrier {D : Type u} [PartialOrder D]
    {ν : DcpoSubprobValuation D} (hν : ν.IsSimpleValuation) :
    ν ∈ MValuationCarrier D :=
  Set.mem_sInter.2 fun _ hS ↦ hS.2 ν hν

/-- **Sub-dcpo induction principle** for `MValuationCarrier D`: any directed-supremum-closed
property holding on all simple valuations holds on all elements of `MValuationCarrier D`. -/
theorem mValuationCarrier_induction {D : Type u} [PartialOrder D]
    {P : DcpoSubprobValuation D → Prop} (hclosed : DirSupClosed {ν | P ν})
    (hsimple : ∀ ν : DcpoSubprobValuation D, ν.IsSimpleValuation → P ν) :
    ∀ ν ∈ MValuationCarrier D, P ν :=
  fun _ hν ↦ Set.mem_sInter.1 hν {ν | P ν} ⟨hclosed, hsimple⟩

theorem zero_mem_mValuationCarrier (D : Type u) [PartialOrder D] :
    (SubprobValuation.zero : DcpoSubprobValuation D) ∈ MValuationCarrier D :=
  isSimpleValuation_mem_mValuationCarrier SubprobValuation.isSimpleValuation_zero

theorem dirac_mem_mValuationCarrier {D : Type u} [PartialOrder D] (x : D) :
    SubprobValuation.dirac (Topology.WithScott.toScott x) ∈ MValuationCarrier D :=
  isSimpleValuation_mem_mValuationCarrier (SubprobValuation.isSimpleValuation_dirac _)

theorem convComb_mem_mValuationCarrier {D : Type u} [PartialOrder D] (r : Set.Icc (0 : ℝ) 1)
    {ν₁ ν₂ : DcpoSubprobValuation D} (h₁ : ν₁ ∈ MValuationCarrier D)
    (h₂ : ν₂ ∈ MValuationCarrier D) :
    BarycentricAlgebra.convComb r ν₁ ν₂ ∈ MValuationCarrier D := by
  have hstep1 : ∀ ξ : DcpoSubprobValuation D, ξ.IsSimpleValuation →
      BarycentricAlgebra.convComb r ν₁ ξ ∈ MValuationCarrier D := by
    intro ξ hξ
    refine mValuationCarrier_induction
      (P := fun ν ↦ BarycentricAlgebra.convComb r ν ξ ∈ MValuationCarrier D) ?_ (fun ν hν ↦ ?_)
      ν₁ h₁
    · exact dirSupClosed_preimage
        ((ScottContinuous.id.prodMk (ScottContinuous.const ξ)).comp
          (Kegelspitze.scottContinuous_convComb r))
        (dirSupClosed_mValuationCarrier D)
    · exact isSimpleValuation_mem_mValuationCarrier
        (SubprobValuation.isSimpleValuation_convComb r hν hξ)
  refine mValuationCarrier_induction
    (P := fun ξ ↦ BarycentricAlgebra.convComb r ν₁ ξ ∈ MValuationCarrier D) ?_ hstep1 ν₂ h₂
  exact dirSupClosed_preimage
    (((ScottContinuous.const ν₁).prodMk ScottContinuous.id).comp
      (Kegelspitze.scottContinuous_convComb r))
    (dirSupClosed_mValuationCarrier D)

theorem smulUnit_mem_mValuationCarrier {D : Type u} [PartialOrder D] (r : Set.Icc (0 : ℝ) 1)
    {ν : DcpoSubprobValuation D} (hν : ν ∈ MValuationCarrier D) :
    PointedBarycentricAlgebra.smulUnit r ν ∈ MValuationCarrier D := by
  rw [PointedBarycentricAlgebra.smulUnit_def, SubprobValuation.bot_eq_zero]
  exact convComb_mem_mValuationCarrier r hν (zero_mem_mValuationCarrier D)

theorem op_mem_mValuationCarrier {D : Type u} [PartialOrder D] (p : Set.Ioo (0 : ℝ) 1)
    {ν₁ ν₂ : DcpoSubprobValuation D} (h₁ : ν₁ ∈ MValuationCarrier D)
    (h₂ : ν₂ ∈ MValuationCarrier D) :
    BarycentricAlgebra.op p ν₁ ν₂ ∈ MValuationCarrier D := by
  let r : Set.Icc (0 : ℝ) 1 := ⟨1 - (p : ℝ), ⟨sub_nonneg.2 p.2.2.le, sub_le_self 1 p.2.1.le⟩⟩
  have heq : BarycentricAlgebra.op p ν₁ ν₂ = BarycentricAlgebra.convComb r ν₁ ν₂ := by
    rw [BarycentricAlgebra.convComb_of_mem_Ioo (sub_pos.2 p.2.2) (sub_lt_self 1 p.2.1)]
    congr 1; exact Subtype.ext (by simp [r])
  rw [heq]; exact convComb_mem_mValuationCarrier r h₁ h₂

theorem finSum_mem_mValuationCarrier {D : Type u} [PartialOrder D] {ι : Type*}
    (s : Finset ι) (w : ι → Set.Icc (0 : ℝ) 1) (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1)
    (ν : ι → DcpoSubprobValuation D) (hν : ∀ i ∈ s, ν i ∈ MValuationCarrier D) :
    SubprobValuation.finSum s w hw ν ∈ MValuationCarrier D := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have hzero : SubprobValuation.finSum ∅ w hw ν = SubprobValuation.zero :=
      SubprobValuation.ext fun U ↦ Subtype.ext (by simp)
    rw [hzero]; exact zero_mem_mValuationCarrier D
  | insert a s ha ih =>
    set W : ℝ := ∑ i ∈ insert a s, (w i : ℝ)
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ (w i).2.1
    have hW1 : W ≤ 1 := hw
    by_cases hWeq0 : W = 0
    · have hwi0 : ∀ i ∈ insert a s, (w i : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (w i).2.1).1 hWeq0
      have hzero : SubprobValuation.finSum (insert a s) w hw ν = SubprobValuation.zero := by
        ext U
        rw [SubprobValuation.coe_finSum_apply, SubprobValuation.zero_apply, Set.Icc.coe_zero]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul]
      rw [hzero]; exact zero_mem_mValuationCarrier D
    · have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hWeq0)
      set T : ℝ := ∑ i ∈ s, (w i : ℝ)
      have hWT : W = (w a : ℝ) + T := Finset.sum_insert ha
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ (w i).2.1
      by_cases hTeq0 : T = 0
      · have hwi0 : ∀ i ∈ s, (w i : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (w i).2.1).1 hTeq0
        have heq : SubprobValuation.finSum (insert a s) w hw ν =
            PointedBarycentricAlgebra.smulUnit (w a) (ν a) := by
          ext U
          rw [SubprobValuation.coe_finSum_apply, Finset.sum_insert ha,
            SubprobValuation.smulUnit_apply, PointedBarycentricAlgebra.smulUnit_def,
            BarycentricAlgebra.convComb_unitInterval]
          have htail : ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul]
          rw [htail, add_zero]; simp
        rw [heq]
        exact smulUnit_mem_mValuationCarrier (w a) (hν a (Finset.mem_insert_self a s))
      · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hTeq0)
        let Wicc : Set.Icc (0 : ℝ) 1 := ⟨W, ⟨hW0, hW1⟩⟩
        let r : Set.Icc (0 : ℝ) 1 :=
          ⟨(w a : ℝ) / W, ⟨div_nonneg (w a).2.1 hW0, (div_le_one hWpos).2 (by linarith)⟩⟩
        let w' : ι → Set.Icc (0 : ℝ) 1 := fun i ↦
          if hi : i ∈ s then
            ⟨(w i : ℝ) / T,
              ⟨div_nonneg (w i).2.1 hT0,
               (div_le_one hTpos).2 (Finset.single_le_sum (fun j _ ↦ (w j).2.1) hi)⟩⟩
          else 0
        have hw' : ∑ i ∈ s, (w' i : ℝ) ≤ 1 := by
          have hsum : ∑ i ∈ s, (w' i : ℝ) = 1 := by
            have h1 : ∑ i ∈ s, (w' i : ℝ) = ∑ i ∈ s, (w i : ℝ) / T :=
              Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
            rw [h1, ← Finset.sum_div, div_self hTpos.ne']
          exact hsum.le
        have htail_mem : SubprobValuation.finSum s w' hw' ν ∈ MValuationCarrier D :=
          ih w' hw' fun i hi ↦ hν i (Finset.mem_insert_of_mem hi)
        have heq : SubprobValuation.finSum (insert a s) w hw ν =
            PointedBarycentricAlgebra.smulUnit Wicc
              (BarycentricAlgebra.convComb r (ν a) (SubprobValuation.finSum s w' hw' ν)) := by
          ext U
          rw [SubprobValuation.coe_finSum_apply, Finset.sum_insert ha,
            SubprobValuation.smulUnit_apply, PointedBarycentricAlgebra.smulUnit_def,
            BarycentricAlgebra.convComb_unitInterval, SubprobValuation.convComb_apply,
            BarycentricAlgebra.convComb_unitInterval, SubprobValuation.coe_finSum_apply]
          have h1 : (Wicc : ℝ) * ((r : ℝ) * (ν a U : ℝ)) = (w a : ℝ) * (ν a U : ℝ) := by
            dsimp [Wicc, r]; field_simp
          have h2 : (Wicc : ℝ) * ((1 - (r : ℝ)) * ∑ i ∈ s, (w' i : ℝ) * (ν i U : ℝ)) =
              ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) := by
            have h1mr : (Wicc : ℝ) * (1 - (r : ℝ)) = T := by
              dsimp [Wicc, r]; field_simp; linarith
            rw [← mul_assoc, h1mr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [w', hi, ↓reduceDIte]
            field_simp
          change (w a : ℝ) * (ν a U : ℝ) + ∑ i ∈ s, (w i : ℝ) * (ν i U : ℝ) =
            (Wicc : ℝ) * ((r : ℝ) * (ν a U : ℝ) +
              (1 - (r : ℝ)) * ∑ i ∈ s, (w' i : ℝ) * (ν i U : ℝ)) +
            (1 - (Wicc : ℝ)) * 0
          rw [mul_zero, add_zero, mul_add, h1, h2]
        rw [heq]
        exact smulUnit_mem_mValuationCarrier Wicc
          (convComb_mem_mValuationCarrier r (hν a (Finset.mem_insert_self a s)) htail_mem)

/-- Closure of `MValuationCarrier` under `SubprobValuation.kleisliExtend`. -/
theorem kleisliExtend_mem_mValuationCarrier {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E))
    (hf : ∀ d : D, f d ∈ MValuationCarrier E)
    {ν : DcpoSubprobValuation D} (hν : ν ∈ MValuationCarrier D) :
    SubprobValuation.kleisliExtend f ν ∈ MValuationCarrier E := by
  refine mValuationCarrier_induction
    (P := fun ν ↦ SubprobValuation.kleisliExtend f ν ∈ MValuationCarrier E) ?_ (fun ξ hξ ↦ ?_) ν hν
  · exact dirSupClosed_preimage (SubprobValuation.kleisliExtend f).scottContinuous
      (dirSupClosed_mValuationCarrier E)
  · rcases hξ with ⟨n, w, hw, x, rfl⟩
    rw [SubprobValuation.kleisliExtend_finSum]
    refine finSum_mem_mValuationCarrier Finset.univ w hw _ fun i _ ↦ ?_
    have hdir := SubprobValuation.kleisliExtend_dirac f (Topology.WithScott.ofScott (x i))
    simpa using hdir.symm ▸ hf (Topology.WithScott.ofScott (x i))

/-- An **$\mathcal{M}$-valuation** on a poset `D`: a continuous subprobability valuation belonging
to the smallest sub-dcpo `MValuationCarrier D` containing all simple valuations. -/
structure MValuation (D : Type u) [PartialOrder D] : Type u where
  /-- The underlying continuous subprobability valuation. -/
  val : DcpoSubprobValuation D
  /-- Membership in the minimal sub-dcpo containing all simple valuations. -/
  property : val ∈ MValuationCarrier D

namespace MValuation

section ImplicitDomain

variable {D : Type u} [PartialOrder D]

@[ext] theorem ext {ν₁ ν₂ : MValuation D} (h : ν₁.1 = ν₂.1) : ν₁ = ν₂ := by
  cases ν₁; cases ν₂; congr

/-- Sub-dcpo induction principle restated on `MValuation D`. -/
theorem induction {P : DcpoSubprobValuation D → Prop}
    (hclosed : DirSupClosed {ν | P ν})
    (hsimple : ∀ ν : DcpoSubprobValuation D, ν.IsSimpleValuation → P ν)
    (ν : MValuation D) : P ν.1 :=
  mValuationCarrier_induction hclosed hsimple ν.1 ν.2

/-- Partial order on `MValuation D` inherited from `DcpoSubprobValuation D`. -/
instance instPartialOrder : PartialOrder (MValuation D) :=
  PartialOrder.lift MValuation.val fun _ _ h ↦ ext h

@[simp, grind =] theorem le_iff {ν₁ ν₂ : MValuation D} : ν₁ ≤ ν₂ ↔ ν₁.1 ≤ ν₂.1 := Iff.rfl

/-- Directed-completeness of `MValuation D` as a sub-dcpo of `DcpoSubprobValuation D`. -/
instance instIsDirectedComplete : IsDirectedComplete (MValuation D) where
  exists_isLUB S hSne hSdir := by
    let S' : Set (DcpoSubprobValuation D) := MValuation.val '' S
    have hS'sub : S' ⊆ MValuationCarrier D := Set.image_subset_iff.mpr fun ν _ ↦ ν.2
    have hS'ne : S'.Nonempty := hSne.image MValuation.val
    have hS'dir : DirectedOn (· ≤ ·) S' := directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h)
    let u : DcpoSubprobValuation D := Order.directedSup S' hS'ne hS'dir
    have hu : IsLUB S' u := Order.isLUB_directedSup hS'ne hS'dir
    refine ⟨⟨u, dirSupClosed_mValuationCarrier D hS'sub hS'ne hS'dir hu⟩, ?_, ?_⟩
    · intro ν hνS; exact hu.1 ⟨ν, hνS, rfl⟩
    · intro b hb; exact hu.2 (by rintro _ ⟨ν, hνS, rfl⟩; exact hb hνS)

end ImplicitDomain

/-- The canonical Scott-continuous inclusion `MValuation D → DcpoSubprobValuation D`. -/
@[expose] def valHom (D : Type u) [PartialOrder D] :
    ScottContinuousHom (MValuation D) (DcpoSubprobValuation D) where
  toFun ν := ν.1
  scottContinuous' S hSne hSdir u hSu := by
    let S' : Set (DcpoSubprobValuation D) := MValuation.val '' S
    have hS'sub : S' ⊆ MValuationCarrier D := Set.image_subset_iff.mpr fun ν _ ↦ ν.2
    have hS'ne : S'.Nonempty := hSne.image MValuation.val
    have hS'dir : DirectedOn (· ≤ ·) S' := directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h)
    let w : DcpoSubprobValuation D := Order.directedSup S' hS'ne hS'dir
    have hw : IsLUB S' w := Order.isLUB_directedSup hS'ne hS'dir
    let wM : MValuation D := ⟨w, dirSupClosed_mValuationCarrier D hS'sub hS'ne hS'dir hw⟩
    have hwM : IsLUB S wM :=
      ⟨fun ν hνS ↦ hw.1 ⟨ν, hνS, rfl⟩,
       fun b hb ↦ hw.2 (by rintro _ ⟨ν, hνS, rfl⟩; exact hb hνS)⟩
    have huw : u = wM := hSu.unique hwM
    rw [huw]; exact hw

section Helpers

variable {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]

@[simp, grind =] theorem valHom_apply (ν : MValuation D) : valHom D ν = ν.1 := by rfl

theorem scottContinuous_mk {P : Type*} [Preorder P] {f : P → MValuation D}
    (hf : ScottContinuous (fun x : P ↦ (f x).1)) : ScottContinuous f := by
  intro A hAne hAdir u hAu
  have hlub := hf hAne hAdir hAu
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hxA, rfl⟩; exact hlub.1 ⟨x, hxA, rfl⟩
  · intro b hb; exact hlub.2 (by rintro _ ⟨x, hxA, rfl⟩; exact hb ⟨x, hxA, rfl⟩)

/-- The zero `MValuation`. -/
@[expose] def zero : MValuation D := ⟨SubprobValuation.zero, zero_mem_mValuationCarrier D⟩

@[simp, grind =] theorem val_zero : (zero : MValuation D).1 = SubprobValuation.zero := by rfl

/-- The Dirac `MValuation` at `x : D`. -/
@[expose] noncomputable def dirac (x : D) : MValuation D :=
  ⟨SubprobValuation.dirac (Topology.WithScott.toScott x), dirac_mem_mValuationCarrier x⟩

@[simp, grind =] theorem val_dirac (x : D) :
    (dirac x).1 = SubprobValuation.dirac (Topology.WithScott.toScott x) := by rfl

/-- Pointwise barycentric algebra structure on `MValuation D`. -/
noncomputable instance instBarycentricAlgebra : BarycentricAlgebra (MValuation D) where
  op p ν₁ ν₂ := ⟨BarycentricAlgebra.op p ν₁.1 ν₂.1, op_mem_mValuationCarrier p ν₁.2 ν₂.2⟩
  op_self p ν := ext (BarycentricAlgebra.op_self p ν.1)
  op_symm p ν₁ ν₂ := ext (BarycentricAlgebra.op_symm p ν₁.1 ν₂.1)
  op_assoc p r ν₁ ν₂ ν₃ := ext (BarycentricAlgebra.op_assoc p r ν₁.1 ν₂.1 ν₃.1)

/-- Bottom element `zero` on `MValuation D`. -/
instance instBot : Bot (MValuation D) := ⟨zero⟩

@[simp, grind =] theorem bot_eq_zero : (⊥ : MValuation D) = zero := rfl

/-- Pointed barycentric algebra structure on `MValuation D`. -/
noncomputable instance instPointedBarycentricAlgebra :
    PointedBarycentricAlgebra (MValuation D) where

/-- Closed-interval convex combination on `MValuation D`. -/
@[expose] noncomputable def convComb (r : Set.Icc (0 : ℝ) 1) (ν₁ ν₂ : MValuation D) :
    MValuation D :=
  BarycentricAlgebra.convComb r ν₁ ν₂

@[simp, grind =] theorem val_convComb (r : Set.Icc (0 : ℝ) 1) (ν₁ ν₂ : MValuation D) :
    (BarycentricAlgebra.convComb r ν₁ ν₂).1 = BarycentricAlgebra.convComb r ν₁.1 ν₂.1 := by
  classical
  rw [BarycentricAlgebra.convComb_def, BarycentricAlgebra.convComb_def]
  split_ifs <;> rfl

/-- Unit-interval scalar multiplication on `MValuation D`. -/
@[expose] noncomputable def smulUnit (r : Set.Icc (0 : ℝ) 1) (ν : MValuation D) :
    MValuation D :=
  PointedBarycentricAlgebra.smulUnit r ν

@[simp, grind =] theorem val_smulUnit (r : Set.Icc (0 : ℝ) 1) (ν : MValuation D) :
    (PointedBarycentricAlgebra.smulUnit r ν).1 = PointedBarycentricAlgebra.smulUnit r ν.1 := by
  rw [PointedBarycentricAlgebra.smulUnit_def, PointedBarycentricAlgebra.smulUnit_def,
    val_convComb, bot_eq_zero, val_zero, SubprobValuation.bot_eq_zero]

/-- Kegelspitze structure on `MValuation D`. -/
noncomputable instance instKegelspitze : Kegelspitze (MValuation D) where
  scottContinuous_smulUnit := scottContinuous_mk <| by
    have hfun : (fun p : Set.Icc (0 : ℝ) 1 × MValuation D ↦
        (PointedBarycentricAlgebra.smulUnit p.1 p.2).1) =
        (fun q : Set.Icc (0 : ℝ) 1 × DcpoSubprobValuation D ↦
          PointedBarycentricAlgebra.smulUnit q.1 q.2) ∘
        (fun p : Set.Icc (0 : ℝ) 1 × MValuation D ↦ (p.1, p.2.1)) := by
      funext p; exact val_smulUnit p.1 p.2
    rw [hfun]
    exact (ScottContinuous.fst.prodMk (ScottContinuous.snd.comp (valHom D).scottContinuous)).comp
      Kegelspitze.scottContinuous_smulUnit
  scottContinuous_convComb r := scottContinuous_mk <| by
    have hfun : (fun p : MValuation D × MValuation D ↦
        (BarycentricAlgebra.convComb r p.1 p.2).1) =
        (fun q : DcpoSubprobValuation D × DcpoSubprobValuation D ↦
          BarycentricAlgebra.convComb r q.1 q.2) ∘
        (fun p : MValuation D × MValuation D ↦ (p.1.1, p.2.1)) := by
      funext p; exact val_convComb r p.1 p.2
    rw [hfun]
    exact ((ScottContinuous.fst.comp (valHom D).scottContinuous).prodMk
      (ScottContinuous.snd.comp (valHom D).scottContinuous)).comp
      (Kegelspitze.scottContinuous_convComb r)

end Helpers

/-- The Dirac unit morphism `d ↦ δ_d` for `MValuation`. -/
@[expose] noncomputable def diracHom (D : Type u) [PartialOrder D] :
    ScottContinuousHom D (MValuation D) where
  toFun := dirac
  scottContinuous' := scottContinuous_mk (SubprobValuation.diracHom D).scottContinuous

section KleisliOps

variable {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]

@[simp, grind =] theorem diracHom_apply (d : D) : diracHom D d = dirac d := by rfl

/-- Kleisli extension for `MValuation`: restricts `SubprobValuation.kleisliExtend` to
`MValuationCarrier`. -/
noncomputable def kleisliExtend (f : ScottContinuousHom D (MValuation E)) :
    ScottContinuousHom (MValuation D) (MValuation E) where
  toFun ν :=
    ⟨SubprobValuation.kleisliExtend ((valHom E).comp f) ν.1,
     kleisliExtend_mem_mValuationCarrier ((valHom E).comp f) (fun d ↦ (f d).2) ν.2⟩
  scottContinuous' := scottContinuous_mk <|
    (valHom D).scottContinuous.comp
      (SubprobValuation.kleisliExtend ((valHom E).comp f)).scottContinuous

theorem kleisliExtend_def (f : ScottContinuousHom D (MValuation E)) (ν : MValuation D) :
    kleisliExtend f ν =
      ⟨SubprobValuation.kleisliExtend ((valHom E).comp f) ν.1,
       kleisliExtend_mem_mValuationCarrier ((valHom E).comp f) (fun d ↦ (f d).2) ν.2⟩ := by rfl

@[simp, grind =] theorem val_kleisliExtend (f : ScottContinuousHom D (MValuation E))
    (ν : MValuation D) :
    (kleisliExtend f ν).1 = SubprobValuation.kleisliExtend ((valHom E).comp f) ν.1 := by rfl

@[simp, grind =] theorem kleisliExtend_dirac (f : ScottContinuousHom D (MValuation E)) (d : D) :
    kleisliExtend f (dirac d) = f d :=
  ext (SubprobValuation.kleisliExtend_dirac ((valHom E).comp f) d)

end KleisliOps

@[simp, grind =] theorem kleisliExtend_unit (D : Type u) [PartialOrder D] :
    kleisliExtend (diracHom D) = ScottContinuousHom.id (MValuation D) := by
  apply DFunLike.ext; intro ν; apply ext
  rw [ScottContinuousHom.id_apply, val_kleisliExtend]
  have hunit : (valHom D).comp (diracHom D) = SubprobValuation.diracHom D := by
    apply DFunLike.ext; intro d; rfl
  rw [hunit, SubprobValuation.kleisliExtend_unit, ScottContinuousHom.id_apply]

section MapOps

variable {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]

theorem kleisliExtend_comp (g : ScottContinuousHom E (MValuation F))
    (f : ScottContinuousHom D (MValuation E)) :
    (kleisliExtend g).comp (kleisliExtend f) = kleisliExtend ((kleisliExtend g).comp f) := by
  apply DFunLike.ext; intro ν; apply ext
  simp only [ScottContinuousHom.comp_apply, val_kleisliExtend]
  have hcomp : (valHom F).comp ((kleisliExtend g).comp f) =
      (SubprobValuation.kleisliExtend ((valHom F).comp g)).comp ((valHom E).comp f) := by
    apply DFunLike.ext; intro d; rfl
  rw [hcomp]
  exact DFunLike.congr_fun
    (SubprobValuation.kleisliExtend_comp ((valHom F).comp g) ((valHom E).comp f)) ν.1

/-- Pushforward (functorial action) on `MValuation`. -/
@[expose] noncomputable def map (f : ScottContinuousHom D E) :
    ScottContinuousHom (MValuation D) (MValuation E) :=
  kleisliExtend ((diracHom E).comp f)

theorem map_def (f : ScottContinuousHom D E) :
    map f = kleisliExtend ((diracHom E).comp f) := by rfl

@[simp, grind =] theorem val_map (f : ScottContinuousHom D E) (ν : MValuation D) :
    (map f ν).1 = SubprobValuation.map f ν.1 := by
  rw [map, val_kleisliExtend, SubprobValuation.map_def]
  congr 1

@[simp, grind =] theorem map_dirac (f : ScottContinuousHom D E) (d : D) :
    map f (dirac d) = dirac (f d) :=
  kleisliExtend_dirac ((diracHom E).comp f) d

end MapOps

@[simp, grind =] theorem map_id (D : Type u) [PartialOrder D] :
    map (ScottContinuousHom.id D) = ScottContinuousHom.id (MValuation D) :=
  kleisliExtend_unit D

theorem map_comp {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]
    (g : ScottContinuousHom E F) (f : ScottContinuousHom D E) :
    map (g.comp f) = (map g).comp (map f) := by
  apply DFunLike.ext; intro ν; apply ext
  simp only [ScottContinuousHom.comp_apply, val_map]
  exact DFunLike.congr_fun (SubprobValuation.map_comp g f) ν.1

/-- Monad multiplication `μ : M (M D) → M D`. -/
@[expose] noncomputable def join (D : Type u) [PartialOrder D] :
    ScottContinuousHom (MValuation (MValuation D)) (MValuation D) :=
  kleisliExtend (ScottContinuousHom.id (MValuation D))

theorem join_def (D : Type u) [PartialOrder D] :
    join D = kleisliExtend (ScottContinuousHom.id (MValuation D)) := by rfl

@[simp, grind =] theorem val_join {D : Type u} [PartialOrder D] (Ξ : MValuation (MValuation D)) :
    (join D Ξ).1 = SubprobValuation.kleisliExtend (valHom D) Ξ.1 := by
  rw [join, val_kleisliExtend]
  congr 1

theorem kleisliExtend_eq_join_comp_map {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (MValuation E)) :
    kleisliExtend f = (join E).comp (map f) := by
  rw [join, map, kleisliExtend_comp]
  congr 1
  apply DFunLike.ext; intro d; simp

end MValuation

/-- The commutative valuation endofunctor `M : DcpoCat ⥤ DcpoCat`. -/
@[expose] noncomputable def mValuationFunctor : DcpoCat.{u} ⥤ DcpoCat.{u} where
  obj D := DcpoCat.of (MValuation D)
  map f := DcpoCat.ofHom (MValuation.map f.hom)
  map_id D := DcpoCat.hom_ext fun ν ↦ by
    change MValuation.map (ScottContinuousHom.id D) ν = ν
    rw [MValuation.map_id]; rfl
  map_comp f g := DcpoCat.hom_ext fun ν ↦ by
    change MValuation.map (g.hom.comp f.hom) ν = MValuation.map g.hom (MValuation.map f.hom ν)
    rw [MValuation.map_comp]; rfl

theorem mValuationFunctor_obj (D : DcpoCat.{u}) :
    mValuationFunctor.obj D = DcpoCat.of (MValuation D) := by rfl

@[simp, grind =] theorem mValuationFunctor_map_apply {D E : DcpoCat.{u}} (f : D ⟶ E)
    (ν : MValuation D) : (mValuationFunctor.map f) ν = MValuation.map f.hom ν := by rfl

/-- The commutative valuation monad `M` on `Order.DcpoCat` (Jia–Mislove–Zamdzhiev 2021). -/
@[expose] noncomputable def mValuationMonad : CategoryTheory.Monad DcpoCat.{u} where
  toFunctor := mValuationFunctor
  η :=
    { app := fun D ↦ DcpoCat.ofHom (MValuation.diracHom D)
      naturality := fun _ _ f ↦ DcpoCat.hom_ext fun d ↦ by
        change MValuation.dirac (f d) = MValuation.map f.hom (MValuation.dirac d)
        rw [MValuation.map_dirac] }
  μ :=
    { app := fun D ↦ DcpoCat.ofHom (MValuation.join D)
      naturality := fun D E f ↦ DcpoCat.hom_ext fun Ξ ↦ by
        change MValuation.join E (MValuation.map (MValuation.map f.hom) Ξ) =
          MValuation.map f.hom (MValuation.join D Ξ)
        have h1 : (MValuation.join E).comp (MValuation.map (MValuation.map f.hom)) =
            MValuation.kleisliExtend (MValuation.map f.hom) :=
          (MValuation.kleisliExtend_eq_join_comp_map _).symm
        have h2 : (MValuation.map f.hom).comp (MValuation.join D) =
            MValuation.kleisliExtend (MValuation.map f.hom) := by
          rw [MValuation.map, MValuation.join, MValuation.kleisliExtend_comp]; rfl
        exact DFunLike.congr_fun (h1.trans h2.symm) Ξ }
  assoc D := DcpoCat.hom_ext fun Ξ ↦ by
    change MValuation.join D (MValuation.map (MValuation.join D) Ξ) =
      MValuation.join D (MValuation.join (MValuation D) Ξ)
    have h1 : (MValuation.join D).comp (MValuation.map (MValuation.join D)) =
        MValuation.kleisliExtend (MValuation.join D) :=
      (MValuation.kleisliExtend_eq_join_comp_map _).symm
    have h2 : (MValuation.join D).comp (MValuation.join (MValuation D)) =
        MValuation.kleisliExtend (MValuation.join D) := by
      rw [MValuation.join, MValuation.join, MValuation.kleisliExtend_comp]; rfl
    exact DFunLike.congr_fun (h1.trans h2.symm) Ξ
  left_unit D := DcpoCat.hom_ext fun ν ↦ by
    change MValuation.join D (MValuation.dirac ν) = ν
    rw [MValuation.join]
    exact MValuation.kleisliExtend_dirac (ScottContinuousHom.id (MValuation D)) ν
  right_unit D := DcpoCat.hom_ext fun ν ↦ by
    change MValuation.join D (MValuation.map (MValuation.diracHom D) ν) = ν
    have h := (MValuation.kleisliExtend_eq_join_comp_map (MValuation.diracHom D)).symm
    rw [MValuation.kleisliExtend_unit] at h
    exact DFunLike.congr_fun h ν

/-- Tensorial strength `D × M E → M (D × E)` of the commutative valuation monad `M`. -/
noncomputable def mValuationStrength (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (D × MValuation E) (MValuation (D × E)) where
  toFun p :=
    ⟨subprobValuationStrength D E (p.1, p.2.1),
     kleisliExtend_mem_mValuationCarrier
       ((SubprobValuation.diracHom (D × E)).comp
         ⟨fun y : E ↦ (p.1, y), (ScottContinuous.const p.1).prodMk ScottContinuous.id⟩)
       (fun y ↦ dirac_mem_mValuationCarrier (p.1, y)) p.2.2⟩
  scottContinuous' := MValuation.scottContinuous_mk <|
    (ScottContinuous.fst.prodMk
      (ScottContinuous.snd.comp (MValuation.valHom E).scottContinuous)).comp
      (subprobValuationStrength D E).scottContinuous

theorem mValuationStrength_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (ν : MValuation E) :
    (mValuationStrength D E (x, ν)).1 = subprobValuationStrength D E (x, ν.1) := by rfl

@[simp, grind =] theorem val_mValuationStrength {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (ν : MValuation E) :
    (mValuationStrength D E (x, ν)).1 = subprobValuationStrength D E (x, ν.1) := by rfl

/-- Symmetric costrength `M D × E → M (D × E)` of the commutative valuation monad `M`. -/
noncomputable def mValuationCostrength (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (MValuation D × E) (MValuation (D × E)) where
  toFun p :=
    ⟨subprobValuationCostrength D E (p.1.1, p.2),
     kleisliExtend_mem_mValuationCarrier
       ((SubprobValuation.diracHom (D × E)).comp
         ⟨fun x : D ↦ (x, p.2), ScottContinuous.id.prodMk (ScottContinuous.const p.2)⟩)
       (fun x ↦ dirac_mem_mValuationCarrier (x, p.2)) p.1.2⟩
  scottContinuous' := MValuation.scottContinuous_mk <|
    ((ScottContinuous.fst.comp (MValuation.valHom D).scottContinuous).prodMk
      ScottContinuous.snd).comp
      (subprobValuationCostrength D E).scottContinuous

theorem mValuationCostrength_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (y : E) :
    (mValuationCostrength D E (ν, y)).1 = subprobValuationCostrength D E (ν.1, y) := by rfl

@[simp, grind =] theorem val_mValuationCostrength {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (y : E) :
    (mValuationCostrength D E (ν, y)).1 = subprobValuationCostrength D E (ν.1, y) := by rfl

/-- Strength naturality for `mValuationStrength`. -/
theorem mValuationStrength_naturality {D D' E E' : Type u} [PartialOrder D] [PartialOrder D']
    [PartialOrder E] [PartialOrder E'] (f : ScottContinuousHom D D') (g : ScottContinuousHom E E')
    (x : D) (ν : MValuation E) :
    MValuation.map
        ⟨fun p : D × E ↦ (f p.1, g p.2),
         (ScottContinuous.fst.comp f.scottContinuous).prodMk
           (ScottContinuous.snd.comp g.scottContinuous)⟩
        (mValuationStrength D E (x, ν)) =
      mValuationStrength D' E' (f x, MValuation.map g ν) := by
  apply MValuation.ext
  rw [MValuation.val_map, val_mValuationStrength, val_mValuationStrength, MValuation.val_map]
  exact subprobValuationStrength_naturality f g x ν.1

/-- Strength unit axiom for `mValuationStrength`. -/
@[simp, grind =] theorem mValuationStrength_dirac {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (y : E) :
    mValuationStrength D E (x, MValuation.dirac y) = MValuation.dirac (x, y) :=
  MValuation.ext (subprobValuationStrength_dirac x y)

/-- Strength left-unitor axiom for `mValuationStrength`. -/
theorem mValuationStrength_left_unitor {E : Type u} [PartialOrder E] (ν : MValuation E) :
    MValuation.map ⟨Prod.snd, ScottContinuous.snd⟩
        (mValuationStrength PUnit.{u + 1} E (PUnit.unit, ν)) = ν := by
  apply MValuation.ext
  rw [MValuation.val_map, val_mValuationStrength]
  exact subprobValuationStrength_left_unitor ν.1

/-- Strength associativity axiom for `mValuationStrength`. -/
theorem mValuationStrength_assoc {D E F : Type u} [PartialOrder D] [PartialOrder E]
    [PartialOrder F] (x : D) (y : E) (ν : MValuation F) :
    MValuation.map
        ⟨fun p : (D × E) × F ↦ (p.1.1, (p.1.2, p.2)),
         (ScottContinuous.fst.comp ScottContinuous.fst).prodMk
           ((ScottContinuous.fst.comp ScottContinuous.snd).prodMk ScottContinuous.snd)⟩
        (mValuationStrength (D × E) F ((x, y), ν)) =
      mValuationStrength D (E × F) (x, mValuationStrength E F (y, ν)) := by
  apply MValuation.ext
  rw [MValuation.val_map, val_mValuationStrength, val_mValuationStrength, val_mValuationStrength]
  exact subprobValuationStrength_assoc x y ν.1

/-- Strength multiplication axiom for `mValuationStrength`. -/
theorem mValuationStrength_join {D E : Type u} [PartialOrder D] [PartialOrder E]
    (x : D) (Ξ : MValuation (MValuation E)) :
    MValuation.join (D × E)
        (MValuation.map (mValuationStrength D E)
          (mValuationStrength D (MValuation E) (x, Ξ))) =
      mValuationStrength D E (x, MValuation.join E Ξ) := by
  apply MValuation.ext
  apply SubprobValuation.ext; intro U
  have hmap : SubprobValuation.map (mValuationStrength D E)
      (subprobValuationStrength D (MValuation E) (x, Ξ.1)) =
      SubprobValuation.map
        ⟨fun ν : MValuation E ↦ mValuationStrength D E (x, ν),
         ((ScottContinuous.const x).prodMk ScottContinuous.id).comp
           (mValuationStrength D E).scottContinuous⟩ Ξ.1 := by
    apply SubprobValuation.ext; intro W
    simp only [SubprobValuation.map_apply, subprobValuationStrength_apply]
    congr 1
  rw [MValuation.val_join, MValuation.val_map, val_mValuationStrength, hmap,
    SubprobValuation.kleisliExtend_apply, SubprobValuation.map_def,
    SubprobValuation.choquetIntegralScott_kleisliExtend, val_mValuationStrength,
    subprobValuationStrength_apply, MValuation.val_join, SubprobValuation.kleisliExtend_apply,
    SubprobValuation.choquetIntegralScott_def, SubprobValuation.choquetIntegralScott_def]
  refine SubprobValuation.choquetIntegral_congr Ξ.1 _ _ fun ν ↦ ?_
  change SubprobValuation.choquetIntegralScott
      (SubprobValuation.diracHom _ (mValuationStrength D E (x, Topology.WithScott.ofScott ν)))
      (SubprobValuation.evalOpenHom (MValuation.valHom (D × E)) U) =
    (Topology.WithScott.ofScott ν).1 (sliceRightOpen x U)
  rw [SubprobValuation.diracHom_apply, SubprobValuation.choquetIntegralScott_dirac,
    SubprobValuation.evalOpenHom_apply, MValuation.valHom_apply, val_mValuationStrength,
    subprobValuationStrength_apply]

/-- Left double strength `dstLeft : M D × M E → M (D × E)` induced by `mValuationStrength` and
`mValuationCostrength`. -/
noncomputable def mValuationDstLeft (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (MValuation D × MValuation E) (MValuation (D × E)) where
  toFun p :=
    ⟨SubprobValuation.prodValuationLeft D E (p.1.1, p.2.1),
     kleisliExtend_mem_mValuationCarrier
       ⟨fun x : D ↦ subprobValuationStrength D E (x, p.2.1),
        (ScottContinuous.id.prodMk (ScottContinuous.const p.2.1)).comp
          (subprobValuationStrength D E).scottContinuous⟩
       (fun x ↦ (mValuationStrength D E (x, p.2)).2) p.1.2⟩
  scottContinuous' := MValuation.scottContinuous_mk <|
    ((ScottContinuous.fst.comp (MValuation.valHom D).scottContinuous).prodMk
      (ScottContinuous.snd.comp (MValuation.valHom E).scottContinuous)).comp
      (SubprobValuation.prodValuationLeft D E).scottContinuous

theorem mValuationDstLeft_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    (mValuationDstLeft D E (ν, ξ)).1 = SubprobValuation.prodValuationLeft D E (ν.1, ξ.1) := by rfl

@[simp, grind =] theorem val_mValuationDstLeft {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    (mValuationDstLeft D E (ν, ξ)).1 = SubprobValuation.prodValuationLeft D E (ν.1, ξ.1) := by rfl

/-- Categorical characterization of `mValuationDstLeft` as `μ ∘ M(t) ∘ t'`. -/
theorem mValuationDstLeft_eq_join_map_strength {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    mValuationDstLeft D E (ν, ξ) =
      MValuation.join (D × E)
        (MValuation.map (mValuationStrength D E)
          (mValuationCostrength D (MValuation E) (ν, ξ))) := by
  apply MValuation.ext
  apply SubprobValuation.ext; intro U
  have hmap : SubprobValuation.map (mValuationStrength D E)
      (subprobValuationCostrength D (MValuation E) (ν.1, ξ)) =
      SubprobValuation.map
        ⟨fun x : D ↦ mValuationStrength D E (x, ξ),
         (ScottContinuous.id.prodMk (ScottContinuous.const ξ)).comp
           (mValuationStrength D E).scottContinuous⟩ ν.1 := by
    apply SubprobValuation.ext; intro W
    simp only [SubprobValuation.map_apply, subprobValuationCostrength_apply]
    congr 1
  rw [val_mValuationDstLeft, MValuation.val_join, MValuation.val_map, val_mValuationCostrength,
    hmap, SubprobValuation.kleisliExtend_apply, SubprobValuation.map_def,
    SubprobValuation.choquetIntegralScott_kleisliExtend, SubprobValuation.prodValuationLeft_apply,
    SubprobValuation.choquetIntegralScott_def, SubprobValuation.choquetIntegralScott_def]
  refine SubprobValuation.choquetIntegral_congr ν.1 _ _ fun x ↦ ?_
  change ξ.1 (sliceRightOpen (Topology.WithScott.ofScott x) U) =
    SubprobValuation.choquetIntegralScott
      (SubprobValuation.diracHom _ (mValuationStrength D E (Topology.WithScott.ofScott x, ξ)))
      (SubprobValuation.evalOpenHom (MValuation.valHom (D × E)) U)
  rw [SubprobValuation.diracHom_apply, SubprobValuation.choquetIntegralScott_dirac,
    SubprobValuation.evalOpenHom_apply, MValuation.valHom_apply, val_mValuationStrength,
    subprobValuationStrength_apply]

/-- Right double strength `dstRight : M D × M E → M (D × E)` induced by `mValuationCostrength` and
`mValuationStrength`. -/
noncomputable def mValuationDstRight (D E : Type u) [PartialOrder D] [PartialOrder E] :
    ScottContinuousHom (MValuation D × MValuation E) (MValuation (D × E)) where
  toFun p :=
    ⟨SubprobValuation.prodValuationRight D E (p.1.1, p.2.1),
     kleisliExtend_mem_mValuationCarrier
       ⟨fun y : E ↦ subprobValuationCostrength D E (p.1.1, y),
        ((ScottContinuous.const p.1.1).prodMk ScottContinuous.id).comp
          (subprobValuationCostrength D E).scottContinuous⟩
       (fun y ↦ (mValuationCostrength D E (p.1, y)).2) p.2.2⟩
  scottContinuous' := MValuation.scottContinuous_mk <|
    ((ScottContinuous.fst.comp (MValuation.valHom D).scottContinuous).prodMk
      (ScottContinuous.snd.comp (MValuation.valHom E).scottContinuous)).comp
      (SubprobValuation.prodValuationRight D E).scottContinuous

theorem mValuationDstRight_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    (mValuationDstRight D E (ν, ξ)).1 = SubprobValuation.prodValuationRight D E (ν.1, ξ.1) := by rfl

@[simp, grind =] theorem val_mValuationDstRight {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    (mValuationDstRight D E (ν, ξ)).1 = SubprobValuation.prodValuationRight D E (ν.1, ξ.1) := by rfl

/-- Categorical characterization of `mValuationDstRight` as `μ ∘ M(t') ∘ t`. -/
theorem mValuationDstRight_eq_join_map_costrength {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    mValuationDstRight D E (ν, ξ) =
      MValuation.join (D × E)
        (MValuation.map (mValuationCostrength D E)
          (mValuationStrength (MValuation D) E (ν, ξ))) := by
  apply MValuation.ext
  apply SubprobValuation.ext; intro U
  have hmap : SubprobValuation.map (mValuationCostrength D E)
      (subprobValuationStrength (MValuation D) E (ν, ξ.1)) =
      SubprobValuation.map
        ⟨fun y : E ↦ mValuationCostrength D E (ν, y),
         ((ScottContinuous.const ν).prodMk ScottContinuous.id).comp
           (mValuationCostrength D E).scottContinuous⟩ ξ.1 := by
    apply SubprobValuation.ext; intro W
    simp only [SubprobValuation.map_apply, subprobValuationStrength_apply]
    congr 1
  rw [val_mValuationDstRight, MValuation.val_join, MValuation.val_map, val_mValuationStrength,
    hmap, SubprobValuation.kleisliExtend_apply, SubprobValuation.map_def,
    SubprobValuation.choquetIntegralScott_kleisliExtend, SubprobValuation.prodValuationRight_apply,
    SubprobValuation.choquetIntegralScott_def, SubprobValuation.choquetIntegralScott_def]
  refine SubprobValuation.choquetIntegral_congr ξ.1 _ _ fun y ↦ ?_
  change ν.1 (sliceLeftOpen (Topology.WithScott.ofScott y) U) =
    SubprobValuation.choquetIntegralScott
      (SubprobValuation.diracHom _ (mValuationCostrength D E (ν, Topology.WithScott.ofScott y)))
      (SubprobValuation.evalOpenHom (MValuation.valHom (D × E)) U)
  rw [SubprobValuation.diracHom_apply, SubprobValuation.choquetIntegralScott_dirac,
    SubprobValuation.evalOpenHom_apply, MValuation.valHom_apply, val_mValuationCostrength,
    subprobValuationCostrength_apply]

/-- **Fubini theorem for `MValuation`** (Jia–Mislove–Zamdzhiev 2021): for all `ν : MValuation D`
and `ξ : MValuation E`, the two iterated Choquet integrals agree on every Scott-open subset of
`D × E`. -/
theorem mValuation_fubini {D E : Type u} [PartialOrder D] [PartialOrder E]
    (ν : MValuation D) (ξ : MValuation E) :
    SubprobValuation.prodValuationLeft D E (ν.1, ξ.1) =
      SubprobValuation.prodValuationRight D E (ν.1, ξ.1) := by
  have hstep1 : ∀ ξ' : DcpoSubprobValuation E, ξ'.IsSimpleValuation →
      SubprobValuation.prodValuationLeft D E (ν.1, ξ') =
        SubprobValuation.prodValuationRight D E (ν.1, ξ') := by
    intro ξ' hξ'
    refine MValuation.induction
      (P := fun ν' ↦ SubprobValuation.prodValuationLeft D E (ν', ξ') =
        SubprobValuation.prodValuationRight D E (ν', ξ')) ?_ (fun ν' hν' ↦ ?_) ν
    · exact dirSupClosed_eqLocus
        ((ScottContinuous.id.prodMk (ScottContinuous.const ξ')).comp
          (SubprobValuation.prodValuationLeft D E).scottContinuous)
        ((ScottContinuous.id.prodMk (ScottContinuous.const ξ')).comp
          (SubprobValuation.prodValuationRight D E).scottContinuous)
    · exact SubprobValuation.prodValuationLeft_eq_prodValuationRight_of_simple hν' hξ'
  refine MValuation.induction
    (P := fun ξ' ↦ SubprobValuation.prodValuationLeft D E (ν.1, ξ') =
      SubprobValuation.prodValuationRight D E (ν.1, ξ')) ?_ hstep1 ξ
  exact dirSupClosed_eqLocus
    (((ScottContinuous.const ν.1).prodMk ScottContinuous.id).comp
      (SubprobValuation.prodValuationLeft D E).scottContinuous)
    (((ScottContinuous.const ν.1).prodMk ScottContinuous.id).comp
      (SubprobValuation.prodValuationRight D E).scottContinuous)

/-- **Commutativity of the valuation monad `M`** (Jia–Mislove–Zamdzhiev 2021): the left and right
double strength morphisms `M D × M E → M (D × E)` coincide. -/
theorem mValuation_comm (D E : Type u) [PartialOrder D] [PartialOrder E] :
    mValuationDstLeft D E = mValuationDstRight D E := by
  apply DFunLike.ext; rintro ⟨ν, ξ⟩; apply MValuation.ext
  exact mValuation_fubini ν ξ

/-! ### 3. Non-Degeneracy Witnesses -/

/-- On `Bool`, the Dirac `MValuation` at `true` is distinct from `MValuation.zero`. -/
theorem mValuation_dirac_ne_zero_bool :
    (MValuation.dirac true : MValuation Bool) ≠ MValuation.zero := fun h ↦ by
  have h1 := congrArg (fun ν : MValuation Bool ↦ (ν.1 ⊤ : ℝ)) h
  simp at h1

/-- On `Bool`, `MValuation.dirac false` and `MValuation.dirac true` are distinct. -/
theorem mValuation_dirac_false_ne_true :
    (MValuation.dirac false : MValuation Bool) ≠ MValuation.dirac true := fun h ↦ by
  have hopen : IsOpen ({Topology.WithScott.toScott true} : Set (Topology.WithScott Bool)) := by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
    refine ⟨fun x y hxy hx ↦ ?_, fun S _ _ _ u hSu hu ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hx ⊢
      have hle : (true : Bool) ≤ Topology.WithScott.ofScott y := by
        calc (true : Bool) = Topology.WithScott.ofScott x := by rw [hx]; rfl
          _ ≤ Topology.WithScott.ofScott y := hxy
      cases hy : Topology.WithScott.ofScott y with
      | false => rw [hy] at hle; exact absurd hle (by decide)
      | true => exact congrArg Topology.WithScott.toScott hy
    · rw [Set.mem_singleton_iff] at hu
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hfalse : ∀ s ∈ S, s = Topology.WithScott.toScott false := by
        intro s hs
        cases hsb : Topology.WithScott.ofScott s with
        | false => exact congrArg Topology.WithScott.toScott hsb
        | true =>
          exfalso
          have hmem : s ∈ S ∩ {Topology.WithScott.toScott true} :=
            ⟨hs, Set.mem_singleton_iff.2 (congrArg Topology.WithScott.toScott hsb)⟩
          rw [hdisj] at hmem; exact hmem
      have hub : Topology.WithScott.toScott false ∈ upperBounds S :=
        fun s hs ↦ le_of_eq (hfalse s hs)
      have hle : u ≤ Topology.WithScott.toScott false := hSu.2 hub
      rw [hu] at hle
      exact absurd (show (true : Bool) ≤ false from hle) (by decide)
  let U : Opens (Topology.WithScott Bool) := ⟨{Topology.WithScott.toScott true}, hopen⟩
  have hval := congrArg (fun ν : MValuation Bool ↦ (ν.1 U : ℝ)) h
  have hf : Topology.WithScott.toScott false ∉ U := fun hmem ↦
    Bool.false_ne_true (congrArg Topology.WithScott.ofScott hmem)
  have ht : Topology.WithScott.toScott true ∈ U := rfl
  simp [SubprobValuation.dirac_apply_of_not_mem hf, SubprobValuation.dirac_apply_of_mem ht] at hval

end Order
