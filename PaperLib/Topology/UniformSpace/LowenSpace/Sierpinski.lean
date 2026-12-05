module

public import PaperLib.Topology.UniformSpace.LowenSpace.Category

/-!
# The Lowen Fuzzy Sierpiński Object and Finite Sugeno Lattice Polynomials

This module constructs the `[0, 1]`-valued Lowen fuzzy Sierpiński topology
(`PaperLib.Topology.LowenSpace.sierpinski`), its finite Cartesian powers
(`PaperLib.Topology.LowenSpace.sierpinskiPow`), and the canonical bundled Sierpiński carrier
(`PaperLib.Topology.LowenSierpinski`). We prove that `LowenSierpinski` classifies fuzzy open
subsets via a natural order isomorphism `LowenContinuousMap X LowenSierpinski ≃o FuzzyOpens X`
(`PaperLib.Topology.LowenSierpinski.homOrderIso`) and is initially dense in `LFTSCat`
(`PaperLib.Topology.LowenSpace.eq_iSup_induced_lowenSierpinski`). We then characterize all fuzzy
open sets on finite powers of the Sierpiński object as multivariate Sugeno lattice polynomials with
canonical Boolean-vertex coefficients (`PaperLib.Topology.mem_sierpinskiPow_iff`,
`PaperLib.Topology.eq_iSup_sugenoBasis_of_mem_sierpinskiPow`), derive the unary `a ⊔ (r ⊓ b)` normal
form and its uniqueness (`PaperLib.Topology.mem_sierpinski_iff`,
`PaperLib.Topology.eq_apply_zero_and_apply_one_of_eq_sup_inf`), prove that algebraic squaring
`r ↦ r * r` fails to be fuzzy open (`PaperLib.Topology.sq_not_mem_sierpinski`,
`PaperLib.Topology.not_lowenContinuous_sq_lowenSierpinski`), and show that the classical
coreflection of `LowenSpace.sierpinski` is the upper-ray Scott topology on `unitInterval` so
`LowenSpace.sierpinski` is strictly coarser than its topological modification
(`PaperLib.Topology.sierpinski_lt_inducedFromTop_toTopologicalSpace`).

## Main definitions

- `PaperLib.Topology.LowenSpace.sierpinski`, `PaperLib.Topology.LowenSpace.sierpinskiPow`,
  `PaperLib.Topology.LowenSierpinski`, `PaperLib.Topology.instLowenSpaceLowenSierpinski`: the Lowen
  fuzzy Sierpiński topology on `unitInterval`, its `n`-fold Cartesian power on
  `Fin n → unitInterval`, and the canonical `LowenSierpinski` carrier for `LFTSCat`.
- `PaperLib.Topology.LowenSierpinski.homOrderIso`,
  `PaperLib.Topology.LowenSierpinski.piHomOrderIso`: classification order isomorphisms between
  Lowen continuous maps into `LowenSierpinski` and fuzzy open subsets.

## Main results

- `PaperLib.Topology.isFuzzyOpen_iff_lowenContinuous_sierpinski`,
  `PaperLib.Topology.isFuzzyOpen_iff_lowenContinuous_lowenSierpinski`,
  `PaperLib.Topology.LowenSpace.eq_iSup_induced_lowenSierpinski`: classification of fuzzy opens and
  initial density of `LowenSierpinski`.
- `PaperLib.Topology.mem_sierpinskiPow_iff`,
  `PaperLib.Topology.eq_iSup_sugenoBasis_of_mem_sierpinskiPow`,
  `PaperLib.Topology.mem_sierpinski_iff`, `PaperLib.Topology.sq_not_mem_sierpinski`: multivariate
  and unary Sugeno lattice polynomial normal forms and non-openness of algebraic squaring.
- `PaperLib.Topology.isOpen_toTopologicalSpace_sierpinski_iff`,
  `PaperLib.Topology.sierpinski_lt_inducedFromTop_toTopologicalSpace`: Scott-topology
  characterization of the underlying classical topology of `LowenSpace.sierpinski` and strict
  separation from its topological modification.

## References

- R. Lowen, *Fuzzy topological spaces and fuzzy compactness*, J. Math. Anal. Appl. 56 (1976),
  621--633, DOI `10.1016/0022-247x(76)90029-9`.
- E. E. Kerre, *Fuzzy Sierpinski space and its generalizations*, J. Math. Anal. Appl. 74 (1980),
  318--324, DOI `10.1016/0022-247x(80)90131-6`.
- J.-L. Marichal, *On Sugeno integral as an aggregation function*, Fuzzy Sets and Systems 114
  (2000), 347--365, DOI `10.1016/s0165-0114(98)00116-x`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer, Berlin, 1980, DOI `10.1007/978-3-642-67678-9`.
-/

public section

namespace PaperLib.Topology

universe u v w

/-! ### The Lowen fuzzy Sierpiński topology, finite powers, and canonical wrapper -/

/-- The Lowen fuzzy Sierpiński topology on `unitInterval`, defined as the coarsest stratified
Lowen fuzzy topology containing the identity map `id : unitInterval → unitInterval`. -/
@[expose, instance_reducible]
def LowenSpace.sierpinski : LowenSpace unitInterval :=
  LowenSpace.generateFrom {id}

/-- Definitional expansion of `LowenSpace.sierpinski`. -/
lemma LowenSpace.sierpinski_def :
    LowenSpace.sierpinski = LowenSpace.generateFrom {id} := rfl

/-- Membership in `LowenSpace.sierpinski` coincides with membership in
`LowenSpace.generateFrom {id}`. -/
lemma mem_sierpinski_iff_generateFrom {u : unitInterval → unitInterval} :
    u ∈ LowenSpace.sierpinski ↔ u ∈ LowenSpace.generateFrom {id} := Iff.rfl

/-- The identity map on `unitInterval` is fuzzy open in `LowenSpace.sierpinski`. -/
@[simp]
lemma isFuzzyOpen_id_sierpinski :
    @LowenSpace.IsFuzzyOpen unitInterval LowenSpace.sierpinski id :=
  LowenSpace.mem_generateFrom_of_mem (Set.mem_singleton id)

@[simp]
lemma id_mem_sierpinski : (id : unitInterval → unitInterval) ∈ LowenSpace.sierpinski :=
  isFuzzyOpen_id_sierpinski

/-- The `n`-fold Cartesian power Lowen fuzzy Sierpiński topology on `Fin n → unitInterval`,
carrying the product (`Pi`) Lowen topology of `n` copies of `LowenSpace.sierpinski`. -/
@[expose, instance_reducible]
def LowenSpace.sierpinskiPow (n : ℕ) : LowenSpace (Fin n → unitInterval) :=
  @instLowenSpacePi (Fin n) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski)

/-- Definitional expansion of `LowenSpace.sierpinskiPow`. -/
lemma LowenSpace.sierpinskiPow_def (n : ℕ) :
    LowenSpace.sierpinskiPow n =
      @instLowenSpacePi (Fin n) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski) := rfl

/-- Coordinate projections `r ↦ r i` belong to `LowenSpace.sierpinskiPow n`. -/
@[simp]
lemma eval_mem_sierpinskiPow (n : ℕ) (i : Fin n) :
    (fun r : Fin n → unitInterval ↦ r i) ∈ LowenSpace.sierpinskiPow n :=
  @lowenContinuous_eval (Fin n) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski) i
    (v := id) isFuzzyOpen_id_sierpinski

/-- The `n`-fold Sierpiński power topology `LowenSpace.sierpinskiPow n` coincides with the Lowen
topology generated by the `n` coordinate projections `r ↦ r i`. -/
theorem LowenSpace.sierpinskiPow_eq_generateFrom (n : ℕ) :
    LowenSpace.sierpinskiPow n =
      LowenSpace.generateFrom (Set.range fun i : Fin n ↦ fun r : Fin n → unitInterval ↦ r i) := by
  let g : Set ((Fin n → unitInterval) → unitInterval) :=
    Set.range fun i : Fin n ↦ fun r : Fin n → unitInterval ↦ r i
  refine le_antisymm ?_ ?_
  · have hcont : @LowenContinuous (Fin n → unitInterval) (Fin n → unitInterval)
        (LowenSpace.generateFrom g) (LowenSpace.sierpinskiPow n) (fun r i ↦ r i) := by
      refine @lowenContinuous_pi (Fin n → unitInterval) (LowenSpace.generateFrom g)
        (Fin n) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski) (fun i r ↦ r i) fun i ↦ ?_
      rw [LowenSpace.sierpinski_def,
        lowenContinuous_generateFrom_iff (τX := LowenSpace.generateFrom g),
        Set.forall_mem_singleton]
      exact LowenSpace.mem_generateFrom_of_mem ⟨i, rfl⟩
    intro u hu
    exact hcont hu
  · rw [LowenSpace.generateFrom_le_iff]
    rintro _ ⟨i, rfl⟩
    exact eval_mem_sierpinskiPow n i

/-- Canonical type wrapper for `unitInterval` equipped with the Lowen fuzzy Sierpiński topology
(`instLowenSpaceLowenSierpinski`), avoiding typeclass diamonds with classical topological spaces on
`unitInterval`. -/
@[ext]
structure LowenSierpinski : Type where
  /-- Wrap a point of `unitInterval` in `LowenSierpinski`. -/
  of ::
  /-- Extract the underlying value in `unitInterval`. -/
  val : unitInterval

namespace LowenSierpinski

@[simp] lemma val_of (r : unitInterval) : (of r).val = r := rfl

@[simp] lemma of_val (s : LowenSierpinski) : of s.val = s := rfl

lemma of_inj {r₁ r₂ : unitInterval} : of r₁ = of r₂ ↔ r₁ = r₂ :=
  ⟨congrArg val, congrArg of⟩

@[simp] lemma val_inj {s₁ s₂ : LowenSierpinski} : s₁.val = s₂.val ↔ s₁ = s₂ :=
  ⟨LowenSierpinski.ext, congrArg val⟩

/-- Canonical equivalence between `LowenSierpinski` and `unitInterval`. -/
@[expose]
def equiv : LowenSierpinski ≃ unitInterval where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `LowenSierpinski.equiv`. -/
lemma equiv_def : equiv = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma equiv_apply (s : LowenSierpinski) : equiv s = s.val := rfl

@[simp, grind =] lemma equiv_symm_apply (r : unitInterval) : equiv.symm r = of r := rfl

/-- Zero element `of 0` in `LowenSierpinski`. -/
instance instZero : Zero LowenSierpinski := ⟨of 0⟩

/-- One element `of 1` in `LowenSierpinski`. -/
instance instOne : One LowenSierpinski := ⟨of 1⟩

/-- Pointwise multiplication in `LowenSierpinski` inherited from `unitInterval`. -/
instance instMul : Mul LowenSierpinski := ⟨fun a b ↦ of (a.val * b.val)⟩

/-- Inhabited instance on `LowenSierpinski` defaulted to `0`. -/
instance instInhabited : Inhabited LowenSierpinski := ⟨0⟩

/-- `LowenSierpinski` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial LowenSierpinski :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩⟩

/-- Commutative monoid-with-zero structure on `LowenSierpinski` inherited from `unitInterval`. -/
instance instCommMonoidWithZero : CommMonoidWithZero LowenSierpinski where
  mul := (· * ·)
  mul_assoc _ _ _ := LowenSierpinski.ext (mul_assoc _ _ _)
  one := 1
  one_mul _ := LowenSierpinski.ext (one_mul _)
  mul_one _ := LowenSierpinski.ext (mul_one _)
  mul_comm _ _ := LowenSierpinski.ext (mul_comm _ _)
  zero := 0
  zero_mul _ := LowenSierpinski.ext (zero_mul _)
  mul_zero _ := LowenSierpinski.ext (mul_zero _)

@[simp, grind =] lemma val_zero : (0 : LowenSierpinski).val = 0 := rfl

@[simp, grind =] lemma val_one : (1 : LowenSierpinski).val = 1 := rfl

@[simp, grind =] lemma val_mul (a b : LowenSierpinski) : (a * b).val = a.val * b.val := rfl

@[simp, grind =] lemma of_zero : of 0 = 0 := rfl

@[simp, grind =] lemma of_one : of 1 = 1 := rfl

@[simp, grind =] lemma of_mul (r₁ r₂ : unitInterval) : of (r₁ * r₂) = of r₁ * of r₂ := rfl

/-- Partial order on `LowenSierpinski` lifted from `unitInterval`. -/
instance instPartialOrder : PartialOrder LowenSierpinski :=
  PartialOrder.lift val fun _ _ ↦ LowenSierpinski.ext

/-- Supremum of a set in `LowenSierpinski` lifted from `unitInterval`. -/
noncomputable instance instSupSet : SupSet LowenSierpinski where
  sSup S := of (sSup (val '' S))

/-- Infimum of a set in `LowenSierpinski` lifted from `unitInterval`. -/
noncomputable instance instInfSet : InfSet LowenSierpinski where
  sInf S := of (sInf (val '' S))

/-- Complete lattice structure on `LowenSierpinski` isomorphic to `unitInterval`. -/
noncomputable instance instCompleteLattice : CompleteLattice LowenSierpinski where
  __ := instPartialOrder
  __ := instSupSet
  __ := instInfSet
  sup a b := of (a.val ⊔ b.val)
  le_sup_left a b := (le_sup_left : a.val ≤ a.val ⊔ b.val)
  le_sup_right a b := (le_sup_right : b.val ≤ a.val ⊔ b.val)
  sup_le a b c := (sup_le : a.val ≤ c.val → b.val ≤ c.val → a.val ⊔ b.val ≤ c.val)
  inf a b := of (a.val ⊓ b.val)
  inf_le_left a b := (inf_le_left : a.val ⊓ b.val ≤ a.val)
  inf_le_right a b := (inf_le_right : a.val ⊓ b.val ≤ b.val)
  le_inf a b c := (le_inf : a.val ≤ b.val → a.val ≤ c.val → a.val ≤ b.val ⊓ c.val)
  bot := of ⊥
  bot_le a := (bot_le : (⊥ : unitInterval) ≤ a.val)
  top := of ⊤
  le_top a := (le_top : a.val ≤ (⊤ : unitInterval))
  isLUB_sSup S :=
    ⟨fun s hs ↦ (le_sSup ⟨s, hs, rfl⟩ : s.val ≤ sSup (val '' S)),
      fun b hb ↦ (sSup_le (by rintro _ ⟨s, hs, rfl⟩; exact hb hs) : sSup (val '' S) ≤ b.val)⟩
  isGLB_sInf S :=
    ⟨fun s hs ↦ (sInf_le ⟨s, hs, rfl⟩ : sInf (val '' S) ≤ s.val),
      fun b hb ↦ (le_sInf (by rintro _ ⟨s, hs, rfl⟩; exact hb hs) : b.val ≤ sInf (val '' S))⟩

@[grind =] lemma le_def {a b : LowenSierpinski} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

@[simp, grind =] lemma val_le_val {a b : LowenSierpinski} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

@[simp, grind =] lemma of_le_of {r₁ r₂ : unitInterval} : of r₁ ≤ of r₂ ↔ r₁ ≤ r₂ := Iff.rfl

@[simp, grind =] lemma val_lt_val {a b : LowenSierpinski} : a.val < b.val ↔ a < b := Iff.rfl

@[simp, grind =] lemma of_lt_of {r₁ r₂ : unitInterval} : of r₁ < of r₂ ↔ r₁ < r₂ := Iff.rfl

@[simp, grind =] lemma val_bot : (⊥ : LowenSierpinski).val = ⊥ := rfl

@[simp, grind =] lemma val_top : (⊤ : LowenSierpinski).val = ⊤ := rfl

@[simp, grind =] lemma val_sup (a b : LowenSierpinski) : (a ⊔ b).val = a.val ⊔ b.val := rfl

@[simp, grind =] lemma val_inf (a b : LowenSierpinski) : (a ⊓ b).val = a.val ⊓ b.val := rfl

@[simp, grind =] lemma of_bot : of ⊥ = ⊥ := rfl

@[simp, grind =] lemma of_top : of ⊤ = ⊤ := rfl

@[simp, grind =] lemma of_sup (r₁ r₂ : unitInterval) : of (r₁ ⊔ r₂) = of r₁ ⊔ of r₂ := rfl

@[simp, grind =] lemma of_inf (r₁ r₂ : unitInterval) : of (r₁ ⊓ r₂) = of r₁ ⊓ of r₂ := rfl

/-- Order isomorphism between `LowenSierpinski` and `unitInterval`. -/
@[expose]
def orderIso : LowenSierpinski ≃o unitInterval where
  toEquiv := equiv
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `LowenSierpinski.orderIso`. -/
lemma orderIso_def : orderIso = { toEquiv := equiv, map_rel_iff' := Iff.rfl } := rfl

@[simp, grind =] lemma orderIso_apply (s : LowenSierpinski) : orderIso s = s.val := rfl

@[simp, grind =] lemma orderIso_symm_apply (r : unitInterval) : orderIso.symm r = of r := rfl

@[simp, grind =]
lemma val_iSup {ι : Sort*} (f : ι → LowenSierpinski) : (⨆ i, f i).val = ⨆ i, (f i).val :=
  orderIso.map_iSup f

@[simp, grind =]
lemma val_iInf {ι : Sort*} (f : ι → LowenSierpinski) : (⨅ i, f i).val = ⨅ i, (f i).val :=
  orderIso.map_iInf f

/-- Frame structure on `LowenSierpinski` inherited from `unitInterval`. -/
noncomputable instance instFrame : Order.Frame LowenSierpinski :=
  Order.Frame.ofMinimalAxioms ⟨fun a S ↦ by
    change (a ⊓ sSup S).val ≤ (⨆ b ∈ S, a ⊓ b).val
    rw [val_inf, val_iSup, show (sSup S).val = ⨆ b : S, b.1.val by
      change sSup (val '' S) = ⨆ b : S, b.1.val
      rw [sSup_image, iSup_subtype], inf_iSup_eq]
    refine le_of_eq (le_antisymm (iSup_le fun b ↦ ?_) (iSup_le fun b ↦ ?_))
    · refine le_iSup_of_le b.1 ?_
      rw [val_iSup]
      exact le_iSup_of_le b.2 le_rfl
    · rw [val_iSup]
      exact iSup_le fun hb ↦ le_iSup (fun s : S ↦ a.val ⊓ s.1.val) ⟨b, hb⟩⟩

end LowenSierpinski

/-- Canonical Lowen fuzzy Sierpiński topology on `LowenSierpinski`, induced from
`LowenSpace.sierpinski` along `LowenSierpinski.val`. -/
instance instLowenSpaceLowenSierpinski : LowenSpace LowenSierpinski :=
  LowenSpace.induced LowenSierpinski.val LowenSpace.sierpinski

/-- The underlying coordinate `LowenSierpinski.val : LowenSierpinski → unitInterval` is fuzzy open
in `LowenSierpinski`. -/
@[simp]
lemma isFuzzyOpen_val_lowenSierpinski : LowenSpace.IsFuzzyOpen LowenSierpinski.val :=
  ⟨id, isFuzzyOpen_id_sierpinski, rfl⟩

/-- `LowenSierpinski.val` is Lowen continuous into `LowenSpace.sierpinski`. -/
lemma lowenContinuous_val_lowenSierpinski :
    @LowenContinuous LowenSierpinski unitInterval _ LowenSpace.sierpinski LowenSierpinski.val :=
  lowenContinuous_induced_dom

/-- `LowenSierpinski.of` is Lowen continuous from `LowenSpace.sierpinski` to `LowenSierpinski`. -/
lemma lowenContinuous_of_lowenSierpinski :
    @LowenContinuous unitInterval LowenSierpinski LowenSpace.sierpinski _ LowenSierpinski.of :=
  (lowenContinuous_induced_rng (τZ := LowenSpace.sierpinski)
    (f := LowenSierpinski.val) (τY := LowenSpace.sierpinski)).mpr
    (@LowenContinuous.id unitInterval LowenSpace.sierpinski)

/-- A map `u : LowenSierpinski → unitInterval` is fuzzy open in `LowenSierpinski` if and only if
`u ∘ LowenSierpinski.of` belongs to `LowenSpace.sierpinski`. -/
lemma isFuzzyOpen_lowenSierpinski_iff_mem_sierpinski {u : LowenSierpinski → unitInterval} :
    LowenSpace.IsFuzzyOpen u ↔ (u ∘ LowenSierpinski.of) ∈ LowenSpace.sierpinski := by
  refine ⟨?_, fun hu ↦ ⟨u ∘ LowenSierpinski.of, hu, rfl⟩⟩
  rintro ⟨v, hv, rfl⟩
  exact hv

/-! ### Classification of fuzzy opens via the Sierpiński object and initial density -/

section Classifier

variable {W : Type w} {X : Type u} [LowenSpace W] [LowenSpace X]

/-- Classification of fuzzy open sets via `LowenSpace.sierpinski`: a map `u : X → unitInterval`
is fuzzy open in `X` if and only if `u` is Lowen continuous into `LowenSpace.sierpinski`. -/
theorem isFuzzyOpen_iff_lowenContinuous_sierpinski {u : X → unitInterval} :
    LowenSpace.IsFuzzyOpen u ↔ @LowenContinuous X unitInterval _ LowenSpace.sierpinski u := by
  rw [LowenSpace.sierpinski_def, lowenContinuous_generateFrom_iff, Set.forall_mem_singleton]
  rfl

/-- Classification of fuzzy open sets via `LowenSierpinski`: a map `u : X → unitInterval` is fuzzy
open in `X` if and only if `LowenSierpinski.of ∘ u : X → LowenSierpinski` is Lowen continuous. -/
theorem isFuzzyOpen_iff_lowenContinuous_lowenSierpinski {u : X → unitInterval} :
    LowenSpace.IsFuzzyOpen u ↔ LowenContinuous (LowenSierpinski.of ∘ u) := by
  rw [isFuzzyOpen_iff_lowenContinuous_sierpinski]
  exact (lowenContinuous_induced_rng (f := LowenSierpinski.val)
    (τY := LowenSpace.sierpinski)).symm

/-- A map `g : X → LowenSierpinski` is Lowen continuous if and only if
`LowenSierpinski.val ∘ g : X → unitInterval` is fuzzy open in `X`. -/
lemma lowenContinuous_lowenSierpinski_iff {g : X → LowenSierpinski} :
    LowenContinuous g ↔ LowenSpace.IsFuzzyOpen (LowenSierpinski.val ∘ g) := by
  rw [isFuzzyOpen_iff_lowenContinuous_sierpinski]
  exact lowenContinuous_induced_rng (f := LowenSierpinski.val) (τY := LowenSpace.sierpinski)

/-- Pointwise partial order on `LowenContinuousMap X Y` when the codomain carries a
`PartialOrder`. -/
instance LowenContinuousMap.instPartialOrder {Y : Type v} [LowenSpace Y] [PartialOrder Y] :
    PartialOrder (LowenContinuousMap X Y) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

@[grind =]
lemma LowenContinuousMap.le_def {Y : Type v} [LowenSpace Y] [PartialOrder Y]
    {f g : LowenContinuousMap X Y} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

variable (X) in
/-- Evaluation-at-identity order isomorphism `Θ_X` between bundled Lowen continuous maps
`X → LowenSierpinski` (ordered pointwise) and bundled fuzzy open subsets `FuzzyOpens X`. -/
@[expose]
def LowenSierpinski.homOrderIso : LowenContinuousMap X LowenSierpinski ≃o FuzzyOpens X where
  toFun u := ⟨LowenSierpinski.val ∘ ⇑u,
    lowenContinuous_lowenSierpinski_iff.mp u.lowenContinuous⟩
  invFun v := ⟨LowenSierpinski.of ∘ ⇑v,
    isFuzzyOpen_iff_lowenContinuous_lowenSierpinski.mp v.isFuzzyOpen⟩
  left_inv u := by ext x; rfl
  right_inv v := by ext x; rfl
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `LowenSierpinski.homOrderIso` on underlying functions. -/
lemma LowenSierpinski.homOrderIso_def (u : LowenContinuousMap X LowenSierpinski) :
    LowenSierpinski.homOrderIso X u =
      ⟨LowenSierpinski.val ∘ ⇑u, lowenContinuous_lowenSierpinski_iff.mp u.lowenContinuous⟩ := rfl

lemma LowenSierpinski.coe_homOrderIso (u : LowenContinuousMap X LowenSierpinski) :
    ⇑(LowenSierpinski.homOrderIso X u) = LowenSierpinski.val ∘ ⇑u := rfl

lemma LowenSierpinski.coe_homOrderIso_symm (v : FuzzyOpens X) :
    ⇑((LowenSierpinski.homOrderIso X).symm v) = LowenSierpinski.of ∘ ⇑v := rfl

@[simp, grind =]
lemma LowenSierpinski.homOrderIso_apply (u : LowenContinuousMap X LowenSierpinski) (x : X) :
    LowenSierpinski.homOrderIso X u x = (u x).val := rfl

@[simp, grind =]
lemma LowenSierpinski.homOrderIso_symm_apply (v : FuzzyOpens X) (x : X) :
    (LowenSierpinski.homOrderIso X).symm v x = LowenSierpinski.of (v x) := rfl

/-- Naturality of `LowenSierpinski.homOrderIso` with respect to precomposition by a bundled Lowen
continuous map `f : LowenContinuousMap W X`. -/
@[simp, grind =]
theorem LowenSierpinski.homOrderIso_comp (u : LowenContinuousMap X LowenSierpinski)
    (f : LowenContinuousMap W X) :
    LowenSierpinski.homOrderIso W (u.comp f) = (LowenSierpinski.homOrderIso X u).comp f :=
  rfl

@[simp, grind =]
lemma LowenSierpinski.homOrderIso_symm_comp (v : FuzzyOpens X) (f : LowenContinuousMap W X) :
    (LowenSierpinski.homOrderIso W).symm (v.comp f) =
      ((LowenSierpinski.homOrderIso X).symm v).comp f :=
  rfl

variable (X) in
/-- Initial density of `LowenSierpinski`: every stratified Lowen fuzzy topological space `X`
carries the initial Lowen topology induced by all bundled Lowen continuous maps
`X → LowenSierpinski`. -/
theorem LowenSpace.eq_iSup_induced_lowenSierpinski :
    ‹LowenSpace X› =
      ⨆ u : LowenContinuousMap X LowenSierpinski, LowenSpace.induced (⇑u) inferInstance := by
  refine le_antisymm ?_ (iSup_le fun u ↦ lowenContinuous_iff_induced_le.mp u.lowenContinuous)
  intro v hv
  let u : LowenContinuousMap X LowenSierpinski :=
    (LowenSierpinski.homOrderIso X).symm ⟨v, hv⟩
  have hmem : v ∈ LowenSpace.induced (⇑u) inferInstance :=
    ⟨LowenSierpinski.val, isFuzzyOpen_val_lowenSierpinski, rfl⟩
  exact le_iSup
    (fun w : LowenContinuousMap X LowenSierpinski ↦ LowenSpace.induced (⇑w) inferInstance) u hmem

variable (X) in
/-- Order isomorphism between Lowen continuous maps `X → (Fin n → LowenSierpinski)` and `n`-tuples
of bundled fuzzy open subsets `Fin n → FuzzyOpens X`. -/
@[expose]
def LowenSierpinski.piHomOrderIso (n : ℕ) :
    LowenContinuousMap X (Fin n → LowenSierpinski) ≃o (Fin n → FuzzyOpens X) where
  toFun f i := LowenSierpinski.homOrderIso X ((LowenContinuousMap.eval i).comp f)
  invFun u := LowenContinuousMap.pi fun i ↦ (LowenSierpinski.homOrderIso X).symm (u i)
  left_inv f := by ext x i; rfl
  right_inv u := by ext i x; rfl
  map_rel_iff' := ⟨fun h x i ↦ h i x, fun h i x ↦ h x i⟩

/-- Definitional expansion of `LowenSierpinski.piHomOrderIso`. -/
lemma LowenSierpinski.piHomOrderIso_def (n : ℕ)
    (f : LowenContinuousMap X (Fin n → LowenSierpinski)) (i : Fin n) :
    LowenSierpinski.piHomOrderIso X n f i =
      LowenSierpinski.homOrderIso X ((LowenContinuousMap.eval i).comp f) := rfl

@[simp, grind =]
lemma LowenSierpinski.piHomOrderIso_apply (n : ℕ)
    (f : LowenContinuousMap X (Fin n → LowenSierpinski)) (i : Fin n) (x : X) :
    LowenSierpinski.piHomOrderIso X n f i x = (f x i).val := rfl

@[simp, grind =]
lemma LowenSierpinski.piHomOrderIso_symm_apply (n : ℕ)
    (u : Fin n → FuzzyOpens X) (x : X) (i : Fin n) :
    (LowenSierpinski.piHomOrderIso X n).symm u x i = LowenSierpinski.of (u i x) := rfl

/-- Naturality of `LowenSierpinski.piHomOrderIso` under precomposition by a bundled Lowen
continuous map `g : LowenContinuousMap W X`. -/
@[simp, grind =]
theorem LowenSierpinski.piHomOrderIso_comp (n : ℕ)
    (f : LowenContinuousMap X (Fin n → LowenSierpinski)) (g : LowenContinuousMap W X) :
    LowenSierpinski.piHomOrderIso W n (f.comp g) =
      fun i ↦ (LowenSierpinski.piHomOrderIso X n f i).comp g :=
  rfl

end Classifier

/-! ### Finite Sugeno lattice polynomials and non-openness of algebraic squaring -/

section SugenoPolynomials

/-- Multivariate Sugeno normal form on `LowenSpace.sierpinskiPow n`: a function
`p : (Fin n → unitInterval) → unitInterval` belongs to `LowenSpace.sierpinskiPow n` if and only if
there exist coefficients `c : Finset (Fin n) → unitInterval` such that
`p r = ⨆ A : Finset (Fin n), c A ⊓ A.inf r` for every `r : Fin n → unitInterval`. -/
theorem mem_sierpinskiPow_iff {n : ℕ} {p : (Fin n → unitInterval) → unitInterval} :
    p ∈ LowenSpace.sierpinskiPow n ↔
      ∃ c : Finset (Fin n) → unitInterval,
        ∀ r : Fin n → unitInterval, p r = ⨆ A : Finset (Fin n), c A ⊓ A.inf r := by
  classical
  constructor
  · intro hp
    rw [LowenSpace.sierpinskiPow_eq_generateFrom n] at hp
    obtain ⟨J, d, F, hF, rfl⟩ := LowenSpace.mem_generateFrom_iff.mp hp
    let A : J → Finset (Fin n) := fun j ↦
      Finset.univ.filter fun i : Fin n ↦ (fun r : Fin n → unitInterval ↦ r i) ∈ F j
    have hFinf : ∀ (j : J) (r : Fin n → unitInterval), ((F j).inf id) r = (A j).inf r := by
      intro j r
      rw [Finset.inf_apply]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf fun i hi ↦ ?_
        have hi' : (fun r' : Fin n → unitInterval ↦ r' i) ∈ F j := (Finset.mem_filter.mp hi).2
        exact Finset.inf_le (f := fun v : (Fin n → unitInterval) → unitInterval ↦ v r) hi'
      · refine Finset.le_inf fun v hv ↦ ?_
        obtain ⟨i, rfl⟩ := hF j hv
        have hi : i ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩
        exact Finset.inf_le hi
    refine ⟨fun B ↦ ⨆ (j : J) (_ : A j = B), d j, fun r ↦ ?_⟩
    rw [_root_.iSup_apply]
    have hstep : (⨆ j : J, (Function.const (Fin n → unitInterval) (d j) ⊓ (F j).inf id) r) =
        ⨆ (B : Finset (Fin n)) (j : J) (_ : A j = B), d j ⊓ B.inf r := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun j ↦ ?_
        rw [Pi.inf_apply, Function.const_apply, hFinf j r]
        exact le_iSup_of_le (A j) (le_iSup_of_le j (le_iSup_of_le rfl le_rfl))
      · refine iSup_le fun B ↦ iSup_le fun j ↦ iSup_le fun hB ↦ ?_
        subst hB
        refine le_trans ?_
          (le_iSup (fun k : J ↦ (Function.const (Fin n → unitInterval) (d k) ⊓ (F k).inf id) r) j)
        rw [Pi.inf_apply, Function.const_apply, hFinf j r]
    rw [hstep]
    refine iSup_congr fun B ↦ ?_
    simp only [iSup_inf_eq]
  · rintro ⟨c, hc⟩
    have hp_eq : p = ⨆ A : Finset (Fin n),
        Function.const (Fin n → unitInterval) (c A) ⊓
          A.inf (fun i : Fin n ↦ fun r : Fin n → unitInterval ↦ r i) := by
      funext r
      rw [hc r, _root_.iSup_apply]
      refine iSup_congr fun A ↦ ?_
      rw [Pi.inf_apply, Function.const_apply, Finset.inf_apply]
    rw [hp_eq]
    exact LowenSpace.isFuzzyOpen_iSup (τ := LowenSpace.sierpinskiPow n) fun A ↦
      (LowenSpace.sierpinskiPow n).isFuzzyOpen_inf
        ((LowenSpace.sierpinskiPow n).isFuzzyOpen_const (c A))
        (LowenSpace.isFuzzyOpen_finset_inf (τ := LowenSpace.sierpinskiPow n) A fun i _ ↦
          eval_mem_sierpinskiPow n i)

/-- Canonical Boolean-vertex Sugeno basis representation: every fuzzy open function
`p ∈ LowenSpace.sierpinskiPow n` is uniquely recovered by evaluating `p` at the characteristic
vertices `i ↦ if i ∈ A then 1 else 0` for `A : Finset (Fin n)`. -/
theorem eq_iSup_sugenoBasis_of_mem_sierpinskiPow {n : ℕ}
    {p : (Fin n → unitInterval) → unitInterval} (hp : p ∈ LowenSpace.sierpinskiPow n)
    (r : Fin n → unitInterval) :
    p r = ⨆ A : Finset (Fin n), p (fun i ↦ if i ∈ A then 1 else 0) ⊓ A.inf r := by
  obtain ⟨c, hc⟩ := mem_sierpinskiPow_iff.mp hp
  let e : Finset (Fin n) → Fin n → unitInterval := fun A i ↦ if i ∈ A then 1 else 0
  have h_inf_self : ∀ A : Finset (Fin n), A.inf (e A) = ⊤ := fun A ↦
    le_antisymm le_top (Finset.le_inf fun i hi ↦ by
      simp only [e, hi, ↓reduceIte]
      exact unitInterval.le_one')
  have h_inf_not_sub : ∀ {A B : Finset (Fin n)}, ¬ B ⊆ A → B.inf (e A) = ⊥ := by
    intro A B hBA
    obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp hBA
    refine le_antisymm ?_ bot_le
    refine le_trans (Finset.inf_le hiB) ?_
    simp only [e, hiA, ↓reduceIte]
    exact eq_bot_iff.mp (eq_bot_iff.mpr unitInterval.nonneg')
  refine le_antisymm ?_ ?_
  · rw [hc r]
    refine iSup_mono fun A ↦ inf_le_inf_right (A.inf r) ?_
    rw [hc (e A)]
    refine le_trans ?_ (le_iSup (fun B : Finset (Fin n) ↦ c B ⊓ B.inf (e A)) A)
    rw [h_inf_self A, inf_top_eq]
  · refine iSup_le fun A ↦ ?_
    change p (e A) ⊓ A.inf r ≤ p r
    rw [hc (e A), iSup_inf_eq]
    refine iSup_le fun B ↦ ?_
    by_cases hBA : B ⊆ A
    · have hsub : A.inf r ≤ B.inf r := Finset.le_inf fun i hi ↦ Finset.inf_le (hBA hi)
      have hle : c B ⊓ B.inf (e A) ⊓ A.inf r ≤ c B ⊓ B.inf r :=
        le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_right hsub)
      rw [hc r]
      exact le_trans hle (le_iSup (fun D : Finset (Fin n) ↦ c D ⊓ D.inf r) B)
    · rw [h_inf_not_sub hBA, inf_bot_eq, bot_inf_eq]
      exact bot_le

/-- Every fuzzy open function in `LowenSpace.sierpinskiPow n` is coordinatewise monotone. -/
lemma monotone_of_mem_sierpinskiPow {n : ℕ} {p : (Fin n → unitInterval) → unitInterval}
    (hp : p ∈ LowenSpace.sierpinskiPow n) : Monotone p := by
  obtain ⟨c, hc⟩ := mem_sierpinskiPow_iff.mp hp
  intro r₁ r₂ hr
  rw [hc r₁, hc r₂]
  exact iSup_mono fun A ↦ inf_le_inf_left (c A)
    (Finset.le_inf fun i hi ↦ le_trans (Finset.inf_le hi) (hr i))

/-- Connection between the `Pi` Lowen topology on `Fin n → LowenSierpinski` and
`LowenSpace.sierpinskiPow n`: `p : (Fin n → LowenSierpinski) → unitInterval` is fuzzy open if and
only if `r ↦ p (LowenSierpinski.of ∘ r)` belongs to `LowenSpace.sierpinskiPow n`. -/
theorem isFuzzyOpen_pi_lowenSierpinski_iff {n : ℕ}
    {p : (Fin n → LowenSierpinski) → unitInterval} :
    LowenSpace.IsFuzzyOpen p ↔
      (fun r : Fin n → unitInterval ↦ p (LowenSierpinski.of ∘ r)) ∈
        LowenSpace.sierpinskiPow n := by
  have hTo : @LowenContinuous (Fin n → unitInterval) (Fin n → LowenSierpinski)
      (LowenSpace.sierpinskiPow n) instLowenSpacePi (fun r ↦ LowenSierpinski.of ∘ r) :=
    @lowenContinuous_pi (Fin n → unitInterval) (LowenSpace.sierpinskiPow n)
      (Fin n) (fun _ ↦ LowenSierpinski) _ (fun i r ↦ LowenSierpinski.of (r i)) fun i ↦
      @LowenContinuous.comp (Fin n → unitInterval) unitInterval LowenSierpinski
        (LowenSpace.sierpinskiPow n) LowenSpace.sierpinski instLowenSpaceLowenSierpinski
        LowenSierpinski.of (Function.eval i) lowenContinuous_of_lowenSierpinski
        (@lowenContinuous_eval (Fin n) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski) i)
  have hFrom : @LowenContinuous (Fin n → LowenSierpinski) (Fin n → unitInterval)
      instLowenSpacePi (LowenSpace.sierpinskiPow n) (fun s ↦ LowenSierpinski.val ∘ s) :=
    @lowenContinuous_pi (Fin n → LowenSierpinski) instLowenSpacePi
      (Fin n) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski) (fun i s ↦ (s i).val) fun i ↦
      @LowenContinuous.comp (Fin n → LowenSierpinski) LowenSierpinski unitInterval
        instLowenSpacePi instLowenSpaceLowenSierpinski LowenSpace.sierpinski
        LowenSierpinski.val (Function.eval i) lowenContinuous_val_lowenSierpinski
        (lowenContinuous_eval i)
  exact ⟨fun hp ↦ hTo hp, fun hp ↦ hFrom hp⟩

/-- Multivariate Sugeno normal form on `Fin n → LowenSierpinski`: `p` is fuzzy open if and only if
`p s = ⨆ A : Finset (Fin n), c A ⊓ A.inf (fun i ↦ (s i).val)` for some coefficients `c`. -/
theorem isFuzzyOpen_pi_lowenSierpinski_iff_exists_sugeno {n : ℕ}
    {p : (Fin n → LowenSierpinski) → unitInterval} :
    LowenSpace.IsFuzzyOpen p ↔
      ∃ c : Finset (Fin n) → unitInterval,
        ∀ s : Fin n → LowenSierpinski,
          p s = ⨆ A : Finset (Fin n), c A ⊓ A.inf (fun i ↦ (s i).val) := by
  rw [isFuzzyOpen_pi_lowenSierpinski_iff, mem_sierpinskiPow_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun s ↦ hc (fun i ↦ (s i).val)⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun r ↦ hc (LowenSierpinski.of ∘ r)⟩⟩

/-- Canonical Boolean-vertex Sugeno basis representation on `Fin n → LowenSierpinski`. -/
theorem eq_iSup_sugenoBasis_of_isFuzzyOpen_pi_lowenSierpinski {n : ℕ}
    {p : (Fin n → LowenSierpinski) → unitInterval} (hp : LowenSpace.IsFuzzyOpen p)
    (s : Fin n → LowenSierpinski) :
    p s = ⨆ A : Finset (Fin n),
      p (fun i ↦ if i ∈ A then 1 else 0) ⊓ A.inf (fun i ↦ (s i).val) := by
  have h := eq_iSup_sugenoBasis_of_mem_sierpinskiPow
    (isFuzzyOpen_pi_lowenSierpinski_iff.mp hp) (fun i ↦ (s i).val)
  have hs : (LowenSierpinski.of ∘ fun i : Fin n ↦ (s i).val) = s := funext fun i ↦ (s i).of_val
  have hfun : ∀ A : Finset (Fin n),
      (LowenSierpinski.of ∘ fun i : Fin n ↦ if i ∈ A then (1 : unitInterval) else 0) =
        fun i : Fin n ↦ if i ∈ A then (1 : LowenSierpinski) else 0 := by
    intro A
    funext i
    by_cases hi : i ∈ A <;> simp [hi]
  rw [hs] at h
  rw [h]
  refine iSup_congr fun A ↦ ?_
  rw [hfun A]

/-- Unary Sugeno normal form on `LowenSpace.sierpinski`: a function
`p : unitInterval → unitInterval` belongs to `LowenSpace.sierpinski` if and only if there exist
`a b : unitInterval` with `a ≤ b` such that `p r = a ⊔ (r ⊓ b)` for all `r : unitInterval`. -/
theorem mem_sierpinski_iff {p : unitInterval → unitInterval} :
    p ∈ LowenSpace.sierpinski ↔
      ∃ a b : unitInterval, a ≤ b ∧ ∀ r : unitInterval, p r = a ⊔ (r ⊓ b) := by
  constructor
  · intro hp
    have hp₁ : (fun r : Fin 1 → unitInterval ↦ p (r 0)) ∈ LowenSpace.sierpinskiPow 1 :=
      @lowenContinuous_eval (Fin 1) (fun _ ↦ unitInterval) (fun _ ↦ LowenSpace.sierpinski) 0
        (v := p) hp
    obtain ⟨c, hc⟩ := mem_sierpinskiPow_iff.mp hp₁
    refine ⟨c ∅, c ∅ ⊔ c {0}, le_sup_left, fun r ↦ ?_⟩
    have hcr := hc (fun _ ↦ r)
    have hsup : (⨆ A : Finset (Fin 1), c A ⊓ A.inf (fun _ ↦ r)) = c ∅ ⊔ (r ⊓ c {0}) := by
      refine le_antisymm (iSup_le fun A ↦ ?_) (sup_le ?_ ?_)
      · by_cases h0 : (0 : Fin 1) ∈ A
        · have hA : A = {0} := by
            ext i
            rw [Fin.fin_one_eq_zero i, Finset.mem_singleton]
            exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩
          rw [hA, Finset.inf_singleton, inf_comm]
          exact le_sup_right
        · have hA : A = ∅ := by
            ext i
            rw [Fin.fin_one_eq_zero i]
            simpa using h0
          rw [hA, Finset.inf_empty, inf_top_eq]
          exact le_sup_left
      · refine le_trans ?_ (le_iSup (fun A : Finset (Fin 1) ↦ c A ⊓ A.inf (fun _ ↦ r)) ∅)
        rw [Finset.inf_empty, inf_top_eq]
      · refine le_trans ?_ (le_iSup (fun A : Finset (Fin 1) ↦ c A ⊓ A.inf (fun _ ↦ r)) {0})
        rw [Finset.inf_singleton, inf_comm]
    rw [hcr, hsup, inf_sup_left, ← sup_assoc]
    have habs : c ∅ ⊔ (r ⊓ c ∅) = c ∅ := sup_eq_left.mpr inf_le_right
    rw [habs]
  · rintro ⟨a, b, _, hp⟩
    have hp_eq : p = Function.const unitInterval a ⊔ (id ⊓ Function.const unitInterval b) :=
      funext hp
    rw [hp_eq]
    exact @LowenSpace.IsFuzzyOpen.sup unitInterval LowenSpace.sierpinski _ _
      (LowenSpace.sierpinski.isFuzzyOpen_const a)
      (LowenSpace.sierpinski.isFuzzyOpen_inf isFuzzyOpen_id_sierpinski
        (LowenSpace.sierpinski.isFuzzyOpen_const b))

/-- Unary Sugeno normal form on `LowenSierpinski`: `p : LowenSierpinski → unitInterval` is fuzzy
open if and only if there exist `a b : unitInterval` with `a ≤ b` such that
`p s = a ⊔ (s.val ⊓ b)` for all `s : LowenSierpinski`. -/
theorem isFuzzyOpen_lowenSierpinski_iff {p : LowenSierpinski → unitInterval} :
    LowenSpace.IsFuzzyOpen p ↔
      ∃ a b : unitInterval, a ≤ b ∧ ∀ s : LowenSierpinski, p s = a ⊔ (s.val ⊓ b) := by
  rw [isFuzzyOpen_lowenSierpinski_iff_mem_sierpinski, mem_sierpinski_iff]
  exact ⟨fun ⟨a, b, hab, hp⟩ ↦ ⟨a, b, hab, fun s ↦ hp s.val⟩,
    fun ⟨a, b, hab, hp⟩ ↦ ⟨a, b, hab, fun r ↦ hp (LowenSierpinski.of r)⟩⟩

/-- Uniqueness of coefficients in the unary Sugeno normal form: if `a ≤ b` and
`p r = a ⊔ (r ⊓ b)` for all `r : unitInterval`, then `a = p 0` and `b = p 1`. -/
theorem eq_apply_zero_and_apply_one_of_eq_sup_inf {p : unitInterval → unitInterval}
    {a b : unitInterval} (hab : a ≤ b) (hp : ∀ r : unitInterval, p r = a ⊔ (r ⊓ b)) :
    a = p 0 ∧ b = p 1 := by
  refine ⟨?_, ?_⟩
  · rw [hp 0, inf_of_le_left unitInterval.nonneg', sup_of_le_left unitInterval.nonneg']
  · rw [hp 1, inf_of_le_right unitInterval.le_one', sup_of_le_right hab]

/-- Canonical endpoint representation of unary fuzzy opens in `LowenSpace.sierpinski`: every
`p ∈ LowenSpace.sierpinski` satisfies `p 0 ≤ p 1` and `p r = p 0 ⊔ (r ⊓ p 1)`. -/
theorem eq_apply_zero_sup_inf_apply_one_of_mem_sierpinski {p : unitInterval → unitInterval}
    (hp : p ∈ LowenSpace.sierpinski) :
    p 0 ≤ p 1 ∧ ∀ r : unitInterval, p r = p 0 ⊔ (r ⊓ p 1) := by
  obtain ⟨a, b, hab, hpr⟩ := mem_sierpinski_iff.mp hp
  obtain ⟨rfl, rfl⟩ := eq_apply_zero_and_apply_one_of_eq_sup_inf hab hpr
  exact ⟨hab, hpr⟩

/-- Algebraic squaring `r ↦ r * r` on `unitInterval` does not belong to
`LowenSpace.sierpinski`. -/
theorem sq_not_mem_sierpinski :
    (fun r : unitInterval ↦ r * r) ∉ LowenSpace.sierpinski := by
  intro hsq
  obtain ⟨_, hpr⟩ := eq_apply_zero_sup_inf_apply_one_of_mem_sierpinski hsq
  let rHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := hpr rHalf
  simp only [mul_zero, mul_one, inf_of_le_left unitInterval.le_one',
    sup_of_le_right unitInterval.nonneg'] at hval
  have hreal : ((rHalf * rHalf : unitInterval) : ℝ) = (rHalf : ℝ) := congrArg Subtype.val hval
  change (1 / 2 : ℝ) * (1 / 2) = 1 / 2 at hreal
  norm_num at hreal

/-- Algebraic squaring `r ↦ r * r` on `unitInterval` is not Lowen continuous with respect to
`LowenSpace.sierpinski`. -/
theorem not_lowenContinuous_sq_sierpinski :
    ¬ @LowenContinuous unitInterval unitInterval
        LowenSpace.sierpinski LowenSpace.sierpinski (fun r ↦ r * r) :=
  fun h ↦ sq_not_mem_sierpinski
    ((@isFuzzyOpen_iff_lowenContinuous_sierpinski unitInterval LowenSpace.sierpinski
      (fun r ↦ r * r)).mpr h)

/-- Algebraic squaring `s ↦ s * s` on `LowenSierpinski` is not Lowen continuous. -/
theorem not_lowenContinuous_sq_lowenSierpinski :
    ¬ LowenContinuous (fun s : LowenSierpinski ↦ s * s) := by
  intro h
  have hsq : (fun r : unitInterval ↦ r * r) ∈ LowenSpace.sierpinski :=
    (@LowenContinuous.comp unitInterval LowenSierpinski LowenSierpinski
      LowenSpace.sierpinski instLowenSpaceLowenSierpinski instLowenSpaceLowenSierpinski
      (fun s ↦ s * s) LowenSierpinski.of h lowenContinuous_of_lowenSierpinski)
      isFuzzyOpen_val_lowenSierpinski
  exact sq_not_mem_sierpinski hsq

end SugenoPolynomials

/-! ### Classical Scott coreflection and non-topological nature of `LowenSpace.sierpinski` -/

section TopologicalModification

/-- Every strict upper ray `Set.Ioi t` (`t : unitInterval`) is open in the classical coreflection
`@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski`. -/
theorem isOpen_Ioi_toTopologicalSpace_sierpinski (t : unitInterval) :
    @IsOpen unitInterval (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski)
      (Set.Ioi t) := by
  rw [@LowenSpace.toTopologicalSpace_def unitInterval LowenSpace.sierpinski]
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨@FuzzyOpens.mk unitInterval LowenSpace.sierpinski id isFuzzyOpen_id_sierpinski, t, rfl⟩

/-- The underlying classical topology of `LowenSpace.sierpinski` is the upper-ray Scott topology
on `unitInterval`: a subset `U ⊆ unitInterval` is open if and only if `U = Set.univ` or
`U = Set.Ioi t` for some `t : unitInterval` (with `Set.Ioi 1 = ∅`). -/
theorem isOpen_toTopologicalSpace_sierpinski_iff {U : Set unitInterval} :
    @IsOpen unitInterval (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski) U ↔
      U = Set.univ ∨ ∃ t : unitInterval, U = Set.Ioi t := by
  let tScott : TopologicalSpace unitInterval :=
    { IsOpen := fun V ↦ V = Set.univ ∨ ∃ t : unitInterval, V = Set.Ioi t
      isOpen_univ := Or.inl rfl
      isOpen_inter := by
        rintro V₁ V₂ (rfl | ⟨t₁, rfl⟩) (rfl | ⟨t₂, rfl⟩)
        · exact Or.inl (Set.univ_inter Set.univ)
        · exact Or.inr ⟨t₂, Set.univ_inter _⟩
        · exact Or.inr ⟨t₁, Set.inter_univ _⟩
        · refine Or.inr ⟨t₁ ⊔ t₂, ?_⟩
          ext r
          simp only [Set.mem_inter_iff, Set.mem_Ioi, sup_lt_iff]
      isOpen_sUnion := by
        intro S hS
        by_cases huniv : Set.univ ∈ S
        · exact Or.inl (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv))
        · have hex : ∀ V : S, ∃ t : unitInterval, V.1 = Set.Ioi t := fun V ↦
            (hS V.1 V.2).resolve_left fun hV ↦ huniv (hV ▸ V.2)
          choose t ht using hex
          refine Or.inr ⟨⨅ V : S, t V, ?_⟩
          ext r
          simp only [Set.mem_sUnion, Set.mem_Ioi, iInf_lt_iff, Subtype.exists]
          refine ⟨fun ⟨V, hVS, hrV⟩ ↦ ⟨V, hVS, ?_⟩, fun ⟨V, hVS, htr⟩ ↦ ⟨V, hVS, ?_⟩⟩
          · have hV : V = Set.Ioi (t ⟨V, hVS⟩) := ht ⟨V, hVS⟩
            rwa [hV] at hrV
          · have hV : V = Set.Ioi (t ⟨V, hVS⟩) := ht ⟨V, hVS⟩
            rwa [hV] }
  have hEq : @LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski = tScott := by
    refine le_antisymm ?_ ?_
    · rintro V (rfl | ⟨t, rfl⟩)
      · exact @isOpen_univ unitInterval
          (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski)
      · exact isOpen_Ioi_toTopologicalSpace_sierpinski t
    · rw [@LowenSpace.toTopologicalSpace_def unitInterval LowenSpace.sierpinski,
        TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨⟨uval, hu_open⟩, t, rfl⟩
      obtain ⟨a, b, _, hu⟩ := mem_sierpinski_iff.mp hu_open
      by_cases hta : t < a
      · refine Or.inl (Set.eq_univ_iff_forall.mpr fun r ↦ ?_)
        change t < uval r
        rw [hu r]
        exact lt_of_lt_of_le hta le_sup_left
      · by_cases htb : t < b
        · refine Or.inr ⟨t, ?_⟩
          ext r
          change t < uval r ↔ t < r
          rw [hu r, lt_sup_iff, lt_inf_iff]
          exact ⟨fun h ↦ (h.resolve_left hta).1, fun htr ↦ Or.inr ⟨htr, htb⟩⟩
        · refine Or.inr ⟨1, ?_⟩
          ext r
          change t < uval r ↔ (1 : unitInterval) < r
          rw [hu r]
          have hle : a ⊔ (r ⊓ b) ≤ t :=
            sup_le (not_lt.mp hta) (le_trans inf_le_right (not_lt.mp htb))
          exact ⟨fun h ↦ absurd h (not_lt_of_ge hle),
            fun h ↦ absurd h (not_lt_of_ge unitInterval.le_one')⟩
  rw [hEq]
  rfl

/-- Algebraic squaring `r ↦ r * r` on `unitInterval` is lower semicontinuous with respect to the
underlying classical topology `@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski`.
-/
theorem lowerSemicontinuous_sq_toTopologicalSpace_sierpinski :
    @LowerSemicontinuous unitInterval unitInterval
      (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski) _
      (fun r ↦ r * r) := by
  let tS : TopologicalSpace unitInterval :=
    @LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski
  rw [@lowerSemicontinuous_iff_isOpen_preimage unitInterval unitInterval tS _]
  intro y
  have hpre : (fun r : unitInterval ↦ r * r) ⁻¹' Set.Ioi y =
      ⋃ (r₁ : unitInterval) (_ : y < r₁ * r₁), Set.Ioi r₁ := by
    ext r
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro hyr
      have hyr' : (y : ℝ) < (r : ℝ) * (r : ℝ) := hyr
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.2.1
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := r.2.1
      have hr1 : (r : ℝ) ≤ 1 := r.2.2
      let d : ℝ := (r : ℝ) * (r : ℝ) - (y : ℝ)
      have hd_pos : 0 < d := sub_pos.mpr hyr'
      have hx_mem : (r : ℝ) - d / 2 ∈ unitInterval :=
        ⟨by dsimp only [d]; nlinarith, by dsimp only [d]; linarith⟩
      let r₁ : unitInterval := ⟨(r : ℝ) - d / 2, hx_mem⟩
      refine ⟨r₁, ?_, ?_⟩
      · change (y : ℝ) < ((r : ℝ) - d / 2) * ((r : ℝ) - d / 2)
        have hid : ((r : ℝ) - d / 2) * ((r : ℝ) - d / 2) - (y : ℝ) =
            d * (1 - (r : ℝ)) + d * d / 4 := by
          dsimp only [d]
          ring
        nlinarith [hid, hd_pos]
      · change (r : ℝ) - d / 2 < (r : ℝ)
        linarith [hd_pos]
    · rintro ⟨r₁, hyr₁, hr₁r⟩
      exact lt_of_lt_of_le hyr₁ (mul_le_mul' hr₁r.le hr₁r.le)
  rw [hpre]
  exact @isOpen_iUnion unitInterval _ tS _ fun r₁ ↦
    @isOpen_iUnion unitInterval _ tS _ fun _ ↦ isOpen_Ioi_toTopologicalSpace_sierpinski r₁

/-- `LowenSpace.sierpinski` is strictly coarser than its topological modification
`@LowenSpace.inducedFromTop unitInterval (@LowenSpace.toTopologicalSpace unitInterval
LowenSpace.sierpinski)`, witnessing that the Lowen fuzzy Sierpiński space is not topologically
generated. -/
theorem sierpinski_lt_inducedFromTop_toTopologicalSpace :
    LowenSpace.sierpinski <
      @LowenSpace.inducedFromTop unitInterval
        (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski) := by
  refine lt_of_le_of_ne
    (@LowenSpace.le_inducedFromTop_toTopologicalSpace unitInterval LowenSpace.sierpinski)
    fun hEq ↦ sq_not_mem_sierpinski ?_
  rw [hEq]
  exact lowerSemicontinuous_sq_toTopologicalSpace_sierpinski

/-- `instLowenSpaceLowenSierpinski` is strictly coarser than the Lowen topology induced from its
underlying classical topology `LowenSpace.toTopologicalSpace LowenSierpinski`. -/
theorem lowenSierpinski_lt_inducedFromTop_toTopologicalSpace :
    instLowenSpaceLowenSierpinski <
      @LowenSpace.inducedFromTop LowenSierpinski
        (LowenSpace.toTopologicalSpace LowenSierpinski) := by
  refine lt_of_le_of_ne (LowenSpace.le_inducedFromTop_toTopologicalSpace LowenSierpinski)
    fun hEq ↦ sq_not_mem_sierpinski ?_
  have hcont : @Continuous LowenSierpinski unitInterval
      (LowenSpace.toTopologicalSpace LowenSierpinski)
      (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski)
      LowenSierpinski.val :=
    @LowenContinuous.continuous_toTopologicalSpace LowenSierpinski unitInterval
      instLowenSpaceLowenSierpinski LowenSpace.sierpinski LowenSierpinski.val
      lowenContinuous_val_lowenSierpinski
  have hlsc : @LowerSemicontinuous LowenSierpinski unitInterval
      (LowenSpace.toTopologicalSpace LowenSierpinski) _
      (fun s : LowenSierpinski ↦ s.val * s.val) := by
    rw [@lowerSemicontinuous_iff_isOpen_preimage LowenSierpinski unitInterval
      (LowenSpace.toTopologicalSpace LowenSierpinski) _]
    intro y
    exact @Continuous.isOpen_preimage LowenSierpinski unitInterval
      (LowenSpace.toTopologicalSpace LowenSierpinski)
      (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski)
      LowenSierpinski.val hcont ((fun r : unitInterval ↦ r * r) ⁻¹' Set.Ioi y)
      ((@lowerSemicontinuous_iff_isOpen_preimage unitInterval unitInterval
        (@LowenSpace.toTopologicalSpace unitInterval LowenSpace.sierpinski) _).mp
        lowerSemicontinuous_sq_toTopologicalSpace_sierpinski y)
  have hopen : LowenSpace.IsFuzzyOpen (fun s : LowenSierpinski ↦ s.val * s.val) := by
    change (fun s : LowenSierpinski ↦ s.val * s.val) ∈ instLowenSpaceLowenSierpinski
    rw [hEq]
    exact hlsc
  exact isFuzzyOpen_lowenSierpinski_iff_mem_sierpinski.mp hopen

/-- `LowenSierpinski` is not topologically generated: its canonical Lowen fuzzy topology does not
coincide with the lower-semicontinuous Lowen topology of its classical coreflection. -/
theorem instLowenSpaceLowenSierpinski_ne_inducedFromTop_toTopologicalSpace :
    instLowenSpaceLowenSierpinski ≠
      @LowenSpace.inducedFromTop LowenSierpinski
        (LowenSpace.toTopologicalSpace LowenSierpinski) :=
  lowenSierpinski_lt_inducedFromTop_toTopologicalSpace.ne

end TopologicalModification

end PaperLib.Topology
