module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Algebraic Representations, $T$-Linked Measure-Class Transfer, and Abelian Algebraic Triviality

Foundational measure-theoretic infrastructure for Bader–Furman algebraic representations of
nonsingular group actions, measure-class transfer along $T$-linked spaces, enlargement of the
linking subgroup, and abelian algebraic triviality under ergodic actions of codimension-$c$
subspaces of a real vector space.

## Main declarations

- `PaperLib.Dynamics.Homogeneous.IsNonsingularAction`,
  `PaperLib.Dynamics.Homogeneous.isNonsingularAction_def`,
  `PaperLib.Dynamics.Homogeneous.isNonsingularAction_iff`,
  `PaperLib.Dynamics.Homogeneous.IsNonsingularAction.quasiMeasurePreserving`,
  `PaperLib.Dynamics.Homogeneous.IsNonsingularAction.of_smulInvariantMeasure`,
  `PaperLib.Dynamics.Homogeneous.IsNonsingularAction.congr_measure`.
- `PaperLib.Dynamics.Homogeneous.AlgRep`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.ae_map_smul_left_right`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.const`, `PaperLib.Dynamics.Homogeneous.AlgRep.res`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.map`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.ofAbsolutelyContinuous`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.IsEssentialConst`,
  `PaperLib.Dynamics.Homogeneous.AlgRepHom`, `PaperLib.Dynamics.Homogeneous.AlgRepHom.id`,
  `PaperLib.Dynamics.Homogeneous.AlgRepHom.comp`,
  `PaperLib.Dynamics.Homogeneous.AlgRepHom.res`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial`.
- `PaperLib.Dynamics.Homogeneous.IsTLinked`, `PaperLib.Dynamics.Homogeneous.isTLinked_def`,
  `PaperLib.Dynamics.Homogeneous.isTLinked_iff`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.quasiMeasurePreserving`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.mono`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.ae_eq_transfer_unique`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.transfer`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.transferMap`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.exists_transfer_fun`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.exists_transfer`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.exists_transfer_unique`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.enlarge`,
  `PaperLib.Dynamics.Homogeneous.IsTLinked.transfer_res_ae_eq_transfer_enlarge`.
- `PaperLib.Dynamics.Homogeneous.IsNonsingularVAdd`,
  `PaperLib.Dynamics.Homogeneous.IsErgodicNonsingularVAdd`,
  `PaperLib.Dynamics.Homogeneous.IsErgodicNonsingularVAdd.of_ergodicVAdd`,
  `PaperLib.Dynamics.Homogeneous.IsErgodicNonsingularVAdd.of_submodule`,
  `PaperLib.Dynamics.Homogeneous.IsErgodicNonsingularVAdd.ae_eq_const_of_forall_vadd_ae_eq`,
  `PaperLib.Dynamics.Homogeneous.eq_zero_of_circle_character_equivariant_vadd`,
  `PaperLib.Dynamics.Homogeneous.eq_zero_of_codim_ergodic_circle_character_equivariant_vadd`,
  `PaperLib.Dynamics.Homogeneous.eq_one_and_ae_eq_const_of_hyperplane_ergodic`,
  `PaperLib.Dynamics.Homogeneous.eq_one_and_ae_eq_const_of_codim_ergodic`,
  `PaperLib.Dynamics.Homogeneous.eq_one_and_ae_eq_const_of_codim_ergodic_normed`.
- `PaperLib.Dynamics.Homogeneous.MeasEquivH`, `PaperLib.Dynamics.Homogeneous.AlgRep.twist`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.liftNormalizer`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial.liftNormalizer`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial.liftNormalizer_toFun`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial.liftNormalizer_equivHom_apply_mem`,
  `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial.liftNormalizer_unique`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise RightActions

namespace PaperLib.Dynamics.Homogeneous

/-! ### 1. Nonsingular actions and abstract algebraic representations -/

section NonsingularAction

/-- A left action of `G` on `(X, μ)` is nonsingular if every element `g : G` acts by a
quasi-measure-preserving map `x ↦ g • x` on `(X, μ)`. -/
def IsNonsingularAction (G : Type*) {X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ g : G, QuasiMeasurePreserving (fun x : X ↦ g • x) μ μ

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.IsNonsingularAction`. -/
lemma isNonsingularAction_def (G : Type*) {X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) :
    IsNonsingularAction G μ = ∀ g : G, QuasiMeasurePreserving (fun x : X ↦ g • x) μ μ := by
  rw [IsNonsingularAction]

/-- Characterization of `PaperLib.Dynamics.Homogeneous.IsNonsingularAction`. -/
lemma isNonsingularAction_iff (G : Type*) {X : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) :
    IsNonsingularAction G μ ↔ ∀ g : G, QuasiMeasurePreserving (fun x : X ↦ g • x) μ μ := Iff.rfl

/-- Extract the quasi-measure-preserving witness for an individual element. -/
theorem IsNonsingularAction.quasiMeasurePreserving {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} (h : IsNonsingularAction G μ) (g : G) :
    QuasiMeasurePreserving (fun x : X ↦ g • x) μ μ := h g

/-- Nonsingularity depends only on the equivalence class of the measure `μ`. -/
theorem IsNonsingularAction.congr_measure {G X : Type*} [SMul G X] [MeasurableSpace X]
    {μ ν : Measure X} (h : IsNonsingularAction G μ) (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    IsNonsingularAction G ν := fun g ↦ (h g).mono hνμ hμν

/-- Any measure-preserving measurable group action is nonsingular. -/
theorem IsNonsingularAction.of_smulInvariantMeasure (G : Type*) {X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] : IsNonsingularAction G μ :=
  fun g ↦ (measurePreserving_smul g μ).quasiMeasurePreserving

end NonsingularAction

section AlgRepDefs

/-- An abstract `S`-algebraic representation of a measured `(Γ, S)`-space `(X, μ)` into a target
`(H, I)`-space `V` for a representation `ρ : Γ →* H`, carrying commuting left `Γ`- and right
`S`-actions on `X` (`MulAction Sᵐᵒᵖ X`), left `H`- and right `I`-actions on `V`, a measurable map
`toFun : X → V`, and a homomorphism `equivHom : S →* I` with `μ`-a.e. equivariance. -/
structure AlgRep (Γ S H I X V : Type*)
    [Group Γ] [Group S] [Group H] [Group I]
    [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
    [MeasurableSpace X] [MeasurableSpace V] (μ : Measure X) (ρ : Γ →* H) where
  /-- Underlying measurable map `X → V`. -/
  toFun : X → V
  /-- Right equivariance homomorphism `S →* I`. -/
  equivHom : S →* I
  /-- Measurability of `toFun`. -/
  measurable_toFun : Measurable toFun
  /-- Left `Γ`-equivariance `μ`-almost everywhere. -/
  ae_map_smul_left : ∀ γ : Γ, ∀ᵐ x ∂μ, toFun (γ • x) = ρ γ • toFun x
  /-- Right `S`-equivariance `μ`-almost everywhere. -/
  ae_map_smul_right : ∀ s : S, ∀ᵐ x ∂μ, toFun (x <• s) = toFun x <• equivHom s

attribute [fun_prop] AlgRep.measurable_toFun

namespace AlgRep

variable {Γ S H I X V : Type*}
  [Group Γ] [Group S] [Group H] [Group I]
  [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
  [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} {ρ : Γ →* H}

instance : CoeFun (AlgRep Γ S H I X V μ ρ) (fun _ ↦ X → V) := ⟨AlgRep.toFun⟩

@[simp]
lemma coe_mk (toFun : X → V) (equivHom : S →* I) (hm : Measurable toFun)
    (hl : ∀ γ : Γ, ∀ᵐ x ∂μ, toFun (γ • x) = ρ γ • toFun x)
    (hr : ∀ s : S, ∀ᵐ x ∂μ, toFun (x <• s) = toFun x <• equivHom s) :
    ((⟨toFun, equivHom, hm, hl, hr⟩ : AlgRep Γ S H I X V μ ρ) : X → V) = toFun := rfl

/-- Combined left `Γ`- and right `S`-equivariance when `Sᵐᵒᵖ` acts nonsingularly on `(X, μ)`. -/
theorem ae_map_smul_left_right (φ : AlgRep Γ S H I X V μ ρ)
    (hS : IsNonsingularAction Sᵐᵒᵖ μ) (γ : Γ) (s : S) :
    ∀ᵐ x ∂μ, φ (γ • (x <• s)) = ρ γ • (φ x <• φ.equivHom s) := by
  have h1 : ∀ᵐ x ∂μ, φ (γ • (x <• s)) = ρ γ • φ (x <• s) :=
    (hS (MulOpposite.op s)).ae (φ.ae_map_smul_left γ)
  filter_upwards [h1, φ.ae_map_smul_right s] with x hx1 hx2
  rw [hx1, hx2]

/-- An algebraic representation is essentially constant if it agrees `μ`-a.e. with a constant. -/
def IsEssentialConst (φ : AlgRep Γ S H I X V μ ρ) : Prop :=
  ∃ c : V, (φ : X → V) =ᵐ[μ] Function.const X c

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.IsEssentialConst`. -/
lemma isEssentialConst_def (φ : AlgRep Γ S H I X V μ ρ) :
    φ.IsEssentialConst = ∃ c : V, (φ : X → V) =ᵐ[μ] Function.const X c := by rw [IsEssentialConst]

/-- Characterization of `PaperLib.Dynamics.Homogeneous.AlgRep.IsEssentialConst`. -/
lemma isEssentialConst_iff (φ : AlgRep Γ S H I X V μ ρ) :
    φ.IsEssentialConst ↔ ∃ c : V, (φ : X → V) =ᵐ[μ] Function.const X c := Iff.rfl

/-- Constant algebraic representation at a `ρ(Γ)`-fixed point `v₀ : V`, with trivial `equivHom`. -/
def const (v₀ : V) (hv₀ : ∀ γ : Γ, ρ γ • v₀ = v₀) : AlgRep Γ S H I X V μ ρ where
  toFun := Function.const X v₀
  equivHom := 1
  measurable_toFun := measurable_const
  ae_map_smul_left γ := Eventually.of_forall fun _ ↦ (hv₀ γ).symm
  ae_map_smul_right _ := Eventually.of_forall fun _ ↦ by
    change v₀ = MulOpposite.op (1 : I) • v₀; rw [MulOpposite.op_one, one_smul]

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.const`. -/
lemma const_def (v₀ : V) (hv₀ : ∀ γ : Γ, ρ γ • v₀ = v₀) :
    (const (S := S) (I := I) (X := X) (μ := μ) (ρ := ρ) v₀ hv₀).toFun =
      Function.const X v₀ := by rw [AlgRep.const]
@[simp, grind =] lemma const_apply (v₀ : V) (hv₀ : ∀ γ : Γ, ρ γ • v₀ = v₀) (x : X) :
    (const (S := S) (I := I) (X := X) (μ := μ) (ρ := ρ) v₀ hv₀) x = v₀ :=
  congrFun (const_def v₀ hv₀) x
@[simp, grind =] lemma const_equivHom (v₀ : V) (hv₀ : ∀ γ : Γ, ρ γ • v₀ = v₀) :
    (const (S := S) (I := I) (X := X) (μ := μ) (ρ := ρ) v₀ hv₀).equivHom = 1 := by
  rw [AlgRep.const]
/-- Every constant algebraic representation is essentially constant. -/
theorem isEssentialConst_const (v₀ : V) (hv₀ : ∀ γ : Γ, ρ γ • v₀ = v₀) :
    (const (S := S) (I := I) (X := X) (μ := μ) (ρ := ρ) v₀ hv₀).IsEssentialConst :=
  ⟨v₀, EventuallyEq.rfl⟩

section Res
variable {S' : Type*} [Group S'] [MulAction S'ᵐᵒᵖ X]
/-- Restriction of an `S`-algebraic representation along a homomorphism `f : S' →* S` intertwining
the right actions on `X`. -/
def res (φ : AlgRep Γ S H I X V μ ρ) (f : S' →* S)
    (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') : AlgRep Γ S' H I X V μ ρ where
  toFun := φ.toFun
  equivHom := φ.equivHom.comp f
  measurable_toFun := φ.measurable_toFun
  ae_map_smul_left := φ.ae_map_smul_left
  ae_map_smul_right s' := by
    filter_upwards [φ.ae_map_smul_right (f s')] with x hx
    simpa only [hf s' x, MonoidHom.comp_apply] using hx
/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.res`. -/
lemma res_def (φ : AlgRep Γ S H I X V μ ρ) (f : S' →* S)
    (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') : (φ.res f hf).toFun = φ.toFun := by rw [res]
@[simp, grind =] lemma res_apply (φ : AlgRep Γ S H I X V μ ρ) (f : S' →* S)
    (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') (x : X) : (φ.res f hf) x = φ x :=
  congrFun (res_def φ f hf) x
@[simp, grind =] lemma res_equivHom (φ : AlgRep Γ S H I X V μ ρ) (f : S' →* S)
    (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') :
    (φ.res f hf).equivHom = φ.equivHom.comp f := by
  rw [res]
end Res

section Map
variable {I' V' : Type*} [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V'] [MeasurableSpace V']
/-- Postcomposition along an `(H, S)`-equivariant measurable map `α : V → V'`. -/
def map (φ : AlgRep Γ S H I X V μ ρ) (α : V → V') (hαm : Measurable α) (τ' : S →* I')
    (hαH : ∀ (h : H) (v : V), α (h • v) = h • α v)
    (hαS : ∀ (s : S) (v : V), α (v <• φ.equivHom s) = α v <• τ' s) :
    AlgRep Γ S H I' X V' μ ρ where
  toFun := α ∘ φ.toFun
  equivHom := τ'
  measurable_toFun := hαm.comp φ.measurable_toFun
  ae_map_smul_left γ := by
    filter_upwards [φ.ae_map_smul_left γ] with x hx
    simp only [Function.comp_apply, hx, hαH]
  ae_map_smul_right s := by
    filter_upwards [φ.ae_map_smul_right s] with x hx
    simp only [Function.comp_apply, hx, hαS]
/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.map`. -/
lemma map_def (φ : AlgRep Γ S H I X V μ ρ) (α : V → V') (hαm : Measurable α) (τ' : S →* I')
    (hαH : ∀ (h : H) (v : V), α (h • v) = h • α v)
    (hαS : ∀ (s : S) (v : V), α (v <• φ.equivHom s) = α v <• τ' s) :
    (φ.map α hαm τ' hαH hαS).toFun = α ∘ φ.toFun := by rw [AlgRep.map]
@[simp, grind =] lemma map_apply (φ : AlgRep Γ S H I X V μ ρ) (α : V → V') (hαm : Measurable α)
    (τ' : S →* I') (hαH : ∀ (h : H) (v : V), α (h • v) = h • α v)
    (hαS : ∀ (s : S) (v : V), α (v <• φ.equivHom s) = α v <• τ' s) (x : X) :
    (φ.map α hαm τ' hαH hαS) x = α (φ x) :=
  congrFun (map_def φ α hαm τ' hαH hαS) x
@[simp, grind =] lemma map_equivHom (φ : AlgRep Γ S H I X V μ ρ) (α : V → V') (hαm : Measurable α)
    (τ' : S →* I') (hαH : ∀ (h : H) (v : V), α (h • v) = h • α v)
    (hαS : ∀ (s : S) (v : V), α (v <• φ.equivHom s) = α v <• τ' s) :
    (φ.map α hαm τ' hαH hαS).equivHom = τ' := by
  rw [AlgRep.map]
end Map

/-- Changing the measure to an absolutely continuous measure preserves algebraic representations. -/
def ofAbsolutelyContinuous (φ : AlgRep Γ S H I X V μ ρ) {ν : Measure X} (hνμ : ν ≪ μ) :
    AlgRep Γ S H I X V ν ρ where
  toFun := φ.toFun
  equivHom := φ.equivHom
  measurable_toFun := φ.measurable_toFun
  ae_map_smul_left γ := hνμ.ae_le (φ.ae_map_smul_left γ)
  ae_map_smul_right s := hνμ.ae_le (φ.ae_map_smul_right s)
/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.ofAbsolutelyContinuous`. -/
lemma ofAbsolutelyContinuous_def (φ : AlgRep Γ S H I X V μ ρ) {ν : Measure X} (hνμ : ν ≪ μ) :
    (φ.ofAbsolutelyContinuous hνμ).toFun = φ.toFun := by rw [ofAbsolutelyContinuous]
@[simp, grind =] lemma ofAbsolutelyContinuous_apply (φ : AlgRep Γ S H I X V μ ρ) {ν : Measure X}
    (hνμ : ν ≪ μ) (x : X) : (φ.ofAbsolutelyContinuous hνμ) x = φ x :=
  congrFun (ofAbsolutelyContinuous_def φ hνμ) x
@[simp, grind =] lemma ofAbsolutelyContinuous_equivHom (φ : AlgRep Γ S H I X V μ ρ)
    {ν : Measure X} (hνμ : ν ≪ μ) : (φ.ofAbsolutelyContinuous hνμ).equivHom = φ.equivHom := by
  rw [ofAbsolutelyContinuous]

end AlgRep

/-- A morphism between two `S`-algebraic representations `φ` and `ψ` on `(X, μ)` is an
`(H, S)`-equivariant measurable map `α : V → V'` such that `α ∘ φ = ψ` `μ`-almost everywhere. -/
@[ext]
structure AlgRepHom {Γ S H I I' X V V' : Type*}
    [Group Γ] [Group S] [Group H] [Group I] [Group I']
    [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
    [MulAction H V'] [MulAction I'ᵐᵒᵖ V']
    [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace V']
    {μ : Measure X} {ρ : Γ →* H}
    (φ : AlgRep Γ S H I X V μ ρ) (ψ : AlgRep Γ S H I' X V' μ ρ) where
  /-- Underlying measurable equivariant map `V → V'`. -/
  toFun : V → V'
  /-- Measurability of `toFun`. -/
  measurable_toFun : Measurable toFun
  /-- Left `H`-equivariance of `toFun`. -/
  map_smul_left : ∀ (h : H) (v : V), toFun (h • v) = h • toFun v
  /-- Intertwining of the right `S`-actions through `φ.equivHom` and `ψ.equivHom`. -/
  map_smul_right : ∀ (s : S) (v : V), toFun (v <• φ.equivHom s) = toFun v <• ψ.equivHom s
  /-- Almost everywhere commutation `toFun ∘ φ = ψ`. -/
  ae_comp : ∀ᵐ x ∂μ, toFun (φ x) = ψ x

attribute [fun_prop] AlgRepHom.measurable_toFun

namespace AlgRepHom

variable {Γ S H I I' I'' X V V' V'' : Type*}
  [Group Γ] [Group S] [Group H] [Group I] [Group I'] [Group I'']
  [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
  [MulAction H V'] [MulAction I'ᵐᵒᵖ V'] [MulAction H V''] [MulAction I''ᵐᵒᵖ V'']
  [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace V'] [MeasurableSpace V'']
  {μ : Measure X} {ρ : Γ →* H}
  {φ : AlgRep Γ S H I X V μ ρ} {ψ : AlgRep Γ S H I' X V' μ ρ} {θ : AlgRep Γ S H I'' X V'' μ ρ}

instance : CoeFun (AlgRepHom φ ψ) (fun _ ↦ V → V') := ⟨AlgRepHom.toFun⟩

@[simp]
lemma coe_mk (toFun : V → V') (hm : Measurable toFun)
    (hl : ∀ (h : H) (v : V), toFun (h • v) = h • toFun v)
    (hr : ∀ (s : S) (v : V), toFun (v <• φ.equivHom s) = toFun v <• ψ.equivHom s)
    (hc : ∀ᵐ x ∂μ, toFun (φ x) = ψ x) :
    ((⟨toFun, hm, hl, hr, hc⟩ : AlgRepHom φ ψ) : V → V') = toFun := rfl

/-- Identity morphism on an algebraic representation. -/
def id (φ : AlgRep Γ S H I X V μ ρ) : AlgRepHom φ φ where
  toFun := _root_.id
  measurable_toFun := measurable_id
  map_smul_left _ _ := rfl
  map_smul_right _ _ := rfl
  ae_comp := Eventually.of_forall fun _ ↦ rfl

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRepHom.id`. -/
lemma id_def (φ : AlgRep Γ S H I X V μ ρ) : (id φ).toFun = _root_.id := by rw [id]
@[simp, grind =] lemma id_apply (φ : AlgRep Γ S H I X V μ ρ) (v : V) : (id φ) v = v :=
  congrFun (id_def φ) v
/-- Composition of morphisms of algebraic representations. -/
def comp (β : AlgRepHom ψ θ) (α : AlgRepHom φ ψ) : AlgRepHom φ θ where
  toFun := β.toFun ∘ α.toFun
  measurable_toFun := β.measurable_toFun.comp α.measurable_toFun
  map_smul_left h v := by simp only [Function.comp_apply, α.map_smul_left, β.map_smul_left]
  map_smul_right s v := by simp only [Function.comp_apply, α.map_smul_right, β.map_smul_right]
  ae_comp := by
    filter_upwards [α.ae_comp, β.ae_comp] with x hα hβ
    simp only [Function.comp_apply, hα, hβ]
/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRepHom.comp`. -/
lemma comp_def (β : AlgRepHom ψ θ) (α : AlgRepHom φ ψ) :
    (β.comp α).toFun = β.toFun ∘ α.toFun := by rw [comp]
@[simp, grind =] lemma comp_apply (β : AlgRepHom ψ θ) (α : AlgRepHom φ ψ) (v : V) :
    (β.comp α) v = β (α v) :=
  congrFun (comp_def β α) v
@[simp] lemma comp_id (α : AlgRepHom φ ψ) : α.comp (id φ) = α := AlgRepHom.ext rfl
@[simp] lemma id_comp (α : AlgRepHom φ ψ) : (id ψ).comp α = α := AlgRepHom.ext rfl
lemma comp_assoc {I''' V''' : Type*} [Group I'''] [MulAction H V'''] [MulAction I'''ᵐᵒᵖ V''']
    [MeasurableSpace V'''] {ω : AlgRep Γ S H I''' X V''' μ ρ}
    (γ : AlgRepHom θ ω) (β : AlgRepHom ψ θ) (α : AlgRepHom φ ψ) :
    (γ.comp β).comp α = γ.comp (β.comp α) := AlgRepHom.ext rfl
/-- Restriction of a morphism of `S`-algebraic representations along `f : S' →* S`. -/
def res {S' : Type*} [Group S'] [MulAction S'ᵐᵒᵖ X]
    (α : AlgRepHom φ ψ) (f : S' →* S) (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') :
    AlgRepHom (φ.res f hf) (ψ.res f hf) where
  toFun := α.toFun
  measurable_toFun := α.measurable_toFun
  map_smul_left := α.map_smul_left
  map_smul_right s' v := α.map_smul_right (f s') v
  ae_comp := α.ae_comp
/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRepHom.res`. -/
lemma res_def {S' : Type*} [Group S'] [MulAction S'ᵐᵒᵖ X]
    (α : AlgRepHom φ ψ) (f : S' →* S) (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') :
    (α.res f hf).toFun = α.toFun := by rw [res]
@[simp, grind =] lemma res_apply {S' : Type*} [Group S'] [MulAction S'ᵐᵒᵖ X]
    (α : AlgRepHom φ ψ) (f : S' →* S) (hf : ∀ (s' : S') (x : X), x <• s' = x <• f s') (v : V) :
    (α.res f hf) v = α v :=
  congrFun (res_def α f hf) v

end AlgRepHom

section Initial

/-- An `S`-algebraic representation `φ₀` is initial relative to an admissible class `Adm` of
measurable `(H, I')`-target spaces in universe `u` if every target `(I', V')` satisfying
`Adm I' V'` receives a unique `AlgRepHom` from `φ₀`. -/
def AlgRep.IsInitial.{u} {Γ S H I X V : Type*}
    [Group Γ] [Group S] [Group H] [Group I]
    [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
    [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} {ρ : Γ →* H}
    (Adm : ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V']
      [MeasurableSpace V'], Prop)
    (φ₀ : AlgRep Γ S H I X V μ ρ) : Prop :=
  ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V'] [MeasurableSpace V'],
    Adm I' V' → ∀ (ψ : AlgRep Γ S H I' X V' μ ρ), Nonempty (Unique (AlgRepHom φ₀ ψ))

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial`. -/
lemma AlgRep.isInitial_def.{u} {Γ S H I X V : Type*}
    [Group Γ] [Group S] [Group H] [Group I]
    [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
    [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} {ρ : Γ →* H}
    (Adm : ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V']
      [MeasurableSpace V'], Prop)
    (φ₀ : AlgRep Γ S H I X V μ ρ) :
    φ₀.IsInitial.{u} Adm =
      ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V'] [MeasurableSpace V'],
        Adm I' V' → ∀ (ψ : AlgRep Γ S H I' X V' μ ρ), Nonempty (Unique (AlgRepHom φ₀ ψ)) := by
  rw [AlgRep.IsInitial]

/-- Characterization of `PaperLib.Dynamics.Homogeneous.AlgRep.IsInitial`. -/
lemma AlgRep.isInitial_iff.{u} {Γ S H I X V : Type*}
    [Group Γ] [Group S] [Group H] [Group I]
    [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
    [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} {ρ : Γ →* H}
    (Adm : ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V']
      [MeasurableSpace V'], Prop)
    (φ₀ : AlgRep Γ S H I X V μ ρ) :
    φ₀.IsInitial.{u} Adm ↔
      ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V'] [MeasurableSpace V'],
        Adm I' V' → ∀ (ψ : AlgRep Γ S H I' X V' μ ρ), Nonempty (Unique (AlgRepHom φ₀ ψ)) := Iff.rfl

end Initial

end AlgRepDefs

/-! ### 2. $T$-linked measure-class transfer and subgroup enlargement -/

section TLinked

private lemma right_smul_cancel {I V : Type*} [Group I] [MulAction Iᵐᵒᵖ V] {v₁ v₂ : V} {g : I}
    (h : v₁ <• g = v₂ <• g) : v₁ = v₂ := by
  have h1 := congrArg (fun v : V ↦ v <• g⁻¹) h
  simpa only [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one,
    one_smul] using h1

section IsTLinkedBasic
variable {Z T X : Type*} [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace X]

/-- Two measure spaces `(Z, η)` and `(X, μ)` are `$T$-linked` via an action map
`αT : Z × T → X` and a reference measure `mT` on `T` if `αT` is measurable and the pushforward
`(αT)_*(η ⊗ mT)` is absolutely continuous with respect to `μ`. -/
def IsTLinked (αT : Z × T → X) (η : Measure Z) (mT : Measure T) (μ : Measure X) : Prop :=
  Measurable αT ∧ Measure.map αT (η.prod mT) ≪ μ

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.IsTLinked`. -/
lemma isTLinked_def (αT : Z × T → X) (η : Measure Z) (mT : Measure T) (μ : Measure X) :
    IsTLinked αT η mT μ = (Measurable αT ∧ Measure.map αT (η.prod mT) ≪ μ) := by rw [IsTLinked]

/-- Characterization of `PaperLib.Dynamics.Homogeneous.IsTLinked`. -/
lemma isTLinked_iff (αT : Z × T → X) (η : Measure Z) (mT : Measure T) (μ : Measure X) :
    IsTLinked αT η mT μ ↔ Measurable αT ∧ Measure.map αT (η.prod mT) ≪ μ := Iff.rfl

/-- A `$T$-linked` action map is quasi-measure-preserving from `(Z × T, η ⊗ mT)` to `(X, μ)`. -/
theorem IsTLinked.quasiMeasurePreserving {αT : Z × T → X} {η : Measure Z} {mT : Measure T}
    {μ : Measure X} (h : IsTLinked αT η mT μ) :
    QuasiMeasurePreserving αT (η.prod mT) μ := ⟨h.1.aemeasurable, h.2⟩

/-- `$T$-linking` is monotone with respect to absolute continuity in `(η, mT, μ)`. -/
theorem IsTLinked.mono {αT : Z × T → X} {η η' : Measure Z} {mT mT' : Measure T}
    {μ μ' : Measure X} [SFinite mT]
    (h : IsTLinked αT η mT μ) (hη : η' ≪ η) (hmT : mT' ≪ mT) (hμ : μ ≪ μ') :
    IsTLinked αT η' mT' μ' :=
  ⟨h.1, ((hη.prod hmT).map h.1).trans (h.2.trans hμ)⟩

end IsTLinkedBasic

/-- **Uniqueness of `$T$-linked` transfer**: if `mT ≠ 0` and two functions `φ₀, ψ₀ : Z → V` both
satisfy `φ (αT (z, t)) = φ₀ z <• τ t` for `(η ⊗ mT)`-almost every `(z, t)`, then `φ₀ =ᵐ[η] ψ₀`. -/
theorem IsTLinked.ae_eq_transfer_unique {Z T X I V : Type*}
    [MeasurableSpace Z] [MeasurableSpace T] [Group I] [MulAction Iᵐᵒᵖ V]
    {η : Measure Z} {mT : Measure T} [SFinite mT] [NeZero mT]
    {αT : Z × T → X} {φ : X → V} {τ : T → I} {φ₀ ψ₀ : Z → V}
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (αT p) = φ₀ p.1 <• τ p.2)
    (hψ₀ : ∀ᵐ p ∂(η.prod mT), φ (αT p) = ψ₀ p.1 <• τ p.2) :
    φ₀ =ᵐ[η] ψ₀ := by
  have hprod : ∀ᵐ p ∂(η.prod mT), φ₀ p.1 = ψ₀ p.1 := by
    filter_upwards [hφ₀, hψ₀] with p hp1 hp2
    exact right_smul_cancel (hp1.symm.trans hp2)
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with z hz
  exact hz.exists.choose_spec

section Transfer

variable {Γ ST H I Z X V : Type*}
  [Group Γ] [Group ST] [Group H] [Group I]
  [MulAction Γ Z] [MulAction Γ X] [MulAction STᵐᵒᵖ X] [SMulCommClass Γ STᵐᵒᵖ X]
  [MulAction H V] [MulAction Iᵐᵒᵖ V] [SMulCommClass H Iᵐᵒᵖ V]
  [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace V]
  {S T : Subgroup ST} [MulAction Sᵐᵒᵖ Z] [MeasurableSpace T]
  {η : Measure Z} {mT : Measure T} [SFinite mT] [NeZero mT] {μ : Measure X} {ρ : Γ →* H}
  (ι : Z → X)
  (hlink : IsTLinked (fun p : Z × T ↦ ι p.1 <• (p.2 : ST)) η mT μ)
  (hΓZ : IsNonsingularAction Γ η) (hSZ : IsNonsingularAction Sᵐᵒᵖ η)
  (hSnorm : ∀ (s : S) (t : T), (s : ST) * (t : ST) * (s : ST)⁻¹ ∈ T)
  (hconj_qmp : ∀ s : S,
    QuasiMeasurePreserving (fun t : T ↦ (⟨(s : ST) * (t : ST) * (s : ST)⁻¹,
      hSnorm s t⟩ : T)) mT mT)
  (hιΓ : ∀ (γ : Γ) (z : Z), ι (γ • z) = γ • ι z)
  (hιS : ∀ (s : S) (z : Z), ι (z <• s) = ι z <• (s : ST))

/-- **Transfer of algebraic representations along `$T$-linked` spaces**:
given `S` normalizing `T` inside `ST`, nonsingular `(Γ, S)`-actions on `(Z, η)`, a `$T$-linked`
embedding `ι : Z → X`, and a measurable selector `φ₀ : Z → V` satisfying
`φ (ι z <• t) = φ₀ z <• τ t` for `(η ⊗ mT)`-a.e. `(z, t)`, `φ₀` is an `S`-algebraic representation
on `(Z, η)` with equivariance homomorphism `τ ∘ S.subtype`. -/
def IsTLinked.transfer (φ : AlgRep Γ ST H I X V μ ρ) (φ₀ : Z → V) (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST)) :
    AlgRep Γ S H I Z V η ρ where
  toFun := φ₀
  equivHom := φ.equivHom.comp S.subtype
  measurable_toFun := hφ₀m
  ae_map_smul_left γ := by
    have hqmpΓ : QuasiMeasurePreserving (fun p : Z × T ↦ (γ • p.1, p.2))
        (η.prod mT) (η.prod mT) := (hΓZ γ).prodMap (QuasiMeasurePreserving.id mT)
    have hshifted : ∀ᵐ p ∂(η.prod mT),
        φ (ι (γ • p.1) <• (p.2 : ST)) = φ₀ (γ • p.1) <• φ.equivHom (p.2 : ST) := hqmpΓ.ae hφ₀
    have hΓX : ∀ᵐ p ∂(η.prod mT),
        φ (γ • (ι p.1 <• (p.2 : ST))) = ρ γ • φ (ι p.1 <• (p.2 : ST)) :=
      hlink.quasiMeasurePreserving.ae (φ.ae_map_smul_left γ)
    have hprod : ∀ᵐ p ∂(η.prod mT), φ₀ (γ • p.1) = ρ γ • φ₀ p.1 := by
      filter_upwards [hshifted, hΓX, hφ₀] with p h1 h2 h3
      have hlhs : φ (ι (γ • p.1) <• (p.2 : ST)) = ρ γ • (φ₀ p.1 <• φ.equivHom (p.2 : ST)) := by
        rw [hιΓ, ← smul_comm γ (MulOpposite.op (p.2 : ST)) (ι p.1), h2, h3]
      have hcommV : ρ γ • (φ₀ p.1 <• φ.equivHom (p.2 : ST)) =
          (ρ γ • φ₀ p.1) <• φ.equivHom (p.2 : ST) :=
        smul_comm (ρ γ) (MulOpposite.op (φ.equivHom (p.2 : ST))) (φ₀ p.1)
      exact right_smul_cancel (h1.symm.trans (hlhs.trans hcommV))
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with z hz
    exact hz.exists.choose_spec
  ae_map_smul_right s := by
    let c : T → T := fun t ↦ ⟨(s : ST) * (t : ST) * (s : ST)⁻¹, hSnorm s t⟩
    have hqmpS : QuasiMeasurePreserving (fun p : Z × T ↦ (p.1 <• s, p.2))
        (η.prod mT) (η.prod mT) := (hSZ (MulOpposite.op s)).prodMap (QuasiMeasurePreserving.id mT)
    have hqmpC : QuasiMeasurePreserving (fun p : Z × T ↦ (p.1, c p.2))
        (η.prod mT) (η.prod mT) := (QuasiMeasurePreserving.id η).prodMap (hconj_qmp s)
    have hshifted : ∀ᵐ p ∂(η.prod mT),
        φ (ι (p.1 <• s) <• (p.2 : ST)) = φ₀ (p.1 <• s) <• φ.equivHom (p.2 : ST) := hqmpS.ae hφ₀
    have hconj_eq : ∀ᵐ p ∂(η.prod mT),
        φ (ι p.1 <• (c p.2 : ST)) = φ₀ p.1 <• φ.equivHom (c p.2 : ST) := hqmpC.ae hφ₀
    have hSX : ∀ᵐ p ∂(η.prod mT),
        φ ((ι p.1 <• (c p.2 : ST)) <• (s : ST)) =
          φ (ι p.1 <• (c p.2 : ST)) <• φ.equivHom (s : ST) :=
      (hlink.quasiMeasurePreserving.comp hqmpC).ae (φ.ae_map_smul_right (s : ST))
    have hprod : ∀ᵐ p ∂(η.prod mT), φ₀ (p.1 <• s) = φ₀ p.1 <• φ.equivHom (s : ST) := by
      filter_upwards [hshifted, hconj_eq, hSX] with p h1 h2 h3
      have hact : ι (p.1 <• s) <• (p.2 : ST) = (ι p.1 <• (c p.2 : ST)) <• (s : ST) := by
        rw [hιS, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
        congr 2
        change (s : ST) * (p.2 : ST) = ((s : ST) * (p.2 : ST) * (s : ST)⁻¹) * (s : ST)
        rw [inv_mul_cancel_right]
      have htau : φ.equivHom (c p.2 : ST) * φ.equivHom (s : ST) =
          φ.equivHom (s : ST) * φ.equivHom (p.2 : ST) := by
        rw [← map_mul, ← map_mul]
        congr 1
        change ((s : ST) * (p.2 : ST) * (s : ST)⁻¹) * (s : ST) = (s : ST) * (p.2 : ST)
        rw [inv_mul_cancel_right]
      have heq : φ₀ (p.1 <• s) <• φ.equivHom (p.2 : ST) =
          (φ₀ p.1 <• φ.equivHom (s : ST)) <• φ.equivHom (p.2 : ST) := by
        calc
          φ₀ (p.1 <• s) <• φ.equivHom (p.2 : ST)
              = φ (ι (p.1 <• s) <• (p.2 : ST)) := h1.symm
          _ = φ ((ι p.1 <• (c p.2 : ST)) <• (s : ST)) := by rw [hact]
          _ = φ (ι p.1 <• (c p.2 : ST)) <• φ.equivHom (s : ST) := h3
          _ = (φ₀ p.1 <• φ.equivHom (c p.2 : ST)) <• φ.equivHom (s : ST) := by rw [h2]
          _ = φ₀ p.1 <• (φ.equivHom (c p.2 : ST) * φ.equivHom (s : ST)) := by
              rw [← mul_smul, ← MulOpposite.op_mul]
          _ = φ₀ p.1 <• (φ.equivHom (s : ST) * φ.equivHom (p.2 : ST)) := by rw [htau]
          _ = (φ₀ p.1 <• φ.equivHom (s : ST)) <• φ.equivHom (p.2 : ST) := by
              rw [← mul_smul, ← MulOpposite.op_mul]
      exact right_smul_cancel heq
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with z hz
    exact hz.exists.choose_spec

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.IsTLinked.transfer`. -/
lemma IsTLinked.transfer_def (φ : AlgRep Γ ST H I X V μ ρ) (φ₀ : Z → V) (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST)) :
    (hlink.transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ φ₀ hφ₀m hφ₀).toFun = φ₀ := by
  rw [IsTLinked.transfer]

@[simp, grind =]
lemma IsTLinked.transfer_apply (φ : AlgRep Γ ST H I X V μ ρ) (φ₀ : Z → V) (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST)) (z : Z) :
    (hlink.transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ φ₀ hφ₀m hφ₀) z = φ₀ z :=
  congrFun (hlink.transfer_def ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ φ₀ hφ₀m hφ₀) z

@[simp, grind =]
lemma IsTLinked.transfer_equivHom (φ : AlgRep Γ ST H I X V μ ρ) (φ₀ : Z → V)
    (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST)) :
    (hlink.transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ φ₀ hφ₀m hφ₀).equivHom =
      φ.equivHom.comp S.subtype := by
  rw [IsTLinked.transfer]

section TransferMap
variable {I' V' : Type*} [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V']
  [SMulCommClass H I'ᵐᵒᵖ V'] [MeasurableSpace V']
  {φ : AlgRep Γ ST H I X V μ ρ} {ψ : AlgRep Γ ST H I' X V' μ ρ}

/-- **Functoriality of `$T$-linked` transfer on morphisms**: a morphism `α : AlgRepHom φ ψ` on
`(X, μ)` induces a morphism between the transferred `S`-algebraic representations on `(Z, η)` with
the same underlying equivariant map `α`. -/
def IsTLinked.transferMap (α : AlgRepHom φ ψ) {φ₀ : Z → V} (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST))
    {ψ₀ : Z → V'} (hψ₀m : Measurable ψ₀)
    (hψ₀ : ∀ᵐ p ∂(η.prod mT), ψ (ι p.1 <• (p.2 : ST)) = ψ₀ p.1 <• ψ.equivHom (p.2 : ST)) :
    AlgRepHom
      (hlink.transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ φ₀ hφ₀m hφ₀)
      (hlink.transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS ψ ψ₀ hψ₀m hψ₀) where
  toFun := α.toFun
  measurable_toFun := α.measurable_toFun
  map_smul_left := α.map_smul_left
  map_smul_right s v := α.map_smul_right (s : ST) v
  ae_comp := by
    have hcomp : ∀ᵐ p ∂(η.prod mT),
        α (φ (ι p.1 <• (p.2 : ST))) = ψ (ι p.1 <• (p.2 : ST)) :=
      hlink.quasiMeasurePreserving.ae α.ae_comp
    have hαφ₀ : ∀ᵐ p ∂(η.prod mT),
        ψ (ι p.1 <• (p.2 : ST)) = (α ∘ φ₀) p.1 <• ψ.equivHom (p.2 : ST) := by
      filter_upwards [hcomp, hφ₀] with p hc hp
      rw [← hc, hp, Function.comp_apply, α.map_smul_right (p.2 : ST)]
    exact IsTLinked.ae_eq_transfer_unique (τ := fun t : T ↦ ψ.equivHom (t : ST)) hαφ₀ hψ₀

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.IsTLinked.transferMap`. -/
lemma IsTLinked.transferMap_def (α : AlgRepHom φ ψ) {φ₀ : Z → V} (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST))
    {ψ₀ : Z → V'} (hψ₀m : Measurable ψ₀)
    (hψ₀ : ∀ᵐ p ∂(η.prod mT), ψ (ι p.1 <• (p.2 : ST)) = ψ₀ p.1 <• ψ.equivHom (p.2 : ST)) :
    (hlink.transferMap ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS α hφ₀m hφ₀ hψ₀m hψ₀).toFun =
      α.toFun := by rw [IsTLinked.transferMap]

@[simp, grind =]
lemma IsTLinked.transferMap_apply (α : AlgRepHom φ ψ) {φ₀ : Z → V} (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = φ₀ p.1 <• φ.equivHom (p.2 : ST))
    {ψ₀ : Z → V'} (hψ₀m : Measurable ψ₀)
    (hψ₀ : ∀ᵐ p ∂(η.prod mT), ψ (ι p.1 <• (p.2 : ST)) = ψ₀ p.1 <• ψ.equivHom (p.2 : ST))
    (v : V) :
    (hlink.transferMap ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS α hφ₀m hφ₀ hψ₀m hψ₀) v =
      α v :=
  congrFun (hlink.transferMap_def ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS α hφ₀m hφ₀ hψ₀m hψ₀) v

end TransferMap
end Transfer

section ExistsTransfer

/-- **Existence of a measurable `$T$-linked` transfer function**:
if `(Z, η)` and `(X, μ)` are `$T$-linked` via `(z, t) ↦ ι z <• t` with `η` and `mT` `s`-finite,
`mT ≠ 0` left-invariant on `T`, `[MeasurableEq V]`, jointly measurable right `I`-action on `V`, and
`φ : X → V` is measurable and right `T`-equivariant `μ`-a.e. along a measurable homomorphism
`τ : T →* I`, then there exists a measurable map `φ₀ : Z → V` such that
`φ (ι z <• t) = φ₀ z <• τ t` for `(η ⊗ mT)`-almost every `(z, t)`. -/
theorem IsTLinked.exists_transfer_fun {Z T X I V : Type*}
    [Group T] [Group I] [MulAction Tᵐᵒᵖ X] [MulAction Iᵐᵒᵖ V]
    [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSpace V]
    [MeasurableMul₂ T] [MeasurableInv I] [MeasurableSMul₂ Iᵐᵒᵖ V] [MeasurableEq V]
    {η : Measure Z} {mT : Measure T} {μ : Measure X}
    [SFinite η] [SFinite mT] [NeZero mT] [mT.IsMulLeftInvariant]
    {ι : Z → X} (hlink : IsTLinked (fun p : Z × T ↦ ι p.1 <• p.2) η mT μ)
    {φ : X → V} (hφ : Measurable φ) {τ : T →* I} (hτ : Measurable τ)
    (hφ_equiv : ∀ t : T, ∀ᵐ x ∂μ, φ (x <• t) = φ x <• τ t) :
    ∃ φ₀ : Z → V, Measurable φ₀ ∧
      ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• p.2) = φ₀ p.1 <• τ p.2 := by
  let f : Z × T → V := fun p ↦ φ (ι p.1 <• p.2) <• (τ p.2)⁻¹
  have hf_meas : Measurable f :=
    (measurable_mul_op.comp ((hτ.comp measurable_snd).inv)).smul (hφ.comp hlink.1)
  have hm_mul : MeasurableSet {q : (Z × T) × T | f (q.1.1, q.1.2 * q.2) = f q.1} := by
    have hlhs : Measurable (fun q : (Z × T) × T ↦ f (q.1.1, q.1.2 * q.2)) :=
      hf_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.mul measurable_snd))
    exact measurableSet_eq_fun hlhs (hf_meas.comp measurable_fst)
  have hae_swapped : ∀ᵐ t' ∂mT, ∀ᵐ p ∂(η.prod mT), f (p.1, p.2 * t') = f p := by
    refine Eventually.of_forall fun t' ↦ ?_
    have hstep : ∀ᵐ p ∂(η.prod mT),
        φ ((ι p.1 <• p.2) <• t') = φ (ι p.1 <• p.2) <• τ t' :=
      hlink.quasiMeasurePreserving.ae (hφ_equiv t')
    filter_upwards [hstep] with p hp
    have hact : ι p.1 <• (p.2 * t') = (ι p.1 <• p.2) <• t' := by
      rw [← mul_smul, ← MulOpposite.op_mul]
    change φ (ι p.1 <• (p.2 * t')) <• (τ (p.2 * t'))⁻¹ = φ (ι p.1 <• p.2) <• (τ p.2)⁻¹
    rw [hact, hp, map_mul, mul_inv_rev, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel_left]
  have hae_p_t' : ∀ᵐ p ∂(η.prod mT), ∀ᵐ t' ∂mT, f (p.1, p.2 * t') = f p :=
    (Measure.ae_ae_comm (μ := η.prod mT) (ν := mT) hm_mul).mpr hae_swapped
  have hm_eq : MeasurableSet {q : (Z × T) × T | f (q.1.1, q.2) = f q.1} :=
    measurableSet_eq_fun (hf_meas.comp (measurable_fst.fst.prodMk measurable_snd))
      (hf_meas.comp measurable_fst)
  have hae_p_s : ∀ᵐ p ∂(η.prod mT), ∀ᵐ s ∂mT, f (p.1, s) = f p := by
    filter_upwards [hae_p_t'] with p hp
    have hshifted := (measurePreserving_mul_left mT p.2⁻¹).quasiMeasurePreserving.ae hp
    filter_upwards [hshifted] with s hs
    simpa only [mul_inv_cancel_left] using hs
  have hae_prod_eq : ∀ᵐ q ∂((η.prod mT).prod mT), f (q.1.1, q.2) = f q.1 :=
    (Measure.ae_prod_iff_ae_ae hm_eq).mpr hae_p_s
  have hae_z_ts : ∀ᵐ z ∂η, ∀ᵐ t ∂mT, ∀ᵐ s ∂mT, f (z, s) = f (z, t) := by
    have hmeas_zts : MeasurableSet {r : Z × (T × T) | f (r.1, r.2.2) = f (r.1, r.2.1)} :=
      measurableSet_eq_fun (hf_meas.comp (measurable_fst.prodMk measurable_snd.snd))
        (hf_meas.comp (measurable_fst.prodMk measurable_snd.fst))
    have hassoc : ∀ᵐ r ∂(η.prod (mT.prod mT)), f (r.1, r.2.2) = f (r.1, r.2.1) := by
      have hmp := MeasureTheory.measurePreserving_prodAssoc η mT mT
      exact hmp.symm.quasiMeasurePreserving.ae hae_prod_eq
    filter_upwards [(Measure.ae_prod_iff_ae_ae hmeas_zts).mp hassoc] with z hz
    have hmeas_ts : MeasurableSet {u : T × T | f (z, u.2) = f (z, u.1)} :=
      measurableSet_eq_fun (hf_meas.comp (measurable_const.prodMk measurable_snd))
        (hf_meas.comp (measurable_const.prodMk measurable_fst))
    exact (Measure.ae_prod_iff_ae_ae hmeas_ts).mp hz
  have hm_slice : MeasurableSet {p : Z × T | ∀ᵐ s ∂mT, f (p.1, s) = f p} := by
    let D : Set ((Z × T) × T) := {q : (Z × T) × T | f (q.1.1, q.2) = f q.1}ᶜ
    have hDm : MeasurableSet D := hm_eq.compl
    have hmeas_int : Measurable (fun p : Z × T ↦ ∫⁻ s, D.indicator (1 : (Z × T) × T → ℝ≥0∞)
        (p, s) ∂mT) :=
      (measurable_const.indicator hDm).lintegral_prod_right'
    have hset : {p : Z × T | ∀ᵐ s ∂mT, f (p.1, s) = f p} =
        (fun p : Z × T ↦ ∫⁻ s, D.indicator (1 : (Z × T) × T → ℝ≥0∞) (p, s) ∂mT) ⁻¹' {0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      have hslice_meas : Measurable (fun s : T ↦ D.indicator (1 : (Z × T) × T → ℝ≥0∞) (p, s)) :=
        (measurable_const.indicator hDm).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_eq_zero_iff hslice_meas]
      constructor
      · intro hp
        filter_upwards [hp] with s hs
        simp [D, hs]
      · intro hp
        filter_upwards [hp] with s hs
        by_contra hne
        simp [D, hne] at hs
    rw [hset]
    exact hmeas_int (measurableSet_singleton 0)
  have hae_t_zs : ∀ᵐ t ∂mT, ∀ᵐ z ∂η, ∀ᵐ s ∂mT, f (z, s) = f (z, t) :=
    (Measure.ae_ae_comm (μ := η) (ν := mT) hm_slice).mp hae_z_ts
  obtain ⟨t₀, ht₀⟩ := hae_t_zs.exists
  let φ₀ : Z → V := fun z ↦ f (z, t₀)
  have hφ₀m : Measurable φ₀ := hf_meas.comp (measurable_id.prodMk measurable_const)
  refine ⟨φ₀, hφ₀m, ?_⟩
  have hmeas_rel : MeasurableSet {p : Z × T | φ (ι p.1 <• p.2) = φ₀ p.1 <• τ p.2} :=
    measurableSet_eq_fun (hφ.comp hlink.1)
      ((measurable_mul_op.comp (hτ.comp measurable_snd)).smul (hφ₀m.comp measurable_fst))
  rw [Measure.ae_prod_iff_ae_ae hmeas_rel]
  filter_upwards [ht₀] with z hz
  filter_upwards [hz] with s hs
  have hmul := congrArg (fun v : V ↦ v <• τ s) hs
  simpa only [f, φ₀, ← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel,
    MulOpposite.op_one, one_smul] using hmul

/-- **Existence of `$T$-linked` transfer of algebraic representations**:
under the hypotheses of `IsTLinked.transfer` together with left-invariance of `mT` on `T`,
`SFinite η`, `[MeasurableMul₂ T]`, `[MeasurableInv I]`, `[MeasurableSMul₂ Iᵐᵒᵖ V]`,
`[MeasurableEq V]`, and measurability of `φ.equivHom` on `T`, every `ST`-algebraic representation
`φ` on `(X, μ)` admits a transferred `S`-algebraic representation `ψ` on `(Z, η)` satisfying
`ψ.equivHom = φ.equivHom.comp S.subtype` and
`φ (ι z <• t) = ψ z <• φ.equivHom t` for `(η ⊗ mT)`-almost every `(z, t)`. -/
theorem IsTLinked.exists_transfer {Γ ST H I Z X V : Type*}
    [Group Γ] [Group ST] [Group H] [Group I]
    [MulAction Γ Z] [MulAction Γ X] [MulAction STᵐᵒᵖ X] [SMulCommClass Γ STᵐᵒᵖ X]
    [MulAction H V] [MulAction Iᵐᵒᵖ V] [SMulCommClass H Iᵐᵒᵖ V]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace V]
    {S T : Subgroup ST} [MulAction Sᵐᵒᵖ Z] [MeasurableSpace T]
    [MeasurableMul₂ T] [MeasurableInv I] [MeasurableSMul₂ Iᵐᵒᵖ V] [MeasurableEq V]
    {η : Measure Z} {mT : Measure T} [SFinite η] [SFinite mT] [NeZero mT] [mT.IsMulLeftInvariant]
    {μ : Measure X} {ρ : Γ →* H}
    (ι : Z → X)
    (hlink : IsTLinked (fun p : Z × T ↦ ι p.1 <• (p.2 : ST)) η mT μ)
    (hΓZ : IsNonsingularAction Γ η) (hSZ : IsNonsingularAction Sᵐᵒᵖ η)
    (hSnorm : ∀ (s : S) (t : T), (s : ST) * (t : ST) * (s : ST)⁻¹ ∈ T)
    (hconj_qmp : ∀ s : S,
      QuasiMeasurePreserving (fun t : T ↦ (⟨(s : ST) * (t : ST) * (s : ST)⁻¹,
        hSnorm s t⟩ : T)) mT mT)
    (hιΓ : ∀ (γ : Γ) (z : Z), ι (γ • z) = γ • ι z)
    (hιS : ∀ (s : S) (z : Z), ι (z <• s) = ι z <• (s : ST))
    (φ : AlgRep Γ ST H I X V μ ρ)
    (hτT : Measurable (φ.equivHom.comp T.subtype)) :
    ∃ ψ : AlgRep Γ S H I Z V η ρ,
      ψ.equivHom = φ.equivHom.comp S.subtype ∧
        ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = ψ p.1 <• φ.equivHom (p.2 : ST) := by
  let subOp : Tᵐᵒᵖ →* STᵐᵒᵖ :=
    { toFun := fun t ↦ MulOpposite.op (t.unop : ST)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let : MulAction Tᵐᵒᵖ X := MulAction.compHom X subOp
  obtain ⟨φ₀, hφ₀m, hφ₀⟩ :=
    IsTLinked.exists_transfer_fun (T := T) (I := I) (X := X) (V := V) (η := η) (mT := mT)
      (μ := μ) (ι := ι) hlink φ.measurable_toFun hτT (fun t ↦ φ.ae_map_smul_right (t : ST))
  refine ⟨hlink.transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ φ₀ hφ₀m hφ₀, rfl, hφ₀⟩

/-- **Existence and `η`-a.e. uniqueness of `$T$-linked` transfer**:
under the hypotheses of `IsTLinked.exists_transfer`, there exists a transferred `S`-algebraic
representation `ψ` on `(Z, η)` satisfying the transfer identity, and any other measurable map
`ψ₀ : Z → V` satisfying the same identity agrees with `ψ` `η`-almost everywhere. -/
theorem IsTLinked.exists_transfer_unique {Γ ST H I Z X V : Type*}
    [Group Γ] [Group ST] [Group H] [Group I]
    [MulAction Γ Z] [MulAction Γ X] [MulAction STᵐᵒᵖ X] [SMulCommClass Γ STᵐᵒᵖ X]
    [MulAction H V] [MulAction Iᵐᵒᵖ V] [SMulCommClass H Iᵐᵒᵖ V]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace V]
    {S T : Subgroup ST} [MulAction Sᵐᵒᵖ Z] [MeasurableSpace T]
    [MeasurableMul₂ T] [MeasurableInv I] [MeasurableSMul₂ Iᵐᵒᵖ V] [MeasurableEq V]
    {η : Measure Z} {mT : Measure T} [SFinite η] [SFinite mT] [NeZero mT] [mT.IsMulLeftInvariant]
    {μ : Measure X} {ρ : Γ →* H}
    (ι : Z → X)
    (hlink : IsTLinked (fun p : Z × T ↦ ι p.1 <• (p.2 : ST)) η mT μ)
    (hΓZ : IsNonsingularAction Γ η) (hSZ : IsNonsingularAction Sᵐᵒᵖ η)
    (hSnorm : ∀ (s : S) (t : T), (s : ST) * (t : ST) * (s : ST)⁻¹ ∈ T)
    (hconj_qmp : ∀ s : S,
      QuasiMeasurePreserving (fun t : T ↦ (⟨(s : ST) * (t : ST) * (s : ST)⁻¹,
        hSnorm s t⟩ : T)) mT mT)
    (hιΓ : ∀ (γ : Γ) (z : Z), ι (γ • z) = γ • ι z)
    (hιS : ∀ (s : S) (z : Z), ι (z <• s) = ι z <• (s : ST))
    (φ : AlgRep Γ ST H I X V μ ρ)
    (hτT : Measurable (φ.equivHom.comp T.subtype)) :
    ∃ ψ : AlgRep Γ S H I Z V η ρ,
      ψ.equivHom = φ.equivHom.comp S.subtype ∧
        (∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = ψ p.1 <• φ.equivHom (p.2 : ST)) ∧
        ∀ ψ₀ : Z → V,
          (∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (p.2 : ST)) = ψ₀ p.1 <• φ.equivHom (p.2 : ST)) →
            (ψ : Z → V) =ᵐ[η] ψ₀ := by
  obtain ⟨ψ, hhom, hψ⟩ :=
    hlink.exists_transfer ι hΓZ hSZ hSnorm hconj_qmp hιΓ hιS φ hτT
  exact ⟨ψ, hhom, hψ, fun _ hψ₀ ↦
    IsTLinked.ae_eq_transfer_unique (τ := fun t : T ↦ φ.equivHom (t : ST)) hψ hψ₀⟩

end ExistsTransfer

/-- **Enlargement of the linking subgroup**: if `(Z, η)` and `(X, μ)` are `$T$-linked`, and
`j : T →* T'` is a measurable homomorphism into a larger group `T'` acting nonsingularly on
`(X, μ)` with a left `T'`-invariant `SFinite` measure `mT'`, then `(Z, η)` and `(X, μ)` are
`T'`-linked. -/
theorem IsTLinked.enlarge {Z T T' X : Type*}
    [Group T] [Group T'] [MulAction T'ᵐᵒᵖ X]
    [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace T'] [MeasurableSpace X]
    [MeasurableMul₂ T']
    {η : Measure Z} {mT : Measure T} {mT' : Measure T'} {μ : Measure X}
    [SFinite η] [SFinite mT] [NeZero mT] [SFinite mT'] [mT'.IsMulLeftInvariant]
    (ι : Z → X) (j : T →* T') (hj : Measurable j)
    (hlink : IsTLinked (fun p : Z × T ↦ ι p.1 <• j p.2) η mT μ)
    (hαT' : Measurable (fun p : Z × T' ↦ ι p.1 <• p.2))
    (hT' : IsNonsingularAction T'ᵐᵒᵖ μ) :
    IsTLinked (fun p : Z × T' ↦ ι p.1 <• p.2) η mT' μ := by
  refine ⟨hαT', Measure.AbsolutelyContinuous.mk fun E hE hμE ↦ ?_⟩
  rw [Measure.map_apply hαT' hE]
  have hpre : MeasurableSet ((fun p : Z × T' ↦ ι p.1 <• p.2) ⁻¹' E) := hαT' hE
  rw [Measure.prod_apply hpre]
  have hmeas_act : Measurable (fun q : (Z × T) × T' ↦ ι q.1.1 <• (j q.1.2 * q.2)) :=
    hαT'.comp (measurable_fst.fst.prodMk ((hj.comp measurable_fst.snd).mul measurable_snd))
  have hm3 : MeasurableSet {q : (Z × T) × T' | ι q.1.1 <• (j q.1.2 * q.2) ∉ E} :=
    (hmeas_act hE).compl
  have hnull_swapped : ∀ᵐ g ∂mT', ∀ᵐ p ∂(η.prod mT), ι p.1 <• (j p.2 * g) ∉ E := by
    refine Eventually.of_forall fun g ↦ ?_
    have hEg : μ ((fun x : X ↦ x <• g) ⁻¹' E) = 0 := (hT' (MulOpposite.op g)).preimage_null hμE
    have hnull_p : (η.prod mT) ((fun p : Z × T ↦ ι p.1 <• j p.2) ⁻¹'
        ((fun x : X ↦ x <• g) ⁻¹' E)) = 0 := hlink.quasiMeasurePreserving.preimage_null hEg
    rw [ae_iff]
    refine measure_mono_null ?_ hnull_p
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hp ⊢
    simpa only [← mul_smul, ← MulOpposite.op_mul] using hp
  have hnull_p_g : ∀ᵐ p ∂(η.prod mT), ∀ᵐ g ∂mT', ι p.1 <• (j p.2 * g) ∉ E :=
    (Measure.ae_ae_comm (μ := η.prod mT) (ν := mT') hm3).mpr hnull_swapped
  have hnull_z : ∀ᵐ z ∂η, mT' (Prod.mk z ⁻¹' ((fun p : Z × T' ↦ ι p.1 <• p.2) ⁻¹' E)) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hnull_p_g] with z hz
    obtain ⟨t, ht⟩ := hz.exists
    have hmul0 : mT' ((fun g : T' ↦ j t * g) ⁻¹'
        (Prod.mk z ⁻¹' ((fun p : Z × T' ↦ ι p.1 <• p.2) ⁻¹' E))) = 0 := by
      have hset : ((fun g : T' ↦ j t * g) ⁻¹'
          (Prod.mk z ⁻¹' ((fun p : Z × T' ↦ ι p.1 <• p.2) ⁻¹' E))) =
          {a : T' | ¬ ι z <• (j t * a) ∉ E} := by ext a; simp
      rw [hset]; exact ae_iff.mp ht
    rwa [measure_preimage_mul mT' (j t)] at hmul0
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).mpr hnull_z

/-- **Compatibility of `$T$-linked` transfer under subgroup enlargement**:
if `j : T →* T'` is measurable with left-invariant `mT'`, `φ` is a measurable `T'`-equivariant map
whose restriction transfers to `φ₀` along `T` and to `φ₀'` along `T'`, and `[MeasurableEq V]`, then
`φ₀ =ᵐ[η] φ₀'`. -/
theorem IsTLinked.transfer_res_ae_eq_transfer_enlarge {Z T T' X I V : Type*}
    [Group T] [Group T'] [Group I] [MulAction T'ᵐᵒᵖ X] [MulAction Iᵐᵒᵖ V]
    [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace T'] [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSpace V] [MeasurableMul₂ T'] [MeasurableSMul₂ Iᵐᵒᵖ V]
    [MeasurableEq V]
    {η : Measure Z} {mT : Measure T} {mT' : Measure T'} {μ : Measure X}
    [SFinite η] [SFinite mT] [NeZero mT] [SFinite mT'] [NeZero mT'] [mT'.IsMulLeftInvariant]
    (ι : Z → X) (j : T →* T') (hj : Measurable j)
    (hlink : IsTLinked (fun p : Z × T ↦ ι p.1 <• j p.2) η mT μ)
    (hαT' : Measurable (fun p : Z × T' ↦ ι p.1 <• p.2))
    {φ : X → V} (hφ : Measurable φ) {τ : T' →* I} (hτ : Measurable τ)
    (hφ_equiv : ∀ g : T', ∀ᵐ x ∂μ, φ (x <• g) = φ x <• τ g)
    {φ₀ φ₀' : Z → V} (hφ₀m : Measurable φ₀)
    (hφ₀ : ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• j p.2) = φ₀ p.1 <• τ (j p.2))
    (hφ₀' : ∀ᵐ p ∂(η.prod mT'), φ (ι p.1 <• p.2) = φ₀' p.1 <• τ p.2) :
    φ₀ =ᵐ[η] φ₀' := by
  have hmeas_lhs : Measurable (fun q : (Z × T) × T' ↦ φ (ι q.1.1 <• (j q.1.2 * q.2))) :=
    hφ.comp <| hαT'.comp <|
      measurable_fst.fst.prodMk ((hj.comp measurable_fst.snd).mul measurable_snd)
  have hmeas_rhs : Measurable (fun q : (Z × T) × T' ↦ φ₀ q.1.1 <• τ (j q.1.2 * q.2)) :=
    (measurable_mul_op.comp (hτ.comp ((hj.comp measurable_fst.snd).mul measurable_snd))).smul
      (hφ₀m.comp measurable_fst.fst)
  have hm3 : MeasurableSet
      {q : (Z × T) × T' | φ (ι q.1.1 <• (j q.1.2 * q.2)) = φ₀ q.1.1 <• τ (j q.1.2 * q.2)} :=
    measurableSet_eq_fun hmeas_lhs hmeas_rhs
  have hae_swapped :
      ∀ᵐ g ∂mT', ∀ᵐ p ∂(η.prod mT), φ (ι p.1 <• (j p.2 * g)) = φ₀ p.1 <• τ (j p.2 * g) := by
    refine Eventually.of_forall fun g ↦ ?_
    have hstep : ∀ᵐ p ∂(η.prod mT),
        φ ((ι p.1 <• j p.2) <• g) = φ (ι p.1 <• j p.2) <• τ g :=
      hlink.quasiMeasurePreserving.ae (hφ_equiv g)
    filter_upwards [hstep, hφ₀] with p hp1 hp2
    have hact : ι p.1 <• (j p.2 * g) = (ι p.1 <• j p.2) <• g := by
      rw [← mul_smul, ← MulOpposite.op_mul]
    rw [hact, hp1, hp2, map_mul, ← mul_smul, ← MulOpposite.op_mul]
  have hae_p_g :
      ∀ᵐ p ∂(η.prod mT), ∀ᵐ g ∂mT', φ (ι p.1 <• (j p.2 * g)) = φ₀ p.1 <• τ (j p.2 * g) :=
    (Measure.ae_ae_comm (μ := η.prod mT) (ν := mT') hm3).mpr hae_swapped
  have hmeas_eq2 : MeasurableSet {p : Z × T' | φ (ι p.1 <• p.2) = φ₀ p.1 <• τ p.2} := by
    have hr2 : Measurable (fun p : Z × T' ↦ φ₀ p.1 <• τ p.2) :=
      (measurable_mul_op.comp (hτ.comp measurable_snd)).smul (hφ₀m.comp measurable_fst)
    exact measurableSet_eq_fun (hφ.comp hαT') hr2
  have hφ₀_enlarged : ∀ᵐ p ∂(η.prod mT'), φ (ι p.1 <• p.2) = φ₀ p.1 <• τ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hmeas_eq2]
    filter_upwards [Measure.ae_ae_of_ae_prod hae_p_g] with z hz
    obtain ⟨t, ht⟩ := hz.exists
    have hshifted := (measurePreserving_mul_left mT' (j t)⁻¹).quasiMeasurePreserving.ae ht
    filter_upwards [hshifted] with g hg
    simpa only [mul_inv_cancel_left] using hg
  exact IsTLinked.ae_eq_transfer_unique (τ := fun g : T' ↦ τ g) hφ₀_enlarged hφ₀'

end TLinked

/-! ### 3. Abelian algebraic triviality under ergodic codimension-$c$ actions -/

section AbelianTriviality

/-- A measurable additive action of `E` on `(Y, μ)` is nonsingular if every translation
`y ↦ v +ᵥ y` is quasi-measure-preserving on `(Y, μ)`. -/
def IsNonsingularVAdd (E : Type*) {Y : Type*} [VAdd E Y] [MeasurableSpace Y]
    (μ : Measure Y) : Prop :=
  ∀ v : E, QuasiMeasurePreserving (fun y : Y ↦ v +ᵥ y) μ μ

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.IsNonsingularVAdd`. -/
lemma isNonsingularVAdd_def (E : Type*) {Y : Type*} [VAdd E Y] [MeasurableSpace Y]
    (μ : Measure Y) :
    IsNonsingularVAdd E μ = ∀ v : E, QuasiMeasurePreserving (fun y : Y ↦ v +ᵥ y) μ μ := by
  rw [IsNonsingularVAdd]

/-- Characterization of `PaperLib.Dynamics.Homogeneous.IsNonsingularVAdd`. -/
lemma isNonsingularVAdd_iff (E : Type*) {Y : Type*} [VAdd E Y] [MeasurableSpace Y]
    (μ : Measure Y) :
    IsNonsingularVAdd E μ ↔ ∀ v : E, QuasiMeasurePreserving (fun y : Y ↦ v +ᵥ y) μ μ := Iff.rfl

/-- Nonsingular ergodicity of an additive action of `E` on `(Y, μ)`: every translation is
quasi-measure-preserving and every measurable `E`-almost-invariant set is either `μ`-null or
`μ`-conull. -/
def IsErgodicNonsingularVAdd (E : Type*) {Y : Type*} [VAdd E Y] [MeasurableSpace Y]
    (μ : Measure Y) : Prop :=
  IsNonsingularVAdd E μ ∧
    ∀ ⦃s : Set Y⦄, MeasurableSet s →
      (∀ v : E, (fun y : Y ↦ v +ᵥ y) ⁻¹' s =ᵐ[μ] s) → EventuallyEmptyOrUniv s (ae μ)

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.IsErgodicNonsingularVAdd`. -/
lemma isErgodicNonsingularVAdd_def (E : Type*) {Y : Type*} [VAdd E Y] [MeasurableSpace Y]
    (μ : Measure Y) :
    IsErgodicNonsingularVAdd E μ =
      (IsNonsingularVAdd E μ ∧
        ∀ ⦃s : Set Y⦄, MeasurableSet s →
          (∀ v : E, (fun y : Y ↦ v +ᵥ y) ⁻¹' s =ᵐ[μ] s) → EventuallyEmptyOrUniv s (ae μ)) := by
  rw [IsErgodicNonsingularVAdd]

/-- Characterization of `PaperLib.Dynamics.Homogeneous.IsErgodicNonsingularVAdd`. -/
lemma isErgodicNonsingularVAdd_iff (E : Type*) {Y : Type*} [VAdd E Y] [MeasurableSpace Y]
    (μ : Measure Y) :
    IsErgodicNonsingularVAdd E μ ↔
      IsNonsingularVAdd E μ ∧
        ∀ ⦃s : Set Y⦄, MeasurableSet s →
          (∀ v : E, (fun y : Y ↦ v +ᵥ y) ⁻¹' s =ᵐ[μ] s) → EventuallyEmptyOrUniv s (ae μ) := Iff.rfl

/-- Every measure-preserving ergodic additive action (`ErgodicVAdd`) is nonsingularly ergodic. -/
theorem IsErgodicNonsingularVAdd.of_ergodicVAdd (E : Type*) {Y : Type*} [AddGroup E]
    [AddAction E Y] [MeasurableSpace Y] [MeasurableConstVAdd E Y] (μ : Measure Y)
    [ErgodicVAdd E Y μ] : IsErgodicNonsingularVAdd E μ :=
  ⟨fun v ↦ (measurePreserving_vadd v μ).quasiMeasurePreserving,
    fun _ hs hinv ↦ ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hs hinv⟩

/-- Monotonicity of nonsingular ergodicity under passing to a larger linear space. -/
theorem IsErgodicNonsingularVAdd.of_submodule {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [VAdd E Y] [MeasurableSpace Y] {μ : Measure Y}
    (hE : IsNonsingularVAdd E μ) {W : Submodule ℝ E} (hW : IsErgodicNonsingularVAdd W μ) :
    IsErgodicNonsingularVAdd E μ :=
  ⟨hE, fun _ hs hinv ↦ hW.2 hs fun w ↦ hinv (w : E)⟩

/-- Any measurable map `g : Y → Z` into a nonempty countably separated measurable space that is
`μ`-a.e. invariant under a nonsingularly ergodic action of `E` is `μ`-a.e. constant. -/
theorem IsErgodicNonsingularVAdd.ae_eq_const_of_forall_vadd_ae_eq {E Y Z : Type*} [VAdd E Y]
    [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Z] [MeasurableSpace.CountablySeparated Z]
    {μ : Measure Y} (herg : IsErgodicNonsingularVAdd E μ) {g : Y → Z} (hg : Measurable g)
    (hinv : ∀ v : E, ∀ᵐ y ∂μ, g (v +ᵥ y) = g y) :
    ∃ c : Z, g =ᵐ[μ] Function.const Y c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have hpre : ∀ v : E, (fun y : Y ↦ v +ᵥ y) ⁻¹' (g ⁻¹' U) =ᵐ[μ] g ⁻¹' U := fun v ↦
    ((hinv v).mono fun y hy ↦ by simp only [Set.mem_preimage, hy]).set_eq
  exact eventuallyEmptyOrUniv_iff.mp (herg.2 (hg hU) hpre)

private lemma exists_submodule_le_ker_finrank_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Module.Finite ℝ E] {c : ℕ} (hc1 : 1 ≤ c) (hcd : c ≤ Module.finrank ℝ E)
    {α : E →L[ℝ] ℝ} (hα : α ≠ 0) :
    ∃ W : Submodule ℝ E, W ≤ LinearMap.ker α.toLinearMap ∧
      Module.finrank ℝ W = Module.finrank ℝ E - c := by
  classical
  let K : Submodule ℝ E := LinearMap.ker α.toLinearMap
  have hker_dim : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have hsurj : LinearMap.range α.toLinearMap = ⊤ := by
      rw [Submodule.eq_top_iff']; intro r
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, α v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hα (ContinuousLinearMap.ext hall)
      exact ⟨(r / α v₀) • v₀, by simp [smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker α.toLinearMap
    rw [hsurj, finrank_top, Module.finrank_self] at hrn
    change 1 + Module.finrank ℝ K = Module.finrank ℝ E at hrn; omega
  have hle : Module.finrank ℝ E - c ≤ Module.finrank ℝ K := by omega
  let b := Module.finBasis ℝ K
  let k := Module.finrank ℝ E - c
  let f : Fin k → K := fun j ↦ b ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
  have hfinj : Function.Injective (fun j : Fin k ↦ (⟨j.val, lt_of_lt_of_le j.isLt hle⟩ :
      Fin (Module.finrank ℝ K))) := fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hli : LinearIndependent ℝ f := b.linearIndependent.comp _ hfinj
  let W₀ : Submodule ℝ K := Submodule.span ℝ (Set.range f)
  have hW₀_dim : Module.finrank ℝ W₀ = k := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W₀.map K.subtype, Submodule.map_subtype_le K W₀, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, hW₀_dim]

section VectorSpaceTriviality

variable {E Y Q : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [VAdd E Y] [MeasurableSpace Y] {μ : Measure Y} [NeZero μ]
  [Group Q] [MeasurableSpace Q]

/-- **Hyperplane ergodicity forces triviality of real-linear circle characters**:
if every hyperplane `ker α` of a nonzero continuous linear functional `α : E →L[ℝ] ℝ` acts
nonsingularly ergodically on `(Y, μ)`, and `φ : Y → Q` is a measurable equivariant map for
`τ : E → Q` such that `χ (τ v) = Circle.exp (α v)` for a measurable character `χ : Q →* Circle`,
then `α = 0`. -/
theorem eq_zero_of_circle_character_equivariant_vadd (hE : IsNonsingularVAdd E μ)
    (hker : ∀ α : E →L[ℝ] ℝ, α ≠ 0 → IsErgodicNonsingularVAdd (LinearMap.ker α.toLinearMap) μ)
    {φ : Y → Q} (hφ : Measurable φ) {τ : E → Q}
    (hequiv : ∀ v : E, ∀ᵐ y ∂μ, φ (v +ᵥ y) = τ v * φ y)
    {χ : Q →* Circle} (hχ : Measurable χ) {α : E →L[ℝ] ℝ}
    (hα : ∀ v : E, χ (τ v) = Circle.exp (α v)) : α = 0 := by
  by_contra hne
  have herg := hker α hne
  have hinv : ∀ v : LinearMap.ker α.toLinearMap,
      ∀ᵐ y ∂μ, χ (φ ((v : E) +ᵥ y)) = χ (φ y) := fun v ↦ by
    filter_upwards [hequiv (v : E)] with y hy
    rw [hy, map_mul, hα (v : E)]
    have hv0 : α (v : E) = 0 := v.2
    rw [hv0, Circle.exp_zero, one_mul]
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_forall_vadd_ae_eq (hχ.comp hφ) hinv
  have hexp_one : ∀ v : E, Circle.exp (α v) = 1 := fun v ↦ by
    have hshift : ∀ᵐ y ∂μ, χ (φ (v +ᵥ y)) = c := (hE v).ae hc
    have hmul : ∀ᵐ y ∂μ, Circle.exp (α v) * c = c := by
      filter_upwards [hequiv v, hc, hshift] with y hy1 hy2 hy3
      have hy2' : χ (φ y) = c := hy2
      calc
        Circle.exp (α v) * c = χ (τ v) * χ (φ y) := by rw [hα v, hy2']
        _ = χ (τ v * φ y) := (map_mul χ _ _).symm
        _ = χ (φ (v +ᵥ y)) := by rw [hy1]
        _ = c := hy3
    obtain ⟨y, hy⟩ := hmul.exists
    exact mul_right_cancel (hy.trans (one_mul c).symm)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, α v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
  have hpi : Circle.exp Real.pi = 1 := by
    have h := hexp_one ((Real.pi / α v₀) • v₀)
    rwa [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀] at h
  exact Circle.exp_pi_ne_one hpi

/-- **Codimension-$c$ ergodicity forces triviality of real-linear circle characters**:
if `E` is finite-dimensional over `ℝ` with `1 ≤ c ≤ finrank ℝ E` and every codimension-`c` linear
subspace `W ≤ E` acts nonsingularly ergodically on `(Y, μ)`, then every continuous linear
functional `α : E →L[ℝ] ℝ` factoring `χ ∘ τ` must vanish. -/
theorem eq_zero_of_codim_ergodic_circle_character_equivariant_vadd [Module.Finite ℝ E]
    {c : ℕ} (hc1 : 1 ≤ c) (hcd : c ≤ Module.finrank ℝ E) (hE : IsNonsingularVAdd E μ)
    (hcodim : ∀ W : Submodule ℝ E, Module.finrank ℝ W = Module.finrank ℝ E - c →
      IsErgodicNonsingularVAdd W μ)
    {φ : Y → Q} (hφ : Measurable φ) {τ : E → Q}
    (hequiv : ∀ v : E, ∀ᵐ y ∂μ, φ (v +ᵥ y) = τ v * φ y)
    {χ : Q →* Circle} (hχ : Measurable χ) {α : E →L[ℝ] ℝ}
    (hα : ∀ v : E, χ (τ v) = Circle.exp (α v)) : α = 0 := by
  refine eq_zero_of_circle_character_equivariant_vadd hE (fun β hβ ↦ ?_) hφ hequiv hχ hα
  obtain ⟨W, hWle, hWdim⟩ := exists_submodule_le_ker_finrank_eq hc1 hcd hβ
  have hWerg := hcodim W hWdim
  exact ⟨fun v ↦ hE (v : E), fun _ hs hinv ↦ hWerg.2 hs fun w ↦ hinv ⟨(w : E), hWle w.2⟩⟩

/-- **Abelian algebraic triviality under hyperplane ergodicity**:
if every hyperplane `ker α` of a nonzero continuous linear functional `α : E →L[ℝ] ℝ` acts
nonsingularly ergodically on `(Y, μ)` (with `E` having a nonzero continuous linear functional),
characters `Q →* Circle` separate points of `Q` and factor on `τ` through `Circle.exp ∘ α`, and
`Q` is countably separated, then `τ = 1` and `φ` is `μ`-almost everywhere constant. -/
theorem eq_one_and_ae_eq_const_of_hyperplane_ergodic [MeasurableSpace.CountablySeparated Q]
    (hE : IsNonsingularVAdd E μ) (hdual : ∃ α : E →L[ℝ] ℝ, α ≠ 0)
    (hker : ∀ α : E →L[ℝ] ℝ, α ≠ 0 → IsErgodicNonsingularVAdd (LinearMap.ker α.toLinearMap) μ)
    {φ : Y → Q} (hφ : Measurable φ) {τ : E → Q}
    (hequiv : ∀ v : E, ∀ᵐ y ∂μ, φ (v +ᵥ y) = τ v * φ y)
    (hsep : ∀ q : Q, q ≠ 1 → ∃ (χ : Q →* Circle), Measurable χ ∧
      (∃ α : E →L[ℝ] ℝ, ∀ v : E, χ (τ v) = Circle.exp (α v)) ∧ χ q ≠ 1) :
    (∀ v : E, τ v = 1) ∧ ∃ c : Q, φ =ᵐ[μ] Function.const Y c := by
  have hτ1 : ∀ v : E, τ v = 1 := fun v ↦ by
    by_contra hne
    obtain ⟨χ, hχm, ⟨α, hα⟩, hχne⟩ := hsep (τ v) hne
    have hα0 : α = 0 := eq_zero_of_circle_character_equivariant_vadd hE hker hφ hequiv hχm hα
    have h1 : χ (τ v) = 1 := by rw [hα v, hα0, zero_apply, Circle.exp_zero]
    exact hχne h1
  obtain ⟨α₀, hα₀⟩ := hdual
  have hergE : IsErgodicNonsingularVAdd E μ :=
    IsErgodicNonsingularVAdd.of_submodule hE (hker α₀ hα₀)
  have hinv : ∀ v : E, ∀ᵐ y ∂μ, φ (v +ᵥ y) = φ y := fun v ↦ by
    filter_upwards [hequiv v] with y hy; rw [hy, hτ1 v, one_mul]
  exact ⟨hτ1, hergE.ae_eq_const_of_forall_vadd_ae_eq hφ hinv⟩

/-- **Abelian algebraic triviality under codimension-$c$ ergodicity**:
if `E` is finite-dimensional over `ℝ` with `1 ≤ c ≤ finrank ℝ E`, every codimension-`c` linear
subspace acts nonsingularly ergodically on `(Y, μ)`, and circle characters separate points of `Q`
while factoring on `τ` through `Circle.exp ∘ α`, then `τ = 1` and `φ` is `μ`-almost everywhere
constant. -/
theorem eq_one_and_ae_eq_const_of_codim_ergodic [Module.Finite ℝ E]
    [MeasurableSpace.CountablySeparated Q]
    {c : ℕ} (hc1 : 1 ≤ c) (hcd : c ≤ Module.finrank ℝ E)
    (hE : IsNonsingularVAdd E μ) (hdual : ∃ α : E →L[ℝ] ℝ, α ≠ 0)
    (hcodim : ∀ W : Submodule ℝ E, Module.finrank ℝ W = Module.finrank ℝ E - c →
      IsErgodicNonsingularVAdd W μ)
    {φ : Y → Q} (hφ : Measurable φ) {τ : E → Q}
    (hequiv : ∀ v : E, ∀ᵐ y ∂μ, φ (v +ᵥ y) = τ v * φ y)
    (hsep : ∀ q : Q, q ≠ 1 → ∃ (χ : Q →* Circle), Measurable χ ∧
      (∃ α : E →L[ℝ] ℝ, ∀ v : E, χ (τ v) = Circle.exp (α v)) ∧ χ q ≠ 1) :
    (∀ v : E, τ v = 1) ∧ ∃ c₀ : Q, φ =ᵐ[μ] Function.const Y c₀ := by
  refine eq_one_and_ae_eq_const_of_hyperplane_ergodic hE hdual (fun β hβ ↦ ?_) hφ hequiv hsep
  obtain ⟨W, hWle, hWdim⟩ := exists_submodule_le_ker_finrank_eq hc1 hcd hβ
  have hWerg := hcodim W hWdim
  exact ⟨fun v ↦ hE (v : E), fun _ hs hinv ↦ hWerg.2 hs fun w ↦ hinv ⟨(w : E), hWle w.2⟩⟩

end VectorSpaceTriviality

/-- **Abelian algebraic triviality under codimension-$c$ ergodicity on a normed space**:
specializing `eq_one_and_ae_eq_const_of_codim_ergodic` to a finite-dimensional real normed space
`E`, the hypothesis `1 ≤ c ≤ finrank ℝ E` automatically yields a nonzero continuous linear
functional via Hahn–Banach (`exists_dual_vector`), so `τ = 1` and `φ` is `μ`-almost everywhere
constant without requiring an explicit dual-vector hypothesis. -/
theorem eq_one_and_ae_eq_const_of_codim_ergodic_normed {E Y Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [VAdd E Y] [MeasurableSpace Y] {μ : Measure Y} [NeZero μ]
    [Group Q] [MeasurableSpace Q] [MeasurableSpace.CountablySeparated Q]
    {c : ℕ} (hc1 : 1 ≤ c) (hcd : c ≤ Module.finrank ℝ E)
    (hE : IsNonsingularVAdd E μ)
    (hcodim : ∀ W : Submodule ℝ E, Module.finrank ℝ W = Module.finrank ℝ E - c →
      IsErgodicNonsingularVAdd W μ)
    {φ : Y → Q} (hφ : Measurable φ) {τ : E → Q}
    (hequiv : ∀ v : E, ∀ᵐ y ∂μ, φ (v +ᵥ y) = τ v * φ y)
    (hsep : ∀ q : Q, q ≠ 1 → ∃ (χ : Q →* Circle), Measurable χ ∧
      (∃ α : E →L[ℝ] ℝ, ∀ v : E, χ (τ v) = Circle.exp (α v)) ∧ χ q ≠ 1) :
    (∀ v : E, τ v = 1) ∧ ∃ c₀ : Q, φ =ᵐ[μ] Function.const Y c₀ := by
  have hpos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le
    Nat.zero_lt_one hc1)) hcd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, hgnorm, _⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  have hdual : ∃ α : E →L[ℝ] ℝ, α ≠ 0 :=
    ⟨g, fun h ↦ by simp [h] at hgnorm⟩
  exact eq_one_and_ae_eq_const_of_codim_ergodic hc1 hcd hE hdual hcodim hφ hequiv hsep

end AbelianTriviality

/-! ### 4. Normalizer lifting of initial algebraic representations -/

section MeasEquivHSection

/-- The group of measurable left-`H`-equivariant bijections `V ≃ V` with measurable inverses,
equipped with right-action multiplication `(e₁ * e₂) v = e₂ (e₁ v)`. Living in the same universe
as `V`, it serves as the canonical target automorphism group when lifting an initial algebraic
representation to a normalizing subgroup. -/
structure MeasEquivH (H V : Type*) [Group H] [MulAction H V] [MeasurableSpace V] where
  /-- Underlying bijection `V ≃ V`. -/
  toEquiv : V ≃ V
  /-- Measurability of the forward map. -/
  measurable_toFun : Measurable toEquiv
  /-- Measurability of the inverse map. -/
  measurable_invFun : Measurable toEquiv.symm
  /-- Left `H`-equivariance of `toEquiv`. -/
  map_smul' : ∀ (h : H) (v : V), toEquiv (h • v) = h • toEquiv v

attribute [fun_prop] MeasEquivH.measurable_toFun MeasEquivH.measurable_invFun

namespace MeasEquivH

variable {H V : Type*} [Group H] [MulAction H V] [MeasurableSpace V]

instance : CoeFun (MeasEquivH H V) (fun _ ↦ V → V) := ⟨fun e ↦ e.toEquiv⟩

@[ext] theorem ext {e₁ e₂ : MeasEquivH H V} (h : ∀ v : V, e₁ v = e₂ v) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact Equiv.ext h

@[simp] lemma coe_mk (e : V ≃ V) (hm : Measurable e) (hmi : Measurable e.symm)
    (hH : ∀ (h : H) (v : V), e (h • v) = h • e v) :
    ((⟨e, hm, hmi, hH⟩ : MeasEquivH H V) : V → V) = e := rfl

@[simp, grind =] lemma map_smul (e : MeasEquivH H V) (h : H) (v : V) : e (h • v) = h • e v :=
  e.map_smul' h v

/-- Right-action group structure on `MeasEquivH H V`, where `(e₁ * e₂) v = e₂ (e₁ v)`. -/
instance : Group (MeasEquivH H V) where
  one := ⟨Equiv.refl V, measurable_id, measurable_id, fun _ _ ↦ rfl⟩
  mul e₁ e₂ :=
    ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.measurable_toFun.comp e₁.measurable_toFun,
      e₁.measurable_invFun.comp e₂.measurable_invFun, fun h v ↦ by
        change e₂ (e₁ (h • v)) = h • e₂ (e₁ v); rw [e₁.map_smul', e₂.map_smul']⟩
  inv e :=
    ⟨e.toEquiv.symm, e.measurable_invFun, e.measurable_toFun, fun h v ↦ by
      apply e.toEquiv.injective; rw [e.map_smul']
      exact (e.toEquiv.apply_symm_apply (h • v)).trans
        (congrArg (h • ·) (e.toEquiv.apply_symm_apply v).symm)⟩
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := ext fun v ↦ e.toEquiv.apply_symm_apply v

/-- Definitional expansion of multiplication in `MeasEquivH H V`. -/
lemma mul_def (e₁ e₂ : MeasEquivH H V) : (e₁ * e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl
/-- Definitional expansion of inversion in `MeasEquivH H V`. -/
lemma inv_def (e : MeasEquivH H V) : e⁻¹.toEquiv = e.toEquiv.symm := rfl
@[simp, grind =] lemma one_apply (v : V) : (1 : MeasEquivH H V) v = v := rfl
@[simp, grind =] lemma mul_apply (e₁ e₂ : MeasEquivH H V) (v : V) : (e₁ * e₂) v = e₂ (e₁ v) := rfl
@[simp, grind =] lemma inv_apply (e : MeasEquivH H V) (v : V) : e⁻¹ v = e.toEquiv.symm v := rfl

/-- Canonical right action of `MeasEquivH H V` on `V` via `v <• e = e v`. -/
instance : MulAction (MeasEquivH H V)ᵐᵒᵖ V where
  smul e v := (MulOpposite.unop e) v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Definitional expansion of the right action of `MeasEquivH H V` on `V`. -/
lemma smul_def (e : (MeasEquivH H V)ᵐᵒᵖ) (v : V) : e • v = (MulOpposite.unop e) v := rfl
@[simp, grind =] lemma op_smul_eq_apply (e : MeasEquivH H V) (v : V) : v <• e = e v := rfl

/-- The left `H`-action and canonical right `MeasEquivH H V`-action on `V` commute. -/
instance : SMulCommClass H (MeasEquivH H V)ᵐᵒᵖ V where
  smul_comm h e v := ((MulOpposite.unop e).map_smul' h v).symm

/-- Every element of `(MeasEquivH H V)ᵐᵒᵖ` acts measurably on `V`. -/
instance : MeasurableConstSMul (MeasEquivH H V)ᵐᵒᵖ V where
  measurable_const_smul e := (MulOpposite.unop e).measurable_toFun

end MeasEquivH

end MeasEquivHSection

section NormalizerLift

section TwistSection

variable {Γ S NS H I X V : Type*}
  [Group Γ] [Group S] [Group NS] [Group H] [Group I]
  [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction NSᵐᵒᵖ X] [MulAction H V] [MulAction Iᵐᵒᵖ V]
  [MeasurableSpace X] [MeasurableConstSMul NSᵐᵒᵖ X] [MeasurableSpace V] {μ : Measure X}
  {ρ : Γ →* H} (φ : AlgRep Γ S H I X V μ ρ) (j : S →* NS) (conj : NS →* MulAut S)
  (hconj : ∀ (n : NS) (s : S), j (conj n s) = n * j s * n⁻¹)
  (hj : ∀ (s : S) (x : X), x <• s = x <• j s)
  (hcomm : ∀ (γ : Γ) (n : NS) (x : X), γ • (x <• n) = (γ • x) <• n)
  (hNS_ns : IsNonsingularAction NSᵐᵒᵖ μ)

/-- Twisting an `S`-algebraic representation `φ` by a normalizing element `n : NS` sends `x` to
`φ (x <• n)` and conjugates the right equivariance homomorphism by `n⁻¹`. -/
def AlgRep.twist (n : NS) : AlgRep Γ S H I X V μ ρ where
  toFun x := φ (x <• n)
  equivHom := φ.equivHom.comp (conj n⁻¹).toMonoidHom
  measurable_toFun := φ.measurable_toFun.comp (measurable_const_smul (MulOpposite.op n))
  ae_map_smul_left γ := by
    filter_upwards [(hNS_ns (MulOpposite.op n)).ae (φ.ae_map_smul_left γ)] with x hx
    simpa only [hcomm γ n x] using hx
  ae_map_smul_right s := by
    filter_upwards [(hNS_ns (MulOpposite.op n)).ae (φ.ae_map_smul_right (conj n⁻¹ s))] with x hx
    have hact : (x <• n) <• conj n⁻¹ s = (x <• s) <• n := by
      rw [hj (conj n⁻¹ s) (x <• n), hj s x, ← mul_smul, ← MulOpposite.op_mul,
        ← mul_smul, ← MulOpposite.op_mul, hconj n⁻¹ s]
      simp [mul_assoc]
    simpa only [hact, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using hx

/-- Definitional expansion of `PaperLib.Dynamics.Homogeneous.AlgRep.twist`. -/
lemma AlgRep.twist_def (n : NS) :
    (φ.twist j conj hconj hj hcomm hNS_ns n).toFun = fun x ↦ φ (x <• n) := by rw [AlgRep.twist]
@[simp, grind =] lemma AlgRep.twist_apply (n : NS) (x : X) :
    (φ.twist j conj hconj hj hcomm hNS_ns n) x = φ (x <• n) :=
  congrFun (φ.twist_def j conj hconj hj hcomm hNS_ns n) x
@[simp, grind =] lemma AlgRep.twist_equivHom (n : NS) :
    (φ.twist j conj hconj hj hcomm hNS_ns n).equivHom =
      φ.equivHom.comp (conj n⁻¹).toMonoidHom := by
  rw [AlgRep.twist]

end TwistSection

section LiftTwist

variable {Γ S NS H X I₀ V₀ : Type*}
  [Group Γ] [Group S] [Group NS] [Group H] [Group I₀]
  [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction NSᵐᵒᵖ X] [MulAction H V₀] [MulAction I₀ᵐᵒᵖ V₀]
  [MeasurableSpace X] [MeasurableConstSMul NSᵐᵒᵖ X] [MeasurableSpace V₀]
  {μ : Measure X} {ρ : Γ →* H} (φ₀ : AlgRep Γ S H I₀ X V₀ μ ρ)
  (j : S →* NS) (conj : NS →* MulAut S)
  (hconj : ∀ (n : NS) (s : S), j (conj n s) = n * j s * n⁻¹)
  (hj : ∀ (s : S) (x : X), x <• s = x <• j s)
  (hcomm : ∀ (γ : Γ) (n : NS) (x : X), γ • (x <• n) = (γ • x) <• n)
  (hNS_ns : IsNonsingularAction NSᵐᵒᵖ μ)
  (htwist : ∀ n : NS, Nonempty (Unique (AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns n))))

/-- **Normalizer lifting from unique twist morphisms**: given an `S`-algebraic representation
`φ₀` on `(X, μ)` and a normalizing group `NS` acting nonsingularly on `(X, μ)` in commutation with
`Γ` such that each twisted representation `φ₀.twist n` receives a unique morphism from `φ₀`, the
unique morphisms `φ₀ → φ₀.twist n` assemble into a group homomorphism `NS →* MeasEquivH H V₀`,
turning `φ₀.toFun` into an `NS`-algebraic representation targeting `(MeasEquivH H V₀, V₀)`. -/
noncomputable def AlgRep.liftNormalizer :
    AlgRep Γ NS H (MeasEquivH H V₀) X V₀ μ ρ :=
  let step (n : NS) : AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns n) :=
    (Classical.choice (htwist n)).default
  have huniq : ∀ (n : NS) (α : AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns n)),
      α = step n := fun n α ↦
    (Classical.choice (htwist n)).uniq α
  have h1 : ∀ v : V₀, step 1 v = v := fun v ↦ by
    let e1 : AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns 1) :=
      { toFun := _root_.id, measurable_toFun := measurable_id,
        map_smul_left := fun _ _ ↦ rfl, map_smul_right := fun _ _ ↦ by simp,
        ae_comp := Eventually.of_forall fun _ ↦ by simp }
    exact (congrArg (fun f : AlgRepHom φ₀ _ ↦ f v) (huniq 1 e1)).symm
  have hmul : ∀ (n₁ n₂ : NS) (v : V₀), step (n₁ * n₂) v = step n₂ (step n₁ v) := fun n₁ n₂ v ↦ by
    let c : AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns (n₁ * n₂)) :=
      { toFun := (step n₂).toFun ∘ (step n₁).toFun
        measurable_toFun := (step n₂).measurable_toFun.comp (step n₁).measurable_toFun
        map_smul_left := fun h w ↦ by
          simp only [Function.comp_apply, (step n₁).map_smul_left, (step n₂).map_smul_left]
        map_smul_right := fun s w ↦ by
          simp only [Function.comp_apply, (step n₁).map_smul_right, AlgRep.twist_equivHom,
            MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (step n₂).map_smul_right]
          rw [mul_inv_rev, map_mul, MulAut.mul_apply]
        ae_comp := by
          filter_upwards [(step n₁).ae_comp,
            (hNS_ns (MulOpposite.op n₁)).ae (step n₂).ae_comp] with x hx1 hx2
          simp only [Function.comp_apply, AlgRep.twist_apply] at hx1 hx2 ⊢
          rw [hx1, hx2, ← mul_smul, ← MulOpposite.op_mul] }
    exact (congrArg (fun f : AlgRepHom φ₀ _ ↦ f v) (huniq (n₁ * n₂) c)).symm
  { toFun := φ₀.toFun
    equivHom :=
      { toFun := fun n ↦
          { toEquiv :=
              { toFun := step n, invFun := step n⁻¹
                left_inv := fun v ↦ by rw [← hmul, mul_inv_cancel, h1]
                right_inv := fun v ↦ by rw [← hmul, inv_mul_cancel, h1] }
            measurable_toFun := (step n).measurable_toFun
            measurable_invFun := (step n⁻¹).measurable_toFun
            map_smul' := (step n).map_smul_left }
        map_one' := MeasEquivH.ext h1
        map_mul' := fun n₁ n₂ ↦ MeasEquivH.ext (hmul n₁ n₂) }
    measurable_toFun := φ₀.measurable_toFun
    ae_map_smul_left := φ₀.ae_map_smul_left
    ae_map_smul_right := fun n ↦ (step n).ae_comp.mono fun _ h ↦ h.symm }

/-- The lifted `NS`-algebraic representation has the exact same underlying map as `φ₀`. -/
lemma AlgRep.liftNormalizer_toFun :
    (φ₀.liftNormalizer j conj hconj hj hcomm hNS_ns htwist).toFun = φ₀.toFun := by
  rw [AlgRep.liftNormalizer]

@[simp, grind =] lemma AlgRep.liftNormalizer_apply (x : X) :
    (φ₀.liftNormalizer j conj hconj hj hcomm hNS_ns htwist) x = φ₀ x := by
  exact congrFun (φ₀.liftNormalizer_toFun j conj hconj hj hcomm hNS_ns htwist) x

/-- On elements of `S` (mapped into `NS` via `j`), the lifted right action on `V₀` agrees
pointwise with the original `S`-action via `φ₀.equivHom`, provided the `I₀`-action on `V₀` is
measurable and commutes with `H`, and `conj (j s)` is inner conjugation by `s` on `S`. -/
theorem AlgRep.liftNormalizer_equivHom_apply_mem
    [SMulCommClass H I₀ᵐᵒᵖ V₀] [MeasurableConstSMul I₀ᵐᵒᵖ V₀]
    (hconj_self : ∀ (s t : S), conj (j s) t = s * t * s⁻¹) (s : S) (v : V₀) :
    v <• (φ₀.liftNormalizer j conj hconj hj hcomm hNS_ns htwist).equivHom (j s) =
      v <• φ₀.equivHom s := by
  let m : AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns (j s)) :=
    { toFun := fun w ↦ w <• φ₀.equivHom s
      measurable_toFun := measurable_const_smul (MulOpposite.op (φ₀.equivHom s))
      map_smul_left := fun h w ↦ (smul_comm h (MulOpposite.op (φ₀.equivHom s)) w).symm
      map_smul_right := fun t w ↦ by
        simp only [AlgRep.twist_equivHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          ← mul_smul, ← MulOpposite.op_mul, ← map_mul]
        rw [← map_inv j, hconj_self s⁻¹ t]; simp [mul_assoc]
      ae_comp := (φ₀.ae_map_smul_right s).mono fun x hx ↦ by
        simp only [AlgRep.twist_apply, ← hj s x, hx] }
  have h := (Classical.choice (htwist (j s))).uniq m
  exact (congrArg (fun f : AlgRepHom φ₀ _ ↦ f v) h).symm

end LiftTwist

section LiftInitial

universe u

variable {Γ S NS H X : Type*} {I₀ V₀ : Type u}
  [Group Γ] [Group S] [Group NS] [Group H] [Group I₀]
  [MulAction Γ X] [MulAction Sᵐᵒᵖ X] [MulAction NSᵐᵒᵖ X] [MulAction H V₀] [MulAction I₀ᵐᵒᵖ V₀]
  [MeasurableSpace X] [MeasurableConstSMul NSᵐᵒᵖ X] [MeasurableSpace V₀]
  {μ : Measure X} {ρ : Γ →* H}
  {Adm : ∀ (I' V' : Type u) [Group I'] [MulAction H V'] [MulAction I'ᵐᵒᵖ V']
    [MeasurableSpace V'], Prop}
  {φ₀ : AlgRep Γ S H I₀ X V₀ μ ρ}
  (hinit : φ₀.IsInitial.{u} Adm) (hAdm₀ : Adm I₀ V₀)
  (j : S →* NS) (conj : NS →* MulAut S)
  (hconj : ∀ (n : NS) (s : S), j (conj n s) = n * j s * n⁻¹)
  (hj : ∀ (s : S) (x : X), x <• s = x <• j s)
  (hcomm : ∀ (γ : Γ) (n : NS) (x : X), γ • (x <• n) = (γ • x) <• n)
  (hNS_ns : IsNonsingularAction NSᵐᵒᵖ μ)

/-- **Normalizer lifting of an initial algebraic representation**: given an `Adm`-initial
`S`-algebraic representation `φ₀` on `(X, μ)` with `Adm I₀ V₀` and a normalizing group `NS` acting
nonsingularly on `(X, μ)` in commutation with `Γ`, the unique morphisms `φ₀ → φ₀.twist n` assemble
into a group homomorphism `NS →* MeasEquivH H V₀`, turning `φ₀.toFun` into an `NS`-algebraic
representation targeting `(MeasEquivH H V₀, V₀)`. -/
noncomputable def AlgRep.IsInitial.liftNormalizer :
    AlgRep Γ NS H (MeasEquivH H V₀) X V₀ μ ρ :=
  φ₀.liftNormalizer j conj hconj hj hcomm hNS_ns fun n ↦
    hinit I₀ V₀ hAdm₀ (φ₀.twist j conj hconj hj hcomm hNS_ns n)

/-- The lifted `NS`-algebraic representation has the exact same underlying map as `φ₀`. -/
lemma AlgRep.IsInitial.liftNormalizer_toFun :
    (hinit.liftNormalizer hAdm₀ j conj hconj hj hcomm hNS_ns).toFun = φ₀.toFun := by
  rw [AlgRep.IsInitial.liftNormalizer, AlgRep.liftNormalizer_toFun]

@[simp, grind =] lemma AlgRep.IsInitial.liftNormalizer_apply (x : X) :
    (hinit.liftNormalizer hAdm₀ j conj hconj hj hcomm hNS_ns) x = φ₀ x := by
  exact congrFun (hinit.liftNormalizer_toFun hAdm₀ j conj hconj hj hcomm hNS_ns) x

/-- On elements of `S` (mapped into `NS` via `j`), the lifted right action on `V₀` agrees
pointwise with the original `S`-action via `φ₀.equivHom`, provided the `I₀`-action on `V₀` is
measurable and commutes with `H`, and `conj (j s)` is inner conjugation by `s` on `S`. -/
theorem AlgRep.IsInitial.liftNormalizer_equivHom_apply_mem
    [SMulCommClass H I₀ᵐᵒᵖ V₀] [MeasurableConstSMul I₀ᵐᵒᵖ V₀]
    (hconj_self : ∀ (s t : S), conj (j s) t = s * t * s⁻¹) (s : S) (v : V₀) :
    v <• (hinit.liftNormalizer hAdm₀ j conj hconj hj hcomm hNS_ns).equivHom (j s) =
      v <• φ₀.equivHom s :=
  φ₀.liftNormalizer_equivHom_apply_mem j conj hconj hj hcomm hNS_ns
    (fun _ ↦ hinit I₀ V₀ hAdm₀ _) hconj_self s v

/-- **Universal property of the normalizer lift**: for every admissible target `NS`-algebraic
representation `ψ` on `(J, W)` in universe `u` (`Adm J W`) whose right `J`-action is measurable
and commutes with `H`, there is a unique morphism of `NS`-algebraic representations from
`hinit.liftNormalizer` to `ψ` (agreeing with the unique morphism `φ₀ → ψ.res j hj` on underlying
maps). -/
theorem AlgRep.IsInitial.liftNormalizer_unique
    [SMulCommClass H I₀ᵐᵒᵖ V₀] [MeasurableConstSMul I₀ᵐᵒᵖ V₀]
    (hconj_self : ∀ (s t : S), conj (j s) t = s * t * s⁻¹)
    {J W : Type u} [Group J] [MulAction H W] [MulAction Jᵐᵒᵖ W]
    [SMulCommClass H Jᵐᵒᵖ W] [MeasurableSpace W] [MeasurableConstSMul Jᵐᵒᵖ W]
    (hAdmJW : Adm J W) (ψ : AlgRep Γ NS H J X W μ ρ) :
    Nonempty (Unique (AlgRepHom (hinit.liftNormalizer hAdm₀ j conj hconj hj hcomm hNS_ns) ψ)) := by
  let ψS := ψ.res j hj
  let uS : Unique (AlgRepHom φ₀ ψS) := Classical.choice (hinit J W hAdmJW ψS)
  let β : AlgRepHom φ₀ ψS := uS.default
  have hβ_NS : ∀ (n : NS) (v : V₀),
      β (v <• (hinit.liftNormalizer hAdm₀ j conj hconj hj hcomm hNS_ns).equivHom n) =
        β v <• ψ.equivHom n := fun n v ↦ by
    let αn : AlgRepHom φ₀ (φ₀.twist j conj hconj hj hcomm hNS_ns n) :=
      (Classical.choice (hinit I₀ V₀ hAdm₀ (φ₀.twist j conj hconj hj hcomm hNS_ns n))).default
    let L : AlgRepHom φ₀ (ψS.twist j conj hconj hj hcomm hNS_ns n) :=
      { toFun := β.toFun ∘ αn.toFun
        measurable_toFun := β.measurable_toFun.comp αn.measurable_toFun
        map_smul_left := fun h w ↦ by simp only [comp_apply, αn.map_smul_left, β.map_smul_left]
        map_smul_right := fun s w ↦ by
          simp only [Function.comp_apply, αn.map_smul_right, AlgRep.twist_equivHom,
            MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, β.map_smul_right]
        ae_comp := by
          filter_upwards [αn.ae_comp, (hNS_ns (MulOpposite.op n)).ae β.ae_comp] with x hx1 hx2
          simp only [Function.comp_apply, AlgRep.twist_apply] at hx1 hx2 ⊢; rw [hx1, hx2] }
    let R : AlgRepHom φ₀ (ψS.twist j conj hconj hj hcomm hNS_ns n) :=
      { toFun := fun w ↦ β w <• ψ.equivHom n
        measurable_toFun := (measurable_const_smul (MulOpposite.op (ψ.equivHom n))).comp
          β.measurable_toFun
        map_smul_left := fun h w ↦ by
          rw [β.map_smul_left, ← smul_comm h (MulOpposite.op (ψ.equivHom n)) (β w)]
        map_smul_right := fun s w ↦ by
          rw [β.map_smul_right]
          simp only [ψS, AlgRep.res_equivHom, AlgRep.twist_equivHom, MonoidHom.comp_apply,
            MulEquiv.coe_toMonoidHom, ← mul_smul, ← MulOpposite.op_mul, ← map_mul, hconj n⁻¹ s]
          simp [mul_assoc]
        ae_comp := by
          filter_upwards [β.ae_comp, ψ.ae_map_smul_right n] with x hx1 hx2
          simp only [ψS, AlgRep.twist_apply, AlgRep.res_apply] at hx1 ⊢; rw [hx1, hx2] }
    let uT : Unique (AlgRepHom φ₀ (ψS.twist j conj hconj hj hcomm hNS_ns n)) :=
      Classical.choice (hinit J W hAdmJW (ψS.twist j conj hconj hj hcomm hNS_ns n))
    exact congrArg (fun f : AlgRepHom φ₀ _ ↦ f v) ((uT.uniq L).trans (uT.uniq R).symm)
  let βLift : AlgRepHom (hinit.liftNormalizer hAdm₀ j conj hconj hj hcomm hNS_ns) ψ :=
    { toFun := β.toFun, measurable_toFun := β.measurable_toFun,
      map_smul_left := β.map_smul_left, map_smul_right := hβ_NS, ae_comp := β.ae_comp }
  refine ⟨{ default := βLift, uniq := fun γ ↦ ?_ }⟩
  let γS : AlgRepHom φ₀ ψS :=
    { toFun := γ.toFun, measurable_toFun := γ.measurable_toFun,
      map_smul_left := γ.map_smul_left, ae_comp := γ.ae_comp
      map_smul_right := fun s w ↦ by
        rw [← hinit.liftNormalizer_equivHom_apply_mem hAdm₀ j conj hconj hj hcomm hNS_ns
          hconj_self s w]
        exact γ.map_smul_right (j s) w }
  have hγ : γS.toFun = β.toFun := congrArg AlgRepHom.toFun (uS.uniq γS)
  exact AlgRepHom.ext hγ

end LiftInitial

end NormalizerLift

end PaperLib.Dynamics.Homogeneous
