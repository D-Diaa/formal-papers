module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Pointed Conjugacy Classification of Trivial Continuous Nonabelian Cohomology

When a topological group $G$ acts trivially on a topological group $\Gamma$
($g \cdot \gamma = \gamma$), continuous $1$-cocycles $G \to \Gamma$ coincide with continuous group
homomorphisms $G \to_{\mathrm{cont}} \Gamma$, and the nonabelian coboundary relation reduces to
$\Gamma$-conjugacy $\psi(g) = \gamma^{-1} \varphi(g) \gamma$. This module constructs the pointed
quotient set `TauCeti.NonabelianH1.ConjContinuousHom G Γ` of $\Gamma$-conjugacy classes of
continuous homomorphisms, establishes the canonical pointed bijection
`TauCeti.NonabelianH1.conjContinuousHomEquivNonabelianH1` onto `TauCeti.NonabelianH1 G Γ`, and
exhibits a non-basepoint cohomology class in
`NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3))`.

## Main declarations

* `TauCeti.NonabelianH1.IsConjContinuousHom`, `TauCeti.NonabelianH1.conjContinuousHomSetoid`,
  `TauCeti.NonabelianH1.ConjContinuousHom`, `TauCeti.NonabelianH1.ConjContinuousHom.mk`:
  $\Gamma$-conjugacy relation, setoid, and pointed quotient set of continuous homomorphisms
  $G \to_{\mathrm{cont}} \Gamma$.
* `TauCeti.NonabelianH1.cocycleEquivContinuousMonoidHom`: canonical bijection between continuous
  $1$-cocycles `Cocycle G Γ` and `G →ₜ* Γ` under a trivial $G$-action.
* `TauCeti.NonabelianH1.conjContinuousHomEquivNonabelianH1`,
  `TauCeti.NonabelianH1.nontrivial_of_exists_continuousMonoidHom_ne_one`: canonical pointed
  bijection `ConjContinuousHom G Γ ≃ NonabelianH1 G Γ` and non-triviality criterion.
* `TauCeti.NonabelianH1.nontrivial_zmodTwo_permFinThree`: active `[Nontrivial]` witness on
  `Multiplicative (ZMod 2)` and `Equiv.Perm (Fin 3)`.
-/

@[expose] public section

namespace TauCeti.NonabelianH1

section TrivialAction

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ]

/-- Two continuous group homomorphisms `φ, ψ : G →ₜ* Γ` are `Γ`-conjugate if there exists
`γ : Γ` such that `ψ g = γ⁻¹ * φ g * γ` for every `g : G`. -/
def IsConjContinuousHom (φ ψ : G →ₜ* Γ) : Prop := ∃ γ : Γ, ∀ g : G, ψ g = γ⁻¹ * φ g * γ

/-- Definitional characterization of `IsConjContinuousHom`. -/
@[simp, grind =]
theorem isConjContinuousHom_iff {φ ψ : G →ₜ* Γ} :
    IsConjContinuousHom φ ψ ↔ ∃ γ : Γ, ∀ g : G, ψ g = γ⁻¹ * φ g * γ := Iff.rfl

/-- Reflexivity of `IsConjContinuousHom`. -/
theorem isConjContinuousHom_refl (φ : G →ₜ* Γ) : IsConjContinuousHom φ φ :=
  ⟨1, fun g ↦ by simp⟩

/-- Symmetry of `IsConjContinuousHom`. -/
theorem IsConjContinuousHom.symm {φ ψ : G →ₜ* Γ} (h : IsConjContinuousHom φ ψ) :
    IsConjContinuousHom ψ φ := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ⁻¹, fun g ↦ by simp [hγ g, mul_assoc]⟩

/-- Transitivity of `IsConjContinuousHom`. -/
theorem IsConjContinuousHom.trans {φ ψ χ : G →ₜ* Γ} (h₁ : IsConjContinuousHom φ ψ)
    (h₂ : IsConjContinuousHom ψ χ) : IsConjContinuousHom φ χ := by
  obtain ⟨γ₁, hγ₁⟩ := h₁
  obtain ⟨γ₂, hγ₂⟩ := h₂
  exact ⟨γ₁ * γ₂, fun g ↦ by simp [hγ₁ g, hγ₂ g, mul_assoc]⟩

/-- A continuous homomorphism is conjugate to `1` on the left iff it equals `1`. -/
@[grind =]
theorem isConjContinuousHom_one_left_iff {ψ : G →ₜ* Γ} :
    IsConjContinuousHom 1 ψ ↔ ψ = 1 := by
  constructor
  · rintro ⟨γ, hγ⟩; ext g; simpa using hγ g
  · rintro rfl; exact isConjContinuousHom_refl 1

/-- A continuous homomorphism is conjugate to `1` on the right iff it equals `1`. -/
@[grind =]
theorem isConjContinuousHom_one_right_iff {φ : G →ₜ* Γ} :
    IsConjContinuousHom φ 1 ↔ φ = 1 := by
  refine ⟨fun h ↦ isConjContinuousHom_one_left_iff.mp h.symm, ?_⟩
  rintro rfl; exact isConjContinuousHom_refl 1

variable (G Γ) in
/-- Equivalence relation (`Setoid`) of `Γ`-conjugacy on continuous homomorphisms `G →ₜ* Γ`. -/
def conjContinuousHomSetoid : Setoid (G →ₜ* Γ) where
  r := IsConjContinuousHom
  iseqv := ⟨isConjContinuousHom_refl, IsConjContinuousHom.symm, IsConjContinuousHom.trans⟩

/-- Definitional unfolding of `conjContinuousHomSetoid`. -/
theorem conjContinuousHomSetoid_def :
    conjContinuousHomSetoid G Γ =
      ⟨IsConjContinuousHom,
        ⟨isConjContinuousHom_refl, IsConjContinuousHom.symm, IsConjContinuousHom.trans⟩⟩ := (rfl)

/-- The relation of `conjContinuousHomSetoid G Γ` is `IsConjContinuousHom`. -/
@[simp, grind =]
theorem conjContinuousHomSetoid_rel {φ ψ : G →ₜ* Γ} :
    (conjContinuousHomSetoid G Γ).r φ ψ ↔ IsConjContinuousHom φ ψ := Iff.rfl

variable (G Γ) in
/-- The pointed quotient set $\mathrm{Hom}_{\mathrm{cont}}(G, \Gamma) / \Gamma$ of `Γ`-conjugacy
classes of continuous group homomorphisms `G →ₜ* Γ`, pointed by the class of `1`. -/
def ConjContinuousHom : Type _ := Quotient (conjContinuousHomSetoid G Γ)

/-- The `Γ`-conjugacy class of a continuous group homomorphism `φ : G →ₜ* Γ`. -/
def ConjContinuousHom.mk (φ : G →ₜ* Γ) : ConjContinuousHom G Γ :=
  Quotient.mk (conjContinuousHomSetoid G Γ) φ

/-- Definitional unfolding of `ConjContinuousHom.mk` as `Quotient.mk`. -/
theorem ConjContinuousHom.mk_def (φ : G →ₜ* Γ) :
    ConjContinuousHom.mk φ = Quotient.mk (conjContinuousHomSetoid G Γ) φ := (rfl)

/-- The quotient projection `ConjContinuousHom.mk` is surjective. -/
theorem ConjContinuousHom.mk_surjective :
    Function.Surjective (ConjContinuousHom.mk : (G →ₜ* Γ) → ConjContinuousHom G Γ) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `ConjContinuousHom G Γ`. -/
@[elab_as_elim]
theorem ConjContinuousHom.induction_on {motive : ConjContinuousHom G Γ → Prop}
    (x : ConjContinuousHom G Γ) (h : ∀ φ : G →ₜ* Γ, motive (ConjContinuousHom.mk φ)) :
    motive x := Quotient.inductionOn x h

/-- Two continuous homomorphisms have equal `ConjContinuousHom.mk` iff they are `Γ`-conjugate. -/
@[simp, grind =]
theorem ConjContinuousHom.mk_eq_mk_iff {φ ψ : G →ₜ* Γ} :
    ConjContinuousHom.mk φ = ConjContinuousHom.mk ψ ↔ IsConjContinuousHom φ ψ := Quotient.eq

/-- Basepoint of `ConjContinuousHom G Γ`, given by the conjugacy class of `1`. -/
instance ConjContinuousHom.instOne : One (ConjContinuousHom G Γ) := ⟨ConjContinuousHom.mk 1⟩

/-- Inhabited instance on `ConjContinuousHom G Γ` at the basepoint `1`. -/
instance ConjContinuousHom.instInhabited : Inhabited (ConjContinuousHom G Γ) := ⟨1⟩

/-- Definitional characterization of the basepoint `1 : ConjContinuousHom G Γ`. -/
theorem ConjContinuousHom.one_def : (1 : ConjContinuousHom G Γ) = ConjContinuousHom.mk 1 := (rfl)

/-- The conjugacy class of the trivial homomorphism is the basepoint `1`. -/
@[simp]
theorem ConjContinuousHom.mk_one : ConjContinuousHom.mk (1 : G →ₜ* Γ) = 1 := (rfl)

/-- A conjugacy class `ConjContinuousHom.mk φ` equals `1` if and only if `φ = 1`. -/
@[simp, grind =]
theorem ConjContinuousHom.mk_eq_one_iff {φ : G →ₜ* Γ} :
    ConjContinuousHom.mk φ = 1 ↔ φ = 1 := by
  rw [ConjContinuousHom.one_def, ConjContinuousHom.mk_eq_mk_iff, isConjContinuousHom_one_right_iff]

section TrivialActionEquiv

variable [MulDistribMulAction G Γ]

/-- When `G` acts trivially on `Γ`, continuous `1`-cocycles `Cocycle G Γ` are in canonical
bijection with continuous group homomorphisms `G →ₜ* Γ`. -/
def cocycleEquivContinuousMonoidHom (htriv : ∀ (g : G) (γ : Γ), g • γ = γ) :
    Cocycle G Γ ≃ (G →ₜ* Γ) where
  toFun f :=
    { toFun := f
      map_one' := f.apply_one
      map_mul' := fun g h ↦ by rw [f.apply_mul, htriv]
      continuous_toFun := f.continuous }
  invFun φ :=
    { toFun := φ
      continuous_toFun := φ.continuous
      map_mul' := fun g h ↦ by rw [_root_.map_mul, htriv] }
  left_inv f := Cocycle.ext fun _ ↦ rfl
  right_inv φ := ContinuousMonoidHom.ext fun _ ↦ rfl

/-- Forward evaluation of `cocycleEquivContinuousMonoidHom` preserves underlying function values. -/
@[simp, grind =]
theorem cocycleEquivContinuousMonoidHom_apply (htriv : ∀ (g : G) (γ : Γ), g • γ = γ)
    (f : Cocycle G Γ) (g : G) :
    cocycleEquivContinuousMonoidHom htriv f g = f g := (rfl)

/-- Inverse evaluation of `cocycleEquivContinuousMonoidHom` preserves underlying function values. -/
@[simp, grind =]
theorem cocycleEquivContinuousMonoidHom_symm_apply (htriv : ∀ (g : G) (γ : Γ), g • γ = γ)
    (φ : G →ₜ* Γ) (g : G) :
    (cocycleEquivContinuousMonoidHom htriv).symm φ g = φ g := (rfl)

/-- `cocycleEquivContinuousMonoidHom` sends the trivial cocycle `1` to the trivial homomorphism. -/
@[simp]
theorem cocycleEquivContinuousMonoidHom_one (htriv : ∀ (g : G) (γ : Γ), g • γ = γ) :
    cocycleEquivContinuousMonoidHom htriv 1 = 1 := by ext g; rfl

/-- `(cocycleEquivContinuousMonoidHom htriv).symm` sends `1` to the trivial cocycle `1`. -/
@[simp]
theorem cocycleEquivContinuousMonoidHom_symm_one (htriv : ∀ (g : G) (γ : Γ), g • γ = γ) :
    (cocycleEquivContinuousMonoidHom htriv).symm 1 = 1 := by ext g; rfl

/-- Under a trivial `G`-action on `Γ`, two continuous homomorphisms `φ, ψ : G →ₜ* Γ` define the
same cohomology class in `NonabelianH1 G Γ` if and only if they are `Γ`-conjugate. -/
theorem mk_cocycleEquivContinuousMonoidHom_symm_eq_iff (htriv : ∀ (g : G) (γ : Γ), g • γ = γ)
    {φ ψ : G →ₜ* Γ} :
    mk ((cocycleEquivContinuousMonoidHom htriv).symm φ) =
        mk ((cocycleEquivContinuousMonoidHom htriv).symm ψ) ↔
      IsConjContinuousHom φ ψ := by
  rw [mk_eq_mk_iff, isConjContinuousHom_iff]
  simp only [cocycleEquivContinuousMonoidHom_symm_apply, htriv]

/-- **Pointed bijection for trivial nonabelian actions**: when `G` acts trivially on `Γ`,
`Γ`-conjugacy classes of continuous homomorphisms `ConjContinuousHom G Γ` correspond bijectively
to `NonabelianH1 G Γ`, sending `1` to `1`. -/
noncomputable def conjContinuousHomEquivNonabelianH1 (htriv : ∀ (g : G) (γ : Γ), g • γ = γ) :
    ConjContinuousHom G Γ ≃ NonabelianH1 G Γ :=
  Equiv.ofBijective
    (Quotient.lift (fun φ ↦ mk ((cocycleEquivContinuousMonoidHom htriv).symm φ))
      fun _ _ h ↦ (mk_cocycleEquivContinuousMonoidHom_symm_eq_iff htriv).mpr h)
    ⟨fun x y hxy ↦ by
        induction x using ConjContinuousHom.induction_on with | h φ =>
        induction y using ConjContinuousHom.induction_on with | h ψ =>
        exact ConjContinuousHom.mk_eq_mk_iff.mpr
          ((mk_cocycleEquivContinuousMonoidHom_symm_eq_iff htriv).mp hxy),
      fun c ↦ by
        induction c using induction_on with | mk f =>
        refine ⟨ConjContinuousHom.mk (cocycleEquivContinuousMonoidHom htriv f), ?_⟩
        change mk ((cocycleEquivContinuousMonoidHom htriv).symm
          (cocycleEquivContinuousMonoidHom htriv f)) = mk f
        rw [Equiv.symm_apply_apply]⟩

/-- Evaluation of `conjContinuousHomEquivNonabelianH1` on a conjugacy class representative. -/
@[simp, grind =]
theorem conjContinuousHomEquivNonabelianH1_mk (htriv : ∀ (g : G) (γ : Γ), g • γ = γ)
    (φ : G →ₜ* Γ) :
    conjContinuousHomEquivNonabelianH1 htriv (ConjContinuousHom.mk φ) =
      mk ((cocycleEquivContinuousMonoidHom htriv).symm φ) := (rfl)

/-- Inverse evaluation of `conjContinuousHomEquivNonabelianH1` on a cocycle class. -/
@[simp, grind =]
theorem conjContinuousHomEquivNonabelianH1_symm_mk (htriv : ∀ (g : G) (γ : Γ), g • γ = γ)
    (f : Cocycle G Γ) :
    (conjContinuousHomEquivNonabelianH1 htriv).symm (mk f) =
      ConjContinuousHom.mk (cocycleEquivContinuousMonoidHom htriv f) := by
  apply (conjContinuousHomEquivNonabelianH1 htriv).injective
  rw [Equiv.apply_symm_apply, conjContinuousHomEquivNonabelianH1_mk, Equiv.symm_apply_apply]

/-- `conjContinuousHomEquivNonabelianH1` preserves the basepoint `1`. -/
@[simp, grind =]
theorem conjContinuousHomEquivNonabelianH1_one (htriv : ∀ (g : G) (γ : Γ), g • γ = γ) :
    conjContinuousHomEquivNonabelianH1 htriv 1 = 1 := by
  rw [ConjContinuousHom.one_def, conjContinuousHomEquivNonabelianH1_mk,
    cocycleEquivContinuousMonoidHom_symm_one, mk_one]

/-- `(conjContinuousHomEquivNonabelianH1 htriv).symm` preserves the basepoint `1`. -/
@[simp, grind =]
theorem conjContinuousHomEquivNonabelianH1_symm_one (htriv : ∀ (g : G) (γ : Γ), g • γ = γ) :
    (conjContinuousHomEquivNonabelianH1 htriv).symm 1 = 1 := by
  rw [one_def, conjContinuousHomEquivNonabelianH1_symm_mk,
    cocycleEquivContinuousMonoidHom_one, ConjContinuousHom.mk_one]

/-- When `G` acts trivially on `Γ` and admits a non-trivial continuous homomorphism `φ : G →ₜ* Γ`,
the pointed cohomology set `NonabelianH1 G Γ` has at least two distinct classes. -/
theorem nontrivial_of_exists_continuousMonoidHom_ne_one
    (htriv : ∀ (g : G) (γ : Γ), g • γ = γ)
    (hφ : ∃ φ : G →ₜ* Γ, φ ≠ 1) :
    Nontrivial (NonabelianH1 G Γ) := by
  obtain ⟨φ, hφ1⟩ := hφ
  refine ⟨conjContinuousHomEquivNonabelianH1 htriv (ConjContinuousHom.mk φ), 1, fun h ↦ hφ1 ?_⟩
  rw [← conjContinuousHomEquivNonabelianH1_one htriv] at h
  exact ConjContinuousHom.mk_eq_one_iff.mp ((conjContinuousHomEquivNonabelianH1 htriv).injective h)

end TrivialActionEquiv

end TrivialAction

section PermWitness

attribute [local instance] trivialMulDistribMulAction

private def swapHomZModTwoPermFinThree : Multiplicative (ZMod 2) →ₜ* Equiv.Perm (Fin 3) :=
  let hsq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by rw [sq]; exact Equiv.swap_mul_self 0 1
  { toFun := fun x ↦ (Equiv.swap (0 : Fin 3) 1) ^ x.toAdd.val
    map_one' := rfl
    map_mul' := fun x y ↦ by
      rw [toAdd_mul, ZMod.val_add, ← pow_add]
      set s := x.toAdd.val + y.toAdd.val
      conv_rhs => rw [← Nat.div_add_mod s 2, pow_add, pow_mul, hsq, one_pow, one_mul]
    continuous_toFun := continuous_of_discreteTopology }

private theorem swapHomZModTwoPermFinThree_ne_one : swapHomZModTwoPermFinThree ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun ψ : Multiplicative (ZMod 2) →ₜ* Equiv.Perm (Fin 3) ↦
    ψ (Multiplicative.ofAdd (1 : ZMod 2)) 0) h
  change ((Equiv.swap (0 : Fin 3) 1) ^ (1 : ZMod 2).val) 0 = (0 : Fin 3) at h1
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [hval, pow_one, Equiv.swap_apply_left] at h1
  exact absurd h1 (by decide)

/-- Active `[Nontrivial]` witness (trivial discrete action): for discrete `Multiplicative (ZMod 2)`
acting trivially on discrete `Equiv.Perm (Fin 3)`, the transposition `Equiv.swap 0 1` defines a
non-basepoint continuous cohomology class in
`NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3))`. -/
theorem nontrivial_zmodTwo_permFinThree :
    Nontrivial (NonabelianH1 (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3))) :=
  nontrivial_of_exists_continuousMonoidHom_ne_one
    (fun _ _ ↦ trivialMulDistribMulAction_smul _ _)
    ⟨swapHomZModTwoPermFinThree, swapHomZModTwoPermFinThree_ne_one⟩

/-- Positive and negative separation witness for `IsConjContinuousHom`: on
`Multiplicative (ZMod 2) →ₜ* Equiv.Perm (Fin 3)`, there exist continuous homomorphisms `φ, ψ`
such that `IsConjContinuousHom φ φ` holds while `IsConjContinuousHom φ ψ` fails. -/
theorem exists_isConjContinuousHom_and_not_zmodTwo_permFinThree :
    ∃ φ ψ : Multiplicative (ZMod 2) →ₜ* Equiv.Perm (Fin 3),
      IsConjContinuousHom φ φ ∧ ¬ IsConjContinuousHom φ ψ :=
  ⟨swapHomZModTwoPermFinThree, 1, isConjContinuousHom_refl _,
    fun h ↦ swapHomZModTwoPermFinThree_ne_one (isConjContinuousHom_one_right_iff.mp h)⟩

end PermWitness

end TauCeti.NonabelianH1
