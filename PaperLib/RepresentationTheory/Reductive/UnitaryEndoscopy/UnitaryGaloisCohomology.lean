module

public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.UnitaryTorusCentralizer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Galois Cohomology of Unitary Tori and Rational Conjugacy Invariants

Explicit computation of `H¹(Γ, T)` via `TauCeti.NonabelianH1` for norm-1 and hyperbolic tori,
local sign specialization via `TauCeti.hilbertSymbolHom`, the Hermitian discriminant invariant
on `H¹(Γ, U(σ, H))` with component-sign product formula, and the bijection between rational
conjugacy classes inside a stable conjugacy class and `ker(H¹(Γ, C_γ) → H¹(Γ, U(σ, H)))`,
all unconditionally under standard Lean axioms.
-/

public section
namespace PaperLib.UnitaryEndoscopy
open Matrix BruhatTits TauCeti

/-! ### Part 2: Explicit Galois Cohomology `H¹(Γ, T)` via `NonabelianH1` -/

section GaloisGroupTwo
local notation "Γ₂" => Multiplicative (ZMod 2)

/-- The non-identity generator of `Multiplicative (ZMod 2)`. -/
def galGen : Γ₂ := Multiplicative.ofAdd (1 : ZMod 2)

theorem galGen_def : galGen = Multiplicative.ofAdd (1 : ZMod 2) := by rfl

@[simp] theorem galGen_ne_one : galGen ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)

@[simp] theorem galGen_mul_galGen : galGen * galGen = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2); congr 1

@[simp] theorem galGen_inv : galGen⁻¹ = galGen := by rw [inv_eq_iff_mul_eq_one, galGen_mul_galGen]

theorem eq_one_or_eq_galGen (g : Γ₂) : g = 1 ∨ g = galGen := by
  rcases Fin.eq_zero_or_eq_succ (Multiplicative.toAdd g) with h | ⟨k, hk⟩
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    exact Or.inr (Multiplicative.toAdd.injective hk)

/-- Discrete wrapper for a group `G` with `Multiplicative (ZMod 2)` acting via involutive `θ`. -/
structure WithInvolutiveAction {G : Type*} [Group G] (θ : MulAut G)
    (hθ : Function.Involutive θ) where
  /-- The underlying group element. -/
  val : G
namespace WithInvolutiveAction
variable {G : Type*} [Group G] {θ : MulAut G} {hθ : Function.Involutive θ}
@[ext] theorem ext {x y : WithInvolutiveAction θ hθ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instGroup (θ : MulAut G) (hθ : Function.Involutive θ) :
    Group (WithInvolutiveAction θ hθ) :=
  Equiv.group ⟨WithInvolutiveAction.val, WithInvolutiveAction.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instCommGroup {A : Type*} [CommGroup A] (θ : MulAut A) (hθ : Function.Involutive θ) :
    CommGroup (WithInvolutiveAction θ hθ) :=
  Equiv.commGroup ⟨WithInvolutiveAction.val, WithInvolutiveAction.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instTopologicalSpace (θ : MulAut G) (hθ : Function.Involutive θ) :
    TopologicalSpace (WithInvolutiveAction θ hθ) := ⊥

instance instDiscreteTopology (θ : MulAut G) (hθ : Function.Involutive θ) :
    DiscreteTopology (WithInvolutiveAction θ hθ) := ⟨rfl⟩

@[simp] theorem val_one : (1 : WithInvolutiveAction θ hθ).val = 1 := by rfl

@[simp] theorem val_mul (x y : WithInvolutiveAction θ hθ) : (x * y).val = x.val * y.val := by rfl

@[simp] theorem val_inv (x : WithInvolutiveAction θ hθ) : (x⁻¹).val = x.val⁻¹ := by rfl

instance instMulDistribMulAction (θ : MulAut G) (hθ : Function.Involutive θ) :
    MulDistribMulAction Γ₂ (WithInvolutiveAction θ hθ) where
  smul g x := if g = 1 then x else ⟨θ x.val⟩
  one_smul x := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  mul_smul g h x := by
    change (if g * h = 1 then x else ⟨θ x.val⟩) =
      if g = 1 then (if h = 1 then x else ⟨θ x.val⟩)
      else ⟨θ (if h = 1 then x else ⟨θ x.val⟩).val⟩
    rcases eq_one_or_eq_galGen g with rfl | rfl <;>
      rcases eq_one_or_eq_galGen h with rfl | rfl <;> simp [hθ x.val]
  smul_one g := by
    change (if g = 1 then (1 : WithInvolutiveAction θ hθ) else ⟨θ (1 : G)⟩) = 1
    split_ifs <;> simp [WithInvolutiveAction.ext_iff]
  smul_mul g x y := by
    change (if g = 1 then x * y else ⟨θ (x.val * y.val)⟩) =
      (if g = 1 then x else ⟨θ x.val⟩) * (if g = 1 then y else ⟨θ y.val⟩)
    split_ifs <;> simp [WithInvolutiveAction.ext_iff]

@[simp] theorem galGen_smul_val (x : WithInvolutiveAction θ hθ) : (galGen • x).val = θ x.val := by
  change (if galGen = 1 then x else ⟨θ x.val⟩).val = θ x.val
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h galGen_ne_one]
end WithInvolutiveAction

private theorem aut_eq_one_or_of_finrank_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (τ : E ≃ₐ[F] E) :
    τ = 1 ∨ τ = σ := by
  classical
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by rw [IsGalois.card_aut_eq_finrank F E, hdeg]
  have : Finite (E ≃ₐ[F] E) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  have huniv : ({1, σ} : Finset (E ≃ₐ[F] E)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hσ.symm, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard])
  have hmem : τ ∈ ({1, σ} : Finset (E ≃ₐ[F] E)) := by rw [huniv]; exact Finset.mem_univ τ
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- For any quadratic Galois extension `E / F`, `Multiplicative (ZMod 2) ≃* (E ≃ₐ[F] E)`. -/
noncomputable def galTwoMulEquivGaloisGroup {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hdeg : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) :
    Γ₂ ≃* (E ≃ₐ[F] E) := by
  classical
  have hσ2 : σ * σ = 1 := (aut_eq_one_or_of_finrank_two hdeg hσ (σ * σ)).resolve_right fun h ↦
    hσ (mul_left_cancel (a := σ) (by simpa using h))
  exact
    { toFun := fun g ↦ if g = 1 then 1 else σ, invFun := fun τ ↦ if τ = 1 then 1 else galGen
      left_inv := fun g ↦ by rcases eq_one_or_eq_galGen g with rfl | rfl <;> simp [hσ]
      right_inv := fun τ ↦ by
        rcases aut_eq_one_or_of_finrank_two hdeg hσ τ with rfl | rfl <;> simp [hσ]
      map_mul' := fun g h ↦ by
        rcases eq_one_or_eq_galGen g with rfl | rfl <;>
          rcases eq_one_or_eq_galGen h with rfl | rfl <;> simp [hσ2] }

theorem exists_unique_nontrivial_aut_of_finrank_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hdeg : Module.finrank F E = 2) : ∃! σ : E ≃ₐ[F] E, σ ≠ 1 := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by rw [IsGalois.card_aut_eq_finrank F E, hdeg]
  have : Finite (E ≃ₐ[F] E) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  have : Nontrivial (E ≃ₐ[F] E) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : E ≃ₐ[F] E)
  exact ⟨σ, hσ, fun τ hτ ↦ (aut_eq_one_or_of_finrank_two hdeg hσ τ).resolve_left hτ⟩

end GaloisGroupTwo

/-! #### Opaque Lift Helpers, Abelian `H¹` Group Structure, and Product / Pi Decompositions -/

section AbelianAndProductH1
open NonabelianH1 (Cocycle mk mk_surjective induction_on mk_eq_mk_iff mk_eq_one_iff one_def)

section Lifts
variable {Γ A B β : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
  [MulDistribMulAction Γ A] [Group B] [TopologicalSpace B] [MulDistribMulAction Γ B]

private noncomputable def h1Lift (φ : Cocycle Γ A → β)
    (_hφ : ∀ f f', (∃ a : A, ∀ g, f' g = a⁻¹ * f g * g • a) → φ f = φ f') :
    NonabelianH1 Γ A → β := fun x ↦ φ (Classical.choose (mk_surjective x))

private theorem h1Lift_mk (φ : Cocycle Γ A → β)
    (hφ : ∀ f f', (∃ a : A, ∀ g, f' g = a⁻¹ * f g * g • a) → φ f = φ f') (f : Cocycle Γ A) :
    h1Lift φ hφ (mk f) = φ f :=
  hφ _ _ (mk_eq_mk_iff.mp (Classical.choose_spec (mk_surjective (mk f))))

private noncomputable def h1Lift₂ (φ : Cocycle Γ A → Cocycle Γ B → β)
    (_hφ : ∀ f₁ f₁' f₂ f₂', (∃ a : A, ∀ g, f₁' g = a⁻¹ * f₁ g * g • a) →
      (∃ b : B, ∀ g, f₂' g = b⁻¹ * f₂ g * g • b) → φ f₁ f₂ = φ f₁' f₂') :
    NonabelianH1 Γ A → NonabelianH1 Γ B → β :=
  fun x y ↦ φ (Classical.choose (mk_surjective x)) (Classical.choose (mk_surjective y))

private theorem h1Lift₂_mk (φ : Cocycle Γ A → Cocycle Γ B → β)
    (hφ : ∀ f₁ f₁' f₂ f₂', (∃ a : A, ∀ g, f₁' g = a⁻¹ * f₁ g * g • a) →
      (∃ b : B, ∀ g, f₂' g = b⁻¹ * f₂ g * g • b) → φ f₁ f₂ = φ f₁' f₂')
    (f₁ : Cocycle Γ A) (f₂ : Cocycle Γ B) : h1Lift₂ φ hφ (mk f₁) (mk f₂) = φ f₁ f₂ :=
  hφ _ _ _ _ (mk_eq_mk_iff.mp (Classical.choose_spec (mk_surjective (mk f₁))))
    (mk_eq_mk_iff.mp (Classical.choose_spec (mk_surjective (mk f₂))))
end Lifts

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Pointwise product of `1`-cocycles in a commutative `Γ`-group. -/
def abelianCocycleMul {A : Type*} [CommGroup A] [TopologicalSpace A] [MulDistribMulAction Γ A]
    (f₁ f₂ : Cocycle Γ A) : Cocycle Γ A where
  toFun g := f₁ g * f₂ g; continuous_toFun := continuous_of_discreteTopology
  map_mul' g h := by rw [f₁.apply_mul, f₂.apply_mul, smul_mul', mul_mul_mul_comm]

/-- Pointwise inverse of a `1`-cocycle in a commutative `Γ`-group. -/
def abelianCocycleInv {A : Type*} [CommGroup A] [TopologicalSpace A] [MulDistribMulAction Γ A]
    (f : Cocycle Γ A) : Cocycle Γ A where
  toFun g := (f g)⁻¹; continuous_toFun := continuous_of_discreteTopology
  map_mul' g h := by rw [f.apply_mul, mul_inv, smul_inv', mul_comm]

/-- Canonical `CommGroup` structure on `NonabelianH1 Γ A` for commutative `A` and discrete `Γ`. -/
@[instance_reducible]
noncomputable def commGroupNonabelianH1 {A : Type*} [CommGroup A] [TopologicalSpace A]
    [MulDistribMulAction Γ A] : CommGroup (NonabelianH1 Γ A) := by
  let mulFn := h1Lift₂ (fun f₁ f₂ : Cocycle Γ A ↦ mk (abelianCocycleMul f₁ f₂))
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ mk_eq_mk_iff.mpr ⟨a * b, fun g ↦ by
      change _ * _ = (a * b)⁻¹ * (_ * _) * g • (a * b)
      rw [ha g, hb g, mul_inv, smul_mul']; ac_rfl⟩)
  let invFn := h1Lift (fun f : Cocycle Γ A ↦ mk (abelianCocycleInv f))
    (fun _ _ ⟨a, ha⟩ ↦ mk_eq_mk_iff.mpr ⟨a⁻¹, fun g ↦ by
      change _⁻¹ = (a⁻¹)⁻¹ * _⁻¹ * g • a⁻¹
      rw [ha g, smul_inv', inv_inv, mul_inv, mul_inv, inv_inv]⟩)
  exact
    { mul := mulFn, inv := invFn, one := 1
      mul_assoc := fun x y z ↦ induction_on x fun f₁ ↦ induction_on y fun f₂ ↦
        induction_on z fun f₃ ↦ by
          change mulFn (mulFn _ _) _ = mulFn _ (mulFn _ _); simp only [mulFn, h1Lift₂_mk]
          exact congrArg mk (by ext g; exact mul_assoc (f₁ g) (f₂ g) (f₃ g))
      one_mul := fun x ↦ induction_on x fun f ↦ by
        rw [one_def]; change mulFn _ _ = _; simp only [mulFn, h1Lift₂_mk]
        exact congrArg mk (by ext g; exact one_mul (f g))
      mul_one := fun x ↦ induction_on x fun f ↦ by
        rw [one_def]; change mulFn _ _ = _; simp only [mulFn, h1Lift₂_mk]
        exact congrArg mk (by ext g; exact mul_one (f g))
      inv_mul_cancel := fun x ↦ induction_on x fun f ↦ by
        rw [one_def]; change mulFn (invFn _) _ = _; simp only [mulFn, invFn, h1Lift_mk, h1Lift₂_mk]
        exact congrArg mk (by ext g; exact inv_mul_cancel (f g))
      mul_comm := fun x y ↦ induction_on x fun f₁ ↦ induction_on y fun f₂ ↦ by
        change mulFn _ _ = mulFn _ _; simp only [mulFn, h1Lift₂_mk]
        exact congrArg mk (by ext g; exact mul_comm (f₁ g) (f₂ g)) }

/-- Product decomposition `H¹(Γ, A × B) ≃ H¹(Γ, A) × H¹(Γ, B)`. -/
noncomputable def nonabelianH1ProdEquiv {A B : Type*} [Group A] [TopologicalSpace A]
    [MulDistribMulAction Γ A] [Group B] [TopologicalSpace B] [MulDistribMulAction Γ B] :
    NonabelianH1 Γ (A × B) ≃ NonabelianH1 Γ A × NonabelianH1 Γ B := by
  let toF := h1Lift (fun f : Cocycle Γ (A × B) ↦
      (mk ⟨fun g ↦ (f g).1, continuous_of_discreteTopology,
          fun g h ↦ congrArg Prod.fst (f.apply_mul g h)⟩,
       mk ⟨fun g ↦ (f g).2, continuous_of_discreteTopology,
          fun g h ↦ congrArg Prod.snd (f.apply_mul g h)⟩))
    (fun _ _ ⟨a, ha⟩ ↦ Prod.ext (mk_eq_mk_iff.mpr ⟨a.1, fun g ↦ congrArg Prod.fst (ha g)⟩)
      (mk_eq_mk_iff.mpr ⟨a.2, fun g ↦ congrArg Prod.snd (ha g)⟩))
  let invF := fun p : NonabelianH1 Γ A × NonabelianH1 Γ B ↦
    h1Lift₂ (fun (fA : Cocycle Γ A) (fB : Cocycle Γ B) ↦
        mk ⟨fun g ↦ (fA g, fB g), continuous_of_discreteTopology,
          fun g h ↦ Prod.ext (fA.apply_mul g h) (fB.apply_mul g h)⟩)
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
        mk_eq_mk_iff.mpr ⟨(a, b), fun g ↦ Prod.ext (ha g) (hb g)⟩) p.1 p.2
  exact
    { toFun := toF, invFun := invF
      left_inv := fun x ↦ induction_on x fun f ↦ by
        simp only [toF, invF, h1Lift_mk, h1Lift₂_mk]; exact congrArg mk (by ext g <;> rfl)
      right_inv := fun ⟨x, y⟩ ↦ induction_on x fun fA ↦ induction_on y fun fB ↦ by
        simp only [toF, invF, h1Lift₂_mk, h1Lift_mk]
        exact Prod.ext (congrArg mk (by ext g; rfl)) (congrArg mk (by ext g; rfl)) }

/-- Indexed product decomposition `H¹(Γ, ∀ i, A i) ≃ ∀ i, H¹(Γ, A i)`. -/
noncomputable def nonabelianH1PiEquiv {I : Type*} {A : I → Type*}
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MulDistribMulAction Γ (A i)] :
    NonabelianH1 Γ (∀ i, A i) ≃ ∀ i, NonabelianH1 Γ (A i) := by
  let toF := h1Lift (fun (f : Cocycle Γ (∀ i, A i)) i ↦
      mk ⟨fun g ↦ f g i, continuous_of_discreteTopology, fun g h ↦ congrFun (f.apply_mul g h) i⟩)
    (fun _ _ ⟨a, ha⟩ ↦ funext fun i ↦ mk_eq_mk_iff.mpr ⟨a i, fun g ↦ congrFun (ha g) i⟩)
  let invF : (∀ i, NonabelianH1 Γ (A i)) → NonabelianH1 Γ (∀ i, A i) := fun α ↦
    let rep := fun i ↦ Classical.choose (mk_surjective (α i))
    mk ⟨fun g i ↦ rep i g, continuous_of_discreteTopology,
      fun g h ↦ funext fun i ↦ (rep i).apply_mul g h⟩
  exact
    { toFun := toF, invFun := invF
      left_inv := fun x ↦ induction_on x fun f ↦ by
        simp only [toF, invF, h1Lift_mk]; rw [mk_eq_mk_iff]
        let fi : ∀ i, Cocycle Γ (A i) := fun i ↦
          ⟨fun g ↦ f g i, continuous_of_discreteTopology, fun g h ↦ congrFun (f.apply_mul g h) i⟩
        have hcomp : ∀ i, ∃ a : A i, ∀ g, fi i g =
            a⁻¹ * (Classical.choose (mk_surjective (mk (fi i))) : Cocycle Γ (A i)) g * g • a :=
          fun i ↦ mk_eq_mk_iff.mp (Classical.choose_spec (mk_surjective (mk (fi i))))
        exact ⟨fun i ↦ Classical.choose (hcomp i), fun g ↦ funext fun i ↦
          Classical.choose_spec (hcomp i) g⟩
      right_inv := fun α ↦ funext fun i ↦ by
        simp only [toF, invF, h1Lift_mk]; exact Classical.choose_spec (mk_surjective (α i)) }

@[simp] theorem nonabelianH1PiEquiv_mk {I : Type*} {A : I → Type*}
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MulDistribMulAction Γ (A i)]
    (f : Cocycle Γ (∀ i, A i)) (i : I) :
    nonabelianH1PiEquiv (mk f) i =
      mk ⟨fun g ↦ f g i, continuous_of_discreteTopology, fun g h ↦ congrFun (f.apply_mul g h) i⟩ :=
  by dsimp [nonabelianH1PiEquiv]; exact congrFun (h1Lift_mk _ _ f) i

/-- `nonabelianH1PiEquiv` is multiplicative with respect to `commGroupNonabelianH1`. -/
theorem nonabelianH1PiEquiv_map_mul {I : Type*} {A : I → Type*}
    [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MulDistribMulAction Γ (A i)]
    (x y : NonabelianH1 Γ (∀ i, A i)) :
    let _ : CommGroup (NonabelianH1 Γ (∀ i, A i)) := commGroupNonabelianH1
    let _ : ∀ i, CommGroup (NonabelianH1 Γ (A i)) := fun _ ↦ commGroupNonabelianH1
    nonabelianH1PiEquiv (x * y) = nonabelianH1PiEquiv x * nonabelianH1PiEquiv y := by
  let _ : CommGroup (NonabelianH1 Γ (∀ i, A i)) := commGroupNonabelianH1
  let _ : ∀ i, CommGroup (NonabelianH1 Γ (A i)) := fun _ ↦ commGroupNonabelianH1
  refine induction_on x fun f₁ ↦ induction_on y fun f₂ ↦ funext fun i ↦ ?_
  change nonabelianH1PiEquiv (h1Lift₂ _ _ (mk f₁) (mk f₂)) i =
    h1Lift₂ _ _ (nonabelianH1PiEquiv (mk f₁) i) (nonabelianH1PiEquiv (mk f₂) i)
  simp only [h1Lift₂_mk, nonabelianH1PiEquiv_mk]
  rfl

private noncomputable def h1Congr {A B : Type*} [Group A] [TopologicalSpace A]
    [MulDistribMulAction Γ A] [Group B] [TopologicalSpace B] [MulDistribMulAction Γ B]
    (e : A ≃* B) (he : ∀ (g : Γ) (a : A), e (g • a) = g • e a) :
    NonabelianH1 Γ A ≃ NonabelianH1 Γ B :=
  have he' : ∀ g b, e.symm (g • b) = g • e.symm b := fun g b ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  { toFun := h1Lift (fun f ↦ mk ⟨fun g ↦ e (f g), continuous_of_discreteTopology,
        fun g h ↦ by rw [f.apply_mul, map_mul, he]⟩)
      (fun _ _ ⟨a, ha⟩ ↦ mk_eq_mk_iff.mpr ⟨e a, fun g ↦ by simp [ha g, map_mul, map_inv, he]⟩)
    invFun := h1Lift (fun f ↦ mk ⟨fun g ↦ e.symm (f g), continuous_of_discreteTopology,
        fun g h ↦ by rw [f.apply_mul, map_mul, he']⟩)
      (fun _ _ ⟨a, ha⟩ ↦ mk_eq_mk_iff.mpr ⟨e.symm a, fun g ↦ by simp [ha g, map_mul, map_inv, he']⟩)
    left_inv := fun x ↦ induction_on x fun f ↦ by
      rw [h1Lift_mk, h1Lift_mk]; exact congrArg mk (Cocycle.ext fun g ↦ e.symm_apply_apply (f g))
    right_inv := fun x ↦ induction_on x fun f ↦ by
      rw [h1Lift_mk, h1Lift_mk]; exact congrArg mk (Cocycle.ext fun g ↦ e.apply_symm_apply (f g)) }

end AbelianAndProductH1

/-! #### Norm-1 Torus Action, Hilbert 90 / `H¹` Computation, and Hyperbolic Vanishing -/

section NormOneAndSwapH1
open NonabelianH1 (Cocycle mk induction_on mk_eq_mk_iff mk_eq_one_iff)
open WithInvolutiveAction (galGen_smul_val val_one val_mul val_inv)
local notation "Γ₂" => Multiplicative (ZMod 2)
variable {A : Type*} [CommRing A]

/-- Fixed units `{a ∈ Aˣ | τ(a) = a}` of an involution `τ : A ≃+* A`. -/
def fixedUnits (τ : A ≃+* A) : Subgroup Aˣ where
  carrier := {a : Aˣ | Units.map τ.toMonoidHom a = a}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢; rw [ha]

theorem fixedUnits_def (τ : A ≃+* A) :
    (fixedUnits τ : Set Aˣ) = {a : Aˣ | Units.map τ.toMonoidHom a = a} := by rfl

@[simp] theorem mem_fixedUnits_iff {τ : A ≃+* A} {a : Aˣ} :
    a ∈ fixedUnits τ ↔ Units.map τ.toMonoidHom a = a := by rfl

theorem mem_fixedUnits_val_iff {τ : A ≃+* A} {a : Aˣ} :
    a ∈ fixedUnits τ ↔ τ (a : A) = (a : A) := by rw [mem_fixedUnits_iff, Units.ext_iff]; rfl

/-- The norm homomorphism `Aˣ →* fixedUnits τ` sending `x ↦ x * τ(x)`. -/
def involutionNormHom (τ : A ≃+* A) (hτ : Function.Involutive τ) : Aˣ →* fixedUnits τ where
  toFun x := ⟨x * Units.map τ.toMonoidHom x, mem_fixedUnits_val_iff.mpr (by
    change τ ((x : A) * τ (x : A)) = (x : A) * τ (x : A); rw [map_mul, hτ (x : A), mul_comm])⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext; change (x : A) * (y : A) * τ ((x : A) * (y : A)) =
      ((x : A) * τ (x : A)) * ((y : A) * τ (y : A)); rw [map_mul]; ring

/-- The norm subgroup `N(Aˣ) ≤ fixedUnits τ`. -/
def involutionNormSubgroup (τ : A ≃+* A) (hτ : Function.Involutive τ) : Subgroup (fixedUnits τ) :=
  (involutionNormHom τ hτ).range

theorem involutionNormSubgroup_def (τ : A ≃+* A) (hτ : Function.Involutive τ) :
    involutionNormSubgroup τ hτ = (involutionNormHom τ hτ).range := by rfl

theorem mem_involutionNormSubgroup_iff {τ : A ≃+* A} {hτ : Function.Involutive τ}
    {a : fixedUnits τ} :
    a ∈ involutionNormSubgroup τ hτ ↔ ∃ x : Aˣ, x * Units.map τ.toMonoidHom x = a.1 := by
  simp only [involutionNormSubgroup_def, MonoidHom.mem_range, Subtype.ext_iff]; rfl

/-- Involutive automorphism `x ↦ (τ x)⁻¹` on `Aˣ`. -/
def normOneTwistAut (τ : A ≃+* A) (hτ : Function.Involutive τ) : MulAut Aˣ where
  toFun x := (Units.map τ.toMonoidHom x)⁻¹; invFun x := (Units.map τ.toMonoidHom x)⁻¹
  left_inv x := by
    change (Units.map τ.toMonoidHom (Units.map τ.toMonoidHom x)⁻¹)⁻¹ = x
    rw [map_inv, inv_inv]; exact Units.ext (hτ (x : A))
  right_inv x := by
    change (Units.map τ.toMonoidHom (Units.map τ.toMonoidHom x)⁻¹)⁻¹ = x
    rw [map_inv, inv_inv]; exact Units.ext (hτ (x : A))
  map_mul' x y := by rw [map_mul, mul_inv, mul_comm]

theorem normOneTwistAut_involutive (τ : A ≃+* A) (hτ : Function.Involutive τ) :
    Function.Involutive (normOneTwistAut τ hτ) := (normOneTwistAut τ hτ).left_inv

/-- `Aˣ` equipped with the discrete topology and `galGen • x = (τ x)⁻¹`. -/
abbrev WithNormOneAction (τ : A ≃+* A) (hτ : Function.Involutive τ) :=
  WithInvolutiveAction (normOneTwistAut τ hτ) (normOneTwistAut_involutive τ hτ)

theorem fixed_iff_mem_involutionNormOne {τ : A ≃+* A} {hτ : Function.Involutive τ}
    (x : WithNormOneAction τ hτ) : galGen • x = x ↔ x.val ∈ involutionNormOne τ := by
  rw [WithInvolutiveAction.ext_iff, galGen_smul_val, mem_involutionNormOne_iff]
  exact inv_eq_iff_mul_eq_one

noncomputable instance instCommGroupH1NormOne {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    (τ : A ≃+* A) (hτ : Function.Involutive τ) :
    CommGroup (NonabelianH1 Γ₂ (WithNormOneAction τ hτ)) := commGroupNonabelianH1

variable {tΓ : TopologicalSpace Γ₂}

/-- Any `1`-cocycle for `WithNormOneAction τ hτ` takes a `τ`-fixed value at `galGen`. -/
theorem normOneCocycle_galGen_mem_fixed {τ : A ≃+* A} {hτ : Function.Involutive τ}
    (f : Cocycle Γ₂ (WithNormOneAction τ hτ)) : (f galGen).val ∈ fixedUnits τ := by
  rw [mem_fixedUnits_iff]
  have hmul := congrArg WithInvolutiveAction.val (f.apply_mul galGen galGen)
  rw [galGen_mul_galGen, f.apply_one] at hmul
  simp only [val_one, val_mul, galGen_smul_val] at hmul
  exact (mul_inv_eq_one.mp hmul.symm).symm

variable [@DiscreteTopology Γ₂ tΓ]

/-- **Hilbert 90 / `H¹` of a norm-1 torus**:
`H¹(Γ, WithNormOneAction τ hτ) ≃* fixedUnits τ ⧸ involutionNormSubgroup τ hτ`. -/
noncomputable def h1NormOneTorusMulEquiv (τ : A ≃+* A) (hτ : Function.Involutive τ) :
    NonabelianH1 Γ₂ (WithNormOneAction τ hτ) ≃* (fixedUnits τ ⧸ involutionNormSubgroup τ hτ) := by
  let toQ : Cocycle Γ₂ (WithNormOneAction τ hτ) → fixedUnits τ ⧸ involutionNormSubgroup τ hτ :=
    fun f ↦ QuotientGroup.mk ⟨(f galGen).val, normOneCocycle_galGen_mem_fixed f⟩
  have hwd : ∀ f f' : Cocycle Γ₂ (WithNormOneAction τ hτ),
      (∃ a, ∀ g, f' g = a⁻¹ * f g * g • a) → toQ f = toQ f' := by
    rintro f f' ⟨a, ha⟩; dsimp [toQ]; rw [QuotientGroup.eq, mem_involutionNormSubgroup_iff]
    refine ⟨a.val⁻¹, ?_⟩
    have hval := congrArg WithInvolutiveAction.val (ha galGen)
    simp only [val_mul, val_inv, galGen_smul_val] at hval
    change a.val⁻¹ * Units.map τ.toMonoidHom a.val⁻¹ = (f galGen).val⁻¹ * (f' galGen).val
    rw [hval, map_inv]
    change a.val⁻¹ * (Units.map τ.toMonoidHom a.val)⁻¹ =
      (f galGen).val⁻¹ * (a.val⁻¹ * (f galGen).val * (Units.map τ.toMonoidHom a.val)⁻¹)
    rw [mul_comm a.val⁻¹ (f galGen).val, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  let fromFixed : fixedUnits τ → Cocycle Γ₂ (WithNormOneAction τ hτ) := fun a ↦
    ⟨fun g ↦ if g = 1 then 1 else ⟨a.1⟩, continuous_of_discreteTopology, fun g h ↦ by
      rcases eq_one_or_eq_galGen g with rfl | rfl <;>
        rcases eq_one_or_eq_galGen h with rfl | rfl
      · simp
      · simp
      · simp
      · simp only [galGen_mul_galGen, ↓reduceIte, galGen_ne_one]
        apply WithInvolutiveAction.ext; simp only [val_one, val_mul, galGen_smul_val]
        change (1 : Aˣ) = a.1 * (Units.map τ.toMonoidHom a.1)⁻¹
        rw [mem_fixedUnits_iff.mp a.2, mul_inv_cancel]⟩
  have hfg : ∀ a : fixedUnits τ, (fromFixed a galGen).val = a.1 := fun a ↦ by simp [fromFixed]
  have hwd_inv : ∀ a b : fixedUnits τ,
      (QuotientGroup.mk a : fixedUnits τ ⧸ involutionNormSubgroup τ hτ) = QuotientGroup.mk b →
      mk (fromFixed a) = mk (fromFixed b) := by
    intro a b hab; rw [QuotientGroup.eq, mem_involutionNormSubgroup_iff] at hab
    obtain ⟨x, hx⟩ := hab; rw [mk_eq_mk_iff]; refine ⟨⟨x⁻¹⟩, fun g ↦ ?_⟩
    rcases eq_one_or_eq_galGen g with rfl | rfl
    · simp [fromFixed]
    · apply WithInvolutiveAction.ext; rw [val_mul, val_mul, val_inv, galGen_smul_val, hfg, hfg]
      change b.1 = (x⁻¹)⁻¹ * a.1 * (Units.map τ.toMonoidHom x⁻¹)⁻¹
      rw [inv_inv, map_inv, inv_inv]
      have hx' : x * Units.map τ.toMonoidHom x = a.1⁻¹ * b.1 := hx
      calc b.1 = a.1 * (a.1⁻¹ * b.1) := by group
        _ = a.1 * (x * Units.map τ.toMonoidHom x) := by rw [← hx']
        _ = x * a.1 * Units.map τ.toMonoidHom x := by ac_rfl
  exact
    { toFun := h1Lift toQ hwd
      invFun := Quotient.lift (fun a ↦ mk (fromFixed a))
        (fun a b h ↦ hwd_inv a b (Quotient.sound h))
      left_inv := fun x ↦ induction_on x fun f ↦ by
        rw [h1Lift_mk]; apply congrArg mk; ext g
        rcases eq_one_or_eq_galGen g with rfl | rfl <;> simp [fromFixed, f.apply_one]
      right_inv := fun q ↦ Quotient.inductionOn' q fun a ↦ by
        change h1Lift toQ hwd (mk (fromFixed a)) = QuotientGroup.mk a
        rw [h1Lift_mk]; exact congrArg QuotientGroup.mk (Subtype.ext (hfg a))
      map_mul' := fun x y ↦ induction_on x fun f₁ ↦ induction_on y fun f₂ ↦ by
        change h1Lift toQ hwd (h1Lift₂ _ _ _ _) = _
        rw [h1Lift₂_mk, h1Lift_mk, h1Lift_mk, h1Lift_mk]
        dsimp [toQ, abelianCocycleMul]; rw [← QuotientGroup.mk_mul]; rfl }

/-- Equivalence version of `h1NormOneTorusMulEquiv`. -/
noncomputable def h1NormOneTorusEquiv (τ : A ≃+* A) (hτ : Function.Involutive τ) :
    NonabelianH1 Γ₂ (WithNormOneAction τ hτ) ≃ (fixedUnits τ ⧸ involutionNormSubgroup τ hτ) :=
  (h1NormOneTorusMulEquiv τ hτ).toEquiv

@[simp] theorem h1NormOneTorusMulEquiv_mk (τ : A ≃+* A) (hτ : Function.Involutive τ)
    (f : Cocycle Γ₂ (WithNormOneAction τ hτ)) :
    h1NormOneTorusMulEquiv τ hτ (mk f) =
      QuotientGroup.mk ⟨(f galGen).val, normOneCocycle_galGen_mem_fixed f⟩ := by
  dsimp [h1NormOneTorusMulEquiv]; exact h1Lift_mk _ _ f

/-- Swap automorphism `(x, y) ↦ (y, x)` on `Lˣ × Lˣ`. -/
def swapUnitsAut (L : Type*) [CommRing L] : MulAut (Lˣ × Lˣ) where
  toFun p := (p.2, p.1); invFun p := (p.2, p.1)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

theorem swapUnitsAut_involutive (L : Type*) [CommRing L] :
    Function.Involutive (swapUnitsAut L) := fun _ ↦ rfl

/-- `Lˣ × Lˣ` with discrete topology and hyperbolic swap action `galGen • (x, y) = (y, x)`. -/
abbrev WithSwapAction (L : Type*) [CommRing L] :=
  WithInvolutiveAction (swapUnitsAut L) (swapUnitsAut_involutive L)

omit [@DiscreteTopology Γ₂ tΓ] in
/-- **Vanishing of `H¹` for hyperbolic / swap tori (Shapiro + Hilbert 90)**. -/
theorem subsingleton_h1_swapTorus (L : Type*) [CommRing L] :
    Subsingleton (NonabelianH1 Γ₂ (WithSwapAction L)) := by
  have h1 : ∀ z : NonabelianH1 Γ₂ (WithSwapAction L), z = 1 := fun z ↦ induction_on z fun f ↦ by
    rw [mk_eq_one_iff]
    have hmul := congrArg WithInvolutiveAction.val (f.apply_mul galGen galGen)
    rw [galGen_mul_galGen, f.apply_one] at hmul
    simp only [val_one, val_mul, galGen_smul_val] at hmul
    have h12 : (f galGen).val.1 * (f galGen).val.2 = 1 := congrArg Prod.fst hmul.symm
    refine ⟨⟨((f galGen).val.1⁻¹, 1)⟩, fun g ↦ ?_⟩
    rcases eq_one_or_eq_galGen g with rfl | rfl
    · simp [f.apply_one]
    · apply WithInvolutiveAction.ext; rw [val_mul, val_inv, galGen_smul_val]
      exact Prod.ext (by simp [swapUnitsAut])
        (by simp [swapUnitsAut, eq_inv_of_mul_eq_one_right h12])
  exact Subsingleton.intro fun x y ↦ by rw [h1 x, h1 y]

omit [@DiscreteTopology Γ₂ tΓ] in
/-- Vanishing of `H¹` for `WithNormOneAction (swapRingEquiv L)`. -/
theorem subsingleton_h1_normOne_swap (L : Type*) [CommRing L] :
    Subsingleton (NonabelianH1 Γ₂
      (WithNormOneAction (swapRingEquiv L) (swapRingEquiv_involutive L))) := by
  have h1 : ∀ z : NonabelianH1 Γ₂
      (WithNormOneAction (swapRingEquiv L) (swapRingEquiv_involutive L)), z = 1 :=
    fun z ↦ induction_on z fun f ↦ by
      rw [mk_eq_one_iff]
      have h12 : (MulEquiv.prodUnits (f galGen).val).2 = (MulEquiv.prodUnits (f galGen).val).1 :=
        Units.ext (congrArg Prod.fst (congrArg Units.val (normOneCocycle_galGen_mem_fixed f)))
      let u : Lˣ := (MulEquiv.prodUnits (f galGen).val).1
      refine ⟨⟨MulEquiv.prodUnits.symm (u⁻¹, 1)⟩, fun g ↦ ?_⟩
      rcases eq_one_or_eq_galGen g with rfl | rfl
      · simp [f.apply_one]
      · apply WithInvolutiveAction.ext; rw [val_mul, val_inv, galGen_smul_val]
        apply Units.ext; apply Prod.ext
        · change (u : L) = ((u⁻¹)⁻¹ : Lˣ) * (1⁻¹ : Lˣ); simp
        · change ((MulEquiv.prodUnits (f galGen).val).2 : L) = (1⁻¹ : Lˣ) * ((u⁻¹)⁻¹ : Lˣ)
          simp [h12, u]
  exact Subsingleton.intro fun x y ↦ by rw [h1 x, h1 y]

/-- **`H¹` of a product unitary torus**: swap factors vanish and `H¹(Γ, T)` reduces canonically
to `∀ i : I, fixedUnits (τ i) ⧸ involutionNormSubgroup (τ i) (hτ i)`. -/
noncomputable def h1UnitaryTorusEquiv {I J : Type*} {Ei : I → Type*} {Lj : J → Type*}
    [∀ i, CommRing (Ei i)] [∀ j, CommRing (Lj j)] (τ : ∀ i, Ei i ≃+* Ei i)
    (hτ : ∀ i, Function.Involutive (τ i)) :
    NonabelianH1 Γ₂ (WithNormOneAction (productAlgebraInvolution (L := Lj) τ)
        (productAlgebraInvolution_involutive hτ)) ≃
      ∀ i : I, fixedUnits (τ i) ⧸ involutionNormSubgroup (τ i) (hτ i) := by
  let eU : WithNormOneAction (productAlgebraInvolution (L := Lj) τ)
        (productAlgebraInvolution_involutive hτ) ≃*
      (∀ i : I, WithNormOneAction (τ i) (hτ i)) ×
        (∀ j : J, WithNormOneAction (swapRingEquiv (Lj j)) (swapRingEquiv_involutive (Lj j))) :=
    { toFun := fun x ↦ (fun i ↦ ⟨MulEquiv.piUnits (MulEquiv.prodUnits x.val).1 i⟩,
        fun j ↦ ⟨MulEquiv.piUnits (MulEquiv.prodUnits x.val).2 j⟩)
      invFun := fun p ↦ ⟨MulEquiv.prodUnits.symm
        (MulEquiv.piUnits.symm fun i ↦ (p.1 i).val, MulEquiv.piUnits.symm fun j ↦ (p.2 j).val)⟩
      left_inv := fun _ ↦ WithInvolutiveAction.ext (Units.ext (Prod.ext rfl rfl))
      right_inv := fun _ ↦ Prod.ext (funext fun _ ↦ WithInvolutiveAction.ext (Units.ext rfl))
        (funext fun _ ↦ WithInvolutiveAction.ext (Units.ext rfl))
      map_mul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ WithInvolutiveAction.ext (Units.ext rfl))
        (funext fun _ ↦ WithInvolutiveAction.ext (Units.ext rfl)) }
  have he : ∀ (g : Γ₂) x, eU (g • x) = g • eU x := fun g x ↦ by
    rcases eq_one_or_eq_galGen g with rfl | rfl
    · simp
    · exact Prod.ext
        (funext fun i ↦ WithInvolutiveAction.ext (Units.ext (by
          simp only [eU, MulEquiv.coe_mk, Equiv.coe_fn_mk, Prod.smul_mk, Pi.smul_apply,
            galGen_smul_val]; rfl)))
        (funext fun j ↦ WithInvolutiveAction.ext (Units.ext (by
          simp only [eU, MulEquiv.coe_mk, Equiv.coe_fn_mk, Prod.smul_mk, Pi.smul_apply,
            galGen_smul_val]; rfl)))
  have : ∀ j : J, Subsingleton (NonabelianH1 Γ₂
      (WithNormOneAction (swapRingEquiv (Lj j)) (swapRingEquiv_involutive (Lj j)))) :=
    fun j ↦ subsingleton_h1_normOne_swap (Lj j)
  let _ : Unique (∀ j : J, NonabelianH1 Γ₂
      (WithNormOneAction (swapRingEquiv (Lj j)) (swapRingEquiv_involutive (Lj j)))) :=
    { default := fun _ ↦ 1, uniq := fun f ↦ funext fun j ↦ Subsingleton.elim (f j) 1 }
  exact (h1Congr eU he).trans (nonabelianH1ProdEquiv.trans
    ((Equiv.prodCongr (nonabelianH1PiEquiv.trans
      (Equiv.piCongrRight fun i ↦ h1NormOneTorusEquiv (τ i) (hτ i))) nonabelianH1PiEquiv).trans
      (Equiv.prodUnique _ _)))

/-! #### Local Field Specialization via `hilbertSymbolHom` -/

section LocalSignSpecialization
variable {F : Type*} [Field F]

/-- Quadratic conjugation `⟨x, y⟩ ↦ ⟨x, -y⟩` on `QuadraticAlgebra F a 0`. -/
def quadraticConj (a : F) : QuadraticAlgebra F a 0 ≃+* QuadraticAlgebra F a 0 where
  toFun z := star z; invFun z := star z; left_inv z := star_star z; right_inv z := star_star z
  map_mul' z w := by rw [star_mul, mul_comm]
  map_add' z w := star_add z w

@[simp] theorem quadraticConj_apply (a : F) (z : QuadraticAlgebra F a 0) :
    quadraticConj a z = star z := by rfl

theorem quadraticConj_involutive (a : F) : Function.Involutive (quadraticConj a) := star_star

private theorem hilbertSymbolHom_surjective (a : Fˣ)
    (hindex : (quadraticNormSubgroup (a : F)).index = 2) :
    Function.Surjective (hilbertSymbolHom a (hindex ▸ dvd_rfl)) := fun ε ↦ by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, by rw [hilbertSymbolHom_apply, hilbertSymbol_one_right]⟩
  · obtain ⟨b, hb⟩ := exists_hilbertSymbol_eq_neg_one_of_index_eq_two a hindex
    exact ⟨b, by rw [hilbertSymbolHom_apply, hb]⟩

private theorem fixedUnits_quadraticConj_im_eq_zero (h2 : (2 : F) ≠ 0) (a : F)
    (u : fixedUnits (quadraticConj a)) : (u.1 : QuadraticAlgebra F a 0).im = 0 := by
  have hfix := congrArg QuadraticAlgebra.im (mem_fixedUnits_val_iff.mp u.2)
  simp only [quadraticConj_apply, QuadraticAlgebra.im_star] at hfix
  exact (mul_eq_zero.mp (show (2 : F) * _ = 0 by linear_combination -hfix)).resolve_left h2

/-- `Fˣ ⧸ quadraticNormSubgroup (a : F) ≃* ℤˣ` when the norm index is `2`. -/
noncomputable def localNormQuotientEquivSign (a : Fˣ)
    (hindex : (quadraticNormSubgroup (a : F)).index = 2) :
    (Fˣ ⧸ quadraticNormSubgroup (a : F)) ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_hilbertSymbolHom a (hindex ▸ dvd_rfl)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (hilbertSymbolHom a (hindex ▸ dvd_rfl))
      (hilbertSymbolHom_surjective a hindex))

@[simp] theorem localNormQuotientEquivSign_mk (a : Fˣ)
    (hindex : (quadraticNormSubgroup (a : F)).index = 2) (b : Fˣ) :
    localNormQuotientEquivSign a hindex (QuotientGroup.mk b) = hilbertSymbol a b := by
  change hilbertSymbolHom a (hindex ▸ dvd_rfl) b = hilbertSymbol a b
  exact hilbertSymbolHom_apply a _ b

/-- When `2 ≠ 0` in `F`, `fixedUnits (quadraticConj a) ≃* Fˣ`. -/
def fixedUnitsQuadraticConjEquiv (h2 : (2 : F) ≠ 0) (a : F) :
    fixedUnits (quadraticConj a) ≃* Fˣ where
  toFun u :=
    ⟨(u.1 : QuadraticAlgebra F a 0).re,
      ((u.1⁻¹ : (QuadraticAlgebra F a 0)ˣ) : QuadraticAlgebra F a 0).re,
      by have h := congrArg QuadraticAlgebra.re (Units.mul_inv u.1)
         simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
           fixedUnits_quadraticConj_im_eq_zero h2 a u, mul_zero, zero_mul, add_zero] at h; exact h,
      by have h := congrArg QuadraticAlgebra.re (Units.inv_mul u.1)
         simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
           fixedUnits_quadraticConj_im_eq_zero h2 a u, mul_zero, add_zero] at h; exact h⟩
  invFun x := ⟨Units.map (algebraMap F (QuadraticAlgebra F a 0)).toMonoidHom x, by
    rw [mem_fixedUnits_val_iff]; change star (algebraMap F (QuadraticAlgebra F a 0) (x : F)) = _
    rw [QuadraticAlgebra.algebraMap_eq]; ext <;> simp⟩
  left_inv u := Subtype.ext (Units.ext (by
    change algebraMap F (QuadraticAlgebra F a 0) (u.1 : QuadraticAlgebra F a 0).re = u.1
    rw [QuadraticAlgebra.algebraMap_eq]; ext <;> simp [fixedUnits_quadraticConj_im_eq_zero h2 a u]))
  right_inv x := Units.ext (by
    change (algebraMap F (QuadraticAlgebra F a 0) (x : F)).re = (x : F)
    rw [QuadraticAlgebra.algebraMap_eq]; rfl)
  map_mul' u v := Units.ext (by
    change ((u.1 : QuadraticAlgebra F a 0) * (v.1 : QuadraticAlgebra F a 0)).re = _
    simp [QuadraticAlgebra.re_mul, fixedUnits_quadraticConj_im_eq_zero h2 a u])

/-- **Local norm-1 torus `H¹` sign isomorphism**. -/
noncomputable def h1LocalNormOneEquivSign (h2 : (2 : F) ≠ 0) (a : Fˣ)
    (hindex : (quadraticNormSubgroup (a : F)).index = 2) :
    NonabelianH1 Γ₂
        (WithNormOneAction (quadraticConj (a : F)) (quadraticConj_involutive (a : F))) ≃* ℤˣ := by
  let eFix := fixedUnitsQuadraticConjEquiv h2 (a : F)
  let φ : fixedUnits (quadraticConj (a : F)) →* ℤˣ :=
    (hilbertSymbolHom a (hindex ▸ dvd_rfl)).comp eFix.toMonoidHom
  have hker : φ.ker = involutionNormSubgroup (quadraticConj (a : F))
      (quadraticConj_involutive (a : F)) := by
    ext u
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, ker_hilbertSymbolHom,
      mem_quadraticNormSubgroup_iff, mem_involutionNormSubgroup_iff]
    constructor
    · rintro ⟨z, hz⟩; refine ⟨z, Units.ext ?_⟩; ext
      · change ((z : QuadraticAlgebra F (a : F) 0) * star (z : QuadraticAlgebra F (a : F) 0)).re = _
        have hre : (eFix.toMonoidHom u : F) = (u.1 : QuadraticAlgebra F (a : F) 0).re := rfl
        rw [← hre, ← hz, QuadraticAlgebra.norm_def]
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star]; ring
      · change ((z : QuadraticAlgebra F (a : F) 0) * star (z : QuadraticAlgebra F (a : F) 0)).im = _
        rw [fixedUnits_quadraticConj_im_eq_zero h2 (a : F) u]
        simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star]; ring
    · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩
      have hre := congrArg (fun w : QuadraticAlgebra F (a : F) 0 ↦ w.re) (congrArg Units.val hz)
      change (z : QuadraticAlgebra F (a : F) 0).norm = (u.1 : QuadraticAlgebra F (a : F) 0).re
      rw [← hre, QuadraticAlgebra.norm_def]
      change (z : QuadraticAlgebra F (a : F) 0).re * (z : QuadraticAlgebra F (a : F) 0).re +
          0 * _ * _ - (a : F) * _ * _ =
        ((z : QuadraticAlgebra F (a : F) 0) * star (z : QuadraticAlgebra F (a : F) 0)).re
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring
  exact (h1NormOneTorusMulEquiv (quadraticConj (a : F)) (quadraticConj_involutive (a : F))).trans
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ
        ((hilbertSymbolHom_surjective a hindex).comp eFix.surjective)))

/-- Product of `r` local non-split quadratic norm-1 factors has `H¹(Γ, T) ≃ (Fin r → ℤˣ)`. -/
noncomputable def h1LocalNormOnePiEquivSign {r : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2) :
    NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
        (quadraticConj_involutive (a i : F))) ≃ (Fin r → ℤˣ) :=
  nonabelianH1PiEquiv.trans
    (Equiv.piCongrRight fun i ↦ (h1LocalNormOneEquivSign h2 (a i) (hindex i)).toEquiv)

theorem card_h1LocalNormOnePi {r : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2) :
    Nat.card (NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
        (quadraticConj_involutive (a i : F)))) = 2 ^ r := by
  have h2card : Fintype.card ℤˣ = 2 := by decide
  rw [Nat.card_congr (h1LocalNormOnePiEquivSign h2 a hindex), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, h2card]

end LocalSignSpecialization
end NormOneAndSwapH1

/-! ### Part 3: `H¹(Γ, U(n, H))`, Hermitian Discriminant, and Rational Conjugacy Invariants -/

section UnitaryH1AndConjugacy
open NonabelianH1 (Cocycle mk induction_on mk_eq_mk_iff mk_eq_one_iff one_def)
open WithInvolutiveAction (galGen_smul_val val_one val_mul val_inv)
local notation "Γ₂" => Multiplicative (ZMod 2)
variable {E : Type*} [Field E] {n : ℕ}

section UnitaryTwist
variable (σ : E ≃+* E) (hσ : Function.Involutive σ) (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1)

/-- The twisted involutive automorphism `g ↦ H⁻¹ * ((g.map σ)ᵀ)⁻¹ * H` of `GL (Fin n) E`. -/
def unitaryTwistAut : MulAut (GL (Fin n) E) :=
  have hH_st : sigmaTransposeGL (σ : E →+* E) H = H := Units.ext hH
  have hσ' : Function.Involutive (σ : E →+* E) := hσ
  { toFun := fun g ↦ H⁻¹ * (sigmaTransposeGL (σ : E →+* E) g)⁻¹ * H
    invFun := fun g ↦ H⁻¹ * (sigmaTransposeGL (σ : E →+* E) g)⁻¹ * H
    left_inv := fun g ↦ by
      simp only [sigmaTransposeGL_mul, sigmaTransposeGL_inv, hH_st,
        sigmaTransposeGL_sigmaTransposeGL hσ', _root_.mul_inv_rev, mul_assoc]; group
    right_inv := fun g ↦ by
      simp only [sigmaTransposeGL_mul, sigmaTransposeGL_inv, hH_st,
        sigmaTransposeGL_sigmaTransposeGL hσ', _root_.mul_inv_rev, mul_assoc]; group
    map_mul' := fun g k ↦ by
      simp only [sigmaTransposeGL_mul, _root_.mul_inv_rev, mul_assoc]
      rw [← mul_assoc H H⁻¹, mul_inv_cancel, one_mul] }

theorem unitaryTwistAut_apply (g : GL (Fin n) E) :
    unitaryTwistAut σ hσ H hH g = H⁻¹ * (sigmaTransposeGL (σ : E →+* E) g)⁻¹ * H := by rfl

theorem unitaryTwistAut_involutive : Function.Involutive (unitaryTwistAut σ hσ H hH) :=
  (unitaryTwistAut σ hσ H hH).left_inv

/-- Fixed points of `unitaryTwistAut σ hσ H hH` are precisely `unitaryGroup σ H.1`. -/
theorem unitaryTwistAut_eq_self_iff (g : GL (Fin n) E) :
    unitaryTwistAut σ hσ H hH g = g ↔ g ∈ unitaryGroup (σ : E →+* E) H.1 := by
  rw [unitaryTwistAut_apply, mem_unitaryGroup_iff]
  constructor <;> intro hg
  · have h2 := congrArg (fun x ↦ sigmaTransposeGL (σ : E →+* E) g * H * x) hg
    simp only [← mul_assoc] at h2
    rw [mul_assoc (sigmaTransposeGL (σ : E →+* E) g) H H⁻¹, mul_inv_cancel, mul_one,
      mul_inv_cancel, one_mul] at h2; exact congrArg Units.val h2.symm
  · have h1 : sigmaTransposeGL (σ : E →+* E) g * H * g = H := Units.ext hg
    calc H⁻¹ * (sigmaTransposeGL (σ : E →+* E) g)⁻¹ * H
        = H⁻¹ * (sigmaTransposeGL (σ : E →+* E) g)⁻¹ *
            (sigmaTransposeGL (σ : E →+* E) g * H * g) := by rw [h1]
      _ = g := by group

/-- `GL (Fin n) E` with discrete topology and twisted action `unitaryTwistAut σ hσ H hH`. -/
abbrev WithUnitaryAction :=
  WithInvolutiveAction (unitaryTwistAut σ hσ H hH) (unitaryTwistAut_involutive σ hσ H hH)

/-- Continuous `Γ`-equivariant determinant map `WithUnitaryAction →ₜ* WithNormOneAction`. -/
def unitaryDetHom : WithUnitaryAction σ hσ H hH →ₜ* WithNormOneAction σ hσ where
  toFun g := ⟨Matrix.GeneralLinearGroup.det g.val⟩
  map_one' := WithInvolutiveAction.ext (map_one Matrix.GeneralLinearGroup.det)
  map_mul' g k := WithInvolutiveAction.ext (map_mul Matrix.GeneralLinearGroup.det g.val k.val)
  continuous_toFun := continuous_of_discreteTopology

theorem unitaryDetHom_smul (s : Γ₂) (g : WithUnitaryAction σ hσ H hH) :
    unitaryDetHom σ hσ H hH (s • g) = s • unitaryDetHom σ hσ H hH g := by
  rcases eq_one_or_eq_galGen s with rfl | rfl
  · simp
  · apply WithInvolutiveAction.ext; rw [galGen_smul_val]
    change Matrix.GeneralLinearGroup.det (galGen • g).val =
      (Units.map σ.toMonoidHom (Matrix.GeneralLinearGroup.det g.val))⁻¹
    rw [galGen_smul_val, unitaryTwistAut_apply, map_mul, map_mul, map_inv, map_inv,
      mul_comm _ (Matrix.GeneralLinearGroup.det H), ← mul_assoc, mul_inv_cancel, one_mul]
    congr 1; apply Units.ext; change ((g.val.1.map σ)ᵀ).det = σ g.val.1.det
    rw [Matrix.det_transpose]; exact (RingHom.map_det (σ : E →+* E) g.val.1).symm

variable {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]

/-- **Hermitian discriminant invariant**: `[c] ↦ [det (c galGen)]`. -/
noncomputable def hermitianDiscInvariant :
    NonabelianH1 Γ₂ (WithUnitaryAction σ hσ H hH) →
      (fixedUnits σ ⧸ involutionNormSubgroup σ hσ) :=
  fun α ↦ h1NormOneTorusMulEquiv σ hσ
    (NonabelianH1.map (ContinuousMonoidHom.id _) (unitaryDetHom σ hσ H hH)
      (fun s g ↦ by simpa using unitaryDetHom_smul σ hσ H hH s g) α)

theorem hermitianDiscInvariant_mk (f : Cocycle Γ₂ (WithUnitaryAction σ hσ H hH)) :
    hermitianDiscInvariant σ hσ H hH (mk f) =
      QuotientGroup.mk ⟨Matrix.GeneralLinearGroup.det (f galGen).val, by
        rw [mem_fixedUnits_iff]
        have h := congrArg (unitaryDetHom σ hσ H hH) (f.apply_mul galGen galGen)
        rw [galGen_mul_galGen, f.apply_one, map_one, map_mul, unitaryDetHom_smul] at h
        have hval := congrArg WithInvolutiveAction.val h
        simp only [val_one, val_mul, galGen_smul_val] at hval
        exact (mul_inv_eq_one.mp hval.symm).symm⟩ := by
  dsimp [hermitianDiscInvariant]; rw [NonabelianH1.map_mk, h1NormOneTorusMulEquiv_mk]
  apply congrArg (QuotientGroup.mk (s := involutionNormSubgroup σ hσ)); apply Subtype.ext
  change ((Cocycle.map (ContinuousMonoidHom.id _) (unitaryDetHom σ hσ H hH) _ f) galGen).val = _
  rw [Cocycle.map_apply]; simp [unitaryDetHom]

@[simp] theorem hermitianDiscInvariant_one : hermitianDiscInvariant σ hσ H hH 1 = 1 := by
  dsimp [hermitianDiscInvariant]; rw [NonabelianH1.map_one, map_one]
end UnitaryTwist

variable {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]

/-- Diagonal embedding `(Fin n → WithNormOneAction σ hσ) →ₜ* WithUnitaryAction σ hσ H hH`. -/
def diagTorusEmbed (σ : E ≃+* E) (hσ : Function.Involutive σ) (h : Fin n → E)
    (hh_ne : ∀ i, h i ≠ 0) (hh_fix : ∀ i, σ (h i) = h i) :
    (Fin n → WithNormOneAction σ hσ) →ₜ*
      WithUnitaryAction σ hσ (diagonalGL h hh_ne) (diagonalGL_hermitian σ h hh_ne hh_fix) where
  toFun u := ⟨diagonalGL (fun i ↦ ((u i).val : E)) (fun i ↦ (u i).val.ne_zero)⟩
  map_one' := WithInvolutiveAction.ext (Units.ext (by ext i j; by_cases hij : i = j <;> simp [hij]))
  map_mul' u v := WithInvolutiveAction.ext (Units.ext (by
    change Matrix.diagonal (fun i ↦ ((u i).val : E) * ((v i).val : E)) =
      Matrix.diagonal (fun i ↦ ((u i).val : E)) * Matrix.diagonal (fun i ↦ ((v i).val : E))
    rw [Matrix.diagonal_mul_diagonal]))
  continuous_toFun := continuous_of_discreteTopology

theorem diagTorusEmbed_smul (σ : E ≃+* E) (hσ : Function.Involutive σ) (h : Fin n → E)
    (hh_ne : ∀ i, h i ≠ 0) (hh_fix : ∀ i, σ (h i) = h i)
    (s : Γ₂) (u : Fin n → WithNormOneAction σ hσ) :
    diagTorusEmbed σ hσ h hh_ne hh_fix (s • u) = s • diagTorusEmbed σ hσ h hh_ne hh_fix u := by
  rcases eq_one_or_eq_galGen s with rfl | rfl
  · simp
  · apply WithInvolutiveAction.ext; rw [galGen_smul_val, unitaryTwistAut_apply]; apply Units.ext
    have hst : (sigmaTransposeGL (σ : E →+* E)
        (diagonalGL (fun i ↦ ((u i).val : E)) (fun i ↦ (u i).val.ne_zero)))⁻¹ =
        diagonalGL (fun i ↦ (σ ((u i).val : E))⁻¹)
          (fun i ↦ inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (u i).val.ne_zero)) := by
      apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j; by_cases hij : i = j
      · subst hij
        simp only [Units.val_mul, Units.val_one, coe_sigmaTransposeGL, coe_diagonalGL,
          Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply,
          ↓reduceIte, RingEquiv.coe_toRingHom, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr (u i).val.ne_zero)
      · simp [hij]
    change Matrix.diagonal (fun i ↦ ((galGen • u i).val : E)) =
      ((diagonalGL h hh_ne)⁻¹ * (sigmaTransposeGL (σ : E →+* E)
        (diagonalGL (fun i ↦ ((u i).val : E)) (fun i ↦ (u i).val.ne_zero)))⁻¹ *
        diagonalGL h hh_ne : GL (Fin n) E).1
    rw [hst]
    simp only [Units.val_mul, coe_diagonalGL, coe_diagonalGL_inv, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [galGen_smul_val]
    have hinv : (((Units.map σ.toMonoidHom (u i).val)⁻¹ : Eˣ) : E) = (σ ((u i).val : E))⁻¹ :=
      eq_inv_of_mul_eq_one_left (Units.inv_mul (Units.map σ.toMonoidHom (u i).val))
    change (((Units.map σ.toMonoidHom (u i).val)⁻¹ : Eˣ) : E) = _
    rw [hinv, mul_comm (h i)⁻¹, mul_assoc, inv_mul_cancel₀ (hh_ne i), mul_one]

/-- **Component-Sign Product Formula**: `hermitianDiscInvariant` on a diagonal torus class equals
the product of the component `H¹` classes. -/
theorem hermitianDiscInvariant_diagonalEmbed (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (h : Fin n → E) (hh_ne : ∀ i, h i ≠ 0) (hh_fix : ∀ i, σ (h i) = h i)
    (α : NonabelianH1 Γ₂ (Fin n → WithNormOneAction σ hσ)) :
    hermitianDiscInvariant σ hσ (diagonalGL h hh_ne) (diagonalGL_hermitian σ h hh_ne hh_fix)
        (NonabelianH1.map (ContinuousMonoidHom.id _) (diagTorusEmbed σ hσ h hh_ne hh_fix)
          (fun s u ↦ by simpa using diagTorusEmbed_smul σ hσ h hh_ne hh_fix s u) α) =
      ∏ i : Fin n, h1NormOneTorusMulEquiv σ hσ (nonabelianH1PiEquiv α i) := by
  refine induction_on α fun f ↦ ?_
  rw [NonabelianH1.map_mk, hermitianDiscInvariant_mk]
  have hprod : ∀ i : Fin n, h1NormOneTorusMulEquiv σ hσ (nonabelianH1PiEquiv (mk f) i) =
      QuotientGroup.mk ⟨(f galGen i).val, normOneCocycle_galGen_mem_fixed
        ⟨fun g ↦ f g i, continuous_of_discreteTopology, fun g k ↦ congrFun (f.apply_mul g k) i⟩⟩ :=
    fun i ↦ by rw [nonabelianH1PiEquiv_mk, h1NormOneTorusMulEquiv_mk]; rfl
  simp_rw [hprod]; rw [← QuotientGroup.mk_prod]
  apply congrArg (QuotientGroup.mk (s := involutionNormSubgroup σ hσ))
  apply Subtype.ext; apply Units.ext
  have hmap : ((Cocycle.map (ContinuousMonoidHom.id _) (diagTorusEmbed σ hσ h hh_ne hh_fix)
      (fun s u ↦ by simpa using diagTorusEmbed_smul σ hσ h hh_ne hh_fix s u) f) galGen).val =
      diagonalGL (fun i ↦ ((f galGen i).val : E)) (fun i ↦ (f galGen i).val.ne_zero) := by
    rw [Cocycle.map_apply]; simp [diagTorusEmbed]
  change ((Matrix.GeneralLinearGroup.det _ : Eˣ) : E) =
    Units.coeHom E (Subgroup.subtype (fixedUnits σ) (∏ x : Fin n, ⟨(f galGen x).val, _⟩))
  rw [hmap, Matrix.GeneralLinearGroup.val_det_apply, coe_diagonalGL, Matrix.det_diagonal,
    map_prod, map_prod]; rfl

/-- Local sign specialization of the component-sign product formula. -/
theorem localSign_hermitianDiscInvariant_diagonalEmbed {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a : Fˣ) (hindex : (quadraticNormSubgroup (a : F)).index = 2)
    [Fact (∀ r : F, r ^ 2 ≠ (a : F) + 0 * r)] (h : Fin n → QuadraticAlgebra F (a : F) 0)
    (hh_ne : ∀ i, h i ≠ 0) (hh_fix : ∀ i, quadraticConj (a : F) (h i) = h i)
    (α : NonabelianH1 Γ₂
      (Fin n → WithNormOneAction (quadraticConj (a : F)) (quadraticConj_involutive (a : F)))) :
    let eQ : (fixedUnits (quadraticConj (a : F)) ⧸
        involutionNormSubgroup (quadraticConj (a : F)) (quadraticConj_involutive (a : F))) ≃* ℤˣ :=
      (h1NormOneTorusMulEquiv (quadraticConj (a : F))
          (quadraticConj_involutive (a : F))).symm.trans (h1LocalNormOneEquivSign h2 a hindex)
    eQ (hermitianDiscInvariant (quadraticConj (a : F)) (quadraticConj_involutive (a : F))
        (diagonalGL h hh_ne) (diagonalGL_hermitian (quadraticConj (a : F)) h hh_ne hh_fix)
        (NonabelianH1.map (ContinuousMonoidHom.id _)
          (diagTorusEmbed (quadraticConj (a : F)) (quadraticConj_involutive (a : F)) h hh_ne hh_fix)
          (fun s u ↦ by
            simpa using diagTorusEmbed_smul (quadraticConj (a : F))
              (quadraticConj_involutive (a : F)) h hh_ne hh_fix s u) α)) =
      ∏ i : Fin n, h1LocalNormOneEquivSign h2 a hindex (nonabelianH1PiEquiv α i) := by
  intro eQ; rw [hermitianDiscInvariant_diagonalEmbed, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by dsimp [eQ]; rw [MulEquiv.symm_apply_apply]

/-! #### Stable Conjugacy, Rational Conjugacy, and the Cohomological Invariant `inv(γ, γ')` -/

/-- Two elements `γ, γ' ∈ U(σ, H)` are **stably conjugate** if conjugate in `GL (Fin n) E`. -/
@[expose] def IsUnitaryStablyConjugate (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E)
    (γ γ' : unitaryGroup σ H) : Prop := ∃ g : GL (Fin n) E, g⁻¹ * γ.1 * g = γ'.1

theorem isUnitaryStablyConjugate_iff (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E)
    (γ γ' : unitaryGroup σ H) :
    IsUnitaryStablyConjugate σ H γ γ' ↔ ∃ g : GL (Fin n) E, g⁻¹ * γ.1 * g = γ'.1 := Iff.rfl

/-- Two elements `γ, γ' ∈ U(σ, H)` are **rationally conjugate** if conjugate in `U(σ, H)`. -/
@[expose] def IsUnitaryRationallyConjugate (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E)
    (γ γ' : unitaryGroup σ H) : Prop := ∃ h : unitaryGroup σ H, h⁻¹ * γ * h = γ'

theorem isUnitaryRationallyConjugate_iff (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E)
    (γ γ' : unitaryGroup σ H) :
    IsUnitaryRationallyConjugate σ H γ γ' ↔ ∃ h : unitaryGroup σ H, h⁻¹ * γ * h = γ' := Iff.rfl

theorem isUnitaryRationallyConjugate_refl (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E)
    (γ : unitaryGroup σ H) : IsUnitaryRationallyConjugate σ H γ γ := ⟨1, by simp⟩

theorem isUnitaryRationallyConjugate_symm {σ : E →+* E} {H : Matrix (Fin n) (Fin n) E}
    {γ γ' : unitaryGroup σ H} (h : IsUnitaryRationallyConjugate σ H γ γ') :
    IsUnitaryRationallyConjugate σ H γ' γ := by obtain ⟨u, rfl⟩ := h; exact ⟨u⁻¹, by group⟩

theorem isUnitaryRationallyConjugate_trans {σ : E →+* E} {H : Matrix (Fin n) (Fin n) E}
    {γ₁ γ₂ γ₃ : unitaryGroup σ H} (h₁₂ : IsUnitaryRationallyConjugate σ H γ₁ γ₂)
    (h₂₃ : IsUnitaryRationallyConjugate σ H γ₂ γ₃) : IsUnitaryRationallyConjugate σ H γ₁ γ₃ := by
  obtain ⟨u, rfl⟩ := h₁₂; obtain ⟨v, rfl⟩ := h₂₃; exact ⟨u * v, by group⟩

/-- Rational conjugacy setoid on the stable conjugacy class of `γ` in `U(σ, H)`. -/
def stableClassRationalSetoid (σ : E →+* E) (H : Matrix (Fin n) (Fin n) E)
    (γ : unitaryGroup σ H) :
    Setoid {γ' : unitaryGroup σ H // IsUnitaryStablyConjugate σ H γ γ'} where
  r x y := IsUnitaryRationallyConjugate σ H x.1 y.1
  iseqv := ⟨fun x ↦ isUnitaryRationallyConjugate_refl σ H x.1,
    fun h ↦ isUnitaryRationallyConjugate_symm h,
    fun h₁ h₂ ↦ isUnitaryRationallyConjugate_trans h₁ h₂⟩

section ConjugacyInvariant
variable (σ : E ≃+* E) (hσ : Function.Involutive σ) (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1)

/-- Restricted involutive automorphism `unitaryTwistAut σ hσ H hH` on `C_{GL_n(E)}(γ)`. -/
def centralizerTwistAut (γ : unitaryGroup (σ : E →+* E) H.1) :
    MulAut (Subgroup.centralizer ({γ.1} : Set (GL (Fin n) E))) :=
  let θ := unitaryTwistAut σ hσ H hH
  have hmem : ∀ x : Subgroup.centralizer ({γ.1} : Set (GL (Fin n) E)),
      θ x.1 ∈ Subgroup.centralizer ({γ.1} : Set (GL (Fin n) E)) := fun x ↦ by
    rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
    have hγ : θ γ.1 = γ.1 := (unitaryTwistAut_eq_self_iff σ hσ H hH γ.1).mpr γ.2
    calc γ.1 * θ x.1 = θ γ.1 * θ x.1 := by rw [hγ]
      _ = θ (γ.1 * x.1) := (map_mul θ γ.1 x.1).symm
      _ = θ (x.1 * γ.1) := by rw [Subgroup.mem_centralizer_iff.mp x.2 γ.1 rfl]
      _ = θ x.1 * γ.1 := by rw [map_mul θ, hγ]
  { toFun := fun x ↦ ⟨θ x.1, hmem x⟩, invFun := fun x ↦ ⟨θ x.1, hmem x⟩
    left_inv := fun x ↦ Subtype.ext (unitaryTwistAut_involutive σ hσ H hH x.1)
    right_inv := fun x ↦ Subtype.ext (unitaryTwistAut_involutive σ hσ H hH x.1)
    map_mul' := fun x y ↦ Subtype.ext (map_mul θ x.1 y.1) }

@[simp]
theorem coe_centralizerTwistAut (γ : unitaryGroup (σ : E →+* E) H.1)
    (x : Subgroup.centralizer ({γ.1} : Set (GL (Fin n) E))) :
    (centralizerTwistAut σ hσ H hH γ x).1 = unitaryTwistAut σ hσ H hH x.1 := by rfl

theorem centralizerTwistAut_involutive (γ : unitaryGroup (σ : E →+* E) H.1) :
    Function.Involutive (centralizerTwistAut σ hσ H hH γ) :=
  (centralizerTwistAut σ hσ H hH γ).left_inv

/-- `C_{GL_n(E)}(γ)` with discrete topology and restricted twisted Galois action. -/
abbrev WithCentralizerAction (γ : unitaryGroup (σ : E →+* E) H.1) :=
  WithInvolutiveAction (centralizerTwistAut σ hσ H hH γ)
    (centralizerTwistAut_involutive σ hσ H hH γ)

/-- Continuous `Γ`-equivariant inclusion `WithCentralizerAction →ₜ* WithUnitaryAction`. -/
def centralizerToUnitaryHom (γ : unitaryGroup (σ : E →+* E) H.1) :
    WithCentralizerAction σ hσ H hH γ →ₜ* WithUnitaryAction σ hσ H hH where
  toFun x := ⟨x.val.1⟩; map_one' := rfl; map_mul' _ _ := rfl
  continuous_toFun := continuous_of_discreteTopology

theorem centralizerToUnitaryHom_smul (γ : unitaryGroup (σ : E →+* E) H.1) (s : Γ₂)
    (x : WithCentralizerAction σ hσ H hH γ) :
    centralizerToUnitaryHom σ hσ H hH γ (s • x) = s • centralizerToUnitaryHom σ hσ H hH γ x := by
  rcases eq_one_or_eq_galGen s with rfl | rfl
  · simp
  · apply WithInvolutiveAction.ext; rw [galGen_smul_val]
    change (galGen • x).val.1 = unitaryTwistAut σ hσ H hH x.val.1; rw [galGen_smul_val]; rfl

/-- Induced map `H¹(Γ, C_γ) → H¹(Γ, U(σ, H))`. -/
def centralizerH1ToUnitary (γ : unitaryGroup (σ : E →+* E) H.1) :
    NonabelianH1 Γ₂ (WithCentralizerAction σ hσ H hH γ) →
      NonabelianH1 Γ₂ (WithUnitaryAction σ hσ H hH) :=
  NonabelianH1.map (ContinuousMonoidHom.id _) (centralizerToUnitaryHom σ hσ H hH γ)
    (fun s x ↦ by simpa using centralizerToUnitaryHom_smul σ hσ H hH γ s x)

/-- For `g⁻¹ * γ * g = γ'` with `γ, γ' ∈ U(σ, H)`, `g * (unitaryTwistAut g)⁻¹ ∈ C_{GL_n(E)}(γ)`. -/
theorem mul_twist_inv_mem_centralizer {γ γ' : unitaryGroup (σ : E →+* E) H.1} {g : GL (Fin n) E}
    (hg : g⁻¹ * γ.1 * g = γ'.1) :
    g * (unitaryTwistAut σ hσ H hH g)⁻¹ ∈ Subgroup.centralizer ({γ.1} : Set (GL (Fin n) E)) := by
  let θ := unitaryTwistAut σ hσ H hH; rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
  have hγ : θ γ.1 = γ.1 := (unitaryTwistAut_eq_self_iff σ hσ H hH γ.1).mpr γ.2
  have hγ' : θ γ'.1 = γ'.1 := (unitaryTwistAut_eq_self_iff σ hσ H hH γ'.1).mpr γ'.2
  have hθ : (θ g)⁻¹ * γ.1 * θ g = g⁻¹ * γ.1 * g := by
    calc (θ g)⁻¹ * γ.1 * θ g = θ (g⁻¹ * γ.1 * g) := by simp only [map_mul, map_inv, hγ]
      _ = g⁻¹ * γ.1 * g := by rw [hg, hγ']
  calc γ.1 * (g * (θ g)⁻¹) = g * (g⁻¹ * γ.1 * g) * (θ g)⁻¹ := by group
    _ = g * ((θ g)⁻¹ * γ.1 * θ g) * (θ g)⁻¹ := by rw [← hθ]
    _ = g * (θ g)⁻¹ * γ.1 := by group

/-- The `1`-cocycle `s ↦ g * (s • g)⁻¹` in `WithCentralizerAction σ hσ H hH γ`. -/
def conjCocycle {γ γ' : unitaryGroup (σ : E →+* E) H.1} (g : GL (Fin n) E)
    (hg : g⁻¹ * γ.1 * g = γ'.1) : Cocycle Γ₂ (WithCentralizerAction σ hσ H hH γ) where
  toFun s := if s = 1 then 1 else ⟨⟨g * (unitaryTwistAut σ hσ H hH g)⁻¹,
    mul_twist_inv_mem_centralizer σ hσ H hH hg⟩⟩
  continuous_toFun := continuous_of_discreteTopology
  map_mul' s t := by
    rcases eq_one_or_eq_galGen s with rfl | rfl <;> rcases eq_one_or_eq_galGen t with rfl | rfl
    · simp
    · simp
    · simp
    · apply WithInvolutiveAction.ext; apply Subtype.ext
      simp only [galGen_mul_galGen, ↓reduceIte, galGen_ne_one, val_one, val_mul, galGen_smul_val]
      change (1 : GL (Fin n) E) = g * (unitaryTwistAut σ hσ H hH g)⁻¹ *
        unitaryTwistAut σ hσ H hH (g * (unitaryTwistAut σ hσ H hH g)⁻¹)
      simp only [map_mul, map_inv, unitaryTwistAut_involutive σ hσ H hH g]; group

@[simp] theorem conjCocycle_galGen_val {γ γ' : unitaryGroup (σ : E →+* E) H.1} (g : GL (Fin n) E)
    (hg : g⁻¹ * γ.1 * g = γ'.1) :
    (conjCocycle σ hσ H hH g hg galGen).val.1 = g * (unitaryTwistAut σ hσ H hH g)⁻¹ := by
  simp [conjCocycle]

/-- Independence of the cohomology class of `conjCocycle` from the stable conjugator `g`. -/
theorem mk_conjCocycle_eq {γ γ' : unitaryGroup (σ : E →+* E) H.1} {g₁ g₂ : GL (Fin n) E}
    (hg₁ : g₁⁻¹ * γ.1 * g₁ = γ'.1) (hg₂ : g₂⁻¹ * γ.1 * g₂ = γ'.1) :
    mk (conjCocycle σ hσ H hH g₁ hg₁) = mk (conjCocycle σ hσ H hH g₂ hg₂) := by
  rw [mk_eq_mk_iff]
  have ht_mem : g₁ * g₂⁻¹ ∈ Subgroup.centralizer ({γ.1} : Set (GL (Fin n) E)) := by
    rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
    calc γ.1 * (g₁ * g₂⁻¹) = g₁ * (g₁⁻¹ * γ.1 * g₁) * g₂⁻¹ := by group
      _ = g₁ * (g₂⁻¹ * γ.1 * g₂) * g₂⁻¹ := by rw [hg₁, hg₂]
      _ = g₁ * g₂⁻¹ * γ.1 := by group
  refine ⟨⟨⟨g₁ * g₂⁻¹, ht_mem⟩⟩, fun s ↦ ?_⟩
  rcases eq_one_or_eq_galGen s with rfl | rfl
  · simp [conjCocycle]
  · apply WithInvolutiveAction.ext; apply Subtype.ext
    rw [val_mul, val_mul, val_inv, galGen_smul_val]
    change (conjCocycle σ hσ H hH g₂ hg₂ galGen).val.1 = (g₁ * g₂⁻¹)⁻¹ *
      (conjCocycle σ hσ H hH g₁ hg₁ galGen).val.1 * unitaryTwistAut σ hσ H hH (g₁ * g₂⁻¹)
    simp only [conjCocycle_galGen_val, map_mul, map_inv]; group

/-- **Cohomological conjugacy invariant `inv(γ, γ')`** in `H¹(Γ, C_γ)`. -/
noncomputable def conjInvariant (γ γ' : unitaryGroup (σ : E →+* E) H.1)
    (hst : IsUnitaryStablyConjugate (σ : E →+* E) H.1 γ γ') :
    NonabelianH1 Γ₂ (WithCentralizerAction σ hσ H hH γ) :=
  mk (conjCocycle σ hσ H hH (Classical.choose hst) (Classical.choose_spec hst))

theorem conjInvariant_eq_mk {γ γ' : unitaryGroup (σ : E →+* E) H.1} {g : GL (Fin n) E}
    (hg : g⁻¹ * γ.1 * g = γ'.1) (hst : IsUnitaryStablyConjugate (σ : E →+* E) H.1 γ γ') :
    conjInvariant σ hσ H hH γ γ' hst = mk (conjCocycle σ hσ H hH g hg) :=
  mk_conjCocycle_eq σ hσ H hH (Classical.choose_spec hst) hg

/-- `conjInvariant` lies in `D(T/F) = ker(H¹(Γ, C_γ) → H¹(Γ, U(σ, H)))`. -/
theorem centralizerH1ToUnitary_conjInvariant (γ γ' : unitaryGroup (σ : E →+* E) H.1)
    (hst : IsUnitaryStablyConjugate (σ : E →+* E) H.1 γ γ') :
    centralizerH1ToUnitary σ hσ H hH γ (conjInvariant σ hσ H hH γ γ' hst) = 1 := by
  obtain ⟨g, hg⟩ := hst
  rw [conjInvariant_eq_mk σ hσ H hH hg ⟨g, hg⟩, centralizerH1ToUnitary, NonabelianH1.map_mk,
    mk_eq_one_iff]
  refine ⟨⟨g⁻¹⟩, fun s ↦ ?_⟩
  rcases eq_one_or_eq_galGen s with rfl | rfl
  · simp [centralizerToUnitaryHom, conjCocycle]
  · apply WithInvolutiveAction.ext; rw [val_mul, val_inv, galGen_smul_val, Cocycle.map_apply]
    change (conjCocycle σ hσ H hH g hg ((ContinuousMonoidHom.id _) galGen)).val.1 =
      (g⁻¹)⁻¹ * unitaryTwistAut σ hσ H hH g⁻¹
    simp only [ContinuousMonoidHom.coe_id, id_eq, conjCocycle_galGen_val, inv_inv, map_inv]

/-- `inv(γ, γ') = inv(γ, γ'')` if and only if `γ'` and `γ''` are rationally conjugate. -/
theorem conjInvariant_eq_iff_rationallyConjugate (γ γ' γ'' : unitaryGroup (σ : E →+* E) H.1)
    (hst' : IsUnitaryStablyConjugate (σ : E →+* E) H.1 γ γ')
    (hst'' : IsUnitaryStablyConjugate (σ : E →+* E) H.1 γ γ'') :
    conjInvariant σ hσ H hH γ γ' hst' = conjInvariant σ hσ H hH γ γ'' hst'' ↔
      IsUnitaryRationallyConjugate (σ : E →+* E) H.1 γ' γ'' := by
  let θ := unitaryTwistAut σ hσ H hH; obtain ⟨g₁, hg₁⟩ := hst'; obtain ⟨g₂, hg₂⟩ := hst''
  rw [conjInvariant_eq_mk σ hσ H hH hg₁ ⟨g₁, hg₁⟩,
    conjInvariant_eq_mk σ hσ H hH hg₂ ⟨g₂, hg₂⟩, mk_eq_mk_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hval := congrArg (fun x : WithCentralizerAction σ hσ H hH γ ↦ x.val.1) (ht galGen)
    rw [val_mul, val_mul, val_inv, galGen_smul_val] at hval
    change (conjCocycle σ hσ H hH g₂ hg₂ galGen).val.1 =
      t.val.1⁻¹ * (conjCocycle σ hσ H hH g₁ hg₁ galGen).val.1 * θ t.val.1 at hval
    simp only [conjCocycle_galGen_val] at hval
    let hGL : GL (Fin n) E := g₁⁻¹ * t.val.1 * g₂
    have hhU : hGL ∈ unitaryGroup (σ : E →+* E) H.1 := by
      rw [← unitaryTwistAut_eq_self_iff σ hσ H hH]; change θ hGL = hGL
      simp only [hGL, map_mul, map_inv]
      calc (θ g₁)⁻¹ * θ t.val.1 * θ g₂
          = g₁⁻¹ * (t.val.1 * (t.val.1⁻¹ * (g₁ * (θ g₁)⁻¹) * θ t.val.1)) * θ g₂ := by group
        _ = g₁⁻¹ * (t.val.1 * (g₂ * (θ g₂)⁻¹)) * θ g₂ := by rw [← hval]
        _ = g₁⁻¹ * t.val.1 * g₂ := by group
    refine ⟨⟨hGL, hhU⟩, Subtype.ext ?_⟩
    have ht_comm := Subgroup.mem_centralizer_iff.mp t.val.2 γ.1 rfl
    change hGL⁻¹ * γ'.1 * hGL = γ''.1; dsimp [hGL]; rw [← hg₁, ← hg₂]
    calc (g₁⁻¹ * t.val.1 * g₂)⁻¹ * (g₁⁻¹ * γ.1 * g₁) * (g₁⁻¹ * t.val.1 * g₂)
        = g₂⁻¹ * t.val.1⁻¹ * (γ.1 * t.val.1) * g₂ := by group
      _ = g₂⁻¹ * γ.1 * g₂ := by rw [ht_comm]; group
  · rintro ⟨h, hh⟩
    have hh_fix : θ h.1 = h.1 := (unitaryTwistAut_eq_self_iff σ hσ H hH h.1).mpr h.2
    have hg₁h : (g₁ * h.1)⁻¹ * γ.1 * (g₁ * h.1) = γ''.1 := by
      calc (g₁ * h.1)⁻¹ * γ.1 * (g₁ * h.1) = h.1⁻¹ * (g₁⁻¹ * γ.1 * g₁) * h.1 := by group
        _ = γ''.1 := by rw [hg₁]; exact congrArg Subtype.val hh
    have hcoeq : conjCocycle σ hσ H hH g₁ hg₁ = conjCocycle σ hσ H hH (g₁ * h.1) hg₁h := by
      refine Cocycle.ext fun s ↦ ?_; rcases eq_one_or_eq_galGen s with rfl | rfl
      · rfl
      · apply WithInvolutiveAction.ext; apply Subtype.ext
        simp only [conjCocycle_galGen_val, map_mul]
        change g₁ * (θ g₁)⁻¹ = g₁ * h.1 * (θ g₁ * θ h.1)⁻¹
        rw [hh_fix]; group
    rw [hcoeq]; exact mk_eq_mk_iff.mp (mk_conjCocycle_eq σ hσ H hH hg₁h hg₂)

/-- **Rational Orbits Bijection Theorem**: rational conjugacy classes inside the stable class of
`γ` are in canonical bijection with `ker(H¹(Γ, C_γ) → H¹(Γ, U(σ, H)))`. -/
noncomputable def rationalOrbitsEquivKerH1 (γ : unitaryGroup (σ : E →+* E) H.1) :
    Quotient (stableClassRationalSetoid (σ : E →+* E) H.1 γ) ≃
      {α : NonabelianH1 Γ₂ (WithCentralizerAction σ hσ H hH γ) //
        centralizerH1ToUnitary σ hσ H hH γ α = 1} := by
  let θ := unitaryTwistAut σ hσ H hH
  let toKer : Quotient (stableClassRationalSetoid (σ : E →+* E) H.1 γ) →
      {α : NonabelianH1 Γ₂ (WithCentralizerAction σ hσ H hH γ) //
        centralizerH1ToUnitary σ hσ H hH γ α = 1} :=
    Quotient.lift (fun x ↦ ⟨conjInvariant σ hσ H hH γ x.1 x.2,
        centralizerH1ToUnitary_conjInvariant σ hσ H hH γ x.1 x.2⟩)
      (fun x y hxy ↦ Subtype.ext
        ((conjInvariant_eq_iff_rationallyConjugate σ hσ H hH γ x.1 y.1 x.2 y.2).mpr hxy))
  refine Equiv.ofBijective toKer ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦
    Quotient.sound ((conjInvariant_eq_iff_rationallyConjugate σ hσ H hH γ x.1 y.1 x.2 y.2).mp
      (congrArg Subtype.val hxy))) hq, fun ⟨α, hα⟩ ↦ induction_on α (fun f hf ↦ ?_) hα⟩
  rw [centralizerH1ToUnitary, NonabelianH1.map_mk, mk_eq_one_iff] at hf
  obtain ⟨a, ha⟩ := hf; let g : GL (Fin n) E := a.val⁻¹
  have hfg : (f galGen).val.1 = g * (θ g)⁻¹ := by
    have h := congrArg WithInvolutiveAction.val (ha galGen)
    rw [val_mul, val_inv, galGen_smul_val, Cocycle.map_apply] at h
    change (f ((ContinuousMonoidHom.id _) galGen)).val.1 = a.val⁻¹ * θ a.val at h
    simpa [g, map_inv] using h
  have hcomm : γ.1 * (g * (θ g)⁻¹) = g * (θ g)⁻¹ * γ.1 := by
    rw [← hfg]; exact Subgroup.mem_centralizer_iff.mp (f galGen).val.2 γ.1 rfl
  have hγ'_mem : g⁻¹ * γ.1 * g ∈ unitaryGroup (σ : E →+* E) H.1 := by
    rw [← unitaryTwistAut_eq_self_iff σ hσ H hH]; change θ (g⁻¹ * γ.1 * g) = _
    have hγ : θ γ.1 = γ.1 := (unitaryTwistAut_eq_self_iff σ hσ H hH γ.1).mpr γ.2
    simp only [map_mul, map_inv, hγ]
    calc (θ g)⁻¹ * γ.1 * θ g = g⁻¹ * (g * (θ g)⁻¹ * γ.1) * θ g := by group
      _ = g⁻¹ * (γ.1 * (g * (θ g)⁻¹)) * θ g := by rw [← hcomm]
      _ = g⁻¹ * γ.1 * g := by group
  refine ⟨Quotient.mk _ ⟨⟨g⁻¹ * γ.1 * g, hγ'_mem⟩, ⟨g, rfl⟩⟩, Subtype.ext ?_⟩
  change conjInvariant σ hσ H hH γ ⟨g⁻¹ * γ.1 * g, hγ'_mem⟩ ⟨g, rfl⟩ = mk f
  rw [conjInvariant_eq_mk σ hσ H hH rfl ⟨g, rfl⟩]; apply congrArg mk
  refine Cocycle.ext fun s ↦ ?_; rcases eq_one_or_eq_galGen s with rfl | rfl
  · simp [conjCocycle, f.apply_one]
  · apply WithInvolutiveAction.ext; apply Subtype.ext; rw [conjCocycle_galGen_val, hfg]
end ConjugacyInvariant
end UnitaryH1AndConjugacy

/-! ### Part 4: Concrete Non-Vacuity Witnesses (`U(1, 1)` over `ℂ / ℝ` and Local Index over `ℝ`) -/

section ConcreteWitnesses

/-- Complex conjugation as a ring automorphism `ℂ ≃+* ℂ`. -/
def complexConjEquiv : ℂ ≃+* ℂ where
  toFun := starRingEnd ℂ; invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj; right_inv := Complex.conj_conj
  map_mul' := map_mul (starRingEnd ℂ); map_add' := map_add (starRingEnd ℂ)

theorem complexConjEquiv_involutive : Function.Involutive complexConjEquiv := Complex.conj_conj

/-- Over `ℝ`, the norm subgroup of `QuadraticAlgebra ℝ (-1) 0` has index `2` in `ℝˣ`. -/
theorem index_quadraticNormSubgroup_neg_one_real :
    (quadraticNormSubgroup (-1 : ℝ)).index = 2 := by
  let signHom : ℝˣ →* ℤˣ :=
    { toFun := fun x ↦ if (0 : ℝ) < (x : ℝ) then 1 else -1, map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;>
          rcases lt_or_gt_of_ne y.ne_zero with hy | hy
        · simp [not_lt.mpr hx.le, not_lt.mpr hy.le, mul_pos_of_neg_of_neg hx hy]
        · simp [not_lt.mpr hx.le, hy, not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le]
        · simp [hx, not_lt.mpr hy.le, not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le]
        · simp [hx, hy, mul_pos hx hy] }
  have hker : signHom.ker = quadraticNormSubgroup (-1 : ℝ) := by
    ext x; rw [MonoidHom.mem_ker, mem_quadraticNormSubgroup_iff_exists_norm_eq]
    constructor
    · intro hx
      have hpos : (0 : ℝ) < (x : ℝ) := by
        by_contra hnp
        have : signHom x = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h hnp
        rw [hx] at this; exact absurd this (by decide)
      exact ⟨⟨Real.sqrt (x : ℝ), 0⟩, by
        rw [QuadraticAlgebra.norm_def]; simp [Real.mul_self_sqrt hpos.le]⟩
    · rintro ⟨z, hz⟩; exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne (by
        rw [← hz, QuadraticAlgebra.norm_def]; nlinarith [sq_nonneg z.re, sq_nonneg z.im])
        x.ne_zero.symm) h
  have hsurj : Function.Surjective signHom := fun ε ↦ by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> [exact ⟨1, by simp [signHom]⟩;
      exact ⟨-1, by simp [signHom]⟩]
  have heq := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective signHom hsurj)
  have hcard2 : Fintype.card ℤˣ = 2 := by decide
  rw [Subgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, hcard2]

/-- Concrete `U(1, 1)` over `ℂ / ℝ` witness: `diag(1, -1)` and `diag(-1, 1)` are stably
conjugate, not rationally conjugate, and define a nontrivial element in `D(T/F)`. -/
private theorem witness_u11_nontrivial_stable_orbit_and_kernel :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    ∃ (H : GL (Fin 2) ℂ) (hH : (H.1.map complexConjEquiv)ᵀ = H.1)
      (γ γ' : unitaryGroup (complexConjEquiv : ℂ →+* ℂ) H.1)
      (hst : IsUnitaryStablyConjugate (complexConjEquiv : ℂ →+* ℂ) H.1 γ γ'),
      ¬ IsUnitaryRationallyConjugate (complexConjEquiv : ℂ →+* ℂ) H.1 γ γ' ∧
      conjInvariant complexConjEquiv complexConjEquiv_involutive H hH γ γ' hst ≠ 1 ∧
      centralizerH1ToUnitary complexConjEquiv complexConjEquiv_involutive H hH γ
        (conjInvariant complexConjEquiv complexConjEquiv_involutive H hH γ γ' hst) = 1 := by
  intro _ _; let c := complexConjEquiv; let hc := complexConjEquiv_involutive
  let h : Fin 2 → ℂ := ![1, -1]; let u' : Fin 2 → ℂ := ![-1, 1]
  have hh_ne : ∀ i, h i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [h]
  have hu'_ne : ∀ i, u' i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [u']
  have hh_fix : ∀ i, c (h i) = h i := fun i ↦ by fin_cases i <;> simp [h, c, complexConjEquiv]
  have hu_n : ∀ i, c (h i) * h i = 1 := fun i ↦ by fin_cases i <;> simp [h, c, complexConjEquiv]
  have hu'_n : ∀ i, c (u' i) * u' i = 1 := fun i ↦ by fin_cases i <;> simp [u', c, complexConjEquiv]
  let H : GL (Fin 2) ℂ := diagonalGL h hh_ne
  have hH : (H.1.map c)ᵀ = H.1 := diagonalGL_hermitian c h hh_ne hh_fix
  let γ : unitaryGroup (c : ℂ →+* ℂ) H.1 :=
    ⟨diagonalGL h hh_ne, by rw [coe_diagonalGL]; exact diagonalGL_mem_unitaryGroup c h h hh_ne hu_n⟩
  let γ' : unitaryGroup (c : ℂ →+* ℂ) H.1 :=
    ⟨diagonalGL u' hu'_ne, by
      rw [coe_diagonalGL]; exact diagonalGL_mem_unitaryGroup c h u' hu'_ne hu'_n⟩
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hS2 : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hst : IsUnitaryStablyConjugate (c : ℂ →+* ℂ) H.1 γ γ' := ⟨⟨S, S, hS2, hS2⟩, by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, γ, γ', h, u', Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
  have hnot_rat : ¬ IsUnitaryRationallyConjugate (c : ℂ →+* ℂ) H.1 γ γ' := by
    rintro ⟨k, hk⟩
    have hk00 : k.1.1 0 0 = 0 := by
      have hcomm : γ.1.1 * k.1.1 = k.1.1 * γ'.1.1 := congrArg Units.val (by
        have hk' : k.1⁻¹ * γ.1 * k.1 = γ'.1 := congrArg Subtype.val hk
        calc γ.1 * k.1 = k.1 * (k.1⁻¹ * γ.1 * k.1) := by group
          _ = k.1 * γ'.1 := by rw [hk'])
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hcomm
      simp only [γ, γ', coe_diagonalGL, Matrix.diagonal_mul, Matrix.mul_diagonal, h, u',
        Matrix.cons_val_zero, one_mul, mul_neg, mul_one] at h00; linear_combination h00 / 2
    have hkU := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (mem_unitaryGroup_iff.mp k.2)
    simp only [H, coe_diagonalGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.diagonal_apply, h, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, hk00, map_zero, zero_mul, mul_zero, zero_add, RingEquiv.coe_toRingHom] at hkU
    have hre := congrArg Complex.re hkU
    simp only [c, complexConjEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, mul_neg, mul_one,
      Complex.neg_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
      Complex.one_re] at hre
    nlinarith [sq_nonneg (k.1.1 1 0).re, sq_nonneg (k.1.1 1 0).im]
  have hinv_ne : conjInvariant c hc H hH γ γ' hst ≠ 1 := by
    intro h1; have hrefl : IsUnitaryStablyConjugate (c : ℂ →+* ℂ) H.1 γ γ := ⟨1, by simp⟩
    have h1_eq : conjInvariant c hc H hH γ γ hrefl = 1 := by
      rw [conjInvariant_eq_mk c hc H hH (by simp : (1 : GL (Fin 2) ℂ)⁻¹ * γ.1 * 1 = γ.1) hrefl,
        NonabelianH1.one_def]
      apply congrArg NonabelianH1.mk; refine NonabelianH1.Cocycle.ext fun s ↦ ?_
      rcases eq_one_or_eq_galGen s with rfl | rfl
      · simp [conjCocycle]
      · apply WithInvolutiveAction.ext; apply Subtype.ext; simp [conjCocycle]
    rw [← h1_eq] at h1
    exact hnot_rat (isUnitaryRationallyConjugate_symm
      ((conjInvariant_eq_iff_rationallyConjugate c hc H hH γ γ' γ hst hrefl).mp h1))
  exact ⟨H, hH, γ, γ', hst, hnot_rat, hinv_ne,
    centralizerH1ToUnitary_conjInvariant c hc H hH γ γ' hst⟩

end ConcreteWitnesses
end PaperLib.UnitaryEndoscopy
end
