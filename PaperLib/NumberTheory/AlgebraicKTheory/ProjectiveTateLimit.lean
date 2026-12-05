module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective $p$-Adic Tate Cohomology Limits and Continuous $1$-Cocycle Comparison

Algebraic theory of projective mod-$p^m$ abelian and module towers, universal inverse-limit
$\mathbb{Z}_p$-modules, and the comparison homomorphism from $p$-adic Tate-twisted $1$-cocycle
cohomology $H^1(G, \mathbb{Z}_p(i))$ to $\varprojlim_m H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$,
following C. Soulé, *Invent. Math.* **55** (1979), 251--295, Section II.1, and W. G. Dwyer and
E. M. Friedlander, *Trans. Amer. Math. Soc.* **292** (1985), 247--280, Sections 2--4, under
standard Lean axioms. Corresponds 1-to-1.
-/

@[expose] public section

namespace NumberTheory.AlgebraicKTheory.ProjectiveTateLimit
noncomputable section
universe u v w

/-! ### Section 1: Projective Abelian Towers, Morphisms, and Inverse Limits -/

/-- An $\mathbb{N}$-indexed projective tower of additive commutative groups $(M_m, \pi_{m,m'})$. -/
structure ProjectiveModTower : Type (u + 1) where
  /-- Carrier additive group $M_m$ at finite precision level $m \in \mathbb{N}$. -/
  level : ℕ → Type u
  /-- Additive commutative group instance on each finite level $M_m$. -/
  [addCommGroupLevel : ∀ m : ℕ, AddCommGroup (level m)]
  /-- Transition additive homomorphism $\pi_{m,m'} : M_{m'} \to+ M_m$ for $m \le m'$. -/
  transition : ∀ {m m' : ℕ}, m ≤ m' → (level m' →+ level m)
  /-- Reflexivity of transition maps: $\pi_{m,m} = \mathrm{id}_{M_m}$. -/
  transition_self : ∀ m : ℕ, transition (le_refl m) = AddMonoidHom.id (level m)
  /-- Directed functoriality: $\pi_{m_1,m_2} \circ \pi_{m_2,m_3} = \pi_{m_1,m_3}$. -/
  transition_comp : ∀ {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
    (transition h₁₂).comp (transition h₂₃) = transition (le_trans h₁₂ h₂₃)

/-- Canonical `AddCommGroup` structure on level $m$ of a `ProjectiveModTower`. -/
scoped instance instAddCommGroupTowerLevel (T : ProjectiveModTower.{u}) (m : ℕ) :
    AddCommGroup (T.level m) := T.addCommGroupLevel m
namespace ProjectiveModTower
variable (T : ProjectiveModTower.{u})
@[scoped simp]
theorem transition_self_apply (m : ℕ) (x : T.level m) : T.transition (le_refl m) x = x :=
  DFunLike.congr_fun (T.transition_self m) x

@[scoped simp] theorem transition_comp_apply {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (x : T.level m₃) :
    T.transition h₁₂ (T.transition h₂₃ x) = T.transition (le_trans h₁₂ h₂₃) x :=
  DFunLike.congr_fun (T.transition_comp h₁₂ h₂₃) x
end ProjectiveModTower
open scoped ProjectiveModTower
/-- Morphism $\varphi : T_1 \to T_2$ of projective abelian towers commuting with transitions. -/
structure ProjectiveTowerHom (T₁ : ProjectiveModTower.{u}) (T₂ : ProjectiveModTower.{v}) where
  /-- Levelwise additive homomorphism $\varphi_m : M_{1,m} \to+ M_{2,m}$. -/
  app : ∀ m : ℕ, T₁.level m →+ T₂.level m
  /-- Naturality with respect to transition homomorphisms for $m \le m'$. -/
  comm_transition : ∀ {m m' : ℕ} (h : m ≤ m') (x : T₁.level m'),
    T₂.transition h (app m' x) = app m (T₁.transition h x)
namespace ProjectiveTowerHom
variable {T₁ : ProjectiveModTower.{u}} {T₂ : ProjectiveModTower.{v}} {T₃ : ProjectiveModTower.{w}}
theorem ext {φ ψ : ProjectiveTowerHom T₁ T₂}
    (h : ∀ (m : ℕ) (x : T₁.level m), φ.app m x = ψ.app m x) : φ = ψ := by
  rcases φ with ⟨_, _⟩
  rcases ψ with ⟨_, _⟩
  congr
  exact funext fun m ↦ DFunLike.ext _ _ (h m)

/-- Identity morphism on a projective abelian tower. -/
def id (T : ProjectiveModTower.{u}) : ProjectiveTowerHom T T where
  app m := AddMonoidHom.id (T.level m)
  comm_transition _ _ := rfl

/-- Composition of morphisms of projective abelian towers. -/
def comp (ψ : ProjectiveTowerHom T₂ T₃) (φ : ProjectiveTowerHom T₁ T₂) :
    ProjectiveTowerHom T₁ T₃ where
  app m := (ψ.app m).comp (φ.app m)
  comm_transition h x := by
    simp only [AddMonoidHom.comp_apply]
    rw [ψ.comm_transition h (φ.app _ x), φ.comm_transition h x]
end ProjectiveTowerHom

/-- Pointwise additive commutative group structure on `ProjectiveTowerHom T₁ T₂`. -/
scoped instance instAddCommGroupProjectiveTowerHom
    {T₁ : ProjectiveModTower.{u}} {T₂ : ProjectiveModTower.{v}} :
    AddCommGroup (ProjectiveTowerHom T₁ T₂) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp only [AddMonoidHom.zero_apply, map_zero]⟩
  add φ ψ := ⟨fun m ↦ φ.app m + ψ.app m, fun h x ↦ by
    simp only [AddMonoidHom.add_apply, map_add, φ.comm_transition h x, ψ.comm_transition h x]⟩
  neg φ := ⟨fun m ↦ -φ.app m, fun h x ↦ by
    simp only [AddMonoidHom.neg_apply, map_neg, φ.comm_transition h x]⟩
  sub φ ψ := ⟨fun m ↦ φ.app m - ψ.app m, fun h x ↦ by
    simp only [AddMonoidHom.sub_apply, map_sub, φ.comm_transition h x, ψ.comm_transition h x]⟩
  nsmul n φ := ⟨fun m ↦ n • φ.app m, fun h x ↦ by
    simp only [AddMonoidHom.nsmul_apply, map_nsmul, φ.comm_transition h x]⟩
  zsmul n φ := ⟨fun m ↦ n • φ.app m, fun h x ↦ by
    simp only [AddMonoidHom.zsmul_apply, map_zsmul, φ.comm_transition h x]⟩
  add_assoc φ ψ ξ := ProjectiveTowerHom.ext fun m x ↦ add_assoc (φ.app m x) (ψ.app m x) (ξ.app m x)
  zero_add φ := ProjectiveTowerHom.ext fun m x ↦ zero_add (φ.app m x)
  add_zero φ := ProjectiveTowerHom.ext fun m x ↦ add_zero (φ.app m x)
  nsmul_zero φ := ProjectiveTowerHom.ext fun m x ↦ zero_nsmul (φ.app m x)
  nsmul_succ n φ := ProjectiveTowerHom.ext fun m x ↦ succ_nsmul (φ.app m x) n
  zsmul_zero' φ := ProjectiveTowerHom.ext fun m x ↦ zero_zsmul (φ.app m x)
  zsmul_succ' n φ := ProjectiveTowerHom.ext fun m x ↦ SubNegMonoid.zsmul_succ' n (φ.app m x)
  zsmul_neg' n φ := ProjectiveTowerHom.ext fun m x ↦ SubNegMonoid.zsmul_neg' n (φ.app m x)
  sub_eq_add_neg φ ψ := ProjectiveTowerHom.ext fun m x ↦ sub_eq_add_neg (φ.app m x) (ψ.app m x)
  neg_add_cancel φ := ProjectiveTowerHom.ext fun m x ↦ neg_add_cancel (φ.app m x)
  add_comm φ ψ := ProjectiveTowerHom.ext fun m x ↦ add_comm (φ.app m x) (ψ.app m x)

/-- Compatible thread $x = (x_m)_{m \in \mathbb{N}} \in \varprojlim_m M_m$ of a tower $T$. -/
structure InverseLimitElement (T : ProjectiveModTower.{u}) : Type u where
  /-- Coordinate value $x_m \in M_m$ at finite level $m$. -/
  val : ∀ m : ℕ, T.level m
  /-- Transition compatibility $\pi_{m,m'}(x_{m'}) = x_m$ whenever $m \le m'$. -/
  compat : ∀ {m m' : ℕ} (h : m ≤ m'), T.transition h (val m') = val m

namespace InverseLimitElement
variable {T : ProjectiveModTower.{u}}
theorem ext {x y : InverseLimitElement T} (h : ∀ m : ℕ, x.val m = y.val m) : x = y := by
  rcases x with ⟨_, _⟩
  rcases y with ⟨_, _⟩
  congr
  exact funext h

/-- Constructs an `InverseLimitElement` from one-step compatibility $\pi_{m,m+1}(v_{m+1}) = v_m$. -/
def ofSuccCompat (v : ∀ m : ℕ, T.level m)
    (hsucc : ∀ m : ℕ, T.transition (Nat.le_succ m) (v (m + 1)) = v m) :
    InverseLimitElement T where
  val := v
  compat {m _} h := by
    induction h with
    | refl => exact T.transition_self_apply m (v m)
    | @step k hmk ih =>
      rw [← T.transition_comp_apply hmk (Nat.le_succ k) (v (k + 1)), hsucc k, ih]
end InverseLimitElement

/-- Coordinatewise `AddCommGroup` structure on `InverseLimitElement T`. -/
scoped instance instAddCommGroupInverseLimitElement (T : ProjectiveModTower.{u}) :
    AddCommGroup (InverseLimitElement T) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ map_zero _⟩
  add x y := ⟨fun m ↦ x.val m + y.val m, fun h ↦ by rw [map_add, x.compat h, y.compat h]⟩
  neg x := ⟨fun m ↦ -x.val m, fun h ↦ by rw [map_neg, x.compat h]⟩
  sub x y := ⟨fun m ↦ x.val m - y.val m, fun h ↦ by rw [map_sub, x.compat h, y.compat h]⟩
  nsmul n x := ⟨fun m ↦ n • x.val m, fun h ↦ by rw [map_nsmul, x.compat h]⟩
  zsmul n x := ⟨fun m ↦ n • x.val m, fun h ↦ by rw [map_zsmul, x.compat h]⟩
  add_assoc x y z := InverseLimitElement.ext fun m ↦ add_assoc (x.val m) (y.val m) (z.val m)
  zero_add x := InverseLimitElement.ext fun m ↦ zero_add (x.val m)
  add_zero x := InverseLimitElement.ext fun m ↦ add_zero (x.val m)
  nsmul_zero x := InverseLimitElement.ext fun m ↦ zero_nsmul (x.val m)
  nsmul_succ n x := InverseLimitElement.ext fun m ↦ succ_nsmul (x.val m) n
  zsmul_zero' x := InverseLimitElement.ext fun m ↦ zero_zsmul (x.val m)
  zsmul_succ' n x := InverseLimitElement.ext fun m ↦ SubNegMonoid.zsmul_succ' n (x.val m)
  zsmul_neg' n x := InverseLimitElement.ext fun m ↦ SubNegMonoid.zsmul_neg' n (x.val m)
  sub_eq_add_neg x y := InverseLimitElement.ext fun m ↦ sub_eq_add_neg (x.val m) (y.val m)
  neg_add_cancel x := InverseLimitElement.ext fun m ↦ neg_add_cancel (x.val m)
  add_comm x y := InverseLimitElement.ext fun m ↦ add_comm (x.val m) (y.val m)

/-- Canonical projection additive homomorphism $\mathrm{ev}_m : \varprojlim_k M_k \to+ M_m$. -/
def evalLevel (T : ProjectiveModTower.{u}) (m : ℕ) : InverseLimitElement T →+ T.level m where
  toFun x := x.val m
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp]
theorem evalLevel_apply (T : ProjectiveModTower.{u}) (m : ℕ) (x : InverseLimitElement T) :
    evalLevel T m x = x.val m := rfl

theorem transition_comp_evalLevel (T : ProjectiveModTower.{u}) {m m' : ℕ} (h : m ≤ m') :
    (T.transition h).comp (evalLevel T m') = evalLevel T m :=
  AddMonoidHom.ext fun x ↦ x.compat h

/-- Universal property lift into `InverseLimitElement T`. -/
def liftToInverseLimit {A : Type v} [AddCommGroup A] (T : ProjectiveModTower.{u})
    (f : ∀ m : ℕ, A →+ T.level m)
    (hf : ∀ {m m' : ℕ} (h : m ≤ m'), (T.transition h).comp (f m') = f m) :
    A →+ InverseLimitElement T where
  toFun a := ⟨fun m ↦ f m a, fun h ↦ DFunLike.congr_fun (hf h) a⟩
  map_zero' := InverseLimitElement.ext fun m ↦ map_zero (f m)
  map_add' a b := InverseLimitElement.ext fun m ↦ map_add (f m) a b

@[scoped simp]
theorem liftToInverseLimit_val {A : Type v} [AddCommGroup A] (T : ProjectiveModTower.{u})
    (f : ∀ m : ℕ, A →+ T.level m)
    (hf : ∀ {m m' : ℕ} (h : m ≤ m'), (T.transition h).comp (f m') = f m) (a : A) (m : ℕ) :
    (liftToInverseLimit T f hf a).val m = f m a := rfl

@[scoped simp] theorem evalLevel_comp_liftToInverseLimit {A : Type v} [AddCommGroup A]
    (T : ProjectiveModTower.{u}) (f : ∀ m : ℕ, A →+ T.level m)
    (hf : ∀ {m m' : ℕ} (h : m ≤ m'), (T.transition h).comp (f m') = f m) (m : ℕ) :
    (evalLevel T m).comp (liftToInverseLimit T f hf) = f m :=
  AddMonoidHom.ext fun _ ↦ rfl

theorem liftToInverseLimit_unique {A : Type v} [AddCommGroup A] (T : ProjectiveModTower.{u})
    (f : ∀ m : ℕ, A →+ T.level m)
    (hf : ∀ {m m' : ℕ} (h : m ≤ m'), (T.transition h).comp (f m') = f m)
    (g : A →+ InverseLimitElement T) (hg : ∀ m : ℕ, (evalLevel T m).comp g = f m) :
    g = liftToInverseLimit T f hf :=
  AddMonoidHom.ext fun a ↦ InverseLimitElement.ext fun m ↦ DFunLike.congr_fun (hg m) a

/-- Complete universal property (existence and uniqueness) of $\varprojlim_m M_m$. -/
theorem existsUnique_liftToInverseLimit {A : Type v} [AddCommGroup A] (T : ProjectiveModTower.{u})
    (f : ∀ m : ℕ, A →+ T.level m)
    (hf : ∀ {m m' : ℕ} (h : m ≤ m'), (T.transition h).comp (f m') = f m) :
    ∃! g : A →+ InverseLimitElement T, ∀ m : ℕ, (evalLevel T m).comp g = f m :=
  ⟨liftToInverseLimit T f hf, evalLevel_comp_liftToInverseLimit T f hf,
    fun g hg ↦ liftToInverseLimit_unique T f hf g hg⟩

/-- Additive subgroup of transition-compatible families $(f_m : A \to+ M_m)_{m \in \mathbb{N}}$. -/
def compatibleHomSubgroup (A : Type v) [AddCommGroup A] (T : ProjectiveModTower.{u}) :
    AddSubgroup (∀ m : ℕ, A →+ T.level m) :=
  ⟨⟨⟨{ f | ∀ {m m' : ℕ} (h : m ≤ m'), (T.transition h).comp (f m') = f m },
    fun {f₁ f₂} hf₁ hf₂ {_ _} h ↦ AddMonoidHom.ext fun a ↦
      (map_add (T.transition h) (f₁ _ a) (f₂ _ a)).trans
        (congr_arg₂ (· + ·) (DFunLike.congr_fun (hf₁ h) a) (DFunLike.congr_fun (hf₂ h) a))⟩,
    fun {_ _} h ↦ AddMonoidHom.ext fun _ ↦ map_zero (T.transition h)⟩,
    fun {f} hf {_ _} h ↦ AddMonoidHom.ext fun a ↦
      (map_neg (T.transition h) (f _ a)).trans
        (congr_arg Neg.neg (DFunLike.congr_fun (hf h) a))⟩

/-- Additive equivalence between `A →+ InverseLimitElement T` and `compatibleHomSubgroup A T`. -/
def homInverseLimitAddEquiv (A : Type v) [AddCommGroup A] (T : ProjectiveModTower.{u}) :
    (A →+ InverseLimitElement T) ≃+ compatibleHomSubgroup A T where
  toFun g := ⟨fun m ↦ (evalLevel T m).comp g, fun {_ _} h ↦ by
    rw [← AddMonoidHom.comp_assoc, transition_comp_evalLevel T h]⟩
  invFun f := liftToInverseLimit T f.1 f.2
  left_inv g := (liftToInverseLimit_unique T _ _ g fun _ ↦ rfl).symm
  right_inv f := Subtype.ext (funext fun m ↦ evalLevel_comp_liftToInverseLimit T f.1 f.2 m)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl)

namespace ProjectiveTowerHom
variable {T₁ : ProjectiveModTower.{u}} {T₂ : ProjectiveModTower.{v}} {T₃ : ProjectiveModTower.{w}}

/-- Induced additive homomorphism $\varprojlim \varphi$ on inverse limits. -/
def mapLimit (φ : ProjectiveTowerHom T₁ T₂) :
    InverseLimitElement T₁ →+ InverseLimitElement T₂ :=
  liftToInverseLimit T₂ (fun m ↦ (φ.app m).comp (evalLevel T₁ m)) fun h ↦ by
    ext x
    simp only [AddMonoidHom.comp_apply, evalLevel_apply]
    rw [φ.comm_transition h (x.val _), x.compat h]

@[scoped simp]
theorem mapLimit_val (φ : ProjectiveTowerHom T₁ T₂) (x : InverseLimitElement T₁) (m : ℕ) :
    (φ.mapLimit x).val m = φ.app m (x.val m) := rfl

@[scoped simp] theorem mapLimit_id (T : ProjectiveModTower.{u}) :
    (ProjectiveTowerHom.id T).mapLimit = AddMonoidHom.id (InverseLimitElement T) :=
  AddMonoidHom.ext fun _ ↦ InverseLimitElement.ext fun _ ↦ rfl

theorem mapLimit_comp (ψ : ProjectiveTowerHom T₂ T₃) (φ : ProjectiveTowerHom T₁ T₂) :
    (ψ.comp φ).mapLimit = ψ.mapLimit.comp φ.mapLimit :=
  AddMonoidHom.ext fun _ ↦ InverseLimitElement.ext fun _ ↦ rfl

theorem mapLimit_injective_of_levelwise (ψ : ProjectiveTowerHom T₁ T₂)
    (hinj : ∀ m : ℕ, Function.Injective (ψ.app m)) : Function.Injective ψ.mapLimit :=
  fun _ _ hxy ↦ InverseLimitElement.ext fun m ↦ hinj m (congr_arg (fun z ↦ z.val m) hxy)

/-- **Left-Exactness of Projective Limits** from levelwise left-injective exactness. -/
theorem mapLimit_exact_of_levelwise (ψ : ProjectiveTowerHom T₁ T₂) (φ : ProjectiveTowerHom T₂ T₃)
    (hinj : ∀ m : ℕ, Function.Injective (ψ.app m))
    (hexact : ∀ m : ℕ, Function.Exact (ψ.app m) (φ.app m)) :
    Function.Exact ψ.mapLimit φ.mapLimit := by
  intro y
  constructor
  · intro hy
    have hex : ∀ m : ℕ, ∃ x : T₁.level m, ψ.app m x = y.val m := fun m ↦
      (hexact m (y.val m)).mp (congr_arg (fun z ↦ z.val m) hy)
    choose v hv using hex
    have hcompat : ∀ {m m' : ℕ} (h : m ≤ m'), T₁.transition h (v m') = v m := fun {m _} h ↦ by
      apply hinj m
      rw [← ψ.comm_transition h (v _), hv _, y.compat h, hv m]
    exact ⟨⟨v, hcompat⟩, InverseLimitElement.ext hv⟩
  · rintro ⟨x, rfl⟩
    exact InverseLimitElement.ext fun m ↦ (hexact m (ψ.app m (x.val m))).mpr ⟨x.val m, rfl⟩
end ProjectiveTowerHom

/-! ### Section 2: Compatible Mod-$p^m$ Module Towers and $\mathbb{Z}_p$-Linear Structure -/

/-- Projective abelian tower equipped with transition-compatible `ZMod (p ^ m)`-module levels. -/
class ModPowTowerModule (p : ℕ) (T : ProjectiveModTower.{u}) where
  /-- Module structure over `ZMod (p ^ m)` on finite level $M_m$. -/
  moduleLevel : ∀ m : ℕ, Module (ZMod (p ^ m)) (T.level m)
  /-- Compatibility of scalar multiplication with tower transition maps. -/
  transition_smul : ∀ {m m' : ℕ} (h : m ≤ m') (r : ZMod (p ^ m')) (x : T.level m'),
    T.transition h (r • x) = (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) r) • T.transition h x

/-- Scoped instance exposing `Module (ZMod (p ^ m)) (T.level m)` from `ModPowTowerModule p T`. -/
scoped instance instModuleTowerLevel (p : ℕ) (T : ProjectiveModTower.{u}) [ModPowTowerModule p T]
    (m : ℕ) : Module (ZMod (p ^ m)) (T.level m) :=
  ModPowTowerModule.moduleLevel (p := p) m

section PadicModuleStructure
variable {p : ℕ} [Fact p.Prime] (T : ProjectiveModTower.{u}) [ModPowTowerModule p T]

/-- Scalar multiplication of $z \in \mathbb{Z}_p$ on $x \in \varprojlim_m M_m$. -/
def padicSmulInverseLimit (z : ℤ_[p]) (x : InverseLimitElement T) : InverseLimitElement T where
  val m := (PadicInt.toZModPow m z) • x.val m
  compat {m m'} h := by
    rw [ModPowTowerModule.transition_smul (p := p) h (PadicInt.toZModPow m' z) (x.val m')]
    have hcast : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (PadicInt.toZModPow m' z) =
        PadicInt.toZModPow m z := by
      rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m m' h]
    rw [hcast, x.compat h]

/-- Canonical $\mathbb{Z}_p$-module structure on `InverseLimitElement T`. -/
scoped instance instModulePadicIntInverseLimitElement : Module ℤ_[p] (InverseLimitElement T) where
  smul := padicSmulInverseLimit T
  one_smul x := InverseLimitElement.ext fun m ↦ by
    change (PadicInt.toZModPow m 1) • x.val m = x.val m
    rw [map_one, one_smul]
  mul_smul r s x := InverseLimitElement.ext fun m ↦ by
    change (PadicInt.toZModPow m (r * s)) • x.val m =
      (PadicInt.toZModPow m r) • ((PadicInt.toZModPow m s) • x.val m)
    rw [map_mul, mul_smul]
  smul_zero r := InverseLimitElement.ext fun m ↦ smul_zero (PadicInt.toZModPow m r)
  smul_add r x y := InverseLimitElement.ext fun m ↦
    smul_add (PadicInt.toZModPow m r) (x.val m) (y.val m)
  add_smul r s x := InverseLimitElement.ext fun m ↦ by
    change (PadicInt.toZModPow m (r + s)) • x.val m =
      (PadicInt.toZModPow m r) • x.val m + (PadicInt.toZModPow m s) • x.val m
    rw [map_add, add_smul]
  zero_smul x := InverseLimitElement.ext fun m ↦ by
    change (PadicInt.toZModPow m 0) • x.val m = 0
    rw [map_zero, zero_smul]

theorem evalLevel_smul_padicInt (m : ℕ) (z : ℤ_[p]) (x : InverseLimitElement T) :
    evalLevel T m (z • x) = (PadicInt.toZModPow m z) • evalLevel T m x := rfl
end PadicModuleStructure

namespace ProjectiveTowerHom
/-- Levelwise `ZMod (p ^ m)`-linearity of a projective tower morphism. -/
def IsModPowLinear (p : ℕ) {T₁ : ProjectiveModTower.{u}} {T₂ : ProjectiveModTower.{v}}
    [ModPowTowerModule p T₁] [ModPowTowerModule p T₂] (φ : ProjectiveTowerHom T₁ T₂) : Prop :=
  ∀ (m : ℕ) (r : ZMod (p ^ m)) (x : T₁.level m), φ.app m (r • x) = r • φ.app m x

/-- Induced $\mathbb{Z}_p$-linear map $\varprojlim \varphi$ on inverse limits. -/
def mapLimitLinear {p : ℕ} [Fact p.Prime] {T₁ : ProjectiveModTower.{u}}
    {T₂ : ProjectiveModTower.{v}} [ModPowTowerModule p T₁] [ModPowTowerModule p T₂]
    (φ : ProjectiveTowerHom T₁ T₂) (hlin : φ.IsModPowLinear p) :
    InverseLimitElement T₁ →ₗ[ℤ_[p]] InverseLimitElement T₂ where
  toAddHom := φ.mapLimit.toAddHom
  map_smul' z x := InverseLimitElement.ext fun m ↦ hlin m (PadicInt.toZModPow m z) (x.val m)
end ProjectiveTowerHom

/-- Canonical projective mod-$p^m$ residue tower $(\mathbb{Z}/p^m\mathbb{Z})_{m \in \mathbb{N}}$. -/
def zmodPowTower (p : ℕ) : ProjectiveModTower.{0} where
  level m := ZMod (p ^ m)
  transition {m _} h := (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom
  transition_self _ := AddMonoidHom.ext fun x ↦ DFunLike.congr_fun ZMod.castHom_self x
  transition_comp {m₁ m₂ _} h₁₂ h₂₃ := by
    ext x
    change ((ZMod.castHom (pow_dvd_pow p h₁₂) (ZMod (p ^ m₁))).comp
      (ZMod.castHom (pow_dvd_pow p h₂₃) (ZMod (p ^ m₂)))) x = _
    rw [ZMod.castHom_comp]
    rfl

/-- Canonical `ModPowTowerModule` structure on `zmodPowTower p`. -/
scoped instance instModPowTowerModuleZModPow (p : ℕ) : ModPowTowerModule p (zmodPowTower p) where
  moduleLevel m := inferInstanceAs (Module (ZMod (p ^ m)) (ZMod (p ^ m)))
  transition_smul {m _} h r x := map_mul (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))) r x

section PadicResidueEquiv
variable (p : ℕ) [Fact p.Prime]
/-- Canonical $\mathbb{Z}_p$-linear reduction map into $\varprojlim_m \mathbb{Z}/p^m\mathbb{Z}$. -/
def padicIntToInverseLimit : ℤ_[p] →ₗ[ℤ_[p]] InverseLimitElement (zmodPowTower p) where
  toFun z := ⟨fun m ↦ PadicInt.toZModPow m z, fun {m m'} h ↦ by
    change ((ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (PadicInt.toZModPow m')) z =
      PadicInt.toZModPow m z
    rw [PadicInt.zmod_cast_comp_toZModPow m m' h]⟩
  map_add' z₁ z₂ := InverseLimitElement.ext fun m ↦ map_add (PadicInt.toZModPow m) z₁ z₂
  map_smul' r z := InverseLimitElement.ext fun m ↦ map_mul (PadicInt.toZModPow m) r z

@[scoped simp] theorem padicIntToInverseLimit_val (z : ℤ_[p]) (m : ℕ) :
    (padicIntToInverseLimit p z).val m = PadicInt.toZModPow m z := rfl

theorem pow_dvd_val_sub_of_zmodPowTower (x : InverseLimitElement (zmodPowTower p)) (m : ℕ) :
    (p : ℤ) ^ m ∣ ((x.val (m + 1) : ZMod (p ^ (m + 1))).val : ℤ) -
      ((x.val m : ZMod (p ^ m)).val : ℤ) := by
  let xm : ZMod (p ^ m) := x.val m
  let xm1 : ZMod (p ^ (m + 1)) := x.val (m + 1)
  change (p : ℤ) ^ m ∣ (xm1.val : ℤ) - (xm.val : ℤ)
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
  simp only [Int.cast_natCast]
  have hcompat : ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) xm1 = xm :=
    x.compat (Nat.le_succ m)
  have hcast : ((xm1.val : ℕ) : ZMod (p ^ m)) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) xm1 := by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))),
      ZMod.natCast_zmod_val xm1]
  rw [hcast, hcompat, ZMod.natCast_zmod_val xm, sub_self]

/-- Inverse limit reconstruction map $\varprojlim_m \mathbb{Z}/p^m\mathbb{Z} \to \mathbb{Z}_p$. -/
def inverseLimitToPadicInt (x : InverseLimitElement (zmodPowTower p)) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun m ↦ ((x.val m : ZMod (p ^ m)).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (pow_dvd_val_sub_of_zmodPowTower p x))

@[scoped simp] theorem toZModPow_inverseLimitToPadicInt
    (x : InverseLimitElement (zmodPowTower p)) (m : ℕ) :
    PadicInt.toZModPow m (inverseLimitToPadicInt p x) = x.val m := by
  let xm : ZMod (p ^ m) := x.val m
  have h1 := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun k ↦ ((x.val k : ZMod (p ^ k)).val : ℤ)) p
    (pow_dvd_val_sub_of_zmodPowTower p x) m
  exact h1.trans ((Int.cast_natCast xm.val).trans (ZMod.natCast_zmod_val xm))

/-- **Canonical $\mathbb{Z}_p$-Linear Isomorphism onto the Mod-$p^m$ Residue Limit**. -/
def padicIntEquivInverseLimit : ℤ_[p] ≃ₗ[ℤ_[p]] InverseLimitElement (zmodPowTower p) :=
  { padicIntToInverseLimit p with
    invFun := inverseLimitToPadicInt p
    left_inv := fun z ↦ PadicInt.ext_of_toZModPow.mp fun m ↦
      toZModPow_inverseLimitToPadicInt p (padicIntToInverseLimit p z) m
    right_inv := fun x ↦ InverseLimitElement.ext fun m ↦
      toZModPow_inverseLimitToPadicInt p x m }
end PadicResidueEquiv

/-! ### Section 3: $p$-Adic and Mod-$p^m$ Tate-Twisted $1$-Cocycles and Cohomology -/

section TwistedCocycles
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]

/-- The $i$-th $p$-adic Tate twist action $g \star_i x := \chi(g)^i \cdot x$ on $\mathbb{Z}_p$. -/
def padicTateAct (χ : G →* ℤ_[p]ˣ) (i : ℕ) (g : G) (x : ℤ_[p]) : ℤ_[p] :=
  ((χ g : ℤ_[p]) ^ i) * x

@[scoped simp] theorem padicTateAct_one (χ : G →* ℤ_[p]ˣ) (i : ℕ) (x : ℤ_[p]) :
    padicTateAct χ i 1 x = x := by
  simp only [padicTateAct, map_one, Units.val_one, one_pow, one_mul]

@[scoped simp]
theorem padicTateAct_zero (χ : G →* ℤ_[p]ˣ) (i : ℕ) (g : G) : padicTateAct χ i g 0 = 0 :=
  mul_zero _

theorem padicTateAct_add (χ : G →* ℤ_[p]ˣ) (i : ℕ) (g : G) (x y : ℤ_[p]) :
    padicTateAct χ i g (x + y) = padicTateAct χ i g x + padicTateAct χ i g y := mul_add _ x y

theorem padicTateAct_sub (χ : G →* ℤ_[p]ˣ) (i : ℕ) (g : G) (x y : ℤ_[p]) :
    padicTateAct χ i g (x - y) = padicTateAct χ i g x - padicTateAct χ i g y := mul_sub _ x y

/-- A $p$-adic $i$-twisted $1$-cocycle $c \in Z^1(G, \mathbb{Z}_p(i))$. -/
structure PadicTwistedCocycle (χ : G →* ℤ_[p]ˣ) (i : ℕ) : Type u where
  /-- Underlying function $G \to \mathbb{Z}_p$. -/
  toFun : G → ℤ_[p]
  /-- Twisted $1$-cocycle identity $c(gh) = c(g) + g \star_i c(h)$. -/
  map_mul_twisted : ∀ g h : G, toFun (g * h) = toFun g + padicTateAct χ i g (toFun h)

namespace PadicTwistedCocycle
variable {χ : G →* ℤ_[p]ˣ} {i : ℕ}
theorem ext {c₁ c₂ : PadicTwistedCocycle χ i} (h : ∀ g : G, c₁.toFun g = c₂.toFun g) :
    c₁ = c₂ := by
  rcases c₁ with ⟨_, _⟩
  rcases c₂ with ⟨_, _⟩
  congr
  exact funext h

@[scoped simp] theorem map_one_eq_zero (c : PadicTwistedCocycle χ i) : c.toFun 1 = 0 := by
  have h1 := c.map_mul_twisted 1 1
  rw [mul_one, padicTateAct_one] at h1
  exact left_eq_add.mp h1
end PadicTwistedCocycle
open scoped PadicTwistedCocycle

/-- Pointwise `AddCommGroup` structure on $Z^1(G, \mathbb{Z}_p(i))$. -/
scoped instance instAddCommGroupPadicTwistedCocycle (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    AddCommGroup (PadicTwistedCocycle χ i) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp only [padicTateAct_zero, add_zero]⟩
  add c₁ c₂ := ⟨fun g ↦ c₁.toFun g + c₂.toFun g, fun g h ↦ by
    rw [c₁.map_mul_twisted, c₂.map_mul_twisted, padicTateAct_add]
    abel⟩
  neg c := ⟨fun g ↦ -c.toFun g, fun g h ↦ by
    simp only [c.map_mul_twisted, padicTateAct]
    ring⟩
  sub c₁ c₂ := ⟨fun g ↦ c₁.toFun g - c₂.toFun g, fun g h ↦ by
    rw [c₁.map_mul_twisted, c₂.map_mul_twisted, padicTateAct_sub]
    abel⟩
  nsmul n c := ⟨fun g ↦ n • c.toFun g, fun g h ↦ by
    simp only [nsmul_eq_mul, c.map_mul_twisted, padicTateAct]
    ring⟩
  zsmul n c := ⟨fun g ↦ n • c.toFun g, fun g h ↦ by
    simp only [zsmul_eq_mul, c.map_mul_twisted, padicTateAct]
    ring⟩
  add_assoc c₁ c₂ c₃ := PadicTwistedCocycle.ext fun g ↦
    add_assoc (c₁.toFun g) (c₂.toFun g) (c₃.toFun g)
  zero_add c := PadicTwistedCocycle.ext fun g ↦ zero_add (c.toFun g)
  add_zero c := PadicTwistedCocycle.ext fun g ↦ add_zero (c.toFun g)
  nsmul_zero c := PadicTwistedCocycle.ext fun g ↦ zero_nsmul (c.toFun g)
  nsmul_succ n c := PadicTwistedCocycle.ext fun g ↦ succ_nsmul (c.toFun g) n
  zsmul_zero' c := PadicTwistedCocycle.ext fun g ↦ zero_zsmul (c.toFun g)
  zsmul_succ' n c := PadicTwistedCocycle.ext fun g ↦ SubNegMonoid.zsmul_succ' n (c.toFun g)
  zsmul_neg' n c := PadicTwistedCocycle.ext fun g ↦ SubNegMonoid.zsmul_neg' n (c.toFun g)
  sub_eq_add_neg c₁ c₂ := PadicTwistedCocycle.ext fun g ↦
    sub_eq_add_neg (c₁.toFun g) (c₂.toFun g)
  neg_add_cancel c := PadicTwistedCocycle.ext fun g ↦ neg_add_cancel (c.toFun g)
  add_comm c₁ c₂ := PadicTwistedCocycle.ext fun g ↦ add_comm (c₁.toFun g) (c₂.toFun g)

/-- Pointwise $\mathbb{Z}_p$-module structure on $Z^1(G, \mathbb{Z}_p(i))$. -/
scoped instance instModulePadicTwistedCocycle (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    Module ℤ_[p] (PadicTwistedCocycle χ i) where
  smul r c := ⟨fun g ↦ r * c.toFun g, fun g h ↦ by
    simp only [c.map_mul_twisted, padicTateAct]
    ring⟩
  one_smul c := PadicTwistedCocycle.ext fun g ↦ one_mul (c.toFun g)
  mul_smul r s c := PadicTwistedCocycle.ext fun g ↦ mul_assoc r s (c.toFun g)
  smul_zero r := PadicTwistedCocycle.ext fun _ ↦ mul_zero r
  smul_add r c₁ c₂ := PadicTwistedCocycle.ext fun g ↦ mul_add r (c₁.toFun g) (c₂.toFun g)
  add_smul r s c := PadicTwistedCocycle.ext fun g ↦ add_mul r s (c.toFun g)
  zero_smul _ := PadicTwistedCocycle.ext fun _ ↦ zero_mul _

/-- The $\mathbb{Z}_p$-linear $1$-coboundary map $\partial_i$. -/
def padicCoboundaryLinear (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    ℤ_[p] →ₗ[ℤ_[p]] PadicTwistedCocycle χ i where
  toFun a := ⟨fun g ↦ padicTateAct χ i g a - a, fun g h ↦ by
    simp only [padicTateAct, map_mul, Units.val_mul, mul_pow]
    ring⟩
  map_add' a b := PadicTwistedCocycle.ext fun g ↦ by
    change padicTateAct χ i g (a + b) - (a + b) =
      (padicTateAct χ i g a - a) + (padicTateAct χ i g b - b)
    simp only [padicTateAct]
    ring
  map_smul' r a := PadicTwistedCocycle.ext fun g ↦ by
    change padicTateAct χ i g (r * a) - r * a = r * (padicTateAct χ i g a - a)
    simp only [padicTateAct]
    ring

@[scoped simp] theorem padicCoboundaryLinear_toFun (χ : G →* ℤ_[p]ˣ) (i : ℕ) (a : ℤ_[p]) (g : G) :
    (padicCoboundaryLinear χ i a).toFun g = padicTateAct χ i g a - a := rfl

/-- Submodule $B^1(G, \mathbb{Z}_p(i))$ of $p$-adic $i$-twisted $1$-coboundaries. -/
def PadicTwistedCoboundarySubmodule (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    Submodule ℤ_[p] (PadicTwistedCocycle χ i) :=
  LinearMap.range (padicCoboundaryLinear χ i)

theorem mem_padicTwistedCoboundarySubmodule_iff {χ : G →* ℤ_[p]ˣ} {i : ℕ}
    (c : PadicTwistedCocycle χ i) : c ∈ PadicTwistedCoboundarySubmodule χ i ↔
      ∃ a : ℤ_[p], ∀ g : G, c.toFun g = padicTateAct χ i g a - a :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun g ↦ (congr_arg (fun z ↦ z.toFun g) ha).symm⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, PadicTwistedCocycle.ext fun g ↦ (ha g).symm⟩⟩

/-- First $p$-adic Tate-twisted group cohomology module $H^1(G, \mathbb{Z}_p(i))$. -/
def PadicTateH1 (χ : G →* ℤ_[p]ˣ) (i : ℕ) : Type u :=
  PadicTwistedCocycle χ i ⧸ PadicTwistedCoboundarySubmodule χ i

/-- `AddCommGroup` structure on `PadicTateH1 χ i`. -/
scoped instance instAddCommGroupPadicTateH1 (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    AddCommGroup (PadicTateH1 χ i) :=
  Submodule.Quotient.addCommGroup (PadicTwistedCoboundarySubmodule χ i)

/-- $\mathbb{Z}_p$-module structure on `PadicTateH1 χ i`. -/
scoped instance instModulePadicTateH1 (χ : G →* ℤ_[p]ˣ) (i : ℕ) : Module ℤ_[p] (PadicTateH1 χ i) :=
  Submodule.Quotient.module (PadicTwistedCoboundarySubmodule χ i)

/-- Canonical $\mathbb{Z}_p$-linear cohomology quotient map $Z^1 \to H^1(G, \mathbb{Z}_p(i))$. -/
def mkPadicTateH1 (χ : G →* ℤ_[p]ˣ) (i : ℕ) : PadicTwistedCocycle χ i →ₗ[ℤ_[p]] PadicTateH1 χ i :=
  Submodule.mkQ (PadicTwistedCoboundarySubmodule χ i)

theorem mkPadicTateH1_eq_zero_iff {χ : G →* ℤ_[p]ˣ} {i : ℕ} (c : PadicTwistedCocycle χ i) :
    mkPadicTateH1 χ i c = 0 ↔ ∃ a : ℤ_[p], ∀ g : G, c.toFun g = padicTateAct χ i g a - a := by
  change (Submodule.Quotient.mk c :
    PadicTwistedCocycle χ i ⧸ PadicTwistedCoboundarySubmodule χ i) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_padicTwistedCoboundarySubmodule_iff]

/-- Mod-$p^m$ $i$-th Tate twist action $g \star_{i,m} x := (\chi(g) \bmod p^m)^i \cdot x$. -/
def modPowTateAct (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (g : G) (x : ZMod (p ^ m)) : ZMod (p ^ m) :=
  ((PadicInt.toZModPow m (χ g : ℤ_[p])) ^ i) * x

@[scoped simp] theorem modPowTateAct_one (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (x : ZMod (p ^ m)) :
    modPowTateAct χ i m 1 x = x := by
  simp only [modPowTateAct, map_one, Units.val_one, one_pow, one_mul]

@[scoped simp] theorem modPowTateAct_zero (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (g : G) :
    modPowTateAct χ i m g 0 = 0 := mul_zero _

theorem toZModPow_padicTateAct (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (g : G) (x : ℤ_[p]) :
    PadicInt.toZModPow m (padicTateAct χ i g x) =
      modPowTateAct χ i m g (PadicInt.toZModPow m x) := by
  simp only [padicTateAct, modPowTateAct, map_mul, map_pow]

theorem castHom_modPowTateAct (χ : G →* ℤ_[p]ˣ) (i : ℕ) {m m' : ℕ} (h : m ≤ m') (g : G)
    (x : ZMod (p ^ m')) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (modPowTateAct χ i m' g x) =
      modPowTateAct χ i m g (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x) := by
  simp only [modPowTateAct, map_mul, map_pow]
  congr 2
  rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m m' h]

/-- A mod-$p^m$ $i$-twisted $1$-cocycle $\bar{c} \in Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
structure ModPowTwistedCocycle (χ : G →* ℤ_[p]ˣ) (i m : ℕ) : Type u where
  /-- Underlying function $G \to \mathbb{Z}/p^m\mathbb{Z}$. -/
  toFun : G → ZMod (p ^ m)
  /-- Mod-$p^m$ twisted $1$-cocycle law $\bar{c}(gh) = \bar{c}(g) + g \star_{i,m} \bar{c}(h)$. -/
  map_mul_twisted : ∀ g h : G, toFun (g * h) = toFun g + modPowTateAct χ i m g (toFun h)

namespace ModPowTwistedCocycle
theorem ext {χ : G →* ℤ_[p]ˣ} {i m : ℕ} {c₁ c₂ : ModPowTwistedCocycle χ i m}
    (h : ∀ g : G, c₁.toFun g = c₂.toFun g) : c₁ = c₂ := by
  rcases c₁ with ⟨_, _⟩
  rcases c₂ with ⟨_, _⟩
  congr
  exact funext h
end ModPowTwistedCocycle

/-- Pointwise `AddCommGroup` structure on $Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
scoped instance instAddCommGroupModPowTwistedCocycle (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    AddCommGroup (ModPowTwistedCocycle χ i m) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp only [modPowTateAct_zero, add_zero]⟩
  add c₁ c₂ := ⟨fun g ↦ c₁.toFun g + c₂.toFun g, fun g h ↦ by
    simp only [c₁.map_mul_twisted, c₂.map_mul_twisted, modPowTateAct]
    ring⟩
  neg c := ⟨fun g ↦ -c.toFun g, fun g h ↦ by
    simp only [c.map_mul_twisted, modPowTateAct]
    ring⟩
  sub c₁ c₂ := ⟨fun g ↦ c₁.toFun g - c₂.toFun g, fun g h ↦ by
    simp only [c₁.map_mul_twisted, c₂.map_mul_twisted, modPowTateAct]
    ring⟩
  nsmul n c := ⟨fun g ↦ n • c.toFun g, fun g h ↦ by
    simp only [nsmul_eq_mul, c.map_mul_twisted, modPowTateAct]
    ring⟩
  zsmul n c := ⟨fun g ↦ n • c.toFun g, fun g h ↦ by
    simp only [zsmul_eq_mul, c.map_mul_twisted, modPowTateAct]
    ring⟩
  add_assoc c₁ c₂ c₃ := ModPowTwistedCocycle.ext fun g ↦
    add_assoc (c₁.toFun g) (c₂.toFun g) (c₃.toFun g)
  zero_add c := ModPowTwistedCocycle.ext fun g ↦ zero_add (c.toFun g)
  add_zero c := ModPowTwistedCocycle.ext fun g ↦ add_zero (c.toFun g)
  nsmul_zero c := ModPowTwistedCocycle.ext fun g ↦ zero_nsmul (c.toFun g)
  nsmul_succ n c := ModPowTwistedCocycle.ext fun g ↦ succ_nsmul (c.toFun g) n
  zsmul_zero' c := ModPowTwistedCocycle.ext fun g ↦ zero_zsmul (c.toFun g)
  zsmul_succ' n c := ModPowTwistedCocycle.ext fun g ↦ SubNegMonoid.zsmul_succ' n (c.toFun g)
  zsmul_neg' n c := ModPowTwistedCocycle.ext fun g ↦ SubNegMonoid.zsmul_neg' n (c.toFun g)
  sub_eq_add_neg c₁ c₂ := ModPowTwistedCocycle.ext fun g ↦
    sub_eq_add_neg (c₁.toFun g) (c₂.toFun g)
  neg_add_cancel c := ModPowTwistedCocycle.ext fun g ↦ neg_add_cancel (c.toFun g)
  add_comm c₁ c₂ := ModPowTwistedCocycle.ext fun g ↦ add_comm (c₁.toFun g) (c₂.toFun g)

/-- Pointwise `ZMod (p ^ m)`-module structure on $Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
scoped instance instModuleModPowTwistedCocycle (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    Module (ZMod (p ^ m)) (ModPowTwistedCocycle χ i m) where
  smul r c := ⟨fun g ↦ r * c.toFun g, fun g h ↦ by
    simp only [c.map_mul_twisted, modPowTateAct]
    ring⟩
  one_smul c := ModPowTwistedCocycle.ext fun g ↦ one_mul (c.toFun g)
  mul_smul r s c := ModPowTwistedCocycle.ext fun g ↦ mul_assoc r s (c.toFun g)
  smul_zero r := ModPowTwistedCocycle.ext fun _ ↦ mul_zero r
  smul_add r c₁ c₂ := ModPowTwistedCocycle.ext fun g ↦ mul_add r (c₁.toFun g) (c₂.toFun g)
  add_smul r s c := ModPowTwistedCocycle.ext fun g ↦ add_mul r s (c.toFun g)
  zero_smul _ := ModPowTwistedCocycle.ext fun _ ↦ zero_mul _

/-- The `ZMod (p ^ m)`-linear coboundary map $\partial_{i,m}$. -/
def modPowCoboundaryHom (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    ZMod (p ^ m) →ₗ[ZMod (p ^ m)] ModPowTwistedCocycle χ i m where
  toFun b := ⟨fun g ↦ modPowTateAct χ i m g b - b, fun g h ↦ by
    simp only [modPowTateAct, map_mul, Units.val_mul, mul_pow]
    ring⟩
  map_add' b₁ b₂ := ModPowTwistedCocycle.ext fun g ↦ by
    change modPowTateAct χ i m g (b₁ + b₂) - (b₁ + b₂) =
      (modPowTateAct χ i m g b₁ - b₁) + (modPowTateAct χ i m g b₂ - b₂)
    simp only [modPowTateAct]
    ring
  map_smul' r b := ModPowTwistedCocycle.ext fun g ↦ by
    change modPowTateAct χ i m g (r * b) - r * b = r * (modPowTateAct χ i m g b - b)
    simp only [modPowTateAct]
    ring

/-- Submodule $B^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ of mod-$p^m$ $1$-coboundaries. -/
def ModPowCoboundarySubmodule (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    Submodule (ZMod (p ^ m)) (ModPowTwistedCocycle χ i m) :=
  LinearMap.range (modPowCoboundaryHom χ i m)

theorem mem_modPowCoboundarySubmodule_iff {χ : G →* ℤ_[p]ˣ} {i m : ℕ}
    (c : ModPowTwistedCocycle χ i m) : c ∈ ModPowCoboundarySubmodule χ i m ↔
      ∃ b : ZMod (p ^ m), ∀ g : G, c.toFun g = modPowTateAct χ i m g b - b :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, fun g ↦ (congr_arg (fun z ↦ z.toFun g) hb).symm⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, ModPowTwistedCocycle.ext fun g ↦ (hb g).symm⟩⟩

/-- First mod-$p^m$ Tate-twisted group cohomology module $H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
def ModPowTateH1 (χ : G →* ℤ_[p]ˣ) (i m : ℕ) : Type u :=
  ModPowTwistedCocycle χ i m ⧸ ModPowCoboundarySubmodule χ i m

/-- `AddCommGroup` structure on `ModPowTateH1 χ i m`. -/
scoped instance instAddCommGroupModPowTateH1 (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    AddCommGroup (ModPowTateH1 χ i m) :=
  Submodule.Quotient.addCommGroup (ModPowCoboundarySubmodule χ i m)

/-- `ZMod (p ^ m)`-module structure on `ModPowTateH1 χ i m`. -/
scoped instance instModuleModPowTateH1 (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    Module (ZMod (p ^ m)) (ModPowTateH1 χ i m) :=
  Submodule.Quotient.module (ModPowCoboundarySubmodule χ i m)

/-- Canonical `ZMod (p ^ m)`-linear quotient map $Z^1 \to H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
def mkModPowTateH1 (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    ModPowTwistedCocycle χ i m →ₗ[ZMod (p ^ m)] ModPowTateH1 χ i m :=
  Submodule.mkQ (ModPowCoboundarySubmodule χ i m)

theorem mkModPowTateH1_eq_zero_iff {χ : G →* ℤ_[p]ˣ} {i m : ℕ} (c : ModPowTwistedCocycle χ i m) :
    mkModPowTateH1 χ i m c = 0 ↔
      ∃ b : ZMod (p ^ m), ∀ g : G, c.toFun g = modPowTateAct χ i m g b - b := by
  change (Submodule.Quotient.mk c :
    ModPowTwistedCocycle χ i m ⧸ ModPowCoboundarySubmodule χ i m) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_modPowCoboundarySubmodule_iff]

/-- Level transition additive homomorphism on mod-$p^m$ cocycles for $m \le m'$. -/
def modPowCocycleTransition (χ : G →* ℤ_[p]ˣ) (i : ℕ) {m m' : ℕ} (h : m ≤ m') :
    ModPowTwistedCocycle χ i m' →+ ModPowTwistedCocycle χ i m where
  toFun c := ⟨fun g ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (c.toFun g), fun g₁ g₂ ↦ by
    rw [c.map_mul_twisted, map_add, castHom_modPowTateAct χ i h]⟩
  map_zero' := ModPowTwistedCocycle.ext fun _ ↦ map_zero _
  map_add' c₁ c₂ := ModPowTwistedCocycle.ext fun g ↦ map_add _ (c₁.toFun g) (c₂.toFun g)

/-- Level transition additive homomorphism on `ModPowTateH1` for $m \le m'$. -/
def modPowH1Transition (χ : G →* ℤ_[p]ˣ) (i : ℕ) {m m' : ℕ} (h : m ≤ m') :
    ModPowTateH1 χ i m' →+ ModPowTateH1 χ i m :=
  QuotientAddGroup.lift (ModPowCoboundarySubmodule χ i m').toAddSubgroup
    ((mkModPowTateH1 χ i m).toAddMonoidHom.comp (modPowCocycleTransition χ i h)) (by
      intro c hc
      obtain ⟨b, hb⟩ := (mem_modPowCoboundarySubmodule_iff c).mp hc
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
      rw [mkModPowTateH1_eq_zero_iff]
      refine ⟨ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b, fun g ↦ ?_⟩
      change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (c.toFun g) = _
      rw [hb g, map_sub, castHom_modPowTateAct χ i h])

@[scoped simp] theorem modPowH1Transition_mk (χ : G →* ℤ_[p]ˣ) (i : ℕ) {m m' : ℕ} (h : m ≤ m')
    (c : ModPowTwistedCocycle χ i m') :
    modPowH1Transition χ i h (mkModPowTateH1 χ i m' c) =
      mkModPowTateH1 χ i m (modPowCocycleTransition χ i h c) := rfl

/-- Projective abelian tower $(H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i)))_{m \in \mathbb{N}}$. -/
def modPowTateH1Tower (χ : G →* ℤ_[p]ˣ) (i : ℕ) : ProjectiveModTower.{u} where
  level m := ModPowTateH1 χ i m
  transition {_ _} h := modPowH1Transition χ i h
  transition_self m := by
    ext x
    refine Submodule.Quotient.induction_on (ModPowCoboundarySubmodule χ i m) x fun c ↦ ?_
    change modPowH1Transition χ i (le_refl m) (mkModPowTateH1 χ i m c) = mkModPowTateH1 χ i m c
    rw [modPowH1Transition_mk]
    congr 1
    exact ModPowTwistedCocycle.ext fun g ↦ DFunLike.congr_fun ZMod.castHom_self (c.toFun g)
  transition_comp {m₁ m₂ m₃} h₁₂ h₂₃ := by
    ext x
    refine Submodule.Quotient.induction_on (ModPowCoboundarySubmodule χ i m₃) x fun c ↦ ?_
    change modPowH1Transition χ i h₁₂ (modPowH1Transition χ i h₂₃ (mkModPowTateH1 χ i m₃ c)) =
      modPowH1Transition χ i (le_trans h₁₂ h₂₃) (mkModPowTateH1 χ i m₃ c)
    rw [modPowH1Transition_mk, modPowH1Transition_mk, modPowH1Transition_mk]
    congr 1
    apply ModPowTwistedCocycle.ext
    intro g
    change ((ZMod.castHom (pow_dvd_pow p h₁₂) (ZMod (p ^ m₁))).comp
      (ZMod.castHom (pow_dvd_pow p h₂₃) (ZMod (p ^ m₂)))) (c.toFun g) = _
    rw [ZMod.castHom_comp]
    rfl

/-- Compatible `ModPowTowerModule` structure on `modPowTateH1Tower χ i`. -/
scoped instance instModPowTowerModuleTateH1 (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    ModPowTowerModule p (modPowTateH1Tower χ i) where
  moduleLevel m := instModuleModPowTateH1 χ i m
  transition_smul {m m'} h r x := by
    refine Submodule.Quotient.induction_on (ModPowCoboundarySubmodule χ i m') x fun c ↦ ?_
    change modPowH1Transition χ i h (mkModPowTateH1 χ i m' (r • c)) =
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) r) •
        modPowH1Transition χ i h (mkModPowTateH1 χ i m' c)
    rw [modPowH1Transition_mk, modPowH1Transition_mk, ← map_smul]
    congr 1
    exact ModPowTwistedCocycle.ext fun g ↦
      map_mul (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))) r (c.toFun g)

/-- Mod-$p^m$ cocycle reduction homomorphism on $Z^1(G, \mathbb{Z}_p(i))$. -/
def modPowCocycleMap (χ : G →* ℤ_[p]ˣ) (i m : ℕ) :
    PadicTwistedCocycle χ i →+ ModPowTwistedCocycle χ i m where
  toFun c := ⟨fun g ↦ PadicInt.toZModPow m (c.toFun g), fun g h ↦ by
    rw [c.map_mul_twisted, map_add, toZModPow_padicTateAct]⟩
  map_zero' := ModPowTwistedCocycle.ext fun _ ↦ map_zero _
  map_add' c₁ c₂ := ModPowTwistedCocycle.ext fun g ↦ map_add _ (c₁.toFun g) (c₂.toFun g)

@[scoped simp]
theorem modPowCocycleMap_toFun (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (c : PadicTwistedCocycle χ i)
    (g : G) : (modPowCocycleMap χ i m c).toFun g = PadicInt.toZModPow m (c.toFun g) := rfl

/-- Mod-$p^m$ cohomology reduction homomorphism on $H^1(G, \mathbb{Z}_p(i))$. -/
def modPowH1Map (χ : G →* ℤ_[p]ˣ) (i m : ℕ) : PadicTateH1 χ i →+ ModPowTateH1 χ i m :=
  QuotientAddGroup.lift (PadicTwistedCoboundarySubmodule χ i).toAddSubgroup
    ((mkModPowTateH1 χ i m).toAddMonoidHom.comp (modPowCocycleMap χ i m)) (by
      intro c hc
      obtain ⟨a, ha⟩ := (mem_padicTwistedCoboundarySubmodule_iff c).mp hc
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
      rw [mkModPowTateH1_eq_zero_iff]
      refine ⟨PadicInt.toZModPow m a, fun g ↦ ?_⟩
      rw [modPowCocycleMap_toFun, ha g, map_sub, toZModPow_padicTateAct])

@[scoped simp] theorem modPowH1Map_mk (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (c : PadicTwistedCocycle χ i) :
    modPowH1Map χ i m (mkPadicTateH1 χ i c) = mkModPowTateH1 χ i m (modPowCocycleMap χ i m c) := rfl

theorem modPowH1Transition_comp_modPowH1Map (χ : G →* ℤ_[p]ˣ) (i : ℕ) {m m' : ℕ} (h : m ≤ m') :
    (modPowH1Transition χ i h).comp (modPowH1Map χ i m') = modPowH1Map χ i m := by
  ext x
  refine Submodule.Quotient.induction_on (PadicTwistedCoboundarySubmodule χ i) x fun c ↦ ?_
  change modPowH1Transition χ i h (modPowH1Map χ i m' (mkPadicTateH1 χ i c)) =
    modPowH1Map χ i m (mkPadicTateH1 χ i c)
  rw [modPowH1Map_mk, modPowH1Transition_mk, modPowH1Map_mk]
  congr 1
  apply ModPowTwistedCocycle.ext
  intro g
  change ((ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (PadicInt.toZModPow m'))
    (c.toFun g) = PadicInt.toZModPow m (c.toFun g)
  rw [PadicInt.zmod_cast_comp_toZModPow m m' h]

/-- **Canonical $\mathbb{Z}_p$-Linear Comparison Homomorphism** $\Theta_{\chi,i}$. -/
def padicToProjectiveH1 (χ : G →* ℤ_[p]ˣ) (i : ℕ) :
    PadicTateH1 χ i →ₗ[ℤ_[p]] InverseLimitElement (modPowTateH1Tower χ i) where
  toAddHom := (liftToInverseLimit (modPowTateH1Tower χ i) (modPowH1Map χ i) fun h ↦
    modPowH1Transition_comp_modPowH1Map χ i h).toAddHom
  map_smul' z x := by
    apply InverseLimitElement.ext
    intro m
    refine Submodule.Quotient.induction_on (PadicTwistedCoboundarySubmodule χ i) x fun c ↦ ?_
    change modPowH1Map χ i m (mkPadicTateH1 χ i (z • c)) =
      (PadicInt.toZModPow m z) • modPowH1Map χ i m (mkPadicTateH1 χ i c)
    rw [modPowH1Map_mk, modPowH1Map_mk, ← map_smul]
    congr 1
    exact ModPowTwistedCocycle.ext fun g ↦ map_mul (PadicInt.toZModPow m) z (c.toFun g)

@[scoped simp] theorem padicToProjectiveH1_val (χ : G →* ℤ_[p]ˣ) (i m : ℕ) (x : PadicTateH1 χ i) :
    (padicToProjectiveH1 χ i x).val m = modPowH1Map χ i m x := rfl
end TwistedCocycles

/-! ### Section 4: Coboundary Lifting, Unconditional Injectivity, and $p$-Torsion-Freeness -/

section InjectivityAndTorsionFreeness
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]

private lemma isUnit_iff_toZMod_ne_zero {u : ℤ_[p]} : IsUnit u ↔ PadicInt.toZMod u ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private lemma norm_eq_one_of_toZMod_ne_zero {u : ℤ_[p]} (hu : PadicInt.toZMod u ≠ 0) : ‖u‖ = 1 :=
  PadicInt.isUnit_iff.mp (isUnit_iff_toZMod_ne_zero.mpr hu)

/-- Vanishing of $H^0(G, \mathbb{Z}_p(i))$ under the residue-unit condition. -/
theorem padicTate_invariant_eq_zero {χ : G →* ℤ_[p]ˣ} {i : ℕ} {γ : G}
    (hγ : PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) {a : ℤ_[p]}
    (ha : ∀ g : G, padicTateAct χ i g a = a) : a = 0 := by
  have hu : ‖((χ γ : ℤ_[p]) ^ i - 1)‖ = 1 := norm_eq_one_of_toZMod_ne_zero hγ
  have hsub : ((χ γ : ℤ_[p]) ^ i - 1) * a = 0 := by
    rw [sub_mul, one_mul]
    change padicTateAct χ i γ a - a = 0
    rw [ha γ, sub_self]
  calc
    a = (((χ γ : ℤ_[p]) ^ i - 1).inv * ((χ γ : ℤ_[p]) ^ i - 1)) * a := by
      rw [PadicInt.inv_mul hu, one_mul]
    _ = ((χ γ : ℤ_[p]) ^ i - 1).inv * (((χ γ : ℤ_[p]) ^ i - 1) * a) := mul_assoc _ _ _
    _ = 0 := by rw [hsub, mul_zero]

/-- Vanishing of $H^0(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ at every level $m \in \mathbb{N}$. -/
theorem modPowTate_invariant_eq_zero {χ : G →* ℤ_[p]ˣ} {i : ℕ} (m : ℕ) {γ : G}
    (hγ : PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) {b : ZMod (p ^ m)}
    (hb : ∀ g : G, modPowTateAct χ i m g b = b) : b = 0 := by
  set u : ℤ_[p] := (χ γ : ℤ_[p]) ^ i - 1
  have hu : ‖u‖ = 1 := norm_eq_one_of_toZMod_ne_zero hγ
  have hsub : PadicInt.toZModPow m u * b = 0 := by
    simp only [u, map_sub, map_pow, map_one, sub_mul, one_mul]
    change modPowTateAct χ i m γ b - b = 0
    rw [hb γ, sub_self]
  have hinv : PadicInt.toZModPow m u.inv * PadicInt.toZModPow m u = 1 := by
    rw [← map_mul, PadicInt.inv_mul hu, map_one]
  calc
    b = (PadicInt.toZModPow m u.inv * PadicInt.toZModPow m u) * b := by rw [hinv, one_mul]
    _ = PadicInt.toZModPow m u.inv * (PadicInt.toZModPow m u * b) := mul_assoc _ _ _
    _ = 0 := by rw [hsub, mul_zero]

/-- **Coboundary Lifting and Unique Witness Theorem (Vanishing of $\varprojlim^1 H^0$)**. -/
theorem existsUnique_padicCoboundary_of_modPow {χ : G →* ℤ_[p]ˣ} {i : ℕ} {γ : G}
    (hγ : PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) (c : PadicTwistedCocycle χ i)
    (hmod : ∀ m : ℕ, 1 ≤ m → modPowCocycleMap χ i m c ∈ ModPowCoboundarySubmodule χ i m) :
    let u : ℤ_[p] := (χ γ : ℤ_[p]) ^ i - 1
    let a : ℤ_[p] := c.toFun γ * u.inv
    (∀ g : G, c.toFun g = padicTateAct χ i g a - a) ∧
      ∀ a' : ℤ_[p], (∀ g : G, c.toFun g = padicTateAct χ i g a' - a') → a' = a := by
  intro u a
  have hu : ‖u‖ = 1 := norm_eq_one_of_toZMod_ne_zero hγ
  have hex : ∀ g : G, c.toFun g = padicTateAct χ i g a - a := by
    intro g
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · obtain ⟨bm, hbm⟩ := (mem_modPowCoboundarySubmodule_iff _).mp (hmod m hm)
      have hγm : PadicInt.toZModPow m (c.toFun γ) = PadicInt.toZModPow m u * bm := by
        have h1 := hbm γ
        rw [modPowCocycleMap_toFun, modPowTateAct, ← sub_one_mul] at h1
        rw [h1]
        simp only [u, map_sub, map_pow, map_one]
      have hbm_eq : PadicInt.toZModPow m a = bm := by
        calc
          PadicInt.toZModPow m a =
              PadicInt.toZModPow m (c.toFun γ) * PadicInt.toZModPow m u.inv := map_mul _ _ _
          _ = (PadicInt.toZModPow m u * bm) * PadicInt.toZModPow m u.inv := by rw [hγm]
          _ = (PadicInt.toZModPow m u * PadicInt.toZModPow m u.inv) * bm := by ring
          _ = PadicInt.toZModPow m (u * u.inv) * bm := by rw [map_mul]
          _ = bm := by rw [PadicInt.mul_inv hu, map_one, one_mul]
      have hgm := hbm g
      rw [modPowCocycleMap_toFun, ← hbm_eq, ← toZModPow_padicTateAct, ← map_sub] at hgm
      exact hgm
  refine ⟨hex, fun a' ha' ↦ ?_⟩
  have hdiff : ∀ g : G, padicTateAct χ i g (a' - a) = a' - a := fun g ↦ by
    rw [padicTateAct_sub, sub_eq_iff_eq_add]
    have h1 := ha' g
    have h2 := hex g
    linear_combination h2 - h1
  exact sub_eq_zero.mp (padicTate_invariant_eq_zero hγ hdiff)

/-- **Unconditional Injectivity of `padicToProjectiveH1`** under the residue-unit condition. -/
theorem padicToProjectiveH1_injective {χ : G →* ℤ_[p]ˣ} {i : ℕ}
    (h : ∃ γ : G, PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) :
    Function.Injective (padicToProjectiveH1 χ i) := by
  obtain ⟨γ, hγ⟩ := h
  refine (injective_iff_map_eq_zero (padicToProjectiveH1 χ i)).mpr fun x hx ↦ ?_
  revert hx
  refine Submodule.Quotient.induction_on (PadicTwistedCoboundarySubmodule χ i) x fun c ↦ ?_
  intro hx
  have hmod : ∀ m : ℕ, 1 ≤ m → modPowCocycleMap χ i m c ∈ ModPowCoboundarySubmodule χ i m := by
    intro m _
    have hm0 := congr_arg (fun z ↦ z.val m) hx
    change mkModPowTateH1 χ i m (modPowCocycleMap χ i m c) = (0 : ModPowTateH1 χ i m) at hm0
    exact (mem_modPowCoboundarySubmodule_iff _).mpr ((mkModPowTateH1_eq_zero_iff _).mp hm0)
  exact (mkPadicTateH1_eq_zero_iff c).mpr
    ⟨_, (existsUnique_padicCoboundary_of_modPow hγ c hmod).1⟩

/-- Kernel formulation of `padicToProjectiveH1_injective`. -/
theorem ker_padicToProjectiveH1_eq_bot {χ : G →* ℤ_[p]ˣ} {i : ℕ}
    (h : ∃ γ : G, PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) :
    LinearMap.ker (padicToProjectiveH1 χ i) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (padicToProjectiveH1_injective h)

/-- **$p$-Torsion-Freeness of `PadicTateH1`** under the residue-unit hypothesis. -/
theorem padicTateH1_p_torsion_free {χ : G →* ℤ_[p]ˣ} {i : ℕ}
    (h : ∃ γ : G, PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0)
    {x : PadicTateH1 χ i} (hx : (p : ℤ_[p]) • x = 0) : x = 0 := by
  obtain ⟨γ, hγ⟩ := h
  revert hx
  refine Submodule.Quotient.induction_on (PadicTwistedCoboundarySubmodule χ i) x fun c ↦ ?_
  intro hx
  have hx' : mkPadicTateH1 χ i ((p : ℤ_[p]) • c) = 0 := by
    rw [map_smul]
    exact hx
  obtain ⟨b, hb⟩ := (mkPadicTateH1_eq_zero_iff ((p : ℤ_[p]) • c)).mp hx'
  set u : ℤ_[p] := (χ γ : ℤ_[p]) ^ i - 1
  have hu : ‖u‖ = 1 := norm_eq_one_of_toZMod_ne_zero hγ
  have hγb : (p : ℤ_[p]) * c.toFun γ = u * b := by
    have h1 : (p : ℤ_[p]) * c.toFun γ = padicTateAct χ i γ b - b := hb γ
    rw [padicTateAct] at h1
    linear_combination h1
  set a : ℤ_[p] := c.toFun γ * u.inv
  have hb_eq : b = (p : ℤ_[p]) * a := by
    calc
      b = (u.inv * u) * b := by rw [PadicInt.inv_mul hu, one_mul]
      _ = u.inv * (u * b) := mul_assoc _ _ _
      _ = u.inv * ((p : ℤ_[p]) * c.toFun γ) := by rw [← hγb]
      _ = (p : ℤ_[p]) * a := by
        dsimp only [a]
        ring
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply (mkPadicTateH1_eq_zero_iff c).mpr
  refine ⟨a, fun g ↦ mul_left_cancel₀ hp_ne ?_⟩
  have hg : (p : ℤ_[p]) * c.toFun g = padicTateAct χ i g b - b := hb g
  rw [hb_eq, padicTateAct] at hg
  rw [padicTateAct]
  linear_combination hg

/-- **$p^k$-Torsion-Freeness of `PadicTateH1`** under the residue-unit hypothesis. -/
theorem padicTateH1_pow_p_torsion_free {χ : G →* ℤ_[p]ˣ} {i : ℕ}
    (h : ∃ γ : G, PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) (k : ℕ)
    {x : PadicTateH1 χ i} (hx : ((p : ℤ_[p]) ^ k) • x = 0) : x = 0 := by
  induction k with
  | zero => simpa only [pow_zero, one_smul] using hx
  | succ k ih =>
    rw [pow_succ', mul_smul] at hx
    exact ih (padicTateH1_p_torsion_free h hx)

/-- **Sah's Centralizer Annihilation Lemma**: central $\gamma$ acts by $\chi(\gamma)^i - 1 = 0$. -/
theorem center_annihilates_padicTateH1 {χ : G →* ℤ_[p]ˣ} {i : ℕ} {γ : G}
    (hcent : ∀ g : G, g * γ = γ * g) (x : PadicTateH1 χ i) :
    (((χ γ : ℤ_[p]) ^ i - 1) : ℤ_[p]) • x = 0 := by
  refine Submodule.Quotient.induction_on (PadicTwistedCoboundarySubmodule χ i) x fun c ↦ ?_
  change mkPadicTateH1 χ i ((((χ γ : ℤ_[p]) ^ i - 1) : ℤ_[p]) • c) = 0
  rw [mkPadicTateH1_eq_zero_iff]
  refine ⟨c.toFun γ, fun g ↦ ?_⟩
  have h1 := c.map_mul_twisted g γ
  have h2 := c.map_mul_twisted γ g
  rw [hcent g] at h1
  have heq := h2.symm.trans h1
  change (((χ γ : ℤ_[p]) ^ i - 1) : ℤ_[p]) * c.toFun g =
    padicTateAct χ i g (c.toFun γ) - c.toFun γ
  simp only [padicTateAct] at heq ⊢
  linear_combination heq

/-- Central $\gamma$ with `PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0` kills `PadicTateH1`. -/
theorem subsingleton_padicTateH1_of_central_unit {χ : G →* ℤ_[p]ˣ} {i : ℕ} {γ : G}
    (hcent : ∀ g : G, g * γ = γ * g) (hγ : PadicInt.toZMod ((χ γ : ℤ_[p]) ^ i - 1) ≠ 0) :
    Subsingleton (PadicTateH1 χ i) := by
  have hzero : ∀ x : PadicTateH1 χ i, x = 0 := fun x ↦ by
    set u : ℤ_[p] := (χ γ : ℤ_[p]) ^ i - 1
    have hu : ‖u‖ = 1 := norm_eq_one_of_toZMod_ne_zero hγ
    calc
      x = (u.inv * u) • x := by rw [PadicInt.inv_mul hu, one_smul]
      _ = u.inv • (u • x) := mul_smul u.inv u x
      _ = 0 := by rw [center_annihilates_padicTateH1 hcent x, smul_zero]
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
end InjectivityAndTorsionFreeness

/-! ### Section 5: Concrete `0`-Axiom Ground Producers and Sharpness Counterexamples -/

/-- Concrete mod-$3^m$ residue tower $(\mathbb{Z}/3^m\mathbb{Z})_{m \in \mathbb{N}}$. -/
def zmodPowTowerThree : ProjectiveModTower.{0} := zmodPowTower 3

/-- Concrete mod-$5^m$ residue tower $(\mathbb{Z}/5^m\mathbb{Z})_{m \in \mathbb{N}}$. -/
def zmodPowTowerFive : ProjectiveModTower.{0} := zmodPowTower 5

/-- Compatible `ModPowTowerModule 3` instance on `zmodPowTowerThree`. -/
scoped instance instModPowTowerModuleThree : ModPowTowerModule 3 zmodPowTowerThree :=
  instModPowTowerModuleZModPow 3

/-- Compatible `ModPowTowerModule 5` instance on `zmodPowTowerFive`. -/
scoped instance instModPowTowerModuleFive : ModPowTowerModule 5 zmodPowTowerFive :=
  instModPowTowerModuleZModPow 5

/-- Non-trivial tower endomorphism multiplying levelwise by $2$ on `zmodPowTowerThree`. -/
def doubleZModTowerThreeHom : ProjectiveTowerHom zmodPowTowerThree zmodPowTowerThree where
  app _ := { toFun := fun x ↦ (2 : ℕ) • x, map_zero' := nsmul_zero 2,
             map_add' := fun x y ↦ nsmul_add x y 2 }
  comm_transition {_ _} h x := map_nsmul (zmodPowTowerThree.transition h) 2 x

/-- Non-trivial tower endomorphism multiplying levelwise by $3$ on `zmodPowTowerFive`. -/
def tripleZModTowerFiveHom : ProjectiveTowerHom zmodPowTowerFive zmodPowTowerFive where
  app _ := { toFun := fun x ↦ (3 : ℕ) • x, map_zero' := nsmul_zero 3,
             map_add' := fun x y ↦ nsmul_add x y 3 }
  comm_transition {_ _} h x := map_nsmul (zmodPowTowerFive.transition h) 3 x

/-- Concrete `IsModPowLinear 3` ground witness for `doubleZModTowerThreeHom`. -/
theorem doubleZModTowerThreeHom_isModPowLinear : doubleZModTowerThreeHom.IsModPowLinear 3 :=
  fun _ r x ↦ smul_comm (2 : ℕ) r x

/-- Concrete `IsModPowLinear 5` ground witness for `tripleZModTowerFiveHom`. -/
theorem tripleZModTowerFiveHom_isModPowLinear : tripleZModTowerFiveHom.IsModPowLinear 5 :=
  fun _ r x ↦ smul_comm (3 : ℕ) r x

/-- Non-zero limit element $(1 \bmod 3^m)_{m \in \mathbb{N}}$. -/
def oneLimitThree : InverseLimitElement zmodPowTowerThree where
  val m := (1 : ZMod (3 ^ m))
  compat {m _} h := map_one (ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)))

/-- Non-zero limit element $(2 \bmod 5^m)_{m \in \mathbb{N}}$. -/
def twoLimitFive : InverseLimitElement zmodPowTowerFive where
  val m := (2 : ZMod (5 ^ m))
  compat {m _} h := map_ofNat (ZMod.castHom (pow_dvd_pow 5 h) (ZMod (5 ^ m))) 2

/-- Non-vanishing of the concrete towers, endomorphisms, and limit elements at $p = 3, 5$. -/
theorem concrete_towers_and_limits_nontrivial :
    oneLimitThree ≠ 0 ∧ twoLimitFive ≠ 0 ∧ doubleZModTowerThreeHom ≠ 0 ∧
      doubleZModTowerThreeHom ≠ ProjectiveTowerHom.id zmodPowTowerThree ∧
      tripleZModTowerFiveHom ≠ 0 ∧
      tripleZModTowerFiveHom.mapLimit twoLimitFive ≠ twoLimitFive :=
  ⟨fun h ↦ (by decide : (1 : ZMod (3 ^ 1)) ≠ 0) (congr_arg (fun x ↦ x.val 1) h),
   fun h ↦ (by decide : (2 : ZMod (5 ^ 1)) ≠ 0) (congr_arg (fun x ↦ x.val 1) h),
   fun h ↦ (by decide : ((2 : ℕ) • (1 : ZMod (3 ^ 1))) ≠ 0)
     (congr_arg (fun φ ↦ φ.app 1 (1 : ZMod (3 ^ 1))) h),
   fun h ↦ (by decide : ((2 : ℕ) • (1 : ZMod (3 ^ 1))) ≠ (1 : ZMod (3 ^ 1)))
     (congr_arg (fun φ ↦ φ.app 1 (1 : ZMod (3 ^ 1))) h),
   fun h ↦ (by decide : ((3 : ℕ) • (1 : ZMod (5 ^ 1))) ≠ 0)
     (congr_arg (fun φ ↦ φ.app 1 (1 : ZMod (5 ^ 1))) h),
   fun h ↦ (by decide : ((3 : ℕ) • (2 : ZMod (5 ^ 1))) ≠ (2 : ZMod (5 ^ 1)))
     (congr_arg (fun x ↦ x.val 1) h)⟩

section ConcreteTwistedProducers
/-- Unit $2 \in \mathbb{Z}_p^\times$ for any odd prime $p$. -/
def padicUnitTwo (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ℤ_[p]ˣ :=
  PadicInt.mkUnits (u := (2 : ℚ_[p])) (by
    have hcop : p.Coprime 2 := ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr fun hdvd ↦
      hp2 ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdvd).symm
    exact (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr hcop)

/-- Unit-twist character on $\mathrm{Multiplicative}\ \mathbb{Z}$ sending $n \mapsto 2^n$. -/
def unitTwoChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Multiplicative ℤ →* ℤ_[p]ˣ where
  toFun g := (padicUnitTwo p hp2) ^ Multiplicative.toAdd g
  map_one' := zpow_zero _
  map_mul' g h := by rw [toAdd_mul, zpow_add]

/-- Unit-twist character $n \mapsto 2^n \in \mathbb{Z}_3^\times$. -/
def unitTwoCharThree : Multiplicative ℤ →* (@PadicInt 3 ⟨by decide⟩)ˣ :=
  @unitTwoChar 3 ⟨by decide⟩ (by decide)

/-- Unit-twist character $n \mapsto 2^n \in \mathbb{Z}_5^\times$. -/
def unitTwoCharFive : Multiplicative ℤ →* (@PadicInt 5 ⟨by decide⟩)ˣ :=
  @unitTwoChar 5 ⟨by decide⟩ (by decide)

/-- Sign character $\chi_{\mathrm{sgn},p} : \mathrm{DihedralGroup}\ 0 \to^* \mathbb{Z}_p^\times$. -/
def dihedralSignChar (p : ℕ) [Fact p.Prime] : DihedralGroup 0 →* ℤ_[p]ˣ where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' g h := by
    rcases g with _ | _
    · rcases h with _ | _
      · exact (one_mul 1).symm
      · exact (one_mul (-1)).symm
    · rcases h with _ | _
      · exact (mul_one (-1)).symm
      · exact ((neg_mul_neg (1 : ℤ_[p]ˣ) 1).trans (one_mul 1)).symm

/-- Concrete sign character on $D_\infty$ at $p = 3$. -/
def dihedralSignCharThree : DihedralGroup 0 →* (@PadicInt 3 ⟨by decide⟩)ˣ :=
  @dihedralSignChar 3 ⟨by decide⟩

/-- Concrete sign character on $D_\infty$ at $p = 5$. -/
def dihedralSignCharFive : DihedralGroup 0 →* (@PadicInt 5 ⟨by decide⟩)ˣ :=
  @dihedralSignChar 5 ⟨by decide⟩

/-- Underlying integer coordinate of `ZMod 0`. -/
def zmodZeroToInt (a : ZMod 0) : ℤ := a

/-- Non-coboundary twisted $1$-cocycle $c \in Z^1(D_\infty, \mathbb{Z}_p(1))$. -/
def dihedralTateCocycle (p : ℕ) [Fact p.Prime] : PadicTwistedCocycle (dihedralSignChar p) 1 where
  toFun
    | DihedralGroup.r a => (zmodZeroToInt a : ℤ_[p])
    | DihedralGroup.sr a => -(zmodZeroToInt a : ℤ_[p])
  map_mul_twisted g h := by
    rcases g with a | a
    · rcases h with b | b
      · change ((zmodZeroToInt a + zmodZeroToInt b : ℤ) : ℤ_[p]) =
          (zmodZeroToInt a : ℤ_[p]) + ((1 : ℤ_[p]) ^ 1) * (zmodZeroToInt b : ℤ_[p])
        push_cast
        ring
      · change -((zmodZeroToInt b - zmodZeroToInt a : ℤ) : ℤ_[p]) =
          (zmodZeroToInt a : ℤ_[p]) + ((1 : ℤ_[p]) ^ 1) * -(zmodZeroToInt b : ℤ_[p])
        push_cast
        ring
    · rcases h with b | b
      · change -((zmodZeroToInt a + zmodZeroToInt b : ℤ) : ℤ_[p]) =
          -(zmodZeroToInt a : ℤ_[p]) + ((-1 : ℤ_[p]) ^ 1) * (zmodZeroToInt b : ℤ_[p])
        push_cast
        ring
      · change ((zmodZeroToInt b - zmodZeroToInt a : ℤ) : ℤ_[p]) =
          -(zmodZeroToInt a : ℤ_[p]) + ((-1 : ℤ_[p]) ^ 1) * -(zmodZeroToInt b : ℤ_[p])
        push_cast
        ring

/-- Concrete twisted $1$-cocycle on $D_\infty$ at $p = 3$. -/
def dihedralTateCocycleThree :
    @PadicTwistedCocycle (DihedralGroup 0) _ 3 ⟨by decide⟩ dihedralSignCharThree 1 :=
  @dihedralTateCocycle 3 ⟨by decide⟩

/-- Concrete twisted $1$-cocycle on $D_\infty$ at $p = 5$. -/
def dihedralTateCocycleFive :
    @PadicTwistedCocycle (DihedralGroup 0) _ 5 ⟨by decide⟩ dihedralSignCharFive 1 :=
  @dihedralTateCocycle 5 ⟨by decide⟩

private lemma dihedralSign_residue_unit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    PadicInt.toZMod (((dihedralSignChar p (DihedralGroup.sr 0) : ℤ_[p]) ^ 1) - 1) ≠ 0 := by
  have hval : ((dihedralSignChar p (DihedralGroup.sr 0) : ℤ_[p]) ^ 1) - 1 = -((2 : ℕ) : ℤ_[p]) := by
    change ((-1 : ℤ_[p]) ^ 1) - 1 = -((2 : ℕ) : ℤ_[p])
    push_cast
    ring
  rw [hval, map_neg, map_natCast, neg_ne_zero]
  intro h20
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  exact hp2 ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdvd).symm

private lemma dihedralTateClass_ne_zero (p : ℕ) [Fact p.Prime] :
    mkPadicTateH1 (dihedralSignChar p) 1 (dihedralTateCocycle p) ≠ 0 := by
  intro hzero
  obtain ⟨a, ha⟩ := (mkPadicTateH1_eq_zero_iff (dihedralTateCocycle p)).mp hzero
  have hr1 := ha (DihedralGroup.r 1)
  have hlhs : (dihedralTateCocycle p).toFun (DihedralGroup.r 1) = 1 := Int.cast_one
  have hrhs : padicTateAct (dihedralSignChar p) 1 (DihedralGroup.r 1) a - a = 0 := by
    change ((1 : ℤ_[p]) ^ 1) * a - a = 0
    ring
  rw [hlhs, hrhs] at hr1
  exact one_ne_zero hr1

private lemma unitTwoCoboundary_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    padicCoboundaryLinear (unitTwoChar p hp2) 1 1 ≠ 0 := by
  intro h0
  have h1 := congr_arg (fun c ↦ c.toFun (Multiplicative.ofAdd 1)) h0
  change ((padicUnitTwo p hp2 ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) ^ 1 * 1 - 1 = 0 at h1
  rw [zpow_one, pow_one, mul_one] at h1
  have hval : (((padicUnitTwo p hp2 : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) = 1 := by
    simp only [padicUnitTwo, PadicInt.coe_sub, PadicInt.mkUnits_eq, PadicInt.coe_one]
    norm_num
  rw [h1, PadicInt.coe_zero] at hval
  exact zero_ne_one hval

/-- Non-vanishing and residue-unit witness of the dihedral Tate class at $p = 3$. -/
theorem dihedralTateClassThree_ne_zero :
    @PadicInt.toZMod 3 ⟨by decide⟩
        (((dihedralSignCharThree (DihedralGroup.sr 0) : @PadicInt 3 ⟨by decide⟩) ^ 1) - 1) ≠ 0 ∧
      @mkPadicTateH1 _ _ 3 ⟨by decide⟩ dihedralSignCharThree 1 dihedralTateCocycleThree ≠ 0 :=
  let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  ⟨dihedralSign_residue_unit 3 (by decide), dihedralTateClass_ne_zero 3⟩

/-- Non-vanishing and residue-unit witness of the dihedral Tate class at $p = 5$. -/
theorem dihedralTateClassFive_ne_zero :
    @PadicInt.toZMod 5 ⟨by decide⟩
        (((dihedralSignCharFive (DihedralGroup.sr 0) : @PadicInt 5 ⟨by decide⟩) ^ 1) - 1) ≠ 0 ∧
      @mkPadicTateH1 _ _ 5 ⟨by decide⟩ dihedralSignCharFive 1 dihedralTateCocycleFive ≠ 0 :=
  let hFact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  ⟨dihedralSign_residue_unit 5 (by decide), dihedralTateClass_ne_zero 5⟩

/-- Non-vanishing projective images of dihedral classes and unit-twist cocycles at $p = 3, 5$. -/
theorem dihedralProjectiveImage_ne_zero :
    @padicToProjectiveH1 _ _ 3 ⟨by decide⟩ dihedralSignCharThree 1
        (@mkPadicTateH1 _ _ 3 ⟨by decide⟩ dihedralSignCharThree 1 dihedralTateCocycleThree) ≠ 0 ∧
      @padicToProjectiveH1 _ _ 5 ⟨by decide⟩ dihedralSignCharFive 1
        (@mkPadicTateH1 _ _ 5 ⟨by decide⟩ dihedralSignCharFive 1 dihedralTateCocycleFive) ≠ 0 ∧
      @padicCoboundaryLinear _ _ 3 ⟨by decide⟩ unitTwoCharThree 1 1 ≠ 0 ∧
      @padicCoboundaryLinear _ _ 5 ⟨by decide⟩ unitTwoCharFive 1 1 ≠ 0 :=
  let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hFact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  ⟨fun h0 ↦ dihedralTateClass_ne_zero 3 ((padicToProjectiveH1_injective
      ⟨DihedralGroup.sr 0, dihedralSign_residue_unit 3 (by decide)⟩) (h0.trans (map_zero _).symm)),
   fun h0 ↦ dihedralTateClass_ne_zero 5 ((padicToProjectiveH1_injective
      ⟨DihedralGroup.sr 0, dihedralSign_residue_unit 5 (by decide)⟩) (h0.trans (map_zero _).symm)),
   unitTwoCoboundary_ne_zero 3 (by decide),
   unitTwoCoboundary_ne_zero 5 (by decide)⟩
end ConcreteTwistedProducers

section SharpnessCounterexamples

/-- Trivial $3$-adic character $\chi = 1$ on $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$. -/
def trivialCharModThree : Multiplicative (ZMod 3) →* (@PadicInt 3 ⟨by decide⟩)ˣ := 1

/-- **Sharpness Counterexample 1a (Trivial Twist $\chi = 1$ on $G = \mathbb{Z}/3\mathbb{Z}$)**. -/
theorem sharpness_trivialTwist_modThree_nonuniqueness_and_torsion (i : ℕ) :
    (∀ γ : Multiplicative (ZMod 3),
        ((trivialCharModThree γ : @PadicInt 3 ⟨by decide⟩) ^ i) - 1 = 0) ∧
      @padicCoboundaryLinear _ _ 3 ⟨by decide⟩ trivialCharModThree i 0 =
        @padicCoboundaryLinear _ _ 3 ⟨by decide⟩ trivialCharModThree i 1 ∧
      (0 : @PadicInt 3 ⟨by decide⟩) ≠ 1 ∧
      Subsingleton (@PadicTateH1 _ _ 3 ⟨by decide⟩ trivialCharModThree i) ∧
      ∀ m : ℕ, 1 ≤ m → ∃ x : @ModPowTateH1 _ _ 3 ⟨by decide⟩ trivialCharModThree i m,
        x ≠ 0 ∧ (3 : ZMod (3 ^ m)) • x = 0 := by
  let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hχ0 : ∀ γ : Multiplicative (ZMod 3), ((trivialCharModThree γ : ℤ_[3]) ^ i) - 1 = 0 :=
    fun _ ↦ by simp only [trivialCharModThree, MonoidHom.one_apply, Units.val_one, one_pow,
      sub_self]
  refine ⟨hχ0, ?_, zero_ne_one, ?_, ?_⟩
  · apply PadicTwistedCocycle.ext
    intro _
    change ((1 : ℤ_[3]) ^ i) * 0 - 0 = ((1 : ℤ_[3]) ^ i) * 1 - 1
    ring
  · have hzero : ∀ x : PadicTateH1 trivialCharModThree i, x = 0 := fun x ↦ by
      refine Submodule.Quotient.induction_on
        (PadicTwistedCoboundarySubmodule trivialCharModThree i) x fun c ↦ ?_
      have hc0 : c = 0 := PadicTwistedCocycle.ext fun g ↦ by
        have hadd : ∀ x y : Multiplicative (ZMod 3), c.toFun (x * y) = c.toFun x + c.toFun y := by
          intro x y
          rw [c.map_mul_twisted]
          simp only [padicTateAct, trivialCharModThree, MonoidHom.one_apply, Units.val_one,
            one_pow, one_mul]
        have hg3 : g * (g * g) = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_mul, toAdd_one]
          exact (by decide : ∀ z : ZMod 3, z + (z + z) = 0) (Multiplicative.toAdd g)
        have hsum : (3 : ℤ_[3]) * c.toFun g = 0 := by
          have h1 := congr_arg c.toFun hg3
          rw [hadd, hadd, c.map_one_eq_zero] at h1
          linear_combination h1
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num : (3 : ℤ_[3]) ≠ 0)
      rw [hc0]
      exact map_zero (mkPadicTateH1 trivialCharModThree i)
    exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  · intro m hm
    let scale : ZMod (3 ^ m) := ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))
    have hpow_mul : (3 ^ (m - 1)) * 3 = 3 ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have h3scale : (3 : ZMod (3 ^ m)) * scale = 0 := by
      change ((3 : ℕ) : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0
      rw [← Nat.cast_mul, mul_comm, hpow_mul, ZMod.natCast_self]
    let cm : ModPowTwistedCocycle trivialCharModThree i m :=
      ⟨fun g ↦ scale * (((Multiplicative.toAdd g).val : ℕ) : ZMod (3 ^ m)), fun g h ↦ by
        simp only [modPowTateAct, trivialCharModThree, MonoidHom.one_apply, Units.val_one, map_one,
          one_pow, one_mul, toAdd_mul]
        set a := (Multiplicative.toAdd g).val
        set b := (Multiplicative.toAdd h).val
        rw [ZMod.val_add (Multiplicative.toAdd g) (Multiplicative.toAdd h)]
        have hdiv : (a + b) % 3 + 3 * ((a + b) / 3) = a + b := Nat.mod_add_div (a + b) 3
        have hcast : scale * ((a + b : ℕ) : ZMod (3 ^ m)) =
            scale * (((a + b) % 3 : ℕ) : ZMod (3 ^ m)) := by
          conv_lhs => rw [← hdiv]
          push_cast
          rw [mul_add, ← mul_assoc, mul_comm scale 3, h3scale, zero_mul, add_zero]
        rw [← hcast]
        push_cast
        ring⟩
    refine ⟨mkModPowTateH1 trivialCharModThree i m cm, ?_, ?_⟩
    · intro hzero
      obtain ⟨b, hb⟩ := (mkModPowTateH1_eq_zero_iff cm).mp hzero
      have hg1 := hb (Multiplicative.ofAdd (1 : ZMod 3))
      have hrhs : modPowTateAct trivialCharModThree i m (Multiplicative.ofAdd (1 : ZMod 3)) b - b =
          0 := by
        simp only [modPowTateAct, trivialCharModThree, MonoidHom.one_apply, Units.val_one, map_one,
          one_pow, one_mul, sub_self]
      have hlhs : cm.toFun (Multiplicative.ofAdd (1 : ZMod 3)) = scale := by
        change scale * (((1 : ZMod 3).val : ℕ) : ZMod (3 ^ m)) = scale
        have hv1 : (1 : ZMod 3).val = 1 := rfl
        rw [hv1, Nat.cast_one, mul_one]
      rw [hlhs, hrhs] at hg1
      have hdvd : 3 ^ m ∣ 3 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hg1
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_neZero _)
        (Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hm (by decide))) hdvd
    · rw [← map_smul, mkModPowTateH1_eq_zero_iff]
      refine ⟨0, fun g ↦ ?_⟩
      change (3 : ZMod (3 ^ m)) * cm.toFun g = modPowTateAct trivialCharModThree i m g 0 - 0
      simp only [cm, modPowTateAct_zero, sub_zero, ← mul_assoc, h3scale, zero_mul]

/-- Unit $4 \in \mathbb{Z}_3^\times$ satisfying $4 \equiv 1 \pmod{3}$. -/
def padicUnitFourThree : (@PadicInt 3 ⟨by decide⟩)ˣ :=
  @PadicInt.mkUnits 3 ⟨by decide⟩ (4 : @Padic 3 ⟨by decide⟩) (by
    let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact (Padic.norm_natCast_eq_one_iff (p := 3) (n := 4)).mpr (by decide))

/-- Congruent-to-$1$ character $\chi_4 : n \mapsto 4^n \in \mathbb{Z}_3^\times$. -/
def congruentFourCharThree : Multiplicative ℤ →* (@PadicInt 3 ⟨by decide⟩)ˣ where
  toFun g := padicUnitFourThree ^ Multiplicative.toAdd g
  map_one' := zpow_zero _
  map_mul' g h := by rw [toAdd_mul, zpow_add]

private def geomFourNat : ℕ → @PadicInt 3 ⟨by decide⟩
  | 0 => 0
  | n + 1 => 1 + 4 * geomFourNat n

private lemma three_mul_geomFourNat (n : ℕ) :
    (3 : @PadicInt 3 ⟨by decide⟩) * geomFourNat n = (4 : @PadicInt 3 ⟨by decide⟩) ^ n - 1 := by
  let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n with
  | zero => simp only [geomFourNat, mul_zero, pow_zero, sub_self]
  | succ n ih =>
    simp only [geomFourNat]
    calc
      (3 : ℤ_[3]) * (1 + 4 * geomFourNat n) = 3 + 4 * ((3 : ℤ_[3]) * geomFourNat n) := by ring
      _ = 3 + 4 * ((4 : ℤ_[3]) ^ n - 1) := by rw [ih]
      _ = (4 : ℤ_[3]) ^ (n + 1) - 1 := by ring

private def geomFourInt : ℤ → @PadicInt 3 ⟨by decide⟩
  | Int.ofNat n => geomFourNat n
  | Int.negSucc n => -(((padicUnitFourThree⁻¹ ^ (n + 1) : (@PadicInt 3 ⟨by decide⟩)ˣ) :
      @PadicInt 3 ⟨by decide⟩) * geomFourNat (n + 1))

private lemma three_mul_geomFourInt (k : ℤ) :
    (3 : @PadicInt 3 ⟨by decide⟩) * geomFourInt k =
      ((padicUnitFourThree ^ k : (@PadicInt 3 ⟨by decide⟩)ˣ) : @PadicInt 3 ⟨by decide⟩) - 1 := by
  let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu4 : (padicUnitFourThree : ℤ_[3]) = 4 := rfl
  cases k with
  | ofNat n =>
    simp only [geomFourInt, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu4]
    exact three_mul_geomFourNat n
  | negSucc n =>
    simp only [geomFourInt, zpow_negSucc]
    set v : ℤ_[3] := (((padicUnitFourThree ^ (n + 1))⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
    have hv_eq : (((padicUnitFourThree⁻¹ ^ (n + 1) : ℤ_[3]ˣ) : ℤ_[3])) = v := by rw [inv_pow]
    rw [hv_eq]
    have hv_mul : v * (4 : ℤ_[3]) ^ (n + 1) = 1 := by
      have h1 : (((padicUnitFourThree ^ (n + 1))⁻¹ * padicUnitFourThree ^ (n + 1) : ℤ_[3]ˣ) :
          ℤ_[3]) = 1 := by rw [inv_mul_cancel, Units.val_one]
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hu4] using h1
    calc
      (3 : ℤ_[3]) * -(v * geomFourNat (n + 1)) = -v * ((3 : ℤ_[3]) * geomFourNat (n + 1)) := by ring
      _ = -v * ((4 : ℤ_[3]) ^ (n + 1) - 1) := by rw [three_mul_geomFourNat (n + 1)]
      _ = -(v * (4 : ℤ_[3]) ^ (n + 1)) + v := by ring
      _ = v - 1 := by
        rw [hv_mul]
        ring

/-- **Sharpness Counterexample 1b (Non-Zero $3$-Torsion in `PadicTateH1` When $\chi \equiv 1$)**. -/
theorem sharpness_congruentTwist_padicTateH1_three_torsion :
    ((congruentFourCharThree (Multiplicative.ofAdd 1) : @PadicInt 3 ⟨by decide⟩) - 1 ≠ 0) ∧
      (∀ γ : Multiplicative ℤ, @PadicInt.toZMod 3 ⟨by decide⟩
        (((congruentFourCharThree γ : @PadicInt 3 ⟨by decide⟩) ^ 1) - 1) = 0) ∧
      ∃ x : @PadicTateH1 _ _ 3 ⟨by decide⟩ congruentFourCharThree 1,
        x ≠ 0 ∧ (3 : @PadicInt 3 ⟨by decide⟩) • x = 0 := by
  let hFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu4 : (padicUnitFourThree : ℤ_[3]) = 4 := rfl
  have h3ne : (3 : ℤ_[3]) ≠ 0 := by norm_num
  have h3z : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
    change PadicInt.toZMod ((3 : ℕ) : ℤ_[3]) = 0
    rw [map_natCast, ZMod.natCast_self]
  refine ⟨?_, ?_, ?_⟩
  · change ((padicUnitFourThree ^ (1 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) - 1 ≠ 0
    rw [zpow_one, hu4]
    norm_num
  · intro γ
    have hval : ((congruentFourCharThree γ : ℤ_[3]) ^ 1) - 1 =
        (3 : ℤ_[3]) * geomFourInt (Multiplicative.toAdd γ) := by
      change ((padicUnitFourThree ^ Multiplicative.toAdd γ : ℤ_[3]ˣ) : ℤ_[3]) ^ 1 - 1 = _
      rw [pow_one, three_mul_geomFourInt]
    rw [hval, map_mul, h3z, zero_mul]
  · let c₄ : PadicTwistedCocycle congruentFourCharThree 1 :=
      ⟨fun g ↦ geomFourInt (Multiplicative.toAdd g), fun g h ↦ by
        apply mul_left_cancel₀ h3ne
        rw [mul_add, three_mul_geomFourInt, toAdd_mul, zpow_add, Units.val_mul,
          three_mul_geomFourInt]
        change _ = (((padicUnitFourThree ^ Multiplicative.toAdd g : ℤ_[3]ˣ) : ℤ_[3]) - 1) +
          3 * (((padicUnitFourThree ^ Multiplicative.toAdd g : ℤ_[3]ˣ) : ℤ_[3]) ^ 1 *
            geomFourInt (Multiplicative.toAdd h))
        rw [pow_one]
        have h3h := three_mul_geomFourInt (Multiplicative.toAdd h)
        linear_combination
          -((padicUnitFourThree ^ Multiplicative.toAdd g : ℤ_[3]ˣ) : ℤ_[3]) * h3h⟩
    refine ⟨mkPadicTateH1 congruentFourCharThree 1 c₄, ?_, ?_⟩
    · intro hzero
      obtain ⟨a, ha⟩ := (mkPadicTateH1_eq_zero_iff c₄).mp hzero
      have h1 := ha (Multiplicative.ofAdd 1)
      have hlhs : c₄.toFun (Multiplicative.ofAdd 1) = 1 := by
        change geomFourNat 1 = 1
        simp only [geomFourNat, mul_zero, add_zero]
      have hrhs : padicTateAct congruentFourCharThree 1 (Multiplicative.ofAdd 1) a - a = 3 * a := by
        change ((padicUnitFourThree ^ (1 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) ^ 1 * a - a = 3 * a
        rw [zpow_one, pow_one, hu4]
        ring
      rw [hlhs, hrhs] at h1
      have hmod := congr_arg (PadicInt.toZMod (p := 3)) h1
      rw [map_one, map_mul, h3z, zero_mul] at hmod
      exact one_ne_zero hmod
    · rw [← map_smul, mkPadicTateH1_eq_zero_iff]
      refine ⟨1, fun g ↦ ?_⟩
      change (3 : ℤ_[3]) * geomFourInt (Multiplicative.toAdd g) =
        ((padicUnitFourThree ^ Multiplicative.toAdd g : ℤ_[3]ˣ) : ℤ_[3]) ^ 1 * 1 - 1
      rw [pow_one, mul_one]
      exact three_mul_geomFourInt (Multiplicative.toAdd g)

/-- Non-surjective finite $p$-primary projective tower $(\mathbb{Z}/p^{m+1}\mathbb{Z})_m$. -/
def shiftedNullModTower (p : ℕ) : ProjectiveModTower.{0} where
  level m := ZMod (p ^ (m + 1))
  transition {m m'} h :=
    { toFun := fun x ↦ ((p ^ (m' - m) : ℕ) : ZMod (p ^ (m + 1))) *
        ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) (ZMod (p ^ (m + 1))) x
      map_zero' := by simp only [map_zero, mul_zero]
      map_add' := fun x y ↦ by rw [map_add, mul_add] }
  transition_self _ := AddMonoidHom.ext fun x ↦ by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply, Nat.sub_self, pow_zero,
      Nat.cast_one, one_mul, ZMod.castHom_self, RingHom.id_apply]
  transition_comp {m₁ m₂ m₃} h₁₂ h₂₃ := AddMonoidHom.ext fun x ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_mul, map_natCast, ← mul_assoc, ← Nat.cast_mul, ← pow_add]
    have hsub : m₂ - m₁ + (m₃ - m₂) = m₃ - m₁ := by omega
    rw [hsub]
    congr 1
    change ((ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h₁₂)) (ZMod (p ^ (m₁ + 1)))).comp
      (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h₂₃)) (ZMod (p ^ (m₂ + 1))))) x = _
    rw [ZMod.castHom_comp]

/-- Concrete shifted non-surjective mod-$3^{m+1}$ tower. -/
def shiftedNullTowerThree : ProjectiveModTower.{0} := shiftedNullModTower 3

/-- **Sharpness Counterexample 2 (Non-Surjective Finite Tower With Vanishing Inverse Limit)**. -/
theorem sharpness_nonSurjective_tower_vanishing_limit :
    (∀ m : ℕ, (1 : ZMod (3 ^ (m + 1))) ≠ 0) ∧
      (∀ m : ℕ, ¬Function.Surjective (shiftedNullTowerThree.transition (Nat.le_succ m))) ∧
      ∀ x : InverseLimitElement shiftedNullTowerThree, x = 0 := by
  refine ⟨?_, ?_, fun x ↦ InverseLimitElement.ext fun m ↦ ?_⟩
  · intro m h10
    have hgt : 1 < 3 ^ (m + 1) := Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide)
    have hcast : ((1 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by simpa only [Nat.cast_one] using h10
    exact Nat.not_dvd_of_pos_of_lt (by decide) hgt
      ((ZMod.natCast_eq_zero_iff 1 (3 ^ (m + 1))).mp hcast)
  · intro m hsurj
    obtain ⟨y, hy⟩ := hsurj (1 : ZMod (3 ^ (m + 1)))
    let red : ZMod (3 ^ (m + 1)) →+* ZMod 3 :=
      ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero m)) (ZMod 3)
    have hred := congr_arg red hy
    change red (((3 ^ ((m + 1) - m) : ℕ) : ZMod (3 ^ (m + 1))) * _) = red 1 at hred
    rw [Nat.add_sub_cancel_left, pow_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      map_one] at hred
    exact zero_ne_one hred
  · have hle : m ≤ 2 * m + 1 := by omega
    rw [← x.compat hle]
    change ((3 ^ ((2 * m + 1) - m) : ℕ) : ZMod (3 ^ (m + 1))) * _ = 0
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub, ZMod.natCast_self, zero_mul]
end SharpnessCounterexamples

end
end NumberTheory.AlgebraicKTheory.ProjectiveTateLimit
