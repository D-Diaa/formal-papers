module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.TitsSystem.Parabolic.DoubleCoset
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Kottwitz Sets, Sigma-Centralizers, Weyl--Levi Double Cosets, and Nonabelian Splitting Bijections

This module develops the canonical foundations under standard Lean axioms of the Kottwitz set
`B(G) = G /_σ G` for a
group `G` equipped with a group endomorphism `σ : G →* G`, together with Weyl--Levi double-coset
bijections and nonabelian first-cohomology Levi-parabolic splitting bijections:

1. **Sigma-conjugation, Kottwitz sets, and equivariant functoriality**: `SigmaConjRel G σ`,
   `KottwitzSet G σ`, `sigmaCentralizer G σ b`, functorial maps `KottwitzSet.map` and
   `sigmaCentralizerMap`, and abelian coinvariants `KottwitzSet.commEquivQuotient`.
2. **Pure inner twisting**: twisted Frobenius `sigmaInnerTwist σ b' (g) = b' * σ(g) * b'⁻¹`, the
   bijection `kottwitzInnerTwistEquiv : B(G) ≃ B(G_{b'})` (`[b] ↦ [b * b'⁻¹]`), and centralizer
   isomorphisms `sigmaCentralizerInnerTwistEquiv` and `sigmaCentralizerConjEquiv`.
3. **Kottwitz partial order, basic locus, and `L`-reducible subset**: Kottwitz invariant descent
   `KottwitzSet.kottwitzInvariant`, `KottwitzLE ν κ`, `IsKottwitzBasic`, `hodgeNewtonSet`, and
   `leviReducibleSet` (`Set.range (B(L)_basic → B(G))`).
4. **Weyl--Levi double-coset bijection**: `Subgroup.DoubleCosetSubsetQuotient M L S` (`M \ S / L`)
   and `weylLeviDoubleCosetEquiv : W_M \ W_G / W_L ≃ M \ S / L` (specialized to `TitsSystem`).
5. **Nonabelian `H¹` and Levi-parabolic splitting bijection**: `H1Cocycle Γ G`, `H1Quotient Γ G`
   (bridged to `TauCeti.NonabelianH1`), `H1Cocycle.TwistedGroup`, and
   `h1SemidirectEquiv : H¹(Γ, L) ≃ H¹(Γ, U ⋊ L)` when twisted `H¹(Γ, U_{cL})` vanishes.
6. **Domain-authentic `[Nontrivial]` witnesses**: `σ = id` on `Equiv.Perm (Fin 3)` and coordinate
   swap on `Multiplicative ℤ × Multiplicative ℤ` (`B(Res_{E/F} 𝔾_m) ≃ ℤ`).

## Main declarations

* `TauCeti.sigmaConj`, `TauCeti.SigmaConjRel`, `TauCeti.sigmaConjSetoid`, `TauCeti.KottwitzSet`,
  `TauCeti.KottwitzSet.mk`, `TauCeti.KottwitzSet.map`, `TauCeti.KottwitzSet.mapEquiv`,
  `TauCeti.sigmaCentralizer`, `TauCeti.sigmaCentralizerConjEquiv`, `TauCeti.sigmaCentralizerMap`,
  `TauCeti.KottwitzSet.kottwitzInvariant`, `TauCeti.KottwitzSet.commEquivQuotient`.
* `TauCeti.sigmaInnerTwist`, `TauCeti.kottwitzInnerTwistEquiv`,
  `TauCeti.sigmaCentralizerInnerTwistEquiv`.
* `TauCeti.KottwitzLE`, `TauCeti.IsKottwitzBasic`, `TauCeti.basicLocus`, `TauCeti.hodgeNewtonSet`,
  `TauCeti.leviReducibleSet`.
* `Subgroup.IsDoubleCosetClosed`, `Subgroup.doubleCosetSubsetSetoid`,
  `Subgroup.DoubleCosetSubsetQuotient`, `Subgroup.doubleCosetSubsetToAmbient`,
  `Subgroup.weylLeviDoubleCosetEquiv`, `TauCeti.TitsSystem.weylLeviDoubleCosetEquiv`.
* `TauCeti.H1Cocycle`, `TauCeti.H1Quotient`, `TauCeti.H1Quotient.equivNonabelianH1`,
  `TauCeti.H1Cocycle.TwistedGroup`, `TauCeti.H1Cocycle.instMulDistribMulActionTwistedGroup`,
  `TauCeti.h1SemidirectEquiv`.
* `TauCeti.instNontrivialKottwitzSetPermFin3`, `TauCeti.kottwitzCoordSwapNormEquiv`,
  `TauCeti.instNontrivialKottwitzSetCoordSwap`.
-/

@[expose] public section

namespace TauCeti

/-! ### 1. Sigma-conjugation, Kottwitz sets, and sigma-centralizers -/

section SigmaConj

variable (G : Type*) [Group G] (σ : G →* G)

/-- Left `σ`-conjugation `(g, b) ↦ g * b * (σ g)⁻¹` on a group `G` equipped with `σ : G →* G`. -/
def sigmaConj (g b : G) : G := g * b * (σ g)⁻¹

variable {G σ} in
theorem sigmaConj_def (g b : G) : sigmaConj G σ g b = g * b * (σ g)⁻¹ := rfl

variable {G σ} in
@[simp, grind =] theorem sigmaConj_one (b : G) : sigmaConj G σ 1 b = b := by simp [sigmaConj]

variable {G σ} in
@[simp, grind =] theorem sigmaConj_mul (g₁ g₂ b : G) :
    sigmaConj G σ (g₁ * g₂) b = sigmaConj G σ g₁ (sigmaConj G σ g₂ b) := by
  simp [sigmaConj, mul_assoc]

variable {G σ} in
@[simp, grind =] theorem sigmaConj_inv_sigmaConj (g b : G) :
    sigmaConj G σ g⁻¹ (sigmaConj G σ g b) = b := by
  rw [← sigmaConj_mul, inv_mul_cancel, sigmaConj_one]

variable {G σ} in
@[simp, grind =] theorem sigmaConj_sigmaConj_inv (g b : G) :
    sigmaConj G σ g (sigmaConj G σ g⁻¹ b) = b := by
  rw [← sigmaConj_mul, mul_inv_cancel, sigmaConj_one]

variable {G σ} in
/-- `sigmaConj G σ g b = b` if and only if `g * b = b * σ g`. -/
theorem sigmaConj_eq_self_iff (g b : G) :
    sigmaConj G σ g b = b ↔ g * b = b * σ g := by rw [sigmaConj, mul_inv_eq_iff_eq_mul]

/-- The `σ`-conjugacy relation `b₁ ~ b₂ ↔ ∃ g : G, g * b₁ * (σ g)⁻¹ = b₂`. -/
def SigmaConjRel (b₁ b₂ : G) : Prop := ∃ g : G, sigmaConj G σ g b₁ = b₂

variable {G σ} in
theorem sigmaConjRel_def (b₁ b₂ : G) :
    SigmaConjRel G σ b₁ b₂ = ∃ g : G, sigmaConj G σ g b₁ = b₂ := rfl

variable {G σ} in
@[simp, grind =] theorem sigmaConjRel_iff (b₁ b₂ : G) :
    SigmaConjRel G σ b₁ b₂ ↔ ∃ g : G, sigmaConj G σ g b₁ = b₂ := Iff.rfl

/-- `SigmaConjRel G σ` is an equivalence relation on `G`. -/
theorem equivalence_sigmaConjRel : Equivalence (SigmaConjRel G σ) where
  refl b := ⟨1, sigmaConj_one b⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg ▸ sigmaConj_inv_sigmaConj g _⟩
  trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [sigmaConj_mul, h₁, h₂]⟩

/-- The `σ`-conjugation setoid on `G`. -/
@[instance_reducible]
def sigmaConjSetoid : Setoid G := ⟨SigmaConjRel G σ, equivalence_sigmaConjRel G σ⟩

/-- The **Kottwitz set** `B(G) = G / (b ~ g b σ(g)⁻¹)` of `σ`-conjugacy classes in `G`. -/
def KottwitzSet : Type _ := Quotient (sigmaConjSetoid G σ)

namespace KottwitzSet

variable {G σ}
variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
variable {σ₁ : G₁ →* G₁} {σ₂ : G₂ →* G₂} {σ₃ : G₃ →* G₃}

/-- The canonical quotient map `G → B(G)` sending `b` to its `σ`-conjugacy class `[b]`. -/
def mk (b : G) : KottwitzSet G σ := Quotient.mk (sigmaConjSetoid G σ) b

theorem mk_def (b : G) : mk (G := G) (σ := σ) b = Quotient.mk (sigmaConjSetoid G σ) b := rfl

/-- Surjectivity of `KottwitzSet.mk`. -/
theorem mk_surjective : Function.Surjective (mk (G := G) (σ := σ)) := Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {b₁ b₂ : G} :
    mk (G := G) (σ := σ) b₁ = mk (G := G) (σ := σ) b₂ ↔ SigmaConjRel G σ b₁ b₂ :=
  Quotient.eq (r := sigmaConjSetoid G σ)

@[simp, grind =] theorem mk_sigmaConj (g b : G) :
    mk (G := G) (σ := σ) (sigmaConj G σ g b) = mk (G := G) (σ := σ) b :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, sigmaConj_inv_sigmaConj g b⟩

/-- Induction principle for `KottwitzSet G σ`. -/
@[elab_as_elim] theorem ind {motive : KottwitzSet G σ → Prop}
    (h : ∀ b : G, motive (mk b)) (x : KottwitzSet G σ) : motive x := Quotient.ind h x

/-- Functorial map `B(G₁) → B(G₂)` along a `σ`-equivariant group homomorphism `φ : G₁ →* G₂`. -/
def map (φ : G₁ →* G₂) (hφ : ∀ g, φ (σ₁ g) = σ₂ (φ g)) :
    KottwitzSet G₁ σ₁ → KottwitzSet G₂ σ₂ :=
  Quotient.lift (fun b ↦ mk (G := G₂) (σ := σ₂) (φ b)) fun _ _ ⟨g, hg⟩ ↦
    mk_eq_mk_iff.mpr ⟨φ g, by
      rw [sigmaConj, ← hφ g, ← map_inv, ← map_mul, ← map_mul, ← sigmaConj_def, hg]⟩

theorem map_def (φ : G₁ →* G₂) (hφ : ∀ g, φ (σ₁ g) = σ₂ (φ g)) (b : G₁) :
    map φ hφ (mk b) = mk (φ b) := rfl

@[simp, grind =] theorem map_mk (φ : G₁ →* G₂) (hφ : ∀ g, φ (σ₁ g) = σ₂ (φ g)) (b : G₁) :
    map φ hφ (mk b) = mk (φ b) := rfl

@[simp, grind =] theorem map_id (hσ : ∀ g : G, MonoidHom.id G (σ g) = σ (MonoidHom.id G g))
    (x : KottwitzSet G σ) :
    map (σ₁ := σ) (σ₂ := σ) (MonoidHom.id G) hσ x = x := by
  induction x using ind with | h _ => rfl

theorem map_comp (φ : G₁ →* G₂) (hφ : ∀ g, φ (σ₁ g) = σ₂ (φ g))
    (ψ : G₂ →* G₃) (hψ : ∀ g, ψ (σ₂ g) = σ₃ (ψ g)) (x : KottwitzSet G₁ σ₁) :
    map ψ hψ (map φ hφ x) = map (ψ.comp φ) (fun g ↦ by simp [hφ, hψ]) x := by
  induction x using ind with | h _ => rfl

/-- A `σ`-equivariant group isomorphism `e : G₁ ≃* G₂` induces `B(G₁) ≃ B(G₂)`. -/
def mapEquiv (e : G₁ ≃* G₂) (he : ∀ g, e (σ₁ g) = σ₂ (e g)) :
    KottwitzSet G₁ σ₁ ≃ KottwitzSet G₂ σ₂ where
  toFun := map e.toMonoidHom he
  invFun := map e.symm.toMonoidHom fun h ↦ e.injective <| by
    change e (e.symm (σ₂ h)) = e (σ₁ (e.symm h))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  left_inv x := by induction x using ind with | h _ => simp
  right_inv y := by induction y using ind with | h _ => simp

@[simp, grind =] theorem mapEquiv_mk (e : G₁ ≃* G₂) (he : ∀ g, e (σ₁ g) = σ₂ (e g)) (b : G₁) :
    mapEquiv e he (mk b) = mk (e b) := rfl

@[simp, grind =] theorem mapEquiv_symm_mk (e : G₁ ≃* G₂) (he : ∀ g, e (σ₁ g) = σ₂ (e g)) (b : G₂) :
    (mapEquiv e he).symm (mk b) = mk (e.symm b) := rfl

/-- Any `σ`-invariant homomorphism `v : G →* A` into a commutative group `A` descends to a
canonical Kottwitz invariant `κ : B(G) → A`. -/
def kottwitzInvariant {A : Type*} [CommGroup A] (v : G →* A)
    (hv : ∀ g, v (σ g) = v g) : KottwitzSet G σ → A :=
  Quotient.lift v fun _ _ ⟨g, hg⟩ ↦ by
    rw [← hg, sigmaConj, map_mul, map_mul, map_inv, hv g, mul_right_comm, mul_inv_cancel, one_mul]

theorem kottwitzInvariant_def {A : Type*} [CommGroup A] (v : G →* A)
    (hv : ∀ g, v (σ g) = v g) (b : G) :
    kottwitzInvariant (G := G) (σ := σ) v hv (mk b) = v b := rfl

@[simp, grind =] theorem kottwitzInvariant_mk {A : Type*} [CommGroup A] (v : G →* A)
    (hv : ∀ g, v (σ g) = v g) (b : G) :
    kottwitzInvariant (G := G) (σ := σ) v hv (mk b) = v b := rfl

end KottwitzSet

/-- The **`σ`-centralizer subgroup** `G_b = {g : G | g * b * (σ g)⁻¹ = b}` of `b ∈ G`. -/
def sigmaCentralizer (b : G) : Subgroup G where
  carrier := {g : G | sigmaConj G σ g b = b}
  one_mem' := sigmaConj_one b
  mul_mem' {g₁ g₂} h₁ h₂ := by change sigmaConj G σ (g₁ * g₂) b = b; rw [sigmaConj_mul, h₂, h₁]
  inv_mem' {g} hg := by change sigmaConj G σ g⁻¹ b = b; rw [← hg, sigmaConj_inv_sigmaConj, hg]

variable {G σ}

theorem sigmaCentralizer_def (b : G) :
    (sigmaCentralizer G σ b : Set G) = {g : G | sigmaConj G σ g b = b} := rfl

@[simp, grind =] theorem mem_sigmaCentralizer_iff (b g : G) :
    g ∈ sigmaCentralizer G σ b ↔ sigmaConj G σ g b = b := Iff.rfl

theorem mem_sigmaCentralizer_iff_mul_eq (b g : G) :
    g ∈ sigmaCentralizer G σ b ↔ g * b = b * σ g := sigmaConj_eq_self_iff g b

theorem mem_sigmaCentralizer_one_iff (g : G) :
    g ∈ sigmaCentralizer G σ 1 ↔ σ g = g := by
  rw [mem_sigmaCentralizer_iff_mul_eq, mul_one, one_mul, eq_comm]

/-- Conjugation by `g` induces a canonical group isomorphism `G_b ≃* G_{g b σ(g)⁻¹}`. -/
def sigmaCentralizerConjEquiv (g b : G) :
    sigmaCentralizer G σ b ≃* sigmaCentralizer G σ (sigmaConj G σ g b) where
  toFun x := ⟨g * x.1 * g⁻¹, by
    rw [mem_sigmaCentralizer_iff, sigmaConj_mul, sigmaConj_mul, sigmaConj_inv_sigmaConj,
      (mem_sigmaCentralizer_iff b x.1).mp x.2]⟩
  invFun y := ⟨g⁻¹ * y.1 * g, by
    rw [mem_sigmaCentralizer_iff, sigmaConj_mul, sigmaConj_mul,
      (mem_sigmaCentralizer_iff _ y.1).mp y.2, sigmaConj_inv_sigmaConj]⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv y := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

@[simp, grind =] theorem coe_sigmaCentralizerConjEquiv (g b : G) (x : sigmaCentralizer G σ b) :
    (sigmaCentralizerConjEquiv g b x : G) = g * x.1 * g⁻¹ := rfl

@[simp, grind =] theorem coe_sigmaCentralizerConjEquiv_symm (g b : G)
    (y : sigmaCentralizer G σ (sigmaConj G σ g b)) :
    ((sigmaCentralizerConjEquiv g b).symm y : G) = g⁻¹ * y.1 * g := rfl

/-- A `σ`-equivariant homomorphism `φ : G₁ →* G₂` restricts to `G₁_b →* G₂_{φ b}`. -/
def sigmaCentralizerMap {G₁ G₂ : Type*} [Group G₁] [Group G₂] {σ₁ : G₁ →* G₁} {σ₂ : G₂ →* G₂}
    (φ : G₁ →* G₂) (hφ : ∀ g, φ (σ₁ g) = σ₂ (φ g)) (b : G₁) :
    sigmaCentralizer G₁ σ₁ b →* sigmaCentralizer G₂ σ₂ (φ b) where
  toFun x := ⟨φ x.1, by
    rw [mem_sigmaCentralizer_iff, sigmaConj, ← hφ x.1, ← map_inv, ← map_mul, ← map_mul,
      ← sigmaConj_def, (mem_sigmaCentralizer_iff b x.1).mp x.2]⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ x.1 y.1)

@[simp, grind =] theorem coe_sigmaCentralizerMap {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {σ₁ : G₁ →* G₁} {σ₂ : G₂ →* G₂} (φ : G₁ →* G₂) (hφ : ∀ g, φ (σ₁ g) = σ₂ (φ g))
    (b : G₁) (x : sigmaCentralizer G₁ σ₁ b) :
    (sigmaCentralizerMap φ hφ b x : G₂) = φ x.1 := rfl

end SigmaConj

/-! ### 2. Abelian Kottwitz sets and pure inner twisting -/

section AbelianAndTwist

variable {T : Type*} [CommGroup T]

/-- The coboundary endomorphism `g ↦ g * (σ g)⁻¹` on a commutative group `T`. -/
def sigmaCoboundaryHom (σ : T →* T) : T →* T where
  toFun g := g * (σ g)⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, mul_inv]; ac_rfl

theorem sigmaCoboundaryHom_def (σ : T →* T) (g : T) : sigmaCoboundaryHom σ g = g * (σ g)⁻¹ := rfl

@[simp, grind =] theorem sigmaCoboundaryHom_apply (σ : T →* T) (g : T) :
    sigmaCoboundaryHom σ g = g * (σ g)⁻¹ := rfl

/-- For a commutative group `T`, `B(T) ≃ T ⧸ (1 - σ)T`. -/
def KottwitzSet.commEquivQuotient (σ : T →* T) :
    KottwitzSet T σ ≃ T ⧸ (sigmaCoboundaryHom σ).range where
  toFun := Quotient.lift (QuotientGroup.mk' (sigmaCoboundaryHom σ).range) fun b₁ _ ⟨g, hg⟩ ↦
    QuotientGroup.eq.mpr ⟨g, by
      rw [← hg, sigmaConj_def, sigmaCoboundaryHom_apply]
      calc g * (σ g)⁻¹ = b₁⁻¹ * (b₁ * (g * (σ g)⁻¹)) := (inv_mul_cancel_left b₁ _).symm
        _ = b₁⁻¹ * (g * b₁ * (σ g)⁻¹) := by congr 1; ac_rfl⟩
  invFun := Quotient.lift KottwitzSet.mk fun b₁ b₂ h ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.mp h
    refine KottwitzSet.mk_eq_mk_iff.mpr ⟨g, ?_⟩
    have hg' : g * (σ g)⁻¹ = b₁⁻¹ * b₂ := hg
    calc sigmaConj T σ g b₁ = b₁ * (g * (σ g)⁻¹) := by rw [sigmaConj_def]; ac_rfl
      _ = b₂ := by rw [hg', mul_inv_cancel_left]
  left_inv x := by induction x using KottwitzSet.ind with | h _ => rfl
  right_inv q := by induction q using QuotientGroup.induction_on with | H _ => rfl

@[simp, grind =] theorem KottwitzSet.commEquivQuotient_mk (σ : T →* T) (b : T) :
    KottwitzSet.commEquivQuotient σ (KottwitzSet.mk b) =
      (b : T ⧸ (sigmaCoboundaryHom σ).range) := rfl

@[simp, grind =] theorem KottwitzSet.commEquivQuotient_symm_mk (σ : T →* T) (b : T) :
    (KottwitzSet.commEquivQuotient σ).symm (b : T ⧸ (sigmaCoboundaryHom σ).range) =
      KottwitzSet.mk b := rfl

variable {G : Type*} [Group G]

/-- The **inner-twisted Frobenius endomorphism** `σ_{b'}(g) = b' * σ(g) * b'⁻¹` for `b' ∈ G`. -/
def sigmaInnerTwist (σ : G →* G) (b' : G) : G →* G := (MulAut.conj b').toMonoidHom.comp σ

theorem sigmaInnerTwist_def (σ : G →* G) (b' : G) :
    sigmaInnerTwist σ b' = (MulAut.conj b').toMonoidHom.comp σ := rfl

@[simp, grind =] theorem sigmaInnerTwist_apply (σ : G →* G) (b' g : G) :
    sigmaInnerTwist σ b' g = b' * σ g * b'⁻¹ := rfl

@[simp, grind =] theorem sigmaInnerTwist_one (σ : G →* G) : sigmaInnerTwist σ 1 = σ := by
  ext g; simp

@[simp, grind =] theorem sigmaConj_mul_inv (σ : G →* G) (b' g b : G) :
    sigmaConj G σ g b * b'⁻¹ = sigmaConj G (sigmaInnerTwist σ b') g (b * b'⁻¹) := by
  simp [sigmaConj, sigmaInnerTwist, mul_assoc]

@[simp, grind =] theorem sigmaConj_innerTwist_mul (σ : G →* G) (b' g b : G) :
    sigmaConj G (sigmaInnerTwist σ b') g b * b' = sigmaConj G σ g (b * b') := by
  simp [sigmaConj, sigmaInnerTwist, mul_assoc]

/-- **Pure inner twisting bijection** `B(G) ≃ B(G_{b'})` sending `[b] ↦ [b * b'⁻¹]`. -/
def kottwitzInnerTwistEquiv (σ : G →* G) (b' : G) :
    KottwitzSet G σ ≃ KottwitzSet G (sigmaInnerTwist σ b') where
  toFun := Quotient.lift (fun b ↦ KottwitzSet.mk (b * b'⁻¹)) fun _ _ ⟨g, hg⟩ ↦
    KottwitzSet.mk_eq_mk_iff.mpr ⟨g, by rw [← sigmaConj_mul_inv, hg]⟩
  invFun := Quotient.lift (fun b ↦ KottwitzSet.mk (b * b')) fun _ _ ⟨g, hg⟩ ↦
    KottwitzSet.mk_eq_mk_iff.mpr ⟨g, by rw [← sigmaConj_innerTwist_mul, hg]⟩
  left_inv x := by
    induction x using KottwitzSet.ind with | h _ => exact congrArg KottwitzSet.mk (by simp)
  right_inv y := by
    induction y using KottwitzSet.ind with | h _ => exact congrArg KottwitzSet.mk (by simp)

theorem kottwitzInnerTwistEquiv_def (σ : G →* G) (b' b : G) :
    kottwitzInnerTwistEquiv σ b' (KottwitzSet.mk b) = KottwitzSet.mk (b * b'⁻¹) := rfl

@[simp, grind =] theorem kottwitzInnerTwistEquiv_mk (σ : G →* G) (b' b : G) :
    kottwitzInnerTwistEquiv σ b' (KottwitzSet.mk b) = KottwitzSet.mk (b * b'⁻¹) := rfl

@[simp, grind =] theorem kottwitzInnerTwistEquiv_symm_mk (σ : G →* G) (b' b : G) :
    (kottwitzInnerTwistEquiv σ b').symm (KottwitzSet.mk b) = KottwitzSet.mk (b * b') := rfl

/-- **Pure inner twisting of `σ`-centralizers**: `(G_{b'})_{b * b'⁻¹} ≃* G_b`. -/
def sigmaCentralizerInnerTwistEquiv (σ : G →* G) (b' b : G) :
    sigmaCentralizer G (sigmaInnerTwist σ b') (b * b'⁻¹) ≃* sigmaCentralizer G σ b where
  toFun x := ⟨x.1, by
    have hmul := congrArg (· * b') ((mem_sigmaCentralizer_iff _ x.1).mp x.2)
    simpa only [mem_sigmaCentralizer_iff, sigmaConj_innerTwist_mul, inv_mul_cancel_right]
      using hmul⟩
  invFun y := ⟨y.1, by
    rw [mem_sigmaCentralizer_iff, ← sigmaConj_mul_inv, (mem_sigmaCentralizer_iff b y.1).mp y.2]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp, grind =] theorem coe_sigmaCentralizerInnerTwistEquiv (σ : G →* G) (b' b : G)
    (x : sigmaCentralizer G (sigmaInnerTwist σ b') (b * b'⁻¹)) :
    (sigmaCentralizerInnerTwistEquiv σ b' b x : G) = x.1 := rfl

@[simp, grind =] theorem coe_sigmaCentralizerInnerTwistEquiv_symm (σ : G →* G) (b' b : G)
    (y : sigmaCentralizer G σ b) :
    ((sigmaCentralizerInnerTwistEquiv σ b' b).symm y : G) = y.1 := rfl

end AbelianAndTwist

/-! ### 3. Kottwitz partial order, basic locus, Hodge--Newton set, and `L`-reducible subset -/

section KottwitzPoset

variable {G X π₁ : Type*} [Group G] {σ : G →* G}

/-- The **Kottwitz dominance relation** `x' ≤ x ↔ κ x' = κ x ∧ ν x' ≤ ν x` on `B(G)`. -/
def KottwitzLE [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (x' x : KottwitzSet G σ) : Prop := κ x' = κ x ∧ ν x' ≤ ν x

theorem kottwitzLE_def [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (x' x : KottwitzSet G σ) : KottwitzLE ν κ x' x = (κ x' = κ x ∧ ν x' ≤ ν x) := rfl

@[simp, grind =] theorem kottwitzLE_iff [Preorder X] (ν : KottwitzSet G σ → X)
    (κ : KottwitzSet G σ → π₁) (x' x : KottwitzSet G σ) :
    KottwitzLE ν κ x' x ↔ κ x' = κ x ∧ ν x' ≤ ν x := Iff.rfl

theorem KottwitzLE.refl [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (x : KottwitzSet G σ) : KottwitzLE ν κ x x := ⟨rfl, le_rfl⟩

theorem KottwitzLE.trans [Preorder X] {ν : KottwitzSet G σ → X} {κ : KottwitzSet G σ → π₁}
    {x₁ x₂ x₃ : KottwitzSet G σ} (h₁₂ : KottwitzLE ν κ x₁ x₂) (h₂₃ : KottwitzLE ν κ x₂ x₃) :
    KottwitzLE ν κ x₁ x₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Antisymmetry of `KottwitzLE` when `(ν, κ)` separates elements of `B(G)`. -/
theorem KottwitzLE.antisymm [PartialOrder X] {ν : KottwitzSet G σ → X}
    {κ : KottwitzSet G σ → π₁} (hinj : Function.Injective fun x ↦ (ν x, κ x))
    {x₁ x₂ : KottwitzSet G σ} (h₁₂ : KottwitzLE ν κ x₁ x₂) (h₂₁ : KottwitzLE ν κ x₂ x₁) :
    x₁ = x₂ := hinj (Prod.ext (le_antisymm h₁₂.2 h₂₁.2) h₁₂.1)

/-- Canonical `PartialOrder` on `B(G)` induced by an injective invariant pair `(ν, κ)`. -/
@[instance_reducible]
def kottwitzPartialOrder [PartialOrder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (hinj : Function.Injective fun x ↦ (ν x, κ x)) : PartialOrder (KottwitzSet G σ) where
  le := KottwitzLE ν κ
  le_refl := KottwitzLE.refl ν κ
  le_trans _ _ _ := KottwitzLE.trans
  le_antisymm _ _ := KottwitzLE.antisymm hinj

/-- Unfolding of `(kottwitzPartialOrder ν κ hinj).le` to `KottwitzLE ν κ`. -/
theorem kottwitzPartialOrder_le_iff [PartialOrder X] (ν : KottwitzSet G σ → X)
    (κ : KottwitzSet G σ → π₁) (hinj : Function.Injective fun x ↦ (ν x, κ x))
    (x' x : KottwitzSet G σ) :
    (kottwitzPartialOrder ν κ hinj).le x' x ↔ KottwitzLE ν κ x' x := Iff.rfl

/-- An element `x ∈ B(G)` is **basic** when every `x' ≤ x` satisfies `ν x ≤ ν x'`. -/
def IsKottwitzBasic [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (x : KottwitzSet G σ) : Prop := ∀ x' : KottwitzSet G σ, KottwitzLE ν κ x' x → ν x ≤ ν x'

theorem isKottwitzBasic_def [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (x : KottwitzSet G σ) :
    IsKottwitzBasic ν κ x = ∀ x' : KottwitzSet G σ, KottwitzLE ν κ x' x → ν x ≤ ν x' := rfl

@[simp, grind =] theorem isKottwitzBasic_iff [Preorder X] (ν : KottwitzSet G σ → X)
    (κ : KottwitzSet G σ → π₁) (x : KottwitzSet G σ) :
    IsKottwitzBasic ν κ x ↔ ∀ x' : KottwitzSet G σ, KottwitzLE ν κ x' x → ν x ≤ ν x' := Iff.rfl

/-- When `(ν, κ)` is injective into a partial order, `IsKottwitzBasic` is poset minimality. -/
theorem isKottwitzBasic_iff_minimal [PartialOrder X] {ν : KottwitzSet G σ → X}
    {κ : KottwitzSet G σ → π₁} (hinj : Function.Injective fun x ↦ (ν x, κ x))
    (x : KottwitzSet G σ) :
    IsKottwitzBasic ν κ x ↔ ∀ x', KottwitzLE ν κ x' x → x' = x :=
  ⟨fun hb x' hx' ↦ KottwitzLE.antisymm hinj hx' ⟨hx'.1.symm, hb x' hx'⟩,
   fun hmin x' hx' ↦ by rw [hmin x' hx']⟩

/-- The **basic locus** `B(G)_basic = {x ∈ B(G) | IsKottwitzBasic ν κ x}`. -/
def basicLocus [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁) :
    Set (KottwitzSet G σ) := {x | IsKottwitzBasic ν κ x}

@[simp, grind =] theorem mem_basicLocus_iff [Preorder X] (ν : KottwitzSet G σ → X)
    (κ : KottwitzSet G σ → π₁) (x : KottwitzSet G σ) :
    x ∈ basicLocus ν κ ↔ IsKottwitzBasic ν κ x := Iff.rfl

/-- The **Hodge--Newton admissible subset** `B(G, μ) = {x ∈ B(G) | κ x = μSharp ∧ ν x ≤ μSlope}`. -/
def hodgeNewtonSet [Preorder X] (ν : KottwitzSet G σ → X) (κ : KottwitzSet G σ → π₁)
    (μSlope : X) (μSharp : π₁) : Set (KottwitzSet G σ) :=
  {x | κ x = μSharp ∧ ν x ≤ μSlope}

@[simp, grind =] theorem mem_hodgeNewtonSet_iff [Preorder X] (ν : KottwitzSet G σ → X)
    (κ : KottwitzSet G σ → π₁) (μSlope : X) (μSharp : π₁) (x : KottwitzSet G σ) :
    x ∈ hodgeNewtonSet ν κ μSlope μSharp ↔ κ x = μSharp ∧ ν x ≤ μSlope := Iff.rfl

/-- Downward closure of `hodgeNewtonSet` under `KottwitzLE`. -/
theorem mem_hodgeNewtonSet_of_kottwitzLE [Preorder X] {ν : KottwitzSet G σ → X}
    {κ : KottwitzSet G σ → π₁} {μSlope : X} {μSharp : π₁} {x' x : KottwitzSet G σ}
    (hle : KottwitzLE ν κ x' x) (hx : x ∈ hodgeNewtonSet ν κ μSlope μSharp) :
    x' ∈ hodgeNewtonSet ν κ μSlope μSharp :=
  ⟨hle.1.trans hx.1, hle.2.trans hx.2⟩

/-- The **`L`-reducible subset** `B(G)_L = Set.range (i_L : B(L)_basic → B(G))`. -/
def leviReducibleSet {L XL πL : Type*} [Group L] {σL : L →* L} [Preorder XL]
    (νL : KottwitzSet L σL → XL) (κL : KottwitzSet L σL → πL)
    (iL : L →* G) (hiL : ∀ l, iL (σL l) = σ (iL l)) : Set (KottwitzSet G σ) :=
  Set.range fun θ : basicLocus νL κL ↦ KottwitzSet.map iL hiL θ.1

theorem leviReducibleSet_def {L XL πL : Type*} [Group L] {σL : L →* L} [Preorder XL]
    (νL : KottwitzSet L σL → XL) (κL : KottwitzSet L σL → πL)
    (iL : L →* G) (hiL : ∀ l, iL (σL l) = σ (iL l)) :
    leviReducibleSet νL κL iL hiL =
      Set.range fun θ : basicLocus νL κL ↦ KottwitzSet.map iL hiL θ.1 := rfl

@[simp, grind =] theorem mem_leviReducibleSet_iff {L XL πL : Type*} [Group L] {σL : L →* L}
    [Preorder XL] (νL : KottwitzSet L σL → XL) (κL : KottwitzSet L σL → πL)
    (iL : L →* G) (hiL : ∀ l, iL (σL l) = σ (iL l)) (x : KottwitzSet G σ) :
    x ∈ leviReducibleSet νL κL iL hiL ↔
      ∃ θ : KottwitzSet L σL, IsKottwitzBasic νL κL θ ∧ KottwitzSet.map iL hiL θ = x := by
  simp [leviReducibleSet, Subtype.exists]

end KottwitzPoset

end TauCeti

/-! ### 4. Double-coset subset quotients and the Weyl--Levi Bruhat--Tits coset bijection -/

namespace Subgroup

section DoubleCosetSubset

variable {G : Type*} [Group G]

/-- A subset `S ⊆ G` is closed under `(M, L)`-double cosets when `M * S * L ⊆ S`. -/
def IsDoubleCosetClosed (M L : Subgroup G) (S : Set G) : Prop :=
  ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃l : G⦄, l ∈ L → m * s * l ∈ S

theorem isDoubleCosetClosed_def (M L : Subgroup G) (S : Set G) :
    IsDoubleCosetClosed M L S =
      ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃l : G⦄, l ∈ L → m * s * l ∈ S := rfl

@[simp, grind =] theorem isDoubleCosetClosed_iff (M L : Subgroup G) (S : Set G) :
    IsDoubleCosetClosed M L S ↔
      ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃s : G⦄, s ∈ S → ∀ ⦃l : G⦄, l ∈ L → m * s * l ∈ S := Iff.rfl

/-- Setoid on a subset `S ⊆ G` induced by the `(M, L)`-double-coset relation. -/
@[instance_reducible]
def doubleCosetSubsetSetoid (M L : Subgroup G) (S : Set G) : Setoid S :=
  (DoubleCoset.setoid (M : Set G) L).comap Subtype.val

/-- The double-coset quotient `M \ S / L` for any subset `S ⊆ G`. -/
def DoubleCosetSubsetQuotient (M L : Subgroup G) (S : Set G) : Type _ :=
  Quotient (doubleCosetSubsetSetoid M L S)

namespace DoubleCosetSubsetQuotient

/-- Quotient projection `S → M \ S / L`. -/
def mk (M L : Subgroup G) {S : Set G} (s : S) : DoubleCosetSubsetQuotient M L S :=
  Quotient.mk (doubleCosetSubsetSetoid M L S) s

theorem mk_def (M L : Subgroup G) {S : Set G} (s : S) :
    mk M L s = Quotient.mk (doubleCosetSubsetSetoid M L S) s := rfl

@[simp, grind =] theorem mk_eq_mk_iff {M L : Subgroup G} {S : Set G} {s₁ s₂ : S} :
    mk M L s₁ = mk M L s₂ ↔ DoubleCoset.mk M L s₁.1 = DoubleCoset.mk M L s₂.1 :=
  Quotient.eq.trans DoubleCoset.eq''.symm

/-- Induction principle for `DoubleCosetSubsetQuotient M L S`. -/
@[elab_as_elim] theorem ind {M L : Subgroup G} {S : Set G}
    {motive : DoubleCosetSubsetQuotient M L S → Prop}
    (h : ∀ s : S, motive (mk M L s)) (x : DoubleCosetSubsetQuotient M L S) : motive x :=
  Quotient.ind h x

end DoubleCosetSubsetQuotient

/-- Natural map `M \ S / L → Q \ G / P` induced by subgroup inclusions `M ≤ Q` and `L ≤ P`. -/
def doubleCosetSubsetToAmbient {M L Q P : Subgroup G} (S : Set G) (hM : M ≤ Q) (hL : L ≤ P) :
    DoubleCosetSubsetQuotient M L S → DoubleCoset.Quotient (Q : Set G) P :=
  Quotient.lift (fun s : S ↦ DoubleCoset.mk Q P s.1) fun _ _ h ↦
    let ⟨m, hm, l, hl, hml⟩ := DoubleCoset.rel_iff.mp h
    DoubleCoset.eq.mpr ⟨m, hM hm, l, hL hl, hml⟩

@[simp, grind =] theorem doubleCosetSubsetToAmbient_mk {M L Q P : Subgroup G} (S : Set G)
    (hM : M ≤ Q) (hL : L ≤ P) (s : S) :
    doubleCosetSubsetToAmbient S hM hL (DoubleCosetSubsetQuotient.mk M L s) =
      DoubleCoset.mk Q P s.1 := rfl

/-- **Abstract Weyl--Levi double-coset bijection**: given `M ≤ Q ≤ G` and `L ≤ P ≤ G`, Levi Weyl
subgroups `WM, WL ≤ W`, and `rep : W → S` that respects `(WM, WL)`-double cosets, surjects onto
`M \ S / L`, and injects after composing into `Q \ G / P`, `WM \ W / WL ≃ M \ S / L`. -/
noncomputable def weylLeviDoubleCosetEquiv {W : Type*} [Group W] (WM WL : Subgroup W)
    {M L Q P : Subgroup G} (S : Set G) (hM : M ≤ Q) (hL : L ≤ P) (rep : W → S)
    (hrep : ∀ u ∈ WM, ∀ (w v : W), v ∈ WL →
      DoubleCosetSubsetQuotient.mk M L (rep (u * w * v)) =
        DoubleCosetSubsetQuotient.mk M L (rep w))
    (hsurj : ∀ s : S, ∃ w : W,
      DoubleCosetSubsetQuotient.mk M L (rep w) = DoubleCosetSubsetQuotient.mk M L s)
    (hBT : ∀ w₁ w₂ : W, DoubleCoset.mk Q P (rep w₁).1 = DoubleCoset.mk Q P (rep w₂).1 →
      DoubleCoset.mk WM WL w₁ = DoubleCoset.mk WM WL w₂) :
    DoubleCoset.Quotient (WM : Set W) WL ≃ DoubleCosetSubsetQuotient M L S :=
  Equiv.ofBijective
    (Quotient.lift (fun w ↦ DoubleCosetSubsetQuotient.mk M L (rep w)) fun w₁ _ h ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.rel_iff.mp h
      exact (hrep u hu w₁ v hv).symm)
    ⟨fun q₁ q₂ hF ↦ by
      induction q₁ using Quotient.inductionOn with | h w₁ =>
      induction q₂ using Quotient.inductionOn with | h w₂ =>
      exact hBT w₁ w₂ (congrArg (doubleCosetSubsetToAmbient S hM hL) hF),
     fun y ↦ by
      induction y using DoubleCosetSubsetQuotient.ind with | h s =>
      obtain ⟨w, hw⟩ := hsurj s
      exact ⟨DoubleCoset.mk WM WL w, hw⟩⟩

@[simp, grind =] theorem weylLeviDoubleCosetEquiv_mk {W : Type*} [Group W] (WM WL : Subgroup W)
    {M L Q P : Subgroup G} (S : Set G) (hM : M ≤ Q) (hL : L ≤ P) (rep : W → S)
    (hrep : ∀ u ∈ WM, ∀ (w v : W), v ∈ WL →
      DoubleCosetSubsetQuotient.mk M L (rep (u * w * v)) =
        DoubleCosetSubsetQuotient.mk M L (rep w))
    (hsurj : ∀ s : S, ∃ w : W,
      DoubleCosetSubsetQuotient.mk M L (rep w) = DoubleCosetSubsetQuotient.mk M L s)
    (hBT : ∀ w₁ w₂ : W, DoubleCoset.mk Q P (rep w₁).1 = DoubleCoset.mk Q P (rep w₂).1 →
      DoubleCoset.mk WM WL w₁ = DoubleCoset.mk WM WL w₂) (w : W) :
    weylLeviDoubleCosetEquiv WM WL S hM hL rep hrep hsurj hBT (DoubleCoset.mk WM WL w) =
      DoubleCosetSubsetQuotient.mk M L (rep w) := rfl

end DoubleCosetSubset

end Subgroup

namespace TauCeti.TitsSystem

/-- **Bruhat--Tits Weyl--Levi double-coset bijection for a `TitsSystem`**: discharges Bruhat--Tits
injectivity automatically via `T.parabolicDoubleCosetEquiv J K`. -/
noncomputable def weylLeviDoubleCosetEquiv {G : Type*} [Group G] (T : TitsSystem G)
    (J K : Set T.simple) {M L : Subgroup G} (S : Set G)
    (hM : M ≤ T.standardParabolic J) (hL : L ≤ T.standardParabolic K)
    (rep : T.WeylGroup → S) (hcell : ∀ w, (rep w : G) ∈ T.bruhatCell w)
    (hrep : ∀ u ∈ Subgroup.closure (Subtype.val '' J), ∀ (w v : T.WeylGroup),
      v ∈ Subgroup.closure (Subtype.val '' K) →
        Subgroup.DoubleCosetSubsetQuotient.mk M L (rep (u * w * v)) =
          Subgroup.DoubleCosetSubsetQuotient.mk M L (rep w))
    (hsurj : ∀ s : S, ∃ w : T.WeylGroup,
      Subgroup.DoubleCosetSubsetQuotient.mk M L (rep w) =
        Subgroup.DoubleCosetSubsetQuotient.mk M L s) :
    DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' J) : Set T.WeylGroup)
        (Subgroup.closure (Subtype.val '' K)) ≃
      Subgroup.DoubleCosetSubsetQuotient M L S :=
  Subgroup.weylLeviDoubleCosetEquiv
    (Subgroup.closure (Subtype.val '' J)) (Subgroup.closure (Subtype.val '' K))
    S hM hL rep hrep hsurj fun w₁ w₂ hq ↦ (T.parabolicDoubleCosetEquiv J K).injective <| by
      rw [T.parabolicDoubleCosetEquiv_apply_mk J K (hcell w₁),
        T.parabolicDoubleCosetEquiv_apply_mk J K (hcell w₂), hq]

@[simp, grind =] theorem weylLeviDoubleCosetEquiv_mk {G : Type*} [Group G] (T : TitsSystem G)
    (J K : Set T.simple) {M L : Subgroup G} (S : Set G)
    (hM : M ≤ T.standardParabolic J) (hL : L ≤ T.standardParabolic K)
    (rep : T.WeylGroup → S) (hcell : ∀ w, (rep w : G) ∈ T.bruhatCell w)
    (hrep : ∀ u ∈ Subgroup.closure (Subtype.val '' J), ∀ (w v : T.WeylGroup),
      v ∈ Subgroup.closure (Subtype.val '' K) →
        Subgroup.DoubleCosetSubsetQuotient.mk M L (rep (u * w * v)) =
          Subgroup.DoubleCosetSubsetQuotient.mk M L (rep w))
    (hsurj : ∀ s : S, ∃ w : T.WeylGroup,
      Subgroup.DoubleCosetSubsetQuotient.mk M L (rep w) =
        Subgroup.DoubleCosetSubsetQuotient.mk M L s) (w : T.WeylGroup) :
    T.weylLeviDoubleCosetEquiv J K S hM hL rep hcell hrep hsurj
        (DoubleCoset.mk (Subgroup.closure (Subtype.val '' J))
          (Subgroup.closure (Subtype.val '' K)) w) =
      Subgroup.DoubleCosetSubsetQuotient.mk M L (rep w) := rfl

end TauCeti.TitsSystem

/-! ### 5. Nonabelian `H¹` and the Levi-parabolic semidirect splitting bijection -/

namespace TauCeti

section NonabelianH1Splitting

variable (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction Γ G]

/-- A pure group-theoretic **nonabelian `1`-cocycle** `c : Γ → G` satisfying
`c (γ₁ * γ₂) = c γ₁ * (γ₁ • c γ₂)`. -/
@[ext] structure H1Cocycle where
  /-- Underlying map `Γ → G` of the `1`-cocycle. -/
  toFun : Γ → G
  /-- Crossed homomorphism / `1`-cocycle identity. -/
  map_mul' : ∀ γ₁ γ₂ : Γ, toFun (γ₁ * γ₂) = toFun γ₁ * (γ₁ • toFun γ₂)

namespace H1Cocycle

variable {Γ G}

instance instFunLike : FunLike (H1Cocycle Γ G) Γ G where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem coe_mk (f : Γ → G) (hf : ∀ γ₁ γ₂, f (γ₁ * γ₂) = f γ₁ * (γ₁ • f γ₂)) :
    ⇑(⟨f, hf⟩ : H1Cocycle Γ G) = f := rfl

theorem map_mul (c : H1Cocycle Γ G) (γ₁ γ₂ : Γ) :
    c (γ₁ * γ₂) = c γ₁ * (γ₁ • c γ₂) := c.map_mul' γ₁ γ₂

@[simp, grind =] theorem map_one (c : H1Cocycle Γ G) : c 1 = 1 := by simpa using c.map_mul 1 1

@[simp, grind =] theorem map_inv (c : H1Cocycle Γ G) (γ : Γ) : c γ⁻¹ = γ⁻¹ • (c γ)⁻¹ := by
  have h := c.map_mul γ⁻¹ γ
  rw [inv_mul_cancel, map_one, eq_comm, mul_eq_one_iff_eq_inv] at h
  rw [h, smul_inv']

instance instOne : One (H1Cocycle Γ G) := ⟨⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩⟩

instance instInhabited : Inhabited (H1Cocycle Γ G) := ⟨1⟩

@[simp, grind =] theorem one_apply (γ : Γ) : (1 : H1Cocycle Γ G) γ = 1 := rfl

/-- Two `1`-cocycles `c₁, c₂ : Γ → G` are **cohomologous** when `c₂ γ = g⁻¹ * c₁ γ * (γ • g)`. -/
def Cohomologous (c₁ c₂ : H1Cocycle Γ G) : Prop :=
  ∃ g : G, ∀ γ : Γ, c₂ γ = g⁻¹ * c₁ γ * (γ • g)

@[simp, grind =] theorem cohomologous_iff (c₁ c₂ : H1Cocycle Γ G) :
    Cohomologous c₁ c₂ ↔ ∃ g : G, ∀ γ : Γ, c₂ γ = g⁻¹ * c₁ γ * (γ • g) := Iff.rfl

variable (Γ G) in
/-- Setoid of cohomologous `1`-cocycles on `H1Cocycle Γ G`. -/
@[instance_reducible]
def setoid : Setoid (H1Cocycle Γ G) where
  r := Cohomologous
  iseqv := ⟨fun _ ↦ ⟨1, fun _ ↦ by simp⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun γ ↦ by simp [hg γ, mul_assoc]⟩,
    fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ * g₂, fun γ ↦ by simp [h₁ γ, h₂ γ, mul_assoc, smul_mul']⟩⟩

/-- Functorial pushforward of `1`-cocycles along a `Γ`-equivariant group homomorphism. -/
def map {H : Type*} [Group H] [MulDistribMulAction Γ H] (φ : G →* H)
    (hφ : ∀ (γ : Γ) (g : G), φ (γ • g) = γ • φ g) (c : H1Cocycle Γ G) : H1Cocycle Γ H where
  toFun γ := φ (c γ)
  map_mul' γ₁ γ₂ := by rw [c.map_mul, _root_.map_mul, hφ]

@[simp, grind =] theorem map_apply {H : Type*} [Group H] [MulDistribMulAction Γ H] (φ : G →* H)
    (hφ : ∀ (γ : Γ) (g : G), φ (γ • g) = γ • φ g) (c : H1Cocycle Γ G) (γ : Γ) :
    c.map φ hφ γ = φ (c γ) := rfl

end H1Cocycle

/-- The **pointed-set nonabelian first cohomology** `H¹(Γ, G)`. -/
def H1Quotient : Type _ := Quotient (H1Cocycle.setoid Γ G)

namespace H1Quotient

variable {Γ G}

/-- Class `[c] ∈ H¹(Γ, G)` of a `1`-cocycle `c`. -/
def mk (c : H1Cocycle Γ G) : H1Quotient Γ G := Quotient.mk (H1Cocycle.setoid Γ G) c

theorem mk_def (c : H1Cocycle Γ G) : mk c = Quotient.mk (H1Cocycle.setoid Γ G) c := rfl

instance instOne : One (H1Quotient Γ G) := ⟨mk 1⟩

instance instInhabited : Inhabited (H1Quotient Γ G) := ⟨1⟩

@[simp, grind =] theorem mk_one : mk (1 : H1Cocycle Γ G) = 1 := rfl

@[simp, grind =] theorem mk_eq_mk_iff {c₁ c₂ : H1Cocycle Γ G} :
    mk c₁ = mk c₂ ↔ H1Cocycle.Cohomologous c₁ c₂ := Quotient.eq

theorem mk_eq_one_iff {c : H1Cocycle Γ G} :
    mk c = 1 ↔ ∃ g : G, ∀ γ : Γ, c γ = g⁻¹ * (γ • g) := by
  rw [← mk_one, eq_comm, mk_eq_mk_iff, H1Cocycle.cohomologous_iff]; simp

/-- Induction principle for `H1Quotient Γ G`. -/
@[elab_as_elim] theorem ind {motive : H1Quotient Γ G → Prop}
    (h : ∀ c : H1Cocycle Γ G, motive (mk c)) (x : H1Quotient Γ G) : motive x := Quotient.ind h x

/-- Functorial map `H¹(Γ, G) → H¹(Γ, H)` induced by a `Γ`-equivariant group homomorphism. -/
def map {H : Type*} [Group H] [MulDistribMulAction Γ H] (φ : G →* H)
    (hφ : ∀ (γ : Γ) (g : G), φ (γ • g) = γ • φ g) : H1Quotient Γ G → H1Quotient Γ H :=
  Quotient.lift (fun c ↦ mk (c.map φ hφ)) fun _ _ ⟨g, hg⟩ ↦
    mk_eq_mk_iff.mpr ⟨φ g, fun γ ↦ by
      rw [H1Cocycle.map_apply, hg γ, _root_.map_mul, _root_.map_mul, _root_.map_inv, hφ,
        H1Cocycle.map_apply]⟩

@[simp, grind =] theorem map_mk {H : Type*} [Group H] [MulDistribMulAction Γ H] (φ : G →* H)
    (hφ : ∀ (γ : Γ) (g : G), φ (γ • g) = γ • φ g) (c : H1Cocycle Γ G) :
    map φ hφ (mk c) = mk (c.map φ hφ) := rfl

@[simp, grind =] theorem map_one {H : Type*} [Group H] [MulDistribMulAction Γ H] (φ : G →* H)
    (hφ : ∀ (γ : Γ) (g : G), φ (γ • g) = γ • φ g) : map φ hφ 1 = 1 := by
  rw [← mk_one, map_mk]; exact congrArg mk (DFunLike.ext _ _ fun _ ↦ _root_.map_one φ)

/-- When `Γ` carries the discrete topology, `H1Quotient Γ G ≃ TauCeti.NonabelianH1 Γ G`. -/
noncomputable def equivNonabelianH1
    [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace G] :
    H1Quotient Γ G ≃ NonabelianH1 Γ G :=
  Equiv.ofBijective
    (Quotient.lift
      (fun c : H1Cocycle Γ G ↦ NonabelianH1.mk ⟨c, continuous_of_discreteTopology, c.map_mul⟩)
      fun _ _ ⟨g, hg⟩ ↦ NonabelianH1.mk_eq_mk_iff.mpr ⟨g, hg⟩)
    ⟨fun x y h ↦ by
      induction x using ind with | h _ =>
      induction y using ind with | h _ =>
      exact mk_eq_mk_iff.mpr (NonabelianH1.mk_eq_mk_iff.mp h),
     fun y ↦ by
      obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective y
      exact ⟨mk ⟨c, c.apply_mul⟩, rfl⟩⟩

@[simp, grind =] theorem equivNonabelianH1_mk
    [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace G] (c : H1Cocycle Γ G) :
    equivNonabelianH1 (Γ := Γ) (G := G) (mk c) =
      NonabelianH1.mk ⟨c, continuous_of_discreteTopology, c.map_mul⟩ := rfl

@[simp, grind =] theorem equivNonabelianH1_one
    [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace G] :
    equivNonabelianH1 (Γ := Γ) (G := G) 1 = 1 := rfl

end H1Quotient

end NonabelianH1Splitting

section TwistedGroupDefs

variable {Γ U L : Type*} [Group Γ] [Group U] [Group L] [MulDistribMulAction Γ L]

/-- Group `U` equipped with the `1`-cocycle-twisted `Γ`-action `γ •_{cL} u = φ (cL γ) (γ • u)`. -/
@[ext] structure H1Cocycle.TwistedGroup (φ : L →* MulAut U) (cL : H1Cocycle Γ L) where
  /-- Underlying element of `U`. -/
  val : U

namespace H1Cocycle.TwistedGroup

instance instGroup (φ : L →* MulAut U) (cL : H1Cocycle Γ L) :
    Group (H1Cocycle.TwistedGroup φ cL) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _

@[simp, grind =] theorem val_one (φ : L →* MulAut U) (cL : H1Cocycle Γ L) :
    (1 : H1Cocycle.TwistedGroup φ cL).val = 1 := rfl

@[simp, grind =] theorem val_mul (φ : L →* MulAut U) (cL : H1Cocycle Γ L)
    (x y : H1Cocycle.TwistedGroup φ cL) : (x * y).val = x.val * y.val := rfl

@[simp, grind =] theorem val_inv (φ : L →* MulAut U) (cL : H1Cocycle Γ L)
    (x : H1Cocycle.TwistedGroup φ cL) : x⁻¹.val = x.val⁻¹ := rfl

end H1Cocycle.TwistedGroup

end TwistedGroupDefs

section SemidirectH1Bijection

variable {Γ U L : Type*} [Group Γ] [Group U] [Group L]
variable [MulDistribMulAction Γ U] [MulDistribMulAction Γ L]

/-- Componentwise `Γ`-action by group automorphisms on `U ⋊[φ] L`. -/
@[instance_reducible]
def semidirectMulDistribMulAction (φ : L →* MulAut U)
    (hcompat : ∀ (γ : Γ) (l : L) (u : U), γ • (φ l u) = φ (γ • l) (γ • u)) :
    MulDistribMulAction Γ (U ⋊[φ] L) where
  smul γ x := ⟨γ • x.left, γ • x.right⟩
  one_smul x := by ext <;> [exact one_smul Γ x.left; exact one_smul Γ x.right]
  mul_smul γ₁ γ₂ x := by ext <;> [exact mul_smul γ₁ γ₂ x.left; exact mul_smul γ₁ γ₂ x.right]
  smul_one γ := by ext <;> exact smul_one γ
  smul_mul γ x y := by
    ext
    · change γ • (x.left * φ x.right y.left) = (γ • x.left) * φ (γ • x.right) (γ • y.left)
      rw [smul_mul', hcompat]
    · exact smul_mul' γ x.right y.right

/-- Multiplicative distributive `Γ`-action on `H1Cocycle.TwistedGroup φ cL`. -/
@[instance_reducible]
def H1Cocycle.instMulDistribMulActionTwistedGroup (φ : L →* MulAut U)
    (hcompat : ∀ (γ : Γ) (l : L) (u : U), γ • (φ l u) = φ (γ • l) (γ • u))
    (cL : H1Cocycle Γ L) : MulDistribMulAction Γ (H1Cocycle.TwistedGroup φ cL) where
  smul γ u := ⟨φ (cL γ) (γ • u.val)⟩
  one_smul u := by ext; change φ (cL 1) ((1 : Γ) • u.val) = u.val; simp
  mul_smul γ₁ γ₂ u := by
    ext
    change φ (cL (γ₁ * γ₂)) ((γ₁ * γ₂) • u.val) = φ (cL γ₁) (γ₁ • φ (cL γ₂) (γ₂ • u.val))
    rw [cL.map_mul, _root_.map_mul, MulAut.mul_apply, mul_smul, hcompat]
  smul_one γ := by ext; change φ (cL γ) (γ • (1 : U)) = 1; simp
  smul_mul γ u₁ u₂ := by
    ext
    change φ (cL γ) (γ • (u₁.val * u₂.val)) = φ (cL γ) (γ • u₁.val) * φ (cL γ) (γ • u₂.val)
    rw [smul_mul', _root_.map_mul]

/-- **Levi-parabolic nonabelian `H¹` bijection**: for `P = U ⋊[φ] L`, if every `L`-cocycle-twisted
cohomology set `H¹(Γ, U_{cL})` is trivial, `H¹(Γ, L) ≃ H¹(Γ, U ⋊[φ] L)`. -/
noncomputable def h1SemidirectEquiv (φ : L →* MulAut U)
    (hcompat : ∀ (γ : Γ) (l : L) (u : U), γ • (φ l u) = φ (γ • l) (γ • u))
    (hU : ∀ cL : H1Cocycle Γ L,
      let _ := H1Cocycle.instMulDistribMulActionTwistedGroup φ hcompat cL
      ∀ cU : H1Cocycle Γ (H1Cocycle.TwistedGroup φ cL), H1Quotient.mk cU = 1) :
    @H1Quotient Γ L _ _ _ ≃
      @H1Quotient Γ (U ⋊[φ] L) _ _ (semidirectMulDistribMulAction (Γ := Γ) φ hcompat) := by
  let _ := semidirectMulDistribMulAction (Γ := Γ) φ hcompat
  have hinr : ∀ (γ : Γ) (l : L), SemidirectProduct.inr (φ := φ) (γ • l) =
      γ • SemidirectProduct.inr l := fun γ _ ↦ by
    ext <;> [exact (smul_one γ).symm; rfl]
  have hright : ∀ (γ : Γ) (x : U ⋊[φ] L), SemidirectProduct.rightHom (γ • x) =
      γ • SemidirectProduct.rightHom x := fun _ _ ↦ rfl
  refine
    { toFun := H1Quotient.map SemidirectProduct.inr hinr
      invFun := H1Quotient.map SemidirectProduct.rightHom hright
      left_inv := fun q ↦ by
        induction q using H1Quotient.ind with | h _ =>
        exact congrArg H1Quotient.mk (DFunLike.ext _ _ fun _ ↦ rfl)
      right_inv := fun q ↦ ?_ }
  induction q using H1Quotient.ind with | h cP =>
  simp only [H1Quotient.map_mk]
  let cL : H1Cocycle Γ L := cP.map SemidirectProduct.rightHom hright
  let _ : MulDistribMulAction Γ (H1Cocycle.TwistedGroup φ cL) :=
    H1Cocycle.instMulDistribMulActionTwistedGroup φ hcompat cL
  let cU : H1Cocycle Γ (H1Cocycle.TwistedGroup φ cL) :=
    ⟨fun γ ↦ ⟨(cP γ).left⟩, fun γ₁ γ₂ ↦ by
      ext; exact congrArg SemidirectProduct.left (cP.map_mul γ₁ γ₂)⟩
  obtain ⟨u, hu⟩ := H1Quotient.mk_eq_one_iff.mp (hU cL cU)
  refine H1Quotient.mk_eq_mk_iff.mpr ⟨SemidirectProduct.inl u.val, fun γ ↦ ?_⟩
  have huγ : (cP γ).left = u.val⁻¹ * φ ((cP γ).right) (γ • u.val) := congrArg (·.val) (hu γ)
  have hinv_inl : (SemidirectProduct.inl (φ := φ) u.val)⁻¹ = SemidirectProduct.inl u.val⁻¹ := by
    ext <;> simp
  have hsmul_inl : γ • SemidirectProduct.inl (φ := φ) u.val =
      SemidirectProduct.inl (γ • u.val) := by ext <;> [rfl; exact smul_one γ]
  rw [hinv_inl, hsmul_inl]
  ext
  · simp only [H1Cocycle.map_apply, SemidirectProduct.rightHom_eq_right, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, mul_one, one_mul]
    exact huγ
  · simp [H1Cocycle.map_apply]

@[simp, grind =] theorem h1SemidirectEquiv_mk (φ : L →* MulAut U)
    (hcompat : ∀ (γ : Γ) (l : L) (u : U), γ • (φ l u) = φ (γ • l) (γ • u))
    (hU : ∀ cL : H1Cocycle Γ L,
      let _ := H1Cocycle.instMulDistribMulActionTwistedGroup φ hcompat cL
      ∀ cU : H1Cocycle Γ (H1Cocycle.TwistedGroup φ cL), H1Quotient.mk cU = 1)
    (cL : H1Cocycle Γ L) :
    h1SemidirectEquiv φ hcompat hU (H1Quotient.mk cL) =
      (let _ := semidirectMulDistribMulAction (Γ := Γ) φ hcompat
       H1Quotient.mk (cL.map SemidirectProduct.inr fun γ _ ↦ by
         ext <;> [exact (smul_one γ).symm; rfl])) := rfl

@[simp, grind =] theorem h1SemidirectEquiv_symm_mk (φ : L →* MulAut U)
    (hcompat : ∀ (γ : Γ) (l : L) (u : U), γ • (φ l u) = φ (γ • l) (γ • u))
    (hU : ∀ cL : H1Cocycle Γ L,
      let _ := H1Cocycle.instMulDistribMulActionTwistedGroup φ hcompat cL
      ∀ cU : H1Cocycle Γ (H1Cocycle.TwistedGroup φ cL), H1Quotient.mk cU = 1)
    (cP : @H1Cocycle Γ (U ⋊[φ] L) _ _ (semidirectMulDistribMulAction (Γ := Γ) φ hcompat)) :
    (h1SemidirectEquiv φ hcompat hU).symm
        (@H1Quotient.mk Γ (U ⋊[φ] L) _ _ (semidirectMulDistribMulAction (Γ := Γ) φ hcompat) cP) =
      (let _ := semidirectMulDistribMulAction (Γ := Γ) φ hcompat
       H1Quotient.mk (cP.map SemidirectProduct.rightHom fun _ _ ↦ rfl)) := rfl

end SemidirectH1Bijection

/-! ### 6. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- For `σ = id` on `Equiv.Perm (Fin 3)`, `1` and `Equiv.swap 0 1` are not conjugate. -/
theorem not_sigmaConjRel_id_perm_fin3_one_swap :
    ¬ SigmaConjRel (Equiv.Perm (Fin 3)) (MonoidHom.id _) 1 (Equiv.swap 0 1) := by
  rintro ⟨g, hg⟩
  have hsign := congrArg Equiv.Perm.sign hg
  simp [sigmaConj] at hsign

instance instNontrivialKottwitzSetPermFin3 :
    Nontrivial (KottwitzSet (Equiv.Perm (Fin 3)) (MonoidHom.id _)) :=
  ⟨⟨KottwitzSet.mk 1, KottwitzSet.mk (Equiv.swap 0 1), fun h ↦
    not_sigmaConjRel_id_perm_fin3_one_swap (KottwitzSet.mk_eq_mk_iff.mp h)⟩⟩

/-- Coordinate-swap Frobenius `(x, y) ↦ (y, x)` on `Multiplicative ℤ × Multiplicative ℤ`. -/
def coordSwapHom :
    (Multiplicative ℤ × Multiplicative ℤ) →* (Multiplicative ℤ × Multiplicative ℤ) where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem coordSwapHom_apply (p : Multiplicative ℤ × Multiplicative ℤ) :
    coordSwapHom p = (p.2, p.1) := rfl

/-- Norm homomorphism `(x, y) ↦ x * y` on `Multiplicative ℤ × Multiplicative ℤ`. -/
def coordNormHom : (Multiplicative ℤ × Multiplicative ℤ) →* Multiplicative ℤ where
  toFun p := p.1 * p.2
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul]; ac_rfl

@[simp, grind =] theorem coordNormHom_apply (p : Multiplicative ℤ × Multiplicative ℤ) :
    coordNormHom p = p.1 * p.2 := rfl

/-- Under `coordSwapHom`, `B(Multiplicative ℤ × Multiplicative ℤ) ≃ ℤ` via `toAdd x + toAdd y`. -/
def kottwitzCoordSwapNormEquiv :
    KottwitzSet (Multiplicative ℤ × Multiplicative ℤ) coordSwapHom ≃ ℤ where
  toFun x := Multiplicative.toAdd
    (KottwitzSet.kottwitzInvariant coordNormHom (fun p ↦ mul_comm p.2 p.1) x)
  invFun n := KottwitzSet.mk (Multiplicative.ofAdd n, 1)
  left_inv x := by
    induction x using KottwitzSet.ind with | h p =>
    refine KottwitzSet.mk_eq_mk_iff.mpr ⟨(1, p.2), Prod.ext ?_ ?_⟩
    · change 1 * Multiplicative.ofAdd (Multiplicative.toAdd (p.1 * p.2)) * p.2⁻¹ = p.1
      rw [one_mul, ofAdd_toAdd, mul_inv_cancel_right]
    · change p.2 * 1 * (1 : Multiplicative ℤ)⁻¹ = p.2; simp
  right_inv n := by change Multiplicative.toAdd (Multiplicative.ofAdd n * 1) = n; simp

@[simp, grind =] theorem kottwitzCoordSwapNormEquiv_mk (a b : ℤ) :
    kottwitzCoordSwapNormEquiv
        (KottwitzSet.mk (Multiplicative.ofAdd a, Multiplicative.ofAdd b)) = a + b := by
  change Multiplicative.toAdd (Multiplicative.ofAdd a * Multiplicative.ofAdd b) = a + b
  rw [← ofAdd_add, toAdd_ofAdd]

instance instNontrivialKottwitzSetCoordSwap :
    Nontrivial (KottwitzSet (Multiplicative ℤ × Multiplicative ℤ) coordSwapHom) :=
  ⟨⟨KottwitzSet.mk (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0),
    KottwitzSet.mk (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), fun h ↦ by
      have hv := congrArg kottwitzCoordSwapNormEquiv h
      rw [kottwitzCoordSwapNormEquiv_mk, kottwitzCoordSwapNormEquiv_mk] at hv
      omega⟩⟩

end Witnesses

end TauCeti
