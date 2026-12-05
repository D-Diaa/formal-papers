module

public import PaperLib.Algebra.Lie.CrossedModule
public import PaperLib.Algebra.Lie.OuterAction

/-!
# Precrossed Modules and Ellis's 2-Crossed Modules of Lie Algebras

This module develops the general theory of **precrossed modules** and **2-crossed modules of Lie
algebras** over an arbitrary commutative ring `R`, following Ellis (1993), Martins–Picken (2011),
and Wang (2014):

1. **Precrossed modules (`LieAlgebra.PrecrossedModule`)**: boundary `bdry : M →ₗ⁅R⁆ L` and
   derivation action `act : L →ₗ⁅R⁆ LieDerivation R M M` with `bdry (act x m) = ⁅x, bdry m⁆`,
   core ideals `rangeIdeal` and `kerIdeal`, and `L`-equivariant **Peiffer bracket**
   `peifferBracket m n := ⁅m, n⁆ - act (bdry m) n` (`peifferBracket_eq_zero_iff`,
   `toCrossedModule`).
2. **Ellis's 2-crossed modules (`LieAlgebra.TwoCrossedModule`)**: length-two complex
   `L →[β] H →[α] G`, derivation actions `actH` and `actL`, and `R`-bilinear **Peiffer lifting**
   `peifferLift : H →ₗ[R] H →ₗ[R] L`, inducing `inducedAct : H →ₗ⁅R⁆ LieDerivation R L L` via
   `inducedActDer T y z := -T.peifferLift (T.β z) y` and `inducedCrossedModule : CrossedModule R L
   H`, alongside `IsCrossedBase` (`isCrossedBase_iff_β_peifferLift_eq_zero`,
   `IsCrossedBase.baseCrossedModule`).
3. **Ideals, morphisms, constructors, and the Heisenberg witness**: central `kerβIdeal` in `L`,
   `rangeαIdeal` in `G`, `TwoCrossedModule.Hom` with `Hom.toInducedCrossedModuleHom`, constructors
   `ofCrossedModule`, `selfId`, `ofAbelianTop`, `ofAbelianMid`, `ofLieAlgebraBase`, `prod`, and
   `heisenbergTwoCrossed R` on `TauCeti.heisenberg R → AbelianLie (R × R) → PUnit`.

## Main declarations

* `LieAlgebra.PrecrossedModule`, `LieAlgebra.CrossedModule.toPrecrossedModule`,
  `LieAlgebra.PrecrossedModule.peifferBracket`,
  `LieAlgebra.PrecrossedModule.peifferBracket_eq_zero_iff`,
  `LieAlgebra.PrecrossedModule.toCrossedModule`.
* `LieAlgebra.TwoCrossedModule`, `LieAlgebra.TwoCrossedModule.α_comp_β`,
  `LieAlgebra.TwoCrossedModule.basePrecrossedModule`, `LieAlgebra.TwoCrossedModule.inducedActDer`,
  `LieAlgebra.TwoCrossedModule.inducedAct`, `LieAlgebra.TwoCrossedModule.inducedCrossedModule`,
  `LieAlgebra.TwoCrossedModule.IsCrossedBase`,
  `LieAlgebra.TwoCrossedModule.isCrossedBase_iff_β_peifferLift_eq_zero`,
  `LieAlgebra.TwoCrossedModule.IsCrossedBase.baseCrossedModule`.
* `LieAlgebra.TwoCrossedModule.kerβIdeal`, `LieAlgebra.TwoCrossedModule.kerβIdeal_le_center`,
  `LieAlgebra.TwoCrossedModule.rangeαIdeal`, `LieAlgebra.TwoCrossedModule.Hom`,
  `LieAlgebra.TwoCrossedModule.Hom.toInducedCrossedModuleHom`.
* `LieAlgebra.TwoCrossedModule.ofCrossedModule`, `LieAlgebra.TwoCrossedModule.selfId`,
  `LieAlgebra.TwoCrossedModule.ofAbelianTop`, `LieAlgebra.TwoCrossedModule.ofAbelianMid`,
  `LieAlgebra.TwoCrossedModule.ofLieAlgebraBase`, `LieAlgebra.TwoCrossedModule.prod`,
  `LieAlgebra.TwoCrossedModule.heisenbergTwoCrossed`,
  `LieAlgebra.TwoCrossedModule.isCrossedBase_heisenbergTwoCrossed`,
  `LieAlgebra.TwoCrossedModule.heisenbergTwoCrossed_peifferLift_ne_zero`.
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. Precrossed modules and the Peiffer bracket -/

/-- A **precrossed module** of `R`-Lie algebras consists of a boundary Lie algebra homomorphism
`bdry : M →ₗ⁅R⁆ L` and a Lie algebra homomorphism `act : L →ₗ⁅R⁆ LieDerivation R M M` satisfying
the equivariance identity `bdry (act x m) = ⁅x, bdry m⁆`. -/
@[ext]
structure PrecrossedModule (R : Type*) [CommRing R] (M L : Type*)
    [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] where
  /-- The boundary Lie algebra homomorphism `∂ : M → L`. -/
  bdry : M →ₗ⁅R⁆ L
  /-- The action of `L` on `M` by Lie derivations. -/
  act : L →ₗ⁅R⁆ LieDerivation R M M
  /-- Equivariance of the boundary homomorphism: `∂(x · m) = [x, ∂(m)]`. -/
  bdry_act : ∀ (x : L) (m : M), bdry (act x m) = ⁅x, bdry m⁆

namespace CrossedModule

section ToPrecrossed
variable {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]

/-- The underlying precrossed module of a crossed module, forgetting the Peiffer identity. -/
def toPrecrossedModule (C : CrossedModule R M L) : PrecrossedModule R M L :=
  ⟨C.bdry, C.act, C.bdry_act⟩

@[simp, grind =] theorem toPrecrossedModule_bdry (C : CrossedModule R M L) :
    C.toPrecrossedModule.bdry = C.bdry := rfl

@[simp, grind =] theorem toPrecrossedModule_act (C : CrossedModule R M L) :
    C.toPrecrossedModule.act = C.act := rfl
end ToPrecrossed

end CrossedModule

namespace PrecrossedModule

attribute [simp, grind =] bdry_act

section Basic
variable {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]
variable (P : PrecrossedModule R M L)

/-- Each `P.act x` acts as a Lie derivation on the bracket of `M`. -/
theorem act_lie (x : L) (m n : M) : P.act x ⁅m, n⁆ = ⁅P.act x m, n⁆ + ⁅m, P.act x n⁆ := by
  rw [LieDerivation.apply_lie_eq_add, add_comm]

/-- The action `P.act` respects the Lie bracket of `L` via the commutator of derivations. -/
theorem act_lie_left (x y : L) (m : M) :
    P.act ⁅x, y⁆ m = P.act x (P.act y m) - P.act y (P.act x m) := by
  rw [LieHom.map_lie, LieDerivation.lie_apply]

/-- The image of `P.bdry` as a Lie ideal of `L`. -/
def rangeIdeal : LieIdeal R L :=
  { (P.bdry : M →ₗ[R] L).range with
    lie_mem := fun {x _} ⟨m, hm⟩ ↦ hm ▸ ⟨P.act x m, P.bdry_act x m⟩ }

@[simp, grind =] theorem mem_rangeIdeal (x : L) : x ∈ P.rangeIdeal ↔ ∃ m : M, P.bdry m = x :=
  Iff.rfl

/-- Every boundary element belongs to `P.rangeIdeal`. -/
theorem bdry_mem_rangeIdeal (m : M) : P.bdry m ∈ P.rangeIdeal := ⟨m, rfl⟩

/-- The boundary homomorphism of a precrossed module is an ideal morphism. -/
theorem bdry_isIdealMorphism : P.bdry.IsIdealMorphism := by
  rw [LieHom.isIdealMorphism_iff]; exact fun x m ↦ ⟨P.act x m, (P.bdry_act x m).symm⟩

/-- `P.rangeIdeal` coincides with `P.bdry.idealRange`. -/
theorem rangeIdeal_eq_idealRange : P.rangeIdeal = P.bdry.idealRange := by
  ext x; rw [mem_rangeIdeal, P.bdry.mem_idealRange_iff P.bdry_isIdealMorphism]

/-- The kernel of `P.bdry` as a Lie ideal of `M`. -/
def kerIdeal : LieIdeal R M := P.bdry.ker

@[simp, grind =] theorem mem_kerIdeal (m : M) : m ∈ P.kerIdeal ↔ P.bdry m = 0 := LieHom.mem_ker

/-- The kernel ideal `P.kerIdeal` is preserved by the derivation action of `L`. -/
theorem act_mem_kerIdeal (x : L) {m : M} (hm : m ∈ P.kerIdeal) : P.act x m ∈ P.kerIdeal := by
  rw [mem_kerIdeal, P.bdry_act, (P.mem_kerIdeal m).mp hm, lie_zero]

/-- The **Peiffer bracket** `⟨m, n⟩_Pf := ⁅m, n⁆ - (∂ m) · n` of a precrossed module. -/
def peifferBracket (m n : M) : M := ⁅m, n⁆ - P.act (P.bdry m) n

/-- Definitional expansion of `PrecrossedModule.peifferBracket`. -/
theorem peifferBracket_def (m n : M) : P.peifferBracket m n = ⁅m, n⁆ - P.act (P.bdry m) n := rfl

@[simp, grind =] theorem peifferBracket_zero_left (n : M) : P.peifferBracket 0 n = 0 := by
  simp [peifferBracket_def]

@[simp, grind =] theorem peifferBracket_zero_right (m : M) : P.peifferBracket m 0 = 0 := by
  simp [peifferBracket_def]

/-- The boundary homomorphism annihilates every Peiffer bracket. -/
@[simp, grind =] theorem bdry_peifferBracket (m n : M) : P.bdry (P.peifferBracket m n) = 0 := by
  rw [peifferBracket_def, map_sub, LieHom.map_lie, P.bdry_act, sub_self]

/-- Every Peiffer bracket lies in `P.kerIdeal`. -/
theorem peifferBracket_mem_kerIdeal (m n : M) : P.peifferBracket m n ∈ P.kerIdeal :=
  (P.mem_kerIdeal _).mpr (P.bdry_peifferBracket m n)

/-- `L`-derivation equivariance of the Peiffer bracket:
`x · ⟨m, n⟩_Pf = ⟨x · m, n⟩_Pf + ⟨m, x · n⟩_Pf`. -/
theorem act_peifferBracket (x : L) (m n : M) :
    P.act x (P.peifferBracket m n) =
      P.peifferBracket (P.act x m) n + P.peifferBracket m (P.act x n) := by
  simp only [peifferBracket_def, map_sub, P.act_lie, P.bdry_act]
  rw [← eq_sub_iff_add_eq.mp (P.act_lie_left x (P.bdry m) n)]; abel

/-- Pointwise characterization: `⟨m, n⟩_Pf = 0` iff `(∂ m) · n = ⁅m, n⁆`. -/
theorem peifferBracket_eq_zero_iff (m n : M) :
    P.peifferBracket m n = 0 ↔ P.act (P.bdry m) n = ⁅m, n⁆ := by
  rw [peifferBracket_def, sub_eq_zero, eq_comm]

/-- Global characterization: all Peiffer brackets vanish iff the Peiffer identity holds. -/
theorem forall_peifferBracket_eq_zero_iff :
    (∀ m n : M, P.peifferBracket m n = 0) ↔ ∀ m n : M, P.act (P.bdry m) n = ⁅m, n⁆ := by
  simp_rw [peifferBracket_eq_zero_iff]

/-- Upgrade a precrossed module whose Peiffer bracket vanishes identically to a `CrossedModule`. -/
def toCrossedModule (h : ∀ m n : M, P.peifferBracket m n = 0) : CrossedModule R M L :=
  ⟨P.bdry, P.act, P.bdry_act, fun m n ↦ (P.peifferBracket_eq_zero_iff m n).mp (h m n)⟩

@[simp, grind =] theorem toCrossedModule_bdry (h : ∀ m n : M, P.peifferBracket m n = 0) :
    (P.toCrossedModule h).bdry = P.bdry := rfl

@[simp, grind =] theorem toCrossedModule_act (h : ∀ m n : M, P.peifferBracket m n = 0) :
    (P.toCrossedModule h).act = P.act := rfl

@[simp, grind =] theorem toCrossedModule_toPrecrossedModule
    (h : ∀ m n : M, P.peifferBracket m n = 0) :
    (P.toCrossedModule h).toPrecrossedModule = P := rfl
end Basic

section Separation
/-- The trivial-boundary, trivial-action precrossed module `0 : M → L` for any `R`-Lie algebras `M`
and `L`. -/
def zeroPrecrossedModule (R M L : Type*) [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] : PrecrossedModule R M L :=
  ⟨0, 0, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem zeroPrecrossedModule_bdry (R M L : Type*) [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] :
    (zeroPrecrossedModule R M L).bdry = 0 := rfl

@[simp, grind =] theorem zeroPrecrossedModule_act (R M L : Type*) [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] :
    (zeroPrecrossedModule R M L).act = 0 := rfl

@[simp, grind =] theorem peifferBracket_zeroPrecrossedModule {R M L : Type*} [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] (m n : M) :
    (zeroPrecrossedModule R M L).peifferBracket m n = ⁅m, n⁆ := by simp [peifferBracket_def]

/-- Over any nontrivial commutative ring `R`, the zero precrossed module on `TauCeti.heisenberg R`
has `⟨x, y⟩_Pf = z ≠ 0`, strictly separating `PrecrossedModule` from `CrossedModule`. -/
theorem peifferBracket_zeroPrecrossedModule_heisenberg_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    (zeroPrecrossedModule R (TauCeti.heisenberg R) PUnit.{1}).peifferBracket
      (TauCeti.heisenbergX R) (TauCeti.heisenbergY R) ≠ 0 := by
  rw [peifferBracket_zeroPrecrossedModule, TauCeti.lie_heisenbergX_heisenbergY]
  exact TauCeti.heisenbergZ_ne_zero
end Separation

end PrecrossedModule

namespace CrossedModule
@[simp, grind =] theorem peifferBracket_toPrecrossedModule
    {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]
    (C : CrossedModule R M L) (m n : M) : C.toPrecrossedModule.peifferBracket m n = 0 :=
  (C.toPrecrossedModule.peifferBracket_eq_zero_iff m n).mpr (C.act_bdry m n)

@[simp, grind =] theorem toPrecrossedModule_toCrossedModule
    {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]
    (C : CrossedModule R M L) :
    C.toPrecrossedModule.toCrossedModule C.peifferBracket_toPrecrossedModule = C := rfl
end CrossedModule

/-! ### 2. Ellis's 2-crossed modules of Lie algebras -/

/-- A **2-crossed module of Lie algebras** over `R` (Ellis 1993) consists of a complex of `R`-Lie
algebra homomorphisms `L →[β] H →[α] G` (`α ∘ β = 0`), derivation actions `actH` of `G` on `H` and
`actL` of `G` on `L` compatible with `α` and `β`, and an `R`-bilinear **Peiffer lifting**
`peifferLift : H →ₗ[R] H →ₗ[R] L` (`(y₁, y₂) ↦ {y₁, y₂}`) satisfying `G`-equivariance and Ellis's
five Peiffer-lifting axioms. -/
@[ext]
structure TwoCrossedModule (R : Type*) [CommRing R] (L H G : Type*)
    [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]
    [LieRing G] [LieAlgebra R G] where
  /-- The top boundary Lie algebra homomorphism `β : L → H`. -/
  β : L →ₗ⁅R⁆ H
  /-- The base boundary Lie algebra homomorphism `α : H → G`. -/
  α : H →ₗ⁅R⁆ G
  /-- The action of `G` on `H` by Lie derivations. -/
  actH : G →ₗ⁅R⁆ LieDerivation R H H
  /-- The action of `G` on `L` by Lie derivations. -/
  actL : G →ₗ⁅R⁆ LieDerivation R L L
  /-- The `R`-bilinear Peiffer lifting `{-,-} : H × H → L`. -/
  peifferLift : H →ₗ[R] H →ₗ[R] L
  /-- Chain-complex condition: `α (β z) = 0`. -/
  α_β : ∀ z : L, α (β z) = 0
  /-- Equivariance of `α` with respect to `actH`: `α (x · y) = ⁅x, α y⁆`. -/
  α_actH : ∀ (x : G) (y : H), α (actH x y) = ⁅x, α y⁆
  /-- Equivariance of `β` with respect to `actL` and `actH`: `β (x · z) = x · (β z)`. -/
  β_actL : ∀ (x : G) (z : L), β (actL x z) = actH x (β z)
  /-- `G`-derivation equivariance of the Peiffer lifting:
  `x · {y₁, y₂} = {x · y₁, y₂} + {y₁, x · y₂}`. -/
  actL_peifferLift : ∀ (x : G) (y₁ y₂ : H),
    actL x (peifferLift y₁ y₂) = peifferLift (actH x y₁) y₂ + peifferLift y₁ (actH x y₂)
  /-- Boundary of the Peiffer lifting: `β {y₁, y₂} = ⁅y₁, y₂⁆ - (α y₁) · y₂`. -/
  β_peifferLift : ∀ y₁ y₂ : H, β (peifferLift y₁ y₂) = ⁅y₁, y₂⁆ - actH (α y₁) y₂
  /-- Peiffer lifting on two boundary elements from `L`: `{β z₁, β z₂} = ⁅z₁, z₂⁆`. -/
  peifferLift_β_β : ∀ z₁ z₂ : L, peifferLift (β z₁) (β z₂) = ⁅z₁, z₂⁆
  /-- Left Lie-bracket expansion of the Peiffer lifting:
  `{⁅y₁, y₂⁆, y₃} = (α y₁) · {y₂, y₃} + {y₁, ⁅y₂, y₃⁆} - (α y₂) · {y₁, y₃} - {y₂, ⁅y₁, y₃⁆}`. -/
  peifferLift_lie_left : ∀ y₁ y₂ y₃ : H,
    peifferLift ⁅y₁, y₂⁆ y₃ =
      actL (α y₁) (peifferLift y₂ y₃) + peifferLift y₁ ⁅y₂, y₃⁆ -
        actL (α y₂) (peifferLift y₁ y₃) - peifferLift y₂ ⁅y₁, y₃⁆
  /-- Right Lie-bracket expansion of the Peiffer lifting:
  `{y₁, ⁅y₂, y₃⁆} = {β {y₁, y₂}, y₃} - {β {y₁, y₃}, y₂}`. -/
  peifferLift_lie_right : ∀ y₁ y₂ y₃ : H,
    peifferLift y₁ ⁅y₂, y₃⁆ =
      peifferLift (β (peifferLift y₁ y₂)) y₃ - peifferLift (β (peifferLift y₁ y₃)) y₂
  /-- Symmetrized Peiffer identity on mixed pairs: `{β z, y} + {y, β z} = -(α y) · z`. -/
  peifferLift_β_add : ∀ (z : L) (y : H),
    peifferLift (β z) y + peifferLift y (β z) = -actL (α y) z

namespace TwoCrossedModule

attribute [simp, grind =] α_β α_actH β_actL peifferLift_β_β

section Basic
variable {R L H G : Type*} [CommRing R]
variable [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H] [LieRing G] [LieAlgebra R G]
variable (T : TwoCrossedModule R L H G)

/-- The composite `α ∘ β : L →ₗ⁅R⁆ G` vanishes identically. -/
@[simp, grind =] theorem α_comp_β : T.α.comp T.β = 0 := by ext z; exact T.α_β z

/-- Each `T.actH x` acts as a Lie derivation on `H`. -/
theorem actH_lie (x : G) (y₁ y₂ : H) :
    T.actH x ⁅y₁, y₂⁆ = ⁅T.actH x y₁, y₂⁆ + ⁅y₁, T.actH x y₂⁆ := by
  rw [LieDerivation.apply_lie_eq_add, add_comm]

/-- The action `T.actH` preserves the Lie bracket of `G`. -/
theorem actH_lie_left (x₁ x₂ : G) (y : H) :
    T.actH ⁅x₁, x₂⁆ y = T.actH x₁ (T.actH x₂ y) - T.actH x₂ (T.actH x₁ y) := by
  rw [LieHom.map_lie, LieDerivation.lie_apply]

/-- Each `T.actL x` acts as a Lie derivation on `L`. -/
theorem actL_lie (x : G) (z₁ z₂ : L) :
    T.actL x ⁅z₁, z₂⁆ = ⁅T.actL x z₁, z₂⁆ + ⁅z₁, T.actL x z₂⁆ := by
  rw [LieDerivation.apply_lie_eq_add, add_comm]

/-- The action `T.actL` preserves the Lie bracket of `G`. -/
theorem actL_lie_left (x₁ x₂ : G) (z : L) :
    T.actL ⁅x₁, x₂⁆ z = T.actL x₁ (T.actL x₂ z) - T.actL x₂ (T.actL x₁ z) := by
  rw [LieHom.map_lie, LieDerivation.lie_apply]

/-- The underlying precrossed module `(H, G; α, actH)` at the base of a 2-crossed module. -/
def basePrecrossedModule : PrecrossedModule R H G := ⟨T.α, T.actH, T.α_actH⟩

@[simp, grind =] theorem basePrecrossedModule_bdry : T.basePrecrossedModule.bdry = T.α := rfl

@[simp, grind =] theorem basePrecrossedModule_act : T.basePrecrossedModule.act = T.actH := rfl

/-- `T.β` maps `{y₁, y₂}` to the Peiffer bracket of `basePrecrossedModule`. -/
theorem β_peifferLift_eq_peifferBracket (y₁ y₂ : H) :
    T.β (T.peifferLift y₁ y₂) = T.basePrecrossedModule.peifferBracket y₁ y₂ :=
  T.β_peifferLift y₁ y₂

/-- When the first argument of `peifferLift` lies in `im(β)`, `β {β z, y} = ⁅β z, y⁆`. -/
theorem β_peifferLift_β_left (z : L) (y : H) : T.β (T.peifferLift (T.β z) y) = ⁅T.β z, y⁆ := by
  rw [T.β_peifferLift, T.α_β, map_zero, LieDerivation.zero_apply, sub_zero]

/-- Skew-symmetry of `peifferLift` when pairing `⁅β z₁, y⁆` with `β z₂`. -/
theorem peifferLift_lie_β_left_β_right (z₁ z₂ : L) (y : H) :
    T.peifferLift ⁅T.β z₁, y⁆ (T.β z₂) = -T.peifferLift (T.β z₂) ⁅T.β z₁, y⁆ := by
  have hadd := T.peifferLift_β_add z₂ ⁅T.β z₁, y⁆
  rw [LieHom.map_lie, T.α_β, zero_lie, map_zero, LieDerivation.zero_apply, neg_zero] at hadd
  exact eq_neg_of_add_eq_zero_right hadd

/-! ### 3. Ellis's induced crossed module `(L, H; β, inducedAct)` and `IsCrossedBase` -/

/-- For each `y : H`, the map `z ↦ -{β z, y}` is a Lie derivation of `L`. -/
def inducedActDer (y : H) : LieDerivation R L L where
  toLinearMap := -(T.peifferLift.flip y ∘ₗ T.β.toLinearMap)
  leibniz' z₁ z₂ := by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LieHom.coe_toLinearMap]
    have hleft := T.peifferLift_lie_left (T.β z₁) (T.β z₂) y
    simp only [T.α_β, map_zero, LieDerivation.zero_apply, zero_add, sub_zero] at hleft
    have hterm1 : ⁅z₁, -T.peifferLift (T.β z₂) y⁆ = -T.peifferLift (T.β z₁) ⁅T.β z₂, y⁆ := by
      rw [lie_neg, ← T.peifferLift_β_β, T.β_peifferLift_β_left]
    have hterm2 : ⁅z₂, -T.peifferLift (T.β z₁) y⁆ = -T.peifferLift (T.β z₂) ⁅T.β z₁, y⁆ := by
      rw [lie_neg, ← T.peifferLift_β_β, T.β_peifferLift_β_left]
    rw [LieHom.map_lie, hleft, hterm1, hterm2]; abel

/-- Definitional characterization of `inducedActDer`. -/
theorem inducedActDer_def (y : H) (z : L) : T.inducedActDer y z = -T.peifferLift (T.β z) y := rfl

@[simp, grind =] theorem inducedActDer_apply (y : H) (z : L) :
    T.inducedActDer y z = -T.peifferLift (T.β z) y := rfl

/-- Ellis's induced Lie derivation action `H →ₗ⁅R⁆ LieDerivation R L L` given by
`y ↦ (z ↦ -{β z, y})`. -/
def inducedAct : H →ₗ⁅R⁆ LieDerivation R L L where
  toFun := T.inducedActDer
  map_add' y₁ y₂ := by
    ext z; simp only [inducedActDer_apply, LieDerivation.add_apply, map_add, neg_add]
  map_smul' c y := by
    ext z
    simp only [inducedActDer_apply, RingHom.id_apply, LieDerivation.smul_apply, map_smul, smul_neg]
  map_lie' {y₁ y₂} := by
    ext z; rw [LieDerivation.commutator_apply]
    simp only [inducedActDer_apply, map_neg, neg_neg]
    rw [T.peifferLift_lie_right (T.β z) y₁ y₂]; abel

/-- Definitional identity `T.inducedAct y = T.inducedActDer y`. -/
theorem inducedAct_def (y : H) : T.inducedAct y = T.inducedActDer y := rfl

/-- Evaluation formula `T.inducedAct y z = -T.peifferLift (T.β z) y`. -/
theorem inducedAct_apply (y : H) (z : L) : T.inducedAct y z = -T.peifferLift (T.β z) y := rfl

/-- Expressing `{β z, y}` in terms of `T.inducedAct`. -/
theorem peifferLift_β_left (z : L) (y : H) : T.peifferLift (T.β z) y = -T.inducedAct y z := by
  rw [inducedAct_apply, neg_neg]

/-- Expressing `{y, β z}` in terms of `T.inducedAct` and `T.actL`. -/
theorem peifferLift_β_right (y : H) (z : L) :
    T.peifferLift y (T.β z) = T.inducedAct y z - T.actL (T.α y) z := by
  have h := T.peifferLift_β_add z y; rw [T.peifferLift_β_left] at h
  calc T.peifferLift y (T.β z)
      = -T.inducedAct y z + T.peifferLift y (T.β z) + T.inducedAct y z := by abel
    _ = T.inducedAct y z - T.actL (T.α y) z := by rw [h]; abel

/-- Equivariance of `T.β` for the induced action of `H` on `L`: `β (y ·_ind z) = ⁅y, β z⁆`. -/
@[simp, grind =] theorem β_inducedAct (y : H) (z : L) : T.β (T.inducedAct y z) = ⁅y, T.β z⁆ := by
  rw [inducedAct_apply, map_neg, T.β_peifferLift_β_left, lie_skew]

/-- Peiffer identity for the induced action of `H` on `L`: `(β z₁) ·_ind z₂ = ⁅z₁, z₂⁆`. -/
@[simp, grind =] theorem inducedAct_β (z₁ z₂ : L) : T.inducedAct (T.β z₁) z₂ = ⁅z₁, z₂⁆ := by
  rw [inducedAct_apply, T.peifferLift_β_β, lie_skew]

/-- `G`-derivation compatibility between `actL`, `actH`, and `inducedAct`:
`x · (y ·_ind z) = (x · y) ·_ind z + y ·_ind (x · z)`. -/
theorem actL_inducedAct (x : G) (y : H) (z : L) :
    T.actL x (T.inducedAct y z) =
      T.inducedAct (T.actH x y) z + T.inducedAct y (T.actL x z) := by
  simp only [inducedAct_apply, map_neg, T.actL_peifferLift, T.β_actL]; abel

/-- **Ellis's induced crossed module** `(L, H; β, inducedAct)` associated to `T`. -/
def inducedCrossedModule : CrossedModule R L H :=
  ⟨T.β, T.inducedAct, T.β_inducedAct, T.inducedAct_β⟩

@[simp, grind =] theorem inducedCrossedModule_bdry : T.inducedCrossedModule.bdry = T.β := rfl

@[simp, grind =] theorem inducedCrossedModule_act : T.inducedCrossedModule.act = T.inducedAct := rfl

/-- Predicate stating that `(H, G; α, actH)` satisfies `(α y₁) · y₂ = ⁅y₁, y₂⁆`. -/
def IsCrossedBase : Prop := ∀ y₁ y₂ : H, T.actH (T.α y₁) y₂ = ⁅y₁, y₂⁆

/-- Definitional unfolding of `IsCrossedBase`. -/
theorem isCrossedBase_def : T.IsCrossedBase ↔ ∀ y₁ y₂ : H, T.actH (T.α y₁) y₂ = ⁅y₁, y₂⁆ :=
  Iff.rfl

/-- Characterization of `IsCrossedBase`: `(H, G; α, actH)` is crossed iff `β {y₁, y₂} = 0`. -/
theorem isCrossedBase_iff_β_peifferLift_eq_zero :
    T.IsCrossedBase ↔ ∀ y₁ y₂ : H, T.β (T.peifferLift y₁ y₂) = 0 := by
  simp_rw [isCrossedBase_def, T.β_peifferLift, sub_eq_zero, eq_comm]

/-- `T.IsCrossedBase` holds iff the Peiffer bracket of `T.basePrecrossedModule` vanishes. -/
theorem isCrossedBase_iff_peifferBracket_eq_zero :
    T.IsCrossedBase ↔ ∀ y₁ y₂ : H, T.basePrecrossedModule.peifferBracket y₁ y₂ = 0 :=
  T.basePrecrossedModule.forall_peifferBracket_eq_zero_iff.symm

/-- Upgrade the base `(H, G; α, actH)` under `IsCrossedBase` to a `CrossedModule R H G`. -/
def IsCrossedBase.baseCrossedModule {T : TwoCrossedModule R L H G} (h : T.IsCrossedBase) :
    CrossedModule R H G := ⟨T.α, T.actH, T.α_actH, h⟩

@[simp, grind =] theorem IsCrossedBase.baseCrossedModule_bdry
    {T : TwoCrossedModule R L H G} (h : T.IsCrossedBase) : h.baseCrossedModule.bdry = T.α := rfl

@[simp, grind =] theorem IsCrossedBase.baseCrossedModule_act
    {T : TwoCrossedModule R L H G} (h : T.IsCrossedBase) : h.baseCrossedModule.act = T.actH := rfl

@[simp, grind =] theorem IsCrossedBase.baseCrossedModule_toPrecrossedModule
    {T : TwoCrossedModule R L H G} (h : T.IsCrossedBase) :
    h.baseCrossedModule.toPrecrossedModule = T.basePrecrossedModule := rfl

/-! ### 4. Structural ideals and abelianity consequences -/

/-- The kernel of `T.β` as a Lie ideal of `L`. -/
def kerβIdeal : LieIdeal R L := T.β.ker

/-- Definitional identity `T.kerβIdeal = T.β.ker`. -/
theorem kerβIdeal_def : T.kerβIdeal = T.β.ker := rfl

@[simp, grind =] theorem mem_kerβIdeal (z : L) : z ∈ T.kerβIdeal ↔ T.β z = 0 := LieHom.mem_ker

/-- `T.kerβIdeal` coincides with `T.inducedCrossedModule.kerIdeal`. -/
theorem kerβIdeal_eq_inducedCrossedModule_kerIdeal :
    T.kerβIdeal = T.inducedCrossedModule.kerIdeal := rfl

/-- Elements of `T.kerβIdeal` commute on the left with all of `L`. -/
theorem lie_eq_zero_of_mem_kerβIdeal {z : L} (hz : z ∈ T.kerβIdeal) (z' : L) : ⁅z, z'⁆ = 0 :=
  T.inducedCrossedModule.lie_eq_zero_of_mem_kerIdeal hz z'

/-- Elements of `T.kerβIdeal` commute on the right with all of `L`. -/
theorem lie_eq_zero_of_mem_kerβIdeal_right (z : L) {z' : L} (hz' : z' ∈ T.kerβIdeal) :
    ⁅z, z'⁆ = 0 := T.inducedCrossedModule.lie_eq_zero_of_mem_kerIdeal_right z hz'

/-- The kernel ideal `ker β` of a 2-crossed module is central in `L`. -/
theorem kerβIdeal_le_center : T.kerβIdeal ≤ LieAlgebra.center R L :=
  T.inducedCrossedModule.kerIdeal_le_center

/-- `T.kerβIdeal` is an abelian Lie algebra. -/
instance instIsLieAbelianKerβIdeal : IsLieAbelian T.kerβIdeal :=
  LieAlgebra.abelian_of_le_center R L T.kerβIdeal T.kerβIdeal_le_center

/-- The derivation action `T.actL` of `G` preserves `T.kerβIdeal`. -/
theorem actL_mem_kerβIdeal (x : G) {z : L} (hz : z ∈ T.kerβIdeal) : T.actL x z ∈ T.kerβIdeal := by
  rw [mem_kerβIdeal, T.β_actL, (T.mem_kerβIdeal z).mp hz, map_zero]

/-- The induced action `T.inducedAct` of `H` annihilates `T.kerβIdeal`. -/
theorem inducedAct_eq_zero_of_mem_kerβIdeal (y : H) {z : L} (hz : z ∈ T.kerβIdeal) :
    T.inducedAct y z = 0 := by
  rw [inducedAct_apply, (T.mem_kerβIdeal z).mp hz, map_zero, LinearMap.zero_apply, neg_zero]

/-- Under `T.IsCrossedBase`, all values of `T.peifferLift` lie in `T.kerβIdeal`. -/
theorem peifferLift_mem_kerβIdeal_of_isCrossedBase (h : T.IsCrossedBase) (y₁ y₂ : H) :
    T.peifferLift y₁ y₂ ∈ T.kerβIdeal :=
  (T.mem_kerβIdeal _).mpr ((T.isCrossedBase_iff_β_peifferLift_eq_zero.mp h) y₁ y₂)

/-- The image of `T.α` as a Lie ideal of `G`. -/
def rangeαIdeal : LieIdeal R G := T.basePrecrossedModule.rangeIdeal

@[simp, grind =] theorem mem_rangeαIdeal (x : G) : x ∈ T.rangeαIdeal ↔ ∃ y : H, T.α y = x := Iff.rfl

/-- Every element in the image of `T.α` belongs to `T.rangeαIdeal`. -/
theorem α_mem_rangeαIdeal (y : H) : T.α y ∈ T.rangeαIdeal := ⟨y, rfl⟩

/-- The base boundary homomorphism `T.α` is an ideal morphism. -/
theorem α_isIdealMorphism : T.α.IsIdealMorphism := T.basePrecrossedModule.bdry_isIdealMorphism

/-- `T.rangeαIdeal` agrees with `T.α.idealRange`. -/
theorem rangeαIdeal_eq_idealRange : T.rangeαIdeal = T.α.idealRange :=
  T.basePrecrossedModule.rangeIdeal_eq_idealRange

/-- If `T.β = 0`, then `L` is necessarily an abelian Lie algebra. -/
theorem isLieAbelian_of_β_eq_zero (hβ : T.β = 0) : IsLieAbelian L :=
  ⟨fun z₁ z₂ ↦ by rw [← T.peifferLift_β_β, hβ, zero_apply, map_zero, LinearMap.zero_apply]⟩

/-- If both `T.β = 0` and `T.α = 0`, then `H` is necessarily an abelian Lie algebra. -/
theorem isLieAbelian_of_β_eq_zero_of_α_eq_zero (hβ : T.β = 0) (hα : T.α = 0) : IsLieAbelian H :=
  ⟨fun y₁ y₂ ↦ by
    have h := T.β_peifferLift y₁ y₂
    rw [hβ, hα, zero_apply, zero_apply, map_zero, LieDerivation.zero_apply, sub_zero] at h
    exact h.symm⟩
end Basic

/-! ### 5. Morphisms of 2-crossed modules -/

section Morphisms
variable {R : Type*} [CommRing R]
variable {L₁ H₁ G₁ L₂ H₂ G₂ L₃ H₃ G₃ L₄ H₄ G₄ : Type*}
variable [LieRing L₁] [LieAlgebra R L₁] [LieRing H₁] [LieAlgebra R H₁]
  [LieRing G₁] [LieAlgebra R G₁]
variable [LieRing L₂] [LieAlgebra R L₂] [LieRing H₂] [LieAlgebra R H₂]
  [LieRing G₂] [LieAlgebra R G₂]
variable [LieRing L₃] [LieAlgebra R L₃] [LieRing H₃] [LieAlgebra R H₃]
  [LieRing G₃] [LieAlgebra R G₃]
variable [LieRing L₄] [LieAlgebra R L₄] [LieRing H₄] [LieAlgebra R H₄]
  [LieRing G₄] [LieAlgebra R G₄]

/-- A morphism of 2-crossed modules `T₁ → T₂` consists of Lie algebra homomorphisms
`(toFunL, toFunH, toFunG)` commuting with `β`, `α`, `actH`, `actL`, and `peifferLift`. -/
@[ext]
structure Hom (T₁ : TwoCrossedModule R L₁ H₁ G₁) (T₂ : TwoCrossedModule R L₂ H₂ G₂) where
  /-- The Lie algebra homomorphism on top Lie algebras `L₁ → L₂`. -/
  toFunL : L₁ →ₗ⁅R⁆ L₂
  /-- The Lie algebra homomorphism on middle Lie algebras `H₁ → H₂`. -/
  toFunH : H₁ →ₗ⁅R⁆ H₂
  /-- The Lie algebra homomorphism on base Lie algebras `G₁ → G₂`. -/
  toFunG : G₁ →ₗ⁅R⁆ G₂
  /-- Compatibility with `β`: `β₂ (f_L z) = f_H (β₁ z)`. -/
  comm_β : ∀ z : L₁, T₂.β (toFunL z) = toFunH (T₁.β z)
  /-- Compatibility with `α`: `α₂ (f_H y) = f_G (α₁ y)`. -/
  comm_α : ∀ y : H₁, T₂.α (toFunH y) = toFunG (T₁.α y)
  /-- Equivariance for `actH`: `f_H (x · y) = (f_G x) · (f_H y)`. -/
  comm_actH : ∀ (x : G₁) (y : H₁), toFunH (T₁.actH x y) = T₂.actH (toFunG x) (toFunH y)
  /-- Equivariance for `actL`: `f_L (x · z) = (f_G x) · (f_L z)`. -/
  comm_actL : ∀ (x : G₁) (z : L₁), toFunL (T₁.actL x z) = T₂.actL (toFunG x) (toFunL z)
  /-- Compatibility with the Peiffer lifting: `f_L {y₁, y₂}₁ = {f_H y₁, f_H y₂}₂`. -/
  comm_peifferLift : ∀ y₁ y₂ : H₁,
    toFunL (T₁.peifferLift y₁ y₂) = T₂.peifferLift (toFunH y₁) (toFunH y₂)

namespace Hom
variable {T₁ : TwoCrossedModule R L₁ H₁ G₁} {T₂ : TwoCrossedModule R L₂ H₂ G₂}
variable {T₃ : TwoCrossedModule R L₃ H₃ G₃} {T₄ : TwoCrossedModule R L₄ H₄ G₄}

/-- The identity morphism on a 2-crossed module. -/
def id (T : TwoCrossedModule R L₁ H₁ G₁) : Hom T T :=
  ⟨LieHom.id, LieHom.id, LieHom.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

@[simp, grind =] theorem id_toFunL (T : TwoCrossedModule R L₁ H₁ G₁) :
    (id T).toFunL = LieHom.id := rfl

@[simp, grind =] theorem id_toFunH (T : TwoCrossedModule R L₁ H₁ G₁) :
    (id T).toFunH = LieHom.id := rfl

@[simp, grind =] theorem id_toFunG (T : TwoCrossedModule R L₁ H₁ G₁) :
    (id T).toFunG = LieHom.id := rfl

/-- Composition of morphisms of 2-crossed modules. -/
def comp (g : Hom T₂ T₃) (f : Hom T₁ T₂) : Hom T₁ T₃ where
  toFunL := g.toFunL.comp f.toFunL; toFunH := g.toFunH.comp f.toFunH
  toFunG := g.toFunG.comp f.toFunG
  comm_β z := by simp only [LieHom.comp_apply, g.comm_β, f.comm_β]
  comm_α y := by simp only [LieHom.comp_apply, g.comm_α, f.comm_α]
  comm_actH x y := by simp only [LieHom.comp_apply, f.comm_actH, g.comm_actH]
  comm_actL x z := by simp only [LieHom.comp_apply, f.comm_actL, g.comm_actL]
  comm_peifferLift y₁ y₂ := by simp only [LieHom.comp_apply, f.comm_peifferLift, g.comm_peifferLift]

@[simp, grind =] theorem comp_toFunL (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (g.comp f).toFunL = g.toFunL.comp f.toFunL := rfl

@[simp, grind =] theorem comp_toFunH (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (g.comp f).toFunH = g.toFunH.comp f.toFunH := rfl

@[simp, grind =] theorem comp_toFunG (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (g.comp f).toFunG = g.toFunG.comp f.toFunG := rfl

@[simp, grind =] theorem id_comp (f : Hom T₁ T₂) : (id T₂).comp f = f := by ext <;> rfl

@[simp, grind =] theorem comp_id (f : Hom T₁ T₂) : f.comp (id T₁) = f := by ext <;> rfl

@[simp, grind =] theorem comp_assoc (h : Hom T₃ T₄) (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext <;> rfl

/-- A morphism of 2-crossed modules intertwines the induced `H`-actions on `L`. -/
theorem comm_inducedAct (f : Hom T₁ T₂) (y : H₁) (z : L₁) :
    f.toFunL (T₁.inducedAct y z) = T₂.inducedAct (f.toFunH y) (f.toFunL z) := by
  simp only [inducedAct_apply, map_neg, f.comm_peifferLift, f.comm_β]

/-- Functoriality of Ellis's induced crossed module on morphisms of 2-crossed modules. -/
def toInducedCrossedModuleHom (f : Hom T₁ T₂) :
    CrossedModule.Hom T₁.inducedCrossedModule T₂.inducedCrossedModule :=
  ⟨f.toFunL, f.toFunH, f.comm_β, f.comm_inducedAct⟩

@[simp, grind =] theorem toInducedCrossedModuleHom_toFunM (f : Hom T₁ T₂) :
    f.toInducedCrossedModuleHom.toFunM = f.toFunL := rfl

@[simp, grind =] theorem toInducedCrossedModuleHom_toFunL (f : Hom T₁ T₂) :
    f.toInducedCrossedModuleHom.toFunL = f.toFunH := rfl

@[simp, grind =] theorem toInducedCrossedModuleHom_id (T : TwoCrossedModule R L₁ H₁ G₁) :
    (id T).toInducedCrossedModuleHom = CrossedModule.Hom.id T.inducedCrossedModule := by
  ext <;> rfl

@[simp, grind =] theorem toInducedCrossedModuleHom_comp (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (g.comp f).toInducedCrossedModuleHom =
      g.toInducedCrossedModuleHom.comp f.toInducedCrossedModuleHom := by ext <;> rfl

/-- A morphism of 2-crossed modules carries `kerβIdeal` into `kerβIdeal`. -/
theorem toFunL_mem_kerβIdeal (f : Hom T₁ T₂) {z : L₁} (hz : z ∈ T₁.kerβIdeal) :
    f.toFunL z ∈ T₂.kerβIdeal := f.toInducedCrossedModuleHom.toFunM_mem_kerIdeal hz

/-- A morphism of 2-crossed modules carries `rangeαIdeal` into `rangeαIdeal`. -/
theorem toFunG_mem_rangeαIdeal (f : Hom T₁ T₂) {x : G₁} (hx : x ∈ T₁.rangeαIdeal) :
    f.toFunG x ∈ T₂.rangeαIdeal := by
  rcases (T₁.mem_rangeαIdeal x).mp hx with ⟨y, rfl⟩; exact ⟨f.toFunH y, f.comm_α y⟩
end Hom
end Morphisms

/-! ### 6. Canonical constructors and the Heisenberg 2-crossed module -/

section Constructors
section OfCrossedModule
variable {R H G : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing G] [LieAlgebra R G]

/-- Every crossed module `C : CrossedModule R H G` embeds as a 2-crossed module
`0 → H →[C.bdry] G` with trivial top Lie algebra `PUnit` and zero Peiffer lifting. -/
def ofCrossedModule (C : CrossedModule R H G) : TwoCrossedModule R PUnit.{1} H G where
  β := 0; α := C.bdry; actH := C.act; actL := 0; peifferLift := 0
  α_actH := C.bdry_act; peifferLift_β_β _ _ := rfl
  α_β _ := by simp
  β_actL _ _ := by simp
  actL_peifferLift _ _ _ := by simp
  β_peifferLift y₁ y₂ := by simp [C.act_bdry]
  peifferLift_lie_left _ _ _ := by simp
  peifferLift_lie_right _ _ _ := by simp
  peifferLift_β_add _ _ := by simp

@[simp, grind =] theorem ofCrossedModule_β (C : CrossedModule R H G) :
    (ofCrossedModule C).β = 0 := rfl

@[simp, grind =] theorem ofCrossedModule_α (C : CrossedModule R H G) :
    (ofCrossedModule C).α = C.bdry := rfl

@[simp, grind =] theorem ofCrossedModule_actH (C : CrossedModule R H G) :
    (ofCrossedModule C).actH = C.act := rfl

@[simp, grind =] theorem ofCrossedModule_actL (C : CrossedModule R H G) :
    (ofCrossedModule C).actL = 0 := rfl

@[simp, grind =] theorem ofCrossedModule_peifferLift (C : CrossedModule R H G) :
    (ofCrossedModule C).peifferLift = 0 := rfl

/-- `ofCrossedModule C` always satisfies `IsCrossedBase`. -/
theorem isCrossedBase_ofCrossedModule (C : CrossedModule R H G) :
    (ofCrossedModule C).IsCrossedBase := C.act_bdry

@[simp, grind =] theorem baseCrossedModule_ofCrossedModule (C : CrossedModule R H G) :
    (isCrossedBase_ofCrossedModule C).baseCrossedModule = C := rfl
end OfCrossedModule

section SelfId
variable (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G]

/-- The **identity-top 2-crossed module** `G →[id] G →[0] G` associated to any `R`-Lie algebra `G`,
with adjoint actions `actH = ad`, `actL = ad` and `{y₁, y₂} = ⁅y₁, y₂⁆`. -/
def selfId : TwoCrossedModule R G G G where
  β := LieHom.id; α := 0
  actH := LieDerivation.ad R G; actL := LieDerivation.ad R G
  peifferLift := LieModule.toEnd R G G
  α_β _ := rfl; β_actL _ _ := rfl; peifferLift_β_β _ _ := rfl
  α_actH _ _ := by simp
  actL_peifferLift x y₁ y₂ := by
    simp only [LieDerivation.ad_apply_apply, LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply]
    exact leibniz_lie x y₁ y₂
  β_peifferLift y₁ y₂ := by simp
  peifferLift_lie_left y₁ y₂ y₃ := by
    change ⁅⁅y₁, y₂⁆, y₃⁆ =
      (LieDerivation.ad R G ((0 : G →ₗ⁅R⁆ G) y₁)) ⁅y₂, y₃⁆ + ⁅y₁, ⁅y₂, y₃⁆⁆ -
        (LieDerivation.ad R G ((0 : G →ₗ⁅R⁆ G) y₂)) ⁅y₁, y₃⁆ - ⁅y₂, ⁅y₁, y₃⁆⁆
    simp only [zero_apply, map_zero, LieDerivation.zero_apply, zero_add, sub_zero]
    rw [leibniz_lie y₁ y₂ y₃]; abel
  peifferLift_lie_right y₁ y₂ y₃ := by
    change ⁅y₁, ⁅y₂, y₃⁆⁆ = ⁅⁅y₁, y₂⁆, y₃⁆ - ⁅⁅y₁, y₃⁆, y₂⁆
    rw [leibniz_lie y₁ y₂ y₃, ← lie_skew y₂ ⁅y₁, y₃⁆]; abel
  peifferLift_β_add z y := by
    change ⁅z, y⁆ + ⁅y, z⁆ = -(LieDerivation.ad R G ((0 : G →ₗ⁅R⁆ G) y) z)
    simp only [zero_apply, map_zero, LieDerivation.zero_apply, neg_zero]
    rw [← lie_skew z y]; abel

@[simp, grind =] theorem selfId_β : (selfId R G).β = LieHom.id := rfl

@[simp, grind =] theorem selfId_α : (selfId R G).α = 0 := rfl

@[simp, grind =] theorem selfId_actH : (selfId R G).actH = LieDerivation.ad R G := rfl

@[simp, grind =] theorem selfId_actL : (selfId R G).actL = LieDerivation.ad R G := rfl

/-- The Peiffer lifting of `selfId R G` as a bilinear map is `LieModule.toEnd R G G`. -/
@[grind =] theorem selfId_peifferLift : (selfId R G).peifferLift = LieModule.toEnd R G G :=
  rfl

@[simp, grind =] theorem selfId_peifferLift_apply (y₁ y₂ : G) :
    (selfId R G).peifferLift y₁ y₂ = ⁅y₁, y₂⁆ := rfl

@[simp, grind =] theorem selfId_inducedAct :
    inducedAct (selfId R G) = LieDerivation.ad R G := by
  ext y z
  rw [inducedAct_apply, selfId_β, LieHom.id_apply, selfId_peifferLift_apply,
    LieDerivation.ad_apply_apply]
  exact lie_skew y z

/-- `selfId R G` satisfies `IsCrossedBase` if and only if `G` is abelian. -/
theorem isCrossedBase_selfId_iff : (selfId R G).IsCrossedBase ↔ IsLieAbelian G := by
  rw [isCrossedBase_def]
  refine ⟨fun h ↦ ⟨fun y₁ y₂ ↦ ?_⟩, fun h y₁ y₂ ↦ by simp [trivial_lie_zero G G]⟩
  simpa using (h y₁ y₂).symm

/-- Over any nontrivial commutative ring `R`, `selfId R (TauCeti.heisenberg R)` does not satisfy
`IsCrossedBase`. -/
theorem not_isCrossedBase_selfId_heisenberg [Nontrivial R] :
    ¬ (selfId R (TauCeti.heisenberg R)).IsCrossedBase := by
  rw [isCrossedBase_selfId_iff]; exact TauCeti.not_isLieAbelian_heisenberg (R := R)
end SelfId

section DegreeConcentrated
section Top
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [IsLieAbelian L]

/-- Degree-`2` concentrated 2-crossed module `L → 0 → 0` for an abelian `R`-Lie algebra `L`. -/
def ofAbelianTop : TwoCrossedModule R L PUnit.{1} PUnit.{1} where
  β := 0; α := 0; actH := 0; actL := 0; peifferLift := 0
  α_β _ := rfl; α_actH _ _ := rfl; β_actL _ _ := rfl; β_peifferLift _ _ := rfl
  actL_peifferLift _ _ _ := by simp
  peifferLift_β_β _ _ := by simp [trivial_lie_zero L L]
  peifferLift_lie_left _ _ _ := by simp
  peifferLift_lie_right _ _ _ := by simp
  peifferLift_β_add _ _ := by simp

@[simp, grind =] theorem ofAbelianTop_β : (ofAbelianTop R L).β = 0 := rfl

@[simp, grind =] theorem ofAbelianTop_α : (ofAbelianTop R L).α = 0 := rfl

@[simp, grind =] theorem ofAbelianTop_actH : (ofAbelianTop R L).actH = 0 := rfl

@[simp, grind =] theorem ofAbelianTop_actL : (ofAbelianTop R L).actL = 0 := rfl

@[simp, grind =] theorem ofAbelianTop_peifferLift : (ofAbelianTop R L).peifferLift = 0 := rfl

/-- `ofAbelianTop R L` satisfies `IsCrossedBase`. -/
theorem isCrossedBase_ofAbelianTop : (ofAbelianTop R L).IsCrossedBase := fun _ _ ↦ rfl
end Top

section Mid
variable (R H : Type*) [CommRing R] [LieRing H] [LieAlgebra R H] [IsLieAbelian H]

/-- Degree-`1` concentrated 2-crossed module `0 → H → 0` for an abelian `R`-Lie algebra `H`. -/
def ofAbelianMid : TwoCrossedModule R PUnit.{1} H PUnit.{1} :=
  ofCrossedModule (CrossedModule.ofZero (L := PUnit.{1}) 0)

@[simp, grind =] theorem ofAbelianMid_β : (ofAbelianMid R H).β = 0 := rfl

@[simp, grind =] theorem ofAbelianMid_α : (ofAbelianMid R H).α = 0 := rfl

@[simp, grind =] theorem ofAbelianMid_actH : (ofAbelianMid R H).actH = 0 := rfl

@[simp, grind =] theorem ofAbelianMid_actL : (ofAbelianMid R H).actL = 0 := rfl

@[simp, grind =] theorem ofAbelianMid_peifferLift : (ofAbelianMid R H).peifferLift = 0 := rfl

/-- `ofAbelianMid R H` satisfies `IsCrossedBase`. -/
theorem isCrossedBase_ofAbelianMid : (ofAbelianMid R H).IsCrossedBase :=
  isCrossedBase_ofCrossedModule _
end Mid

section Base
variable (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G]

/-- Degree-`0` concentrated 2-crossed module `0 → 0 → G` for any `R`-Lie algebra `G`. -/
def ofLieAlgebraBase : TwoCrossedModule R PUnit.{1} PUnit.{1} G :=
  ofCrossedModule (CrossedModule.ofLieAlgebra R G)

@[simp, grind =] theorem ofLieAlgebraBase_β : (ofLieAlgebraBase R G).β = 0 := rfl

@[simp, grind =] theorem ofLieAlgebraBase_α : (ofLieAlgebraBase R G).α = 0 := rfl

@[simp, grind =] theorem ofLieAlgebraBase_actH : (ofLieAlgebraBase R G).actH = 0 := rfl

@[simp, grind =] theorem ofLieAlgebraBase_actL : (ofLieAlgebraBase R G).actL = 0 := rfl

@[simp, grind =] theorem ofLieAlgebraBase_peifferLift :
    (ofLieAlgebraBase R G).peifferLift = 0 := rfl

/-- `ofLieAlgebraBase R G` satisfies `IsCrossedBase`. -/
theorem isCrossedBase_ofLieAlgebraBase : (ofLieAlgebraBase R G).IsCrossedBase :=
  isCrossedBase_ofCrossedModule _
end Base
end DegreeConcentrated

section Prod
/-- Product of two Lie derivation actions `(φ₁, φ₂)` on `M₁ × M₂`. -/
def prodDerivationAction {R A₁ M₁ A₂ M₂ : Type*} [CommRing R]
    [LieRing A₁] [LieAlgebra R A₁] [LieRing M₁] [LieAlgebra R M₁]
    [LieRing A₂] [LieAlgebra R A₂] [LieRing M₂] [LieAlgebra R M₂]
    (φ₁ : A₁ →ₗ⁅R⁆ LieDerivation R M₁ M₁) (φ₂ : A₂ →ₗ⁅R⁆ LieDerivation R M₂ M₂) :
    A₁ × A₂ →ₗ⁅R⁆ LieDerivation R (M₁ × M₂) (M₁ × M₂) where
  toFun a :=
    { toLinearMap := (φ₁ a.1).toLinearMap.prodMap (φ₂ a.2).toLinearMap
      leibniz' m n := by ext <;> simp [LieDerivation.apply_lie_eq_sub] }
  map_add' a b := by ext m <;> simp
  map_smul' c a := by ext m <;> simp
  map_lie' {a b} := by
    ext m
    · change φ₁ ⁅a.1, b.1⁆ m.1 = φ₁ a.1 (φ₁ b.1 m.1) - φ₁ b.1 (φ₁ a.1 m.1)
      rw [LieHom.map_lie, LieDerivation.lie_apply]
    · change φ₂ ⁅a.2, b.2⁆ m.2 = φ₂ a.2 (φ₂ b.2 m.2) - φ₂ b.2 (φ₂ a.2 m.2)
      rw [LieHom.map_lie, LieDerivation.lie_apply]

@[simp, grind =] theorem prodDerivationAction_apply {R A₁ M₁ A₂ M₂ : Type*} [CommRing R]
    [LieRing A₁] [LieAlgebra R A₁] [LieRing M₁] [LieAlgebra R M₁]
    [LieRing A₂] [LieAlgebra R A₂] [LieRing M₂] [LieAlgebra R M₂]
    (φ₁ : A₁ →ₗ⁅R⁆ LieDerivation R M₁ M₁) (φ₂ : A₂ →ₗ⁅R⁆ LieDerivation R M₂ M₂)
    (a : A₁ × A₂) (m : M₁ × M₂) : prodDerivationAction φ₁ φ₂ a m = (φ₁ a.1 m.1, φ₂ a.2 m.2) := rfl

variable {R L₁ H₁ G₁ L₂ H₂ G₂ : Type*} [CommRing R]
variable [LieRing L₁] [LieAlgebra R L₁] [LieRing H₁] [LieAlgebra R H₁]
  [LieRing G₁] [LieAlgebra R G₁]
variable [LieRing L₂] [LieAlgebra R L₂] [LieRing H₂] [LieAlgebra R H₂]
  [LieRing G₂] [LieAlgebra R G₂]

/-- Direct product of two 2-crossed modules `T₁` and `T₂` over `R`. -/
def prod (T₁ : TwoCrossedModule R L₁ H₁ G₁) (T₂ : TwoCrossedModule R L₂ H₂ G₂) :
    TwoCrossedModule R (L₁ × L₂) (H₁ × H₂) (G₁ × G₂) where
  β := T₁.β.prodMap T₂.β; α := T₁.α.prodMap T₂.α
  actH := prodDerivationAction T₁.actH T₂.actH; actL := prodDerivationAction T₁.actL T₂.actL
  peifferLift :=
    LinearMap.mk₂ R (fun y y' ↦ (T₁.peifferLift y.1 y'.1, T₂.peifferLift y.2 y'.2))
      (fun a b c ↦ by ext <;> simp) (fun r a b ↦ by ext <;> simp)
      (fun a b c ↦ by ext <;> simp) (fun r a b ↦ by ext <;> simp)
  α_β z := by ext <;> simp
  α_actH x y := by ext <;> simp
  β_actL x z := by ext <;> simp
  actL_peifferLift x y₁ y₂ := by ext <;> simp [T₁.actL_peifferLift, T₂.actL_peifferLift]
  β_peifferLift y₁ y₂ := by ext <;> simp [T₁.β_peifferLift, T₂.β_peifferLift]
  peifferLift_β_β z₁ z₂ := by ext <;> simp
  peifferLift_lie_left y₁ y₂ y₃ := by
    ext <;> simp [T₁.peifferLift_lie_left, T₂.peifferLift_lie_left]
  peifferLift_lie_right y₁ y₂ y₃ := by
    ext <;> simp [T₁.peifferLift_lie_right, T₂.peifferLift_lie_right]
  peifferLift_β_add z y := by ext <;> simp [T₁.peifferLift_β_add, T₂.peifferLift_β_add]

@[simp, grind =] theorem prod_β (T₁ : TwoCrossedModule R L₁ H₁ G₁)
    (T₂ : TwoCrossedModule R L₂ H₂ G₂) : (T₁.prod T₂).β = T₁.β.prodMap T₂.β := rfl

@[simp, grind =] theorem prod_α (T₁ : TwoCrossedModule R L₁ H₁ G₁)
    (T₂ : TwoCrossedModule R L₂ H₂ G₂) : (T₁.prod T₂).α = T₁.α.prodMap T₂.α := rfl

@[simp, grind =] theorem prod_actH_apply (T₁ : TwoCrossedModule R L₁ H₁ G₁)
    (T₂ : TwoCrossedModule R L₂ H₂ G₂) (x : G₁ × G₂) (y : H₁ × H₂) :
    (T₁.prod T₂).actH x y = (T₁.actH x.1 y.1, T₂.actH x.2 y.2) := rfl

@[simp, grind =] theorem prod_actL_apply (T₁ : TwoCrossedModule R L₁ H₁ G₁)
    (T₂ : TwoCrossedModule R L₂ H₂ G₂) (x : G₁ × G₂) (z : L₁ × L₂) :
    (T₁.prod T₂).actL x z = (T₁.actL x.1 z.1, T₂.actL x.2 z.2) := rfl

@[simp, grind =] theorem prod_peifferLift_apply (T₁ : TwoCrossedModule R L₁ H₁ G₁)
    (T₂ : TwoCrossedModule R L₂ H₂ G₂) (y y' : H₁ × H₂) :
    (T₁.prod T₂).peifferLift y y' = (T₁.peifferLift y.1 y'.1, T₂.peifferLift y.2 y'.2) := rfl

/-- A product of two 2-crossed modules has crossed base if and only if both factors do. -/
theorem isCrossedBase_prod_iff (T₁ : TwoCrossedModule R L₁ H₁ G₁)
    (T₂ : TwoCrossedModule R L₂ H₂ G₂) :
    (T₁.prod T₂).IsCrossedBase ↔ T₁.IsCrossedBase ∧ T₂.IsCrossedBase := by
  simp only [isCrossedBase_def]
  refine ⟨fun h ↦ ⟨fun y₁ y₂ ↦ congrArg Prod.fst (h (y₁, 0) (y₂, 0)),
    fun y₁ y₂ ↦ congrArg Prod.snd (h (0, y₁) (0, y₂))⟩,
    fun ⟨h₁, h₂⟩ y₁ y₂ ↦ Prod.ext (h₁ y₁.1 y₂.1) (h₂ y₁.2 y₂.2)⟩
end Prod

section Heisenberg
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R : Type*) [CommRing R]

/-- The central-quotient Lie algebra homomorphism `TauCeti.heisenberg R →ₗ⁅R⁆ AbelianLie (R × R)`
reading off the two superdiagonal entries `(A 0 1, A 1 2)`. -/
def heisenbergBdry : TauCeti.heisenberg R →ₗ⁅R⁆ AbelianLie (R × R) where
  toFun A := ⟨((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2)⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  map_lie' {A B} := by
    rw [TauCeti.lie_eq_smul_heisenbergZ, AbelianLie.lie_eq_zero]; ext <;> simp

/-- Definitional evaluation of `heisenbergBdry`. -/
theorem heisenbergBdry_def (A : TauCeti.heisenberg R) :
    heisenbergBdry R A =
      ⟨((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2)⟩ := rfl

/-- Coordinate formula for `heisenbergBdry` in terms of superdiagonal matrix entries. -/
@[grind =] theorem heisenbergBdry_apply (A : TauCeti.heisenberg R) :
    heisenbergBdry R A =
      ⟨((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2)⟩ := rfl

@[simp, grind =] theorem heisenbergBdry_heisenbergX :
    heisenbergBdry R (TauCeti.heisenbergX R) = ⟨(1, 0)⟩ := by ext <;> simp [heisenbergBdry_apply]

@[simp, grind =] theorem heisenbergBdry_heisenbergY :
    heisenbergBdry R (TauCeti.heisenbergY R) = ⟨(0, 1)⟩ := by ext <;> simp [heisenbergBdry_apply]

@[simp, grind =] theorem heisenbergBdry_heisenbergZ :
    heisenbergBdry R (TauCeti.heisenbergZ R) = 0 := by ext <;> simp [heisenbergBdry_apply]

/-- The symplectic `2 × 2` determinant Peiffer lifting
`AbelianLie (R × R) →ₗ[R] AbelianLie (R × R) →ₗ[R] TauCeti.heisenberg R` sending `(u, v)` to
`(u₁ v₂ - v₁ u₂) • z`. -/
def heisenbergPeifferLift :
    AbelianLie (R × R) →ₗ[R] AbelianLie (R × R) →ₗ[R] TauCeti.heisenberg R :=
  LinearMap.mk₂ R
    (fun u v ↦ (u.val.1 * v.val.2 - v.val.1 * u.val.2) • TauCeti.heisenbergZ R)
    (fun u₁ u₂ v ↦ by
      simp only [AbelianLie.val_add, Prod.fst_add, Prod.snd_add, ← add_smul]; congr 1; ring)
    (fun c u v ↦ by
      simp only [AbelianLie.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
      congr 1; ring)
    (fun u v₁ v₂ ↦ by
      simp only [AbelianLie.val_add, Prod.fst_add, Prod.snd_add, ← add_smul]; congr 1; ring)
    (fun c u v ↦ by
      simp only [AbelianLie.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
      congr 1; ring)

/-- Definitional evaluation of `heisenbergPeifferLift`. -/
theorem heisenbergPeifferLift_def (u v : AbelianLie (R × R)) :
    heisenbergPeifferLift R u v =
      (u.val.1 * v.val.2 - v.val.1 * u.val.2) • TauCeti.heisenbergZ R := rfl

@[simp, grind =] theorem heisenbergPeifferLift_apply (u v : AbelianLie (R × R)) :
    heisenbergPeifferLift R u v =
      (u.val.1 * v.val.2 - v.val.1 * u.val.2) • TauCeti.heisenbergZ R := rfl

/-- The **Heisenberg 2-crossed module**
`TauCeti.heisenberg R →[heisenbergBdry R] AbelianLie (R × R) →[0] PUnit` with symplectic Peiffer
lifting `heisenbergPeifferLift R`. -/
def heisenbergTwoCrossed :
    TwoCrossedModule R (TauCeti.heisenberg R) (AbelianLie (R × R)) PUnit.{1} where
  β := heisenbergBdry R; α := 0; actH := 0; actL := 0; peifferLift := heisenbergPeifferLift R
  α_β _ := rfl; α_actH _ _ := rfl
  β_actL _ _ := by ext <;> simp
  actL_peifferLift _ _ _ := by simp
  β_peifferLift u v := by
    simp only [heisenbergPeifferLift_apply, map_smul, heisenbergBdry_heisenbergZ, smul_zero,
      AbelianLie.lie_eq_zero, zero_apply, LieDerivation.zero_apply, sub_self]
  peifferLift_β_β A B := by
    rw [heisenbergBdry_apply, heisenbergBdry_apply, heisenbergPeifferLift_apply,
      TauCeti.lie_eq_smul_heisenbergZ]
  peifferLift_lie_left _ _ _ := by simp
  peifferLift_lie_right u v w := by
    simp only [AbelianLie.lie_eq_zero, map_zero, heisenbergPeifferLift_apply, map_smul,
      heisenbergBdry_heisenbergZ, smul_zero, LinearMap.zero_apply, sub_self]
  peifferLift_β_add z u := by
    simp only [heisenbergBdry_apply, heisenbergPeifferLift_apply, zero_apply, map_zero,
      LieDerivation.zero_apply, neg_zero, ← add_smul]
    have hzero :
        ((z : Matrix (Fin 3) (Fin 3) R) 0 1 * u.val.2 -
            u.val.1 * (z : Matrix (Fin 3) (Fin 3) R) 1 2) +
          (u.val.1 * (z : Matrix (Fin 3) (Fin 3) R) 1 2 -
            (z : Matrix (Fin 3) (Fin 3) R) 0 1 * u.val.2) = 0 := by ring
    rw [hzero, zero_smul]

@[simp, grind =] theorem heisenbergTwoCrossed_β :
    (heisenbergTwoCrossed R).β = heisenbergBdry R := rfl

@[simp, grind =] theorem heisenbergTwoCrossed_α : (heisenbergTwoCrossed R).α = 0 := rfl

@[simp, grind =] theorem heisenbergTwoCrossed_actH : (heisenbergTwoCrossed R).actH = 0 := rfl

@[simp, grind =] theorem heisenbergTwoCrossed_actL : (heisenbergTwoCrossed R).actL = 0 := rfl

@[simp, grind =] theorem heisenbergTwoCrossed_peifferLift :
    (heisenbergTwoCrossed R).peifferLift = heisenbergPeifferLift R := rfl

/-- Evaluation of the induced `AbelianLie (R × R)`-action on `TauCeti.heisenberg R`. -/
@[simp, grind =] theorem heisenbergTwoCrossed_inducedAct_apply (u : AbelianLie (R × R))
    (A : TauCeti.heisenberg R) :
    inducedAct (heisenbergTwoCrossed R) u A =
      (u.val.1 * (A : Matrix (Fin 3) (Fin 3) R) 1 2 -
        (A : Matrix (Fin 3) (Fin 3) R) 0 1 * u.val.2) • TauCeti.heisenbergZ R := by
  rw [inducedAct_apply, heisenbergTwoCrossed_β, heisenbergTwoCrossed_peifferLift,
    heisenbergBdry_apply, heisenbergPeifferLift_apply, ← neg_smul]
  congr 1; ring

/-- The kernel ideal `ker β` of `heisenbergTwoCrossed R` is the center of `TauCeti.heisenberg R`. -/
theorem kerβIdeal_heisenbergTwoCrossed_eq_center :
    (heisenbergTwoCrossed R).kerβIdeal = LieAlgebra.center R (TauCeti.heisenberg R) := by
  refine le_antisymm (heisenbergTwoCrossed R).kerβIdeal_le_center fun A hA ↦ ?_
  have hmem : A ∈ (R ∙ TauCeti.heisenbergZ R) := by
    rw [← TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]; exact hA
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
  rw [mem_kerβIdeal, heisenbergTwoCrossed_β, map_smul, heisenbergBdry_heisenbergZ, smul_zero]

/-- `heisenbergTwoCrossed R` satisfies `IsCrossedBase` over every commutative ring `R`. -/
theorem isCrossedBase_heisenbergTwoCrossed : (heisenbergTwoCrossed R).IsCrossedBase := by
  intro u v; simp

/-- Over any nontrivial commutative ring `R`, the Peiffer lifting of `heisenbergTwoCrossed R` is
nonzero (`{(1, 0), (0, 1)} = z ≠ 0`). -/
theorem heisenbergTwoCrossed_peifferLift_ne_zero [Nontrivial R] :
    (heisenbergTwoCrossed R).peifferLift ≠ 0 := by
  intro h0
  have heval : (heisenbergTwoCrossed R).peifferLift ⟨(1, 0)⟩ ⟨(0, 1)⟩ = 0 := by rw [h0]; rfl
  simp only [heisenbergTwoCrossed_peifferLift, heisenbergPeifferLift_apply, mul_one, mul_zero,
    sub_zero, one_smul] at heval
  exact TauCeti.heisenbergZ_ne_zero heval

/-- Over any nontrivial commutative ring `R`, Ellis's induced `H`-action of
`heisenbergTwoCrossed R` on `TauCeti.heisenberg R` is nonzero. -/
theorem heisenbergTwoCrossed_inducedAct_ne_zero [Nontrivial R] :
    inducedAct (heisenbergTwoCrossed R) ≠ 0 := by
  intro h0
  have heval : inducedAct (heisenbergTwoCrossed R) ⟨(1, 0)⟩ (TauCeti.heisenbergY R) = 0 := by
    rw [h0]; rfl
  rw [heisenbergTwoCrossed_inducedAct_apply] at heval
  exact TauCeti.heisenbergZ_ne_zero (by simpa using heval)
end Heisenberg

end Constructors

end TwoCrossedModule

end LieAlgebra
