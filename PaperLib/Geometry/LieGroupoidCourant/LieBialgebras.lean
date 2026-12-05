module

public import PaperLib.Algebra.Lie.Coalgebra
public import Mathlib.Algebra.Lie.InvariantForm

/-!
# Algebraic Lie Bialgebras, the Drinfeld Double, and Manin Triples

This module develops the characteristic-free algebraic theory of Lie bialgebras, Lie cobrackets,
Drinfeld doubles, and Manin triples over arbitrary commutative rings. All results are proved under
standard Lean axioms.

## Main declarations

* `LieAlgebra.Bialgebra`: a Lie bialgebra structure on a Lie `R`-algebra `L`, presented via an
  alternating `R`-bilinear Lie bracket `dualBracket` on `Module.Dual R L` satisfying the dual
  Jacobi identity and the `1`-cocycle compatibility identity with the coadjoint representation.
* `LieAlgebra.Bialgebra.ofLieCoalgebra`: canonical bridge constructing a `LieAlgebra.Bialgebra R L`
  from an alternating Lie coalgebra `[LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]` whose
  convolution bracket `LieCoalgebra.dualBracket R L` satisfies the `1`-cocycle identity.
* `LieAlgebra.dualBracketEquivCobracket`, `LieAlgebra.Bialgebra.cobracket`,
  `LieAlgebra.Bialgebra.DualLieAlgebra`: `R`-linear isomorphism with `Alt^2_R(L^*, R)`-valued
  cobrackets and the bundled dual Lie `R`-algebra.
* `LieAlgebra.ManinTriple`, `LieAlgebra.ManinTriple.dualMap`,
  `LieAlgebra.ManinTriple.dualMap_injective`, `LieAlgebra.ManinTriple.toBialgebra`: Manin triples
  `(D, L₁, L₂)` over `R`, injectivity of the pairing-induced map `L₂ →ₗ[R] Module.Dual R L₁`, and
  reconstruction of a `LieAlgebra.Bialgebra R L₁` whenever this duality map is an isomorphism.
* `LieAlgebra.coadjointDual`, `LieAlgebra.drinfeldPairing`, `LieAlgebra.drinfeldBracket`,
  `LieAlgebra.drinfeldBracket_jacobi_iff`, `LieAlgebra.Bialgebra.DrinfeldDouble`,
  `LieAlgebra.Bialgebra.inlLieEquiv`, `LieAlgebra.Bialgebra.inrLieEquiv`,
  `LieAlgebra.Bialgebra.toManinTriple`: Drinfeld double construction and characterization of the
  Jacobi identity on `L × Module.Dual R L` for reflexive Lie algebras.
* `LieAlgebra.AffOne`, `LieAlgebra.AffOne.e1Dual`, `LieAlgebra.AffOne.e2Dual`,
  `LieAlgebra.AffOne.bialgebra`, `LieAlgebra.AffOne.lie_e1_e2_ne_zero`,
  `LieAlgebra.AffOne.dualBracket_e1Dual_e2Dual`,
  `LieAlgebra.AffOne.dualBracket_e1Dual_e2Dual_ne_zero`, `LieAlgebra.AffOne.cobracket_ne_zero`,
  `LieAlgebra.AffOne.maninTriple`: non-abelian two-dimensional Borel Lie bialgebra and
  four-dimensional Manin triple over any nontrivial commutative ring.
-/

public section

noncomputable section

namespace LieAlgebra

/-! ### 1. Lie Bialgebras, Cobracket Correspondence, and `LieCoalgebra` Bridge -/

section LieBialgebraCore

/-- A Lie bialgebra structure on a Lie algebra `L` over a commutative ring `R`, formulated via an
alternating dual Lie bracket `dualBracket` on `Module.Dual R L` satisfying the dual Jacobi identity
and the `1`-cocycle compatibility law with the coadjoint action `⁅x, ξ⁆(z) = -ξ ⁅x, z⁆`. -/
@[ext]
structure Bialgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] where
  /-- Dual Lie bracket `[·, ·]_*` on `Module.Dual R L`. -/
  dualBracket : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L
  /-- Alternation `[ξ, ξ]_* = 0` on `Module.Dual R L`. -/
  dualBracket_self : ∀ ξ : Module.Dual R L, dualBracket ξ ξ = 0
  /-- Dual Jacobi identity on `Module.Dual R L`. -/
  dualBracket_jacobi : ∀ ξ η ζ : Module.Dual R L,
    dualBracket ξ (dualBracket η ζ) + dualBracket η (dualBracket ζ ξ) +
      dualBracket ζ (dualBracket ξ η) = 0
  /-- `1`-cocycle compatibility identity between the brackets of `L` and `Module.Dual R L`. -/
  cocycle : ∀ (x y : L) (ξ η : Module.Dual R L),
    dualBracket ξ η ⁅x, y⁆ =
      dualBracket ⁅y, ξ⁆ η x + dualBracket ξ ⁅y, η⁆ x -
        dualBracket ⁅x, ξ⁆ η y - dualBracket ξ ⁅x, η⁆ y

/-- Two Lie bialgebra structures on `L` coincide if and only if their dual brackets agree. -/
add_decl_doc Bialgebra.ext
/-- Equality of Lie bialgebra structures on `L` is equivalent to equality of `dualBracket`. -/
add_decl_doc Bialgebra.ext_iff

/-- Submodule of alternating `R`-bilinear brackets on `Module.Dual R M`. -/
def alternatingDualBracketSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R (Module.Dual R M →ₗ[R] Module.Dual R M →ₗ[R] Module.Dual R M) where
  carrier := {μ | ∀ ξ : Module.Dual R M, μ ξ ξ = 0}
  zero_mem' _ := rfl
  add_mem' {μ₁ μ₂} h₁ h₂ ξ := by
    change (μ₁ + μ₂) ξ ξ = 0
    simp [h₁ ξ, h₂ ξ]
  smul_mem' c {μ} hμ ξ := by
    change (c • μ) ξ ξ = 0
    simp [hμ ξ]

@[simp, grind =] theorem mem_alternatingDualBracketSubmodule_iff {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    {μ : Module.Dual R M →ₗ[R] Module.Dual R M →ₗ[R] Module.Dual R M} :
    μ ∈ alternatingDualBracketSubmodule R M ↔ ∀ ξ : Module.Dual R M, μ ξ ξ = 0 := by rfl

private theorem vec2_eta {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

private theorem vec2_update_one {α : Type*} [Zero α] (ξ η : α) :
    (![ξ, η] : Fin 2 → α) = Function.update ![ξ, 0] 1 η :=
  funext <| Fin.forall_fin_two.mpr
    ⟨(Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) η ![ξ, 0]).symm,
     (Function.update_self 1 η ![ξ, 0]).symm⟩

private theorem vec2_update_zero {α : Type*} [Zero α] (ξ η : α) :
    (![ξ, η] : Fin 2 → α) = Function.update ![0, η] 0 ξ :=
  funext <| Fin.forall_fin_two.mpr
    ⟨(Function.update_self 0 ξ ![0, η]).symm,
     (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) ξ ![0, η]).symm⟩

/-- Canonical `R`-linear equivalence between alternating `R`-bilinear brackets on `Module.Dual R M`
and Lie cobracket maps `M →ₗ[R] (Module.Dual R M [⋀^Fin 2]→ₗ[R] R)`. -/
def dualBracketEquivCobracket (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ↥(alternatingDualBracketSubmodule R M) ≃ₗ[R]
      (M →ₗ[R] (Module.Dual R M [⋀^Fin 2]→ₗ[R] R)) where
  toFun μ :=
    { toFun x :=
        { toFun v := μ.1 (v 0) (v 1) x
          map_update_add' := by
            intro dec v i α β
            rw [Subsingleton.elim dec (instDecidableEqFin 2)]; clear dec
            revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
            · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
                map_add, LinearMap.add_apply]
            · simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
                map_add, LinearMap.add_apply]
          map_update_smul' := by
            intro dec v i c α
            rw [Subsingleton.elim dec (instDecidableEqFin 2)]; clear dec
            revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
            · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
                map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
            · simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
                map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
          map_eq_zero_of_eq' v i j := by
            have hself := mem_alternatingDualBracketSubmodule_iff.mp μ.2
            revert i j
            refine Fin.forall_fin_two.mpr
              ⟨Fin.forall_fin_two.mpr ⟨fun _ hne ↦ False.elim (hne rfl),
                 fun h _ ↦ by rw [h, hself]; rfl⟩,
               Fin.forall_fin_two.mpr ⟨fun h _ ↦ by rw [← h, hself]; rfl,
                 fun _ hne ↦ False.elim (hne rfl)⟩⟩ }
      map_add' x y := AlternatingMap.ext fun v ↦ map_add (μ.1 (v 0) (v 1)) x y
      map_smul' c x := AlternatingMap.ext fun v ↦ (μ.1 (v 0) (v 1)).map_smul c x }
  map_add' _ _ := LinearMap.ext fun _ ↦ AlternatingMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ AlternatingMap.ext fun _ ↦ rfl
  invFun δ :=
    ⟨{ toFun ξ :=
         { toFun η :=
             { toFun x := δ x ![ξ, η]
               map_add' x y := by rw [map_add, add_apply]
               map_smul' c x := by rw [map_smul, smul_apply]; rfl }
           map_add' η₁ η₂ := LinearMap.ext fun x ↦ by
             change δ x ![ξ, η₁ + η₂] = δ x ![ξ, η₁] + δ x ![ξ, η₂]
             rw [vec2_update_one ξ (η₁ + η₂), (δ x).map_update_add, ← vec2_update_one ξ η₁,
               ← vec2_update_one ξ η₂]
           map_smul' c η := LinearMap.ext fun x ↦ by
             change δ x ![ξ, c • η] = c • δ x ![ξ, η]
             rw [vec2_update_one ξ (c • η), (δ x).map_update_smul, ← vec2_update_one ξ η] }
       map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ LinearMap.ext fun x ↦ by
         change δ x ![ξ₁ + ξ₂, η] = δ x ![ξ₁, η] + δ x ![ξ₂, η]
         rw [vec2_update_zero (ξ₁ + ξ₂) η, (δ x).map_update_add, ← vec2_update_zero ξ₁ η,
           ← vec2_update_zero ξ₂ η]
       map_smul' c ξ := LinearMap.ext fun η ↦ LinearMap.ext fun x ↦ by
         change δ x ![c • ξ, η] = c • δ x ![ξ, η]
         rw [vec2_update_zero (c • ξ) η, (δ x).map_update_smul, ← vec2_update_zero ξ η] },
     mem_alternatingDualBracketSubmodule_iff.mpr fun ξ ↦ LinearMap.ext fun x ↦
       (δ x).map_eq_zero_of_eq ![ξ, ξ] (i := 0) (j := 1) rfl (by decide)⟩
  left_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  right_inv δ := LinearMap.ext fun x ↦ AlternatingMap.ext fun v ↦ by
    conv_rhs => rw [vec2_eta v]
    rfl

@[simp, grind =] theorem dualBracketEquivCobracket_apply_apply {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (μ : ↥(alternatingDualBracketSubmodule R M))
    (x : M) (v : Fin 2 → Module.Dual R M) :
    dualBracketEquivCobracket R M μ x v = μ.1 (v 0) (v 1) x := by rfl

@[simp, grind =] theorem dualBracketEquivCobracket_symm_apply_apply {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (δ : M →ₗ[R] (Module.Dual R M [⋀^Fin 2]→ₗ[R] R))
    (ξ η : Module.Dual R M) (x : M) :
    ((dualBracketEquivCobracket R M).symm δ).1 ξ η x = δ x ![ξ, η] := by rfl

namespace Bialgebra
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Trivial (zero-cobracket) Lie bialgebra structure on any Lie algebra `L`. -/
instance instZero : Zero (Bialgebra R L) :=
  ⟨⟨0, fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩⟩

/-- Default inhabited instance via the zero Lie bialgebra structure. -/
instance instInhabited : Inhabited (Bialgebra R L) := ⟨0⟩

@[simp, grind =] theorem zero_dualBracket : (0 : Bialgebra R L).dualBracket = 0 := by rfl

/-- Scalar rescaling `c • B` of a Lie bialgebra `B` by `c : R`, scaling the dual bracket by `c`. -/
instance instSMul : SMul R (Bialgebra R L) where
  smul c B :=
    { dualBracket := c • B.dualBracket
      dualBracket_self ξ := by simp [B.dualBracket_self]
      dualBracket_jacobi ξ η ζ := by
        have hj := congrArg ((c * c) • ·) (B.dualBracket_jacobi ξ η ζ)
        simp only [LinearMap.smul_apply, map_smul, smul_add, smul_zero] at hj ⊢
        simpa [mul_smul] using hj
      cocycle x y ξ η := by
        have hc := congrArg (c * ·) (B.cocycle x y ξ η)
        simp only [LinearMap.smul_apply, smul_eq_mul]
        linear_combination hc }

@[simp, grind =] theorem smul_dualBracket (c : R) (B : Bialgebra R L) :
    (c • B).dualBracket = c • B.dualBracket := by rfl

/-- Opposite-cobracket negation `-B` of a Lie bialgebra `B`. -/
instance instNeg : Neg (Bialgebra R L) where
  neg B := (-1 : R) • B

@[simp, grind =] theorem neg_dualBracket (B : Bialgebra R L) :
    (-B).dualBracket = -B.dualBracket := by
  change ((-1 : R) • B).dualBracket = -B.dualBracket
  rw [smul_dualBracket, neg_one_smul R B.dualBracket]

/-- Skew-symmetry `B.dualBracket ξ η = -B.dualBracket η ξ` of the dual Lie bracket. -/
theorem dualBracket_skew (B : Bialgebra R L) (ξ η : Module.Dual R L) :
    B.dualBracket ξ η = -B.dualBracket η ξ := by
  have h := B.dualBracket_self (ξ + η)
  simp only [map_add, LinearMap.add_apply, B.dualBracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Leibniz derivation form `B.dualBracket ξ (B.dualBracket η ζ) =
B.dualBracket (B.dualBracket ξ η) ζ + B.dualBracket η (B.dualBracket ξ ζ)` of the dual Jacobi
identity. -/
theorem dualBracket_leibniz (B : Bialgebra R L) (ξ η ζ : Module.Dual R L) :
    B.dualBracket ξ (B.dualBracket η ζ) =
      B.dualBracket (B.dualBracket ξ η) ζ + B.dualBracket η (B.dualBracket ξ ζ) := by
  have hj := B.dualBracket_jacobi ξ η ζ
  rw [B.dualBracket_skew ζ ξ, map_neg, B.dualBracket_skew ζ (B.dualBracket ξ η)] at hj
  rw [← sub_eq_zero, ← hj]; abel

/-- Associated Lie cobracket `δ : L →ₗ[R] (Module.Dual R L [⋀^Fin 2]→ₗ[R] R)`. -/
def cobracket (B : Bialgebra R L) : L →ₗ[R] (Module.Dual R L [⋀^Fin 2]→ₗ[R] R) :=
  dualBracketEquivCobracket R L
    ⟨B.dualBracket, mem_alternatingDualBracketSubmodule_iff.mpr B.dualBracket_self⟩

@[simp, grind =] theorem cobracket_apply (B : Bialgebra R L) (x : L)
    (ξ η : Module.Dual R L) : B.cobracket x ![ξ, η] = B.dualBracket ξ η x := by rfl

/-- Canonical bridge constructing a `LieAlgebra.Bialgebra R L` from an alternating Lie coalgebra
`[LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]` whose convolution bracket
`LieCoalgebra.dualBracket R L` satisfies the `1`-cocycle compatibility identity. -/
def ofLieCoalgebra [LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]
    (hcoc : ∀ (x y : L) (ξ η : Module.Dual R L),
      LieCoalgebra.dualBracket R L ξ η ⁅x, y⁆ =
        LieCoalgebra.dualBracket R L ⁅y, ξ⁆ η x +
          LieCoalgebra.dualBracket R L ξ ⁅y, η⁆ x -
        LieCoalgebra.dualBracket R L ⁅x, ξ⁆ η y -
          LieCoalgebra.dualBracket R L ξ ⁅x, η⁆ y) :
    Bialgebra R L where
  dualBracket := LieCoalgebra.dualBracket R L
  dualBracket_self := LieCoalgebra.dualBracket_self_of_isAlternating
  dualBracket_jacobi ξ η ζ := by
    have hj := LieCoalgebra.dualBracket_jacobi (R := R) (C := L) η ζ ξ
    rw [LieCoalgebra.dualBracket_swap ξ (LieCoalgebra.dualBracket R L η ζ),
      LieCoalgebra.dualBracket_swap η (LieCoalgebra.dualBracket R L ζ ξ),
      LieCoalgebra.dualBracket_swap ζ (LieCoalgebra.dualBracket R L ξ η)] at hj
    have hneg := congrArg Neg.neg hj
    simp only [neg_add, neg_neg, neg_zero] at hneg
    exact hneg
  cocycle := hcoc

@[simp, grind =] theorem dualBracket_ofLieCoalgebra
    [LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]
    (hcoc : ∀ (x y : L) (ξ η : Module.Dual R L),
      LieCoalgebra.dualBracket R L ξ η ⁅x, y⁆ =
        LieCoalgebra.dualBracket R L ⁅y, ξ⁆ η x +
          LieCoalgebra.dualBracket R L ξ ⁅y, η⁆ x -
        LieCoalgebra.dualBracket R L ⁅x, ξ⁆ η y -
          LieCoalgebra.dualBracket R L ξ ⁅x, η⁆ y) :
    (ofLieCoalgebra hcoc).dualBracket = LieCoalgebra.dualBracket R L := by rfl

@[grind =] theorem cobracket_ofLieCoalgebra_apply
    [LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]
    (hcoc : ∀ (x y : L) (ξ η : Module.Dual R L),
      LieCoalgebra.dualBracket R L ξ η ⁅x, y⁆ =
        LieCoalgebra.dualBracket R L ⁅y, ξ⁆ η x +
          LieCoalgebra.dualBracket R L ξ ⁅y, η⁆ x -
        LieCoalgebra.dualBracket R L ⁅x, ξ⁆ η y -
          LieCoalgebra.dualBracket R L ξ ⁅x, η⁆ y)
    (x : L) (ξ η : Module.Dual R L) :
    (ofLieCoalgebra hcoc).cobracket x ![ξ, η] =
      LinearMap.mul' R R (TensorProduct.map ξ η (LieCoalgebra.cobracket x)) := by
  rw [cobracket_apply, dualBracket_ofLieCoalgebra, LieCoalgebra.dualBracket_apply]

/-- Type synonym for `Module.Dual R L` carrying the dual `LieRing` and `LieAlgebra R` structure of
a Lie bialgebra `B`. -/
@[expose] def DualLieAlgebra (_B : Bialgebra R L) : Type _ := Module.Dual R L

namespace DualLieAlgebra

/-- Additive commutative group structure on `B.DualLieAlgebra`. -/
instance instAddCommGroup (B : Bialgebra R L) : AddCommGroup B.DualLieAlgebra :=
  inferInstanceAs (AddCommGroup (Module.Dual R L))

/-- `R`-module structure on `B.DualLieAlgebra`. -/
instance instModule (B : Bialgebra R L) : Module R B.DualLieAlgebra :=
  inferInstanceAs (Module R (Module.Dual R L))

/-- Underlying `R`-linear equivalence `B.DualLieAlgebra ≃ₗ[R] Module.Dual R L`. -/
def equiv (B : Bialgebra R L) : B.DualLieAlgebra ≃ₗ[R] Module.Dual R L := LinearEquiv.refl R _

theorem equiv_def (B : Bialgebra R L) : equiv B = LinearEquiv.refl R _ := by rfl

theorem equiv_apply (B : Bialgebra R L) (ξ : B.DualLieAlgebra) : equiv B ξ = ξ := by rfl

theorem equiv_symm_apply (B : Bialgebra R L) (ξ : Module.Dual R L) :
    (equiv B).symm ξ = ξ := by rfl

/-- Lie bracket `[ξ, η]_*` on `B.DualLieAlgebra`. -/
instance instBracket (B : Bialgebra R L) : Bracket B.DualLieAlgebra B.DualLieAlgebra where
  bracket ξ η := (equiv B).symm (B.dualBracket (equiv B ξ) (equiv B η))

/-- Two elements of `B.DualLieAlgebra` coincide when their images under `equiv B` agree. -/
@[ext] theorem ext {B : Bialgebra R L} {ξ η : B.DualLieAlgebra}
    (h : equiv B ξ = equiv B η) : ξ = η :=
  (equiv B).injective h

/-- Equality in `B.DualLieAlgebra` is equivalent to equality under `equiv B`. -/
add_decl_doc DualLieAlgebra.ext_iff

@[simp, grind =] theorem equiv_lie (B : Bialgebra R L) (ξ η : B.DualLieAlgebra) :
    equiv B ⁅ξ, η⁆ = B.dualBracket (equiv B ξ) (equiv B η) := by rfl

@[simp, grind =] theorem lie_equiv_symm (B : Bialgebra R L) (ξ η : Module.Dual R L) :
    ⁅(equiv B).symm ξ, (equiv B).symm η⁆ = (equiv B).symm (B.dualBracket ξ η) := by rfl

/-- Lie ring structure on `B.DualLieAlgebra` given by `B.dualBracket`. -/
instance instLieRing (B : Bialgebra R L) : LieRing B.DualLieAlgebra where
  add_lie _ _ _ := ext <| by simp only [equiv_lie, map_add, LinearMap.add_apply]
  lie_add _ _ _ := ext <| by simp only [equiv_lie, map_add]
  lie_self _ := ext <| by simp only [equiv_lie, B.dualBracket_self, map_zero]
  leibniz_lie _ _ _ := ext <| by
    simp only [equiv_lie, map_add]
    exact B.dualBracket_leibniz _ _ _

/-- Lie `R`-algebra structure on `B.DualLieAlgebra`. -/
instance instLieAlgebra (B : Bialgebra R L) : LieAlgebra R B.DualLieAlgebra where
  lie_smul _ _ _ := ext <| by simp only [equiv_lie, map_smul]

/-- Canonical Lie `R`-algebra isomorphism identifying `(ofLieCoalgebra hcoc).DualLieAlgebra` with
the convolution Lie algebra `Module.Dual R L` of `[LieCoalgebra R L]`. -/
def toModuleDualLieEquiv [LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]
    (hcoc : ∀ (x y : L) (ξ η : Module.Dual R L),
      LieCoalgebra.dualBracket R L ξ η ⁅x, y⁆ =
        LieCoalgebra.dualBracket R L ⁅y, ξ⁆ η x +
          LieCoalgebra.dualBracket R L ξ ⁅y, η⁆ x -
        LieCoalgebra.dualBracket R L ⁅x, ξ⁆ η y -
          LieCoalgebra.dualBracket R L ξ ⁅x, η⁆ y) :
    (ofLieCoalgebra hcoc).DualLieAlgebra ≃ₗ⁅R⁆ Module.Dual R L :=
  { equiv (ofLieCoalgebra hcoc) with
    map_lie' := fun {ξ η} ↦ by
      change equiv (ofLieCoalgebra hcoc) ⁅ξ, η⁆ =
        ⁅equiv (ofLieCoalgebra hcoc) ξ, equiv (ofLieCoalgebra hcoc) η⁆
      rw [equiv_lie, dualBracket_ofLieCoalgebra, Module.Dual.lie_def] }

@[simp, grind =] theorem toModuleDualLieEquiv_apply [LieCoalgebra R L]
    [LieCoalgebra.IsAlternating R L]
    (hcoc : ∀ (x y : L) (ξ η : Module.Dual R L),
      LieCoalgebra.dualBracket R L ξ η ⁅x, y⁆ =
        LieCoalgebra.dualBracket R L ⁅y, ξ⁆ η x +
          LieCoalgebra.dualBracket R L ξ ⁅y, η⁆ x -
        LieCoalgebra.dualBracket R L ⁅x, ξ⁆ η y -
          LieCoalgebra.dualBracket R L ξ ⁅x, η⁆ y)
    (ξ : (ofLieCoalgebra hcoc).DualLieAlgebra) :
    toModuleDualLieEquiv hcoc ξ = equiv (ofLieCoalgebra hcoc) ξ := by rfl

@[simp, grind =] theorem toModuleDualLieEquiv_symm_apply [LieCoalgebra R L]
    [LieCoalgebra.IsAlternating R L]
    (hcoc : ∀ (x y : L) (ξ η : Module.Dual R L),
      LieCoalgebra.dualBracket R L ξ η ⁅x, y⁆ =
        LieCoalgebra.dualBracket R L ⁅y, ξ⁆ η x +
          LieCoalgebra.dualBracket R L ξ ⁅y, η⁆ x -
        LieCoalgebra.dualBracket R L ⁅x, ξ⁆ η y -
          LieCoalgebra.dualBracket R L ξ ⁅x, η⁆ y)
    (ξ : Module.Dual R L) :
    (toModuleDualLieEquiv hcoc).symm ξ = (equiv (ofLieCoalgebra hcoc)).symm ξ := by rfl

end DualLieAlgebra

end Bialgebra

end LieBialgebraCore

/-! ### 2. Manin Triples and Reconstruction of Lie Bialgebras -/

section ManinTripleTheory

/-- A **Manin triple** `(D, L₁, L₂)` over a commutative ring `R`: a Lie algebra `D` over `R`
equipped with a symmetric, nondegenerate, `ad`-invariant `R`-bilinear form `pairing` such that
`L₁` and `L₂` are complementary isotropic Lie subalgebras of `D`. -/
structure ManinTriple (R D : Type*) [CommRing R] [LieRing D] [LieAlgebra R D]
    (L₁ L₂ : LieSubalgebra R D) where
  /-- Symmetric invariant bilinear pairing on `D`. -/
  pairing : LinearMap.BilinForm R D
  /-- Symmetry `pairing u v = pairing v u`. -/
  isSymm : pairing.IsSymm
  /-- Nondegeneracy of `pairing` on `D`. -/
  nondegenerate : pairing.Nondegenerate
  /-- Adjoint invariance `pairing ⁅u, v⁆ w = -pairing v ⁅u, w⁆`. -/
  lieInvariant : pairing.lieInvariant D
  /-- Isotropy of `L₁`. -/
  isotropic_left : ∀ x ∈ L₁, ∀ y ∈ L₁, pairing x y = 0
  /-- Isotropy of `L₂`. -/
  isotropic_right : ∀ x ∈ L₂, ∀ y ∈ L₂, pairing x y = 0
  /-- Direct-sum submodule decomposition `D = L₁ ⊕ L₂`. -/
  isCompl : IsCompl L₁.toSubmodule L₂.toSubmodule

namespace ManinTriple
variable {R D : Type*} [CommRing R] [LieRing D] [LieAlgebra R D]
  {L₁ L₂ : LieSubalgebra R D}

/-- Canonical `R`-linear duality map `L₂ →ₗ[R] Module.Dual R L₁` induced by a Manin triple `M`,
sending `y ∈ L₂` to the linear form `x ↦ M.pairing x y` on `L₁`. -/
def dualMap (M : ManinTriple R D L₁ L₂) : L₂ →ₗ[R] Module.Dual R L₁ where
  toFun y :=
    { toFun x := M.pairing x.1 y.1
      map_add' x₁ x₂ := by simp
      map_smul' c x := by simp }
  map_add' y₁ y₂ := LinearMap.ext fun x ↦ by simp
  map_smul' c y := LinearMap.ext fun x ↦ by simp [smul_eq_mul]

@[simp, grind =] theorem dualMap_apply (M : ManinTriple R D L₁ L₂) (y : L₂) (x : L₁) :
    M.dualMap y x = M.pairing x.1 y.1 := by rfl

/-- In every Manin triple `(D, L₁, L₂)`, the pairing-induced map `M.dualMap : L₂ →ₗ[R]
Module.Dual R L₁` is injective. -/
theorem dualMap_injective (M : ManinTriple R D L₁ L₂) : Function.Injective M.dualMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  apply Subtype.ext
  apply M.nondegenerate.1 y.1
  intro u
  have htop : u ∈ (⊤ : Submodule R D) := Submodule.mem_top
  rw [← M.isCompl.sup_eq_top, Submodule.mem_sup] at htop
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := htop
  rw [LinearMap.BilinForm.add_right, M.isSymm.eq y.1 u₁]
  have h₁ : M.pairing u₁ y.1 = 0 := congr($hy ⟨u₁, hu₁⟩)
  have h₂ : M.pairing y.1 u₂ = 0 := M.isotropic_right y.1 y.2 u₂ hu₂
  rw [h₁, h₂, add_zero]

private lemma exists_decomp (M : ManinTriple R D L₁ L₂) (z : D) :
    ∃ (z₁ : L₁) (z₂ : L₂), z = z₁.1 + z₂.1 := by
  have htop : z ∈ (⊤ : Submodule R D) := Submodule.mem_top
  rw [← M.isCompl.sup_eq_top, Submodule.mem_sup] at htop
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := htop
  exact ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hu.symm⟩

private lemma right_proj_eq_symm_lie (M : ManinTriple R D L₁ L₂)
    (hbij : Function.Bijective M.dualMap) (x : L₁) (ξ : Module.Dual R L₁)
    (a₁ : L₁) (a₂ : L₂)
    (ha : ⁅x.1, ((LinearEquiv.ofBijective M.dualMap hbij).symm ξ).1⁆ = a₁.1 + a₂.1) :
    a₂ = (LinearEquiv.ofBijective M.dualMap hbij).symm ⁅x, ξ⁆ := by
  let e := LinearEquiv.ofBijective M.dualMap hbij
  apply e.injective
  rw [e.apply_symm_apply]
  ext z
  change M.pairing z.1 a₂.1 = -ξ ⁅x, z⁆
  have hiso : M.pairing z.1 a₁.1 = 0 := M.isotropic_left z.1 z.2 a₁.1 a₁.2
  have hsum : M.pairing z.1 ⁅x.1, (e.symm ξ).1⁆ = M.pairing z.1 a₂.1 := by
    rw [ha, LinearMap.BilinForm.add_right, hiso, zero_add]
  rw [← hsum, M.isSymm.eq z.1, M.lieInvariant x.1 (e.symm ξ).1 z.1,
    M.isSymm.eq (e.symm ξ).1]
  have heval : M.pairing ⁅x, z⁆.1 (e.symm ξ).1 = ξ ⁅x, z⁆ := by
    change M.dualMap (e.symm ξ) ⁅x, z⁆ = ξ ⁅x, z⁆
    exact congr($(e.apply_symm_apply ξ) ⁅x, z⁆)
  exact congrArg Neg.neg heval

/-- **Manin Triple to Lie Bialgebra Reconstruction**: every Manin triple `(D, L₁, L₂)` whose
duality map `M.dualMap : L₂ →ₗ[R] Module.Dual R L₁` is bijective canonically induces a
`LieAlgebra.Bialgebra R L₁` structure by transporting the Lie bracket of `L₂` across `M.dualMap`. -/
def toBialgebra (M : ManinTriple R D L₁ L₂) (hbij : Function.Bijective M.dualMap) :
    Bialgebra R L₁ :=
  let e : L₂ ≃ₗ[R] Module.Dual R L₁ := LinearEquiv.ofBijective M.dualMap hbij
  let μ : Module.Dual R L₁ →ₗ[R] Module.Dual R L₁ →ₗ[R] Module.Dual R L₁ :=
    { toFun ξ :=
        { toFun η := e ⁅e.symm ξ, e.symm η⁆
          map_add' η₁ η₂ := by simp [map_add, lie_add]
          map_smul' c η := by simp [map_smul, lie_smul] }
      map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ by simp [map_add, add_lie]
      map_smul' c ξ := LinearMap.ext fun η ↦ by simp [map_smul, smul_lie] }
  { dualBracket := μ
    dualBracket_self ξ := by simp [μ]
    dualBracket_jacobi ξ η ζ := by
      simp only [μ, LinearMap.coe_mk, AddHom.coe_mk, e.symm_apply_apply]
      rw [← map_add, ← map_add, lie_jacobi, map_zero]
    cocycle x y ξ η := by
      let u := e.symm ξ
      let v := e.symm η
      have hμ_eval : ∀ (α β : Module.Dual R L₁) (z : L₁),
          μ α β z = M.pairing z.1 ⁅(e.symm α).1, (e.symm β).1⁆ := fun _ _ _ ↦ rfl
      rw [hμ_eval, hμ_eval, hμ_eval, hμ_eval, hμ_eval]
      change M.pairing ⁅x.1, y.1⁆ ⁅u.1, v.1⁆ = _
      have hjacD : ⁅x.1, ⁅u.1, v.1⁆⁆ = ⁅⁅x.1, u.1⁆, v.1⁆ + ⁅u.1, ⁅x.1, v.1⁆⁆ :=
        leibniz_lie x.1 u.1 v.1
      have hstep0 : M.pairing ⁅x.1, y.1⁆ ⁅u.1, v.1⁆ =
          -M.pairing y.1 ⁅⁅x.1, u.1⁆, v.1⁆ + -M.pairing y.1 ⁅u.1, ⁅x.1, v.1⁆⁆ := by
        rw [M.lieInvariant x.1 y.1 ⁅u.1, v.1⁆, hjacD, LinearMap.BilinForm.add_right, neg_add]
      obtain ⟨a₁, a₂, ha⟩ := exists_decomp M ⁅x.1, u.1⁆
      have ha₂ := right_proj_eq_symm_lie M hbij x ξ a₁ a₂ ha
      obtain ⟨b₁, b₂, hb⟩ := exists_decomp M ⁅y.1, v.1⁆
      have hb₂ := right_proj_eq_symm_lie M hbij y η b₁ b₂ hb
      obtain ⟨c₁, c₂, hc⟩ := exists_decomp M ⁅x.1, v.1⁆
      have hc₂ := right_proj_eq_symm_lie M hbij x η c₁ c₂ hc
      obtain ⟨d₁, d₂, hd⟩ := exists_decomp M ⁅y.1, u.1⁆
      have hd₂ := right_proj_eq_symm_lie M hbij y ξ d₁ d₂ hd
      have hterm1 : -M.pairing y.1 ⁅⁅x.1, u.1⁆, v.1⁆ =
          M.pairing x.1 ⁅u.1, b₂.1⁆ - M.pairing y.1 ⁅a₂.1, v.1⁆ := by
        rw [ha, add_lie, LinearMap.BilinForm.add_right, neg_add]
        have hcross : -M.pairing y.1 ⁅a₁.1, v.1⁆ = M.pairing x.1 ⁅u.1, b₂.1⁆ := by
          rw [← lie_skew a₁.1 v.1, LinearMap.BilinForm.neg_right, neg_neg,
            M.isSymm.eq y.1 ⁅v.1, a₁.1⁆, M.lieInvariant v.1 a₁.1 y.1,
            ← lie_skew v.1 y.1, LinearMap.BilinForm.neg_right, neg_neg, hb,
            LinearMap.BilinForm.add_right, M.isotropic_left a₁.1 a₁.2 b₁.1 b₁.2, zero_add]
          have h0 : M.pairing a₂.1 b₂.1 = 0 := M.isotropic_right a₂.1 a₂.2 b₂.1 b₂.2
          have htot : M.pairing ⁅x.1, u.1⁆ b₂.1 = M.pairing a₁.1 b₂.1 := by
            rw [ha, LinearMap.BilinForm.add_left, h0, add_zero]
          rw [← htot, ← lie_skew x.1 u.1, LinearMap.BilinForm.neg_left,
            M.lieInvariant u.1 x.1 b₂.1, neg_neg]
        rw [hcross, sub_eq_add_neg]
      have hterm2 : -M.pairing y.1 ⁅u.1, ⁅x.1, v.1⁆⁆ =
          M.pairing x.1 ⁅d₂.1, v.1⁆ - M.pairing y.1 ⁅u.1, c₂.1⁆ := by
        rw [hc, lie_add, LinearMap.BilinForm.add_right, neg_add]
        have hcross : -M.pairing y.1 ⁅u.1, c₁.1⁆ = M.pairing x.1 ⁅d₂.1, v.1⁆ := by
          rw [M.isSymm.eq y.1 ⁅u.1, c₁.1⁆, M.lieInvariant u.1 c₁.1 y.1, neg_neg,
            ← lie_skew u.1 y.1, LinearMap.BilinForm.neg_right, hd,
            LinearMap.BilinForm.add_right, M.isotropic_left c₁.1 c₁.2 d₁.1 d₁.2, zero_add]
          have h0 : M.pairing c₂.1 d₂.1 = 0 := M.isotropic_right c₂.1 c₂.2 d₂.1 d₂.2
          have htot : M.pairing ⁅x.1, v.1⁆ d₂.1 = M.pairing c₁.1 d₂.1 := by
            rw [hc, LinearMap.BilinForm.add_left, h0, add_zero]
          rw [← htot, ← lie_skew x.1 v.1, LinearMap.BilinForm.neg_left,
            M.lieInvariant v.1 x.1 d₂.1, neg_neg, ← lie_skew v.1 d₂.1,
            LinearMap.BilinForm.neg_right, neg_neg]
        rw [hcross, sub_eq_add_neg]
      rw [hstep0, hterm1, hterm2, ha₂, hb₂, hc₂, hd₂]
      change (M.pairing x.1 ⁅u.1, (e.symm ⁅y, η⁆).1⁆ -
          M.pairing y.1 ⁅(e.symm ⁅x, ξ⁆).1, v.1⁆) +
          (M.pairing x.1 ⁅(e.symm ⁅y, ξ⁆).1, v.1⁆ -
            M.pairing y.1 ⁅u.1, (e.symm ⁅x, η⁆).1⁆) = _
      ring }

@[simp, grind =] theorem dualBracket_toBialgebra (M : ManinTriple R D L₁ L₂)
    (hbij : Function.Bijective M.dualMap) (x : L₁) (y₁ y₂ : L₂) :
    (M.toBialgebra hbij).dualBracket (M.dualMap y₁) (M.dualMap y₂) x =
      M.pairing x.1 ⁅y₁.1, y₂.1⁆ := by
  let e : L₂ ≃ₗ[R] Module.Dual R L₁ := LinearEquiv.ofBijective M.dualMap hbij
  have hy₁ : e.symm (M.dualMap y₁) = y₁ := e.symm_apply_apply y₁
  have hy₂ : e.symm (M.dualMap y₂) = y₂ := e.symm_apply_apply y₂
  change e ⁅e.symm (M.dualMap y₁), e.symm (M.dualMap y₂)⁆ x = M.pairing x.1 ⁅y₁.1, y₂.1⁆
  rw [hy₁, hy₂]
  rfl

end ManinTriple

end ManinTripleTheory

/-! ### 3. The Drinfeld Double and Equivalence with Manin Triples -/

section DrinfeldDoubleConstruction

/-- Canonical symmetric bilinear pairing `⟨(x, ξ), (y, η)⟩ = ξ y + η x` on `M × Module.Dual R M`. -/
def drinfeldPairing (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    LinearMap.BilinForm R (M × Module.Dual R M) where
  toFun u :=
    { toFun v := u.2 v.1 + v.2 u.1
      map_add' v₁ v₂ := by simp; ring
      map_smul' c v := by simp [smul_eq_mul]; ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp; ring
  map_smul' c u := LinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring

@[simp, grind =] theorem drinfeldPairing_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u v : M × Module.Dual R M) :
    drinfeldPairing R M u v = u.2 v.1 + v.2 u.1 := by rfl

/-- Symmetry of `drinfeldPairing`. -/
theorem drinfeldPairing_isSymm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    (drinfeldPairing R M).IsSymm :=
  ⟨fun u v ↦ by simp [add_comm]⟩

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.IsReflexive R L]

/-- Dual coadjoint operator `ad^*_ξ : L →ₗ[R] L` associated to a bilinear map `μ` on `L*` over a
reflexive module `L`, characterized by `ζ (coadjointDual μ ξ x) = -μ ξ ζ x`. -/
def coadjointDual (μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L) :
    Module.Dual R L →ₗ[R] L →ₗ[R] L where
  toFun ξ :=
    { toFun x := (Module.evalEquiv R L).symm
        { toFun ζ := -μ ξ ζ x
          map_add' ζ₁ ζ₂ := by simp [map_add]; ring
          map_smul' c ζ := by simp [map_smul] }
      map_add' x y := (Module.evalEquiv R L).injective <| by ext ζ; simp; ring
      map_smul' c x := (Module.evalEquiv R L).injective <| by ext ζ; simp }
  map_add' ξ₁ ξ₂ := LinearMap.ext fun x ↦ (Module.evalEquiv R L).injective <| by
    ext ζ; simp [map_add]; ring
  map_smul' c ξ := LinearMap.ext fun x ↦ (Module.evalEquiv R L).injective <| by
    ext ζ; simp [map_smul]

@[simp, grind =] theorem apply_coadjointDual
    (μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L)
    (ξ ζ : Module.Dual R L) (x : L) :
    ζ (coadjointDual μ ξ x) = -μ ξ ζ x :=
  Module.apply_evalEquiv_symm_apply R L ζ _

/-- Nondegeneracy of `drinfeldPairing` on `L × Module.Dual R L` for reflexive `L`. -/
theorem drinfeldPairing_nondegenerate : (drinfeldPairing R L).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (drinfeldPairing_isSymm (R := R) (M := L)).isRefl).mpr ?_
  rintro ⟨x, ξ⟩ h
  have hξ : ξ = 0 := LinearMap.ext fun y ↦ by simpa using h (y, 0)
  have hx : x = 0 := (Module.bijective_dual_eval R L).1 <| LinearMap.ext fun η ↦ by
    simpa using h (0, η)
  exact Prod.ext hx hξ

/-- Drinfeld double bracket on `L × Module.Dual R L` built from an alternating dual bracket `μ`:
`[(x, ξ), (y, η)] = (⁅x, y⁆ + ad^*_ξ y - ad^*_η x, μ ξ η + ⁅x, η⁆ - ⁅y, ξ⁆)`. -/
def drinfeldBracket (μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L) :
    (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L) where
  toFun u :=
    { toFun v :=
        (⁅u.1, v.1⁆ + coadjointDual μ u.2 v.1 - coadjointDual μ v.2 u.1,
         μ u.2 v.2 + ⁅u.1, v.2⁆ - ⁅v.1, u.2⁆)
      map_add' v₁ v₂ := Prod.ext (by simp [lie_add, map_add]; abel)
        (by simp [map_add, lie_add, add_lie]; abel)
      map_smul' c v := Prod.ext (by simp [lie_smul, map_smul, smul_sub, smul_add])
        (by simp [map_smul, lie_smul, smul_lie, smul_sub, smul_add]) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ Prod.ext
    (by simp [add_lie, map_add]; abel) (by simp [map_add, add_lie, lie_add]; abel)
  map_smul' c u := LinearMap.ext fun v ↦ Prod.ext
    (by simp [smul_lie, map_smul, smul_sub, smul_add])
    (by simp [map_smul, smul_lie, lie_smul, smul_sub, smul_add])

@[simp, grind =] theorem drinfeldBracket_apply
    (μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L)
    (u v : L × Module.Dual R L) :
    drinfeldBracket μ u v =
      (⁅u.1, v.1⁆ + coadjointDual μ u.2 v.1 - coadjointDual μ v.2 u.1,
       μ u.2 v.2 + ⁅u.1, v.2⁆ - ⁅v.1, u.2⁆) := by rfl

/-- Alternation `drinfeldBracket μ u u = 0` when `μ` is alternating. -/
theorem drinfeldBracket_self {μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L}
    (hμ : ∀ ξ, μ ξ ξ = 0) (u : L × Module.Dual R L) :
    drinfeldBracket μ u u = 0 := by
  simp [hμ]

/-- Skew-symmetry `drinfeldBracket μ u v = -drinfeldBracket μ v u` when `μ` is alternating. -/
theorem drinfeldBracket_skew {μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L}
    (hμ : ∀ ξ, μ ξ ξ = 0) (u v : L × Module.Dual R L) :
    drinfeldBracket μ u v = -drinfeldBracket μ v u := by
  have h := drinfeldBracket_self hμ (u + v)
  simp only [map_add, LinearMap.add_apply, drinfeldBracket_self hμ, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Invariance `⟨[u, v]_D, w⟩ = -⟨v, [u, w]_D⟩` of `drinfeldPairing` under `drinfeldBracket`. -/
theorem drinfeldPairing_lieInvariant
    {μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L}
    (hμ : ∀ ξ, μ ξ ξ = 0) (u v w : L × Module.Dual R L) :
    drinfeldPairing R L (drinfeldBracket μ u v) w =
      -drinfeldPairing R L v (drinfeldBracket μ u w) := by
  have hμ_skew : ∀ ξ η : Module.Dual R L, μ ξ η = -μ η ξ := fun ξ η ↦ by
    have h := hμ (ξ + η)
    simp only [map_add, LinearMap.add_apply, hμ, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  rcases u with ⟨x, ξ⟩; rcases v with ⟨y, η⟩; rcases w with ⟨z, ζ⟩
  simp only [drinfeldBracket_apply, drinfeldPairing_apply, map_sub, map_add,
    LinearMap.sub_apply, LinearMap.add_apply, Module.Dual.lie_apply, apply_coadjointDual]
  have h0 : μ η ζ x = -μ ζ η x := congr($(hμ_skew η ζ) x)
  have h1 : ξ ⁅z, y⁆ = -ξ ⁅y, z⁆ := by rw [← lie_skew z y, map_neg]
  rw [h0, h1]
  ring

/-- **Drinfeld Double Jacobi Criterion**: for an alternating bilinear map `μ` on `Module.Dual R L`
over a reflexive Lie algebra `L`, `drinfeldBracket μ` satisfies the Jacobi identity on
`L × Module.Dual R L` if and only if `μ` satisfies the dual Jacobi identity and the `1`-cocycle
law. -/
theorem drinfeldBracket_jacobi_iff
    {μ : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L}
    (hμ : ∀ ξ, μ ξ ξ = 0) :
    (∀ u v w : L × Module.Dual R L,
      drinfeldBracket μ u (drinfeldBracket μ v w) +
        drinfeldBracket μ v (drinfeldBracket μ w u) +
        drinfeldBracket μ w (drinfeldBracket μ u v) = 0) ↔
    (∀ ξ η ζ : Module.Dual R L,
      μ ξ (μ η ζ) + μ η (μ ζ ξ) + μ ζ (μ ξ η) = 0) ∧
    (∀ (x y : L) (ξ η : Module.Dual R L),
      μ ξ η ⁅x, y⁆ =
        μ ⁅y, ξ⁆ η x + μ ξ ⁅y, η⁆ x - μ ⁅x, ξ⁆ η y - μ ξ ⁅x, η⁆ y) := by
  have hμ_skew : ∀ ξ η : Module.Dual R L, μ ξ η = -μ η ξ := fun ξ η ↦ by
    have h := hμ (ξ + η)
    simp only [map_add, LinearMap.add_apply, hμ, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  let J (u v w : L × Module.Dual R L) :=
    drinfeldBracket μ u (drinfeldBracket μ v w) +
      drinfeldBracket μ v (drinfeldBracket μ w u) +
      drinfeldBracket μ w (drinfeldBracket μ u v)
  have hJ_cyc : ∀ u v w, J u v w = J v w u := fun u v w ↦ by simp only [J]; abel
  have hJ_self : ∀ u v, J u u v = 0 := fun u v ↦ by
    simp only [J, drinfeldBracket_self hμ, map_zero, add_zero,
      drinfeldBracket_skew hμ v u, map_neg, add_neg_cancel]
  have hΦ_34_self : ∀ u v w, drinfeldPairing R L (J u v w) w = 0 := fun u v w ↦ by
    have ht1 := drinfeldPairing_lieInvariant hμ u (drinfeldBracket μ v w) w
    have ht2 : drinfeldPairing R L (drinfeldBracket μ v (drinfeldBracket μ w u)) w =
        drinfeldPairing R L (drinfeldBracket μ u w) (drinfeldBracket μ v w) := by
      rw [drinfeldPairing_lieInvariant hμ v, drinfeldBracket_skew hμ w u, map_neg,
        LinearMap.neg_apply, neg_neg]
    have ht3 : drinfeldPairing R L (drinfeldBracket μ w (drinfeldBracket μ u v)) w = 0 := by
      rw [drinfeldPairing_lieInvariant hμ w, drinfeldBracket_self hμ, map_zero, neg_zero]
    dsimp only [J]
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ht1, ht2, ht3, add_zero,
      (drinfeldPairing_isSymm (R := R) (M := L)).eq (drinfeldBracket μ v w) (drinfeldBracket μ u w),
      neg_add_cancel]
  have hcoad : ∀ (a b : L) (α β : Module.Dual R L),
      α ⁅coadjointDual μ β a, b⁆ = μ ⁅b, α⁆ β a := fun a b α β ↦ by
    rw [← lie_skew (coadjointDual μ β a) b, map_neg, ← Module.Dual.lie_apply,
      apply_coadjointDual, congr($(hμ_skew β ⁅b, α⁆) a), LinearMap.neg_apply, neg_neg]
  have h22 : ∀ (x y : L) (ξ η : Module.Dual R L),
      drinfeldPairing R L (J (x, 0) (y, 0) (0, ξ)) (0, η) =
        μ ⁅y, ξ⁆ η x + μ ξ ⁅y, η⁆ x - μ ⁅x, ξ⁆ η y - μ ξ ⁅x, η⁆ y - μ ξ η ⁅x, y⁆ := by
    intro x y ξ η
    simp only [J, map_add, LinearMap.add_apply, drinfeldPairing_lieInvariant hμ]
    simp only [drinfeldBracket_apply, lie_zero, map_zero, LinearMap.zero_apply, add_zero, zero_sub,
      zero_add, sub_zero, lie_neg, lie_skew, drinfeldPairing_apply, map_sub, apply_coadjointDual,
      sub_neg_eq_add, Module.Dual.lie_apply, neg_zero, neg_add_rev, neg_neg, zero_lie, map_neg,
      neg_lie, LinearMap.add_apply, lie_self, sub_self]
    rw [hcoad x y ξ η, hcoad y x ξ η, congr($(hμ_skew ⁅x, η⁆ ξ) y), LinearMap.neg_apply]
    ring
  have h13 : ∀ (x : L) (ξ η ζ : Module.Dual R L),
      drinfeldPairing R L (J (0, ξ) (0, η) (0, ζ)) (x, 0) =
        (μ ξ (μ η ζ) + μ η (μ ζ ξ) + μ ζ (μ ξ η)) x := by
    intro x ξ η ζ
    simp [J]
  have h31 : ∀ (x y z : L) (ξ : Module.Dual R L),
      drinfeldPairing R L (J (x, 0) (y, 0) (z, 0)) (0, ξ) = 0 := by
    intro x y z ξ
    simp only [J, drinfeldBracket_apply, map_zero, LinearMap.zero_apply, lie_zero,
      add_zero, sub_zero, drinfeldPairing_apply, Prod.mk_add_mk]
    rw [zero_add, lie_jacobi x y z, map_zero]
  constructor
  · intro hJ
    refine ⟨fun ξ η ζ ↦ LinearMap.ext fun x ↦ ?_, fun x y ξ η ↦ ?_⟩
    · have h0 := h13 x ξ η ζ
      dsimp only [J] at h0
      rw [hJ (0, ξ) (0, η) (0, ζ), map_zero, LinearMap.zero_apply] at h0
      exact h0.symm
    · have h0 := h22 x y ξ η
      dsimp only [J] at h0
      rw [hJ (x, 0) (y, 0) (0, ξ), map_zero, LinearMap.zero_apply] at h0
      linear_combination h0
  · rintro ⟨hjac_dual, hcoc⟩ u v w
    apply drinfeldPairing_nondegenerate.1
    intro t
    have hJ0 : ∀ z₁ z₂ q r, J (z₁ + z₂) q r = J z₁ q r + J z₂ q r := fun z₁ z₂ q r ↦ by
      simp only [J, map_add, LinearMap.add_apply]; abel
    have hJ1 : ∀ p₀ z₁ z₂ r, J p₀ (z₁ + z₂) r = J p₀ z₁ r + J p₀ z₂ r := fun p₀ z₁ z₂ r ↦ by
      rw [hJ_cyc, hJ0, ← hJ_cyc, ← hJ_cyc p₀ z₂]
    have hJ2 : ∀ p₀ q z₁ z₂, J p₀ q (z₁ + z₂) = J p₀ q z₁ + J p₀ q z₂ := fun p₀ q z₁ z₂ ↦ by
      rw [hJ_cyc, hJ_cyc q, hJ0, ← hJ_cyc q, ← hJ_cyc p₀, ← hJ_cyc q, ← hJ_cyc p₀]
    have hpure : ∀ a b c d : L × Module.Dual R L,
        ((a.2 = 0 ∨ a.1 = 0) ∧ (b.2 = 0 ∨ b.1 = 0) ∧
          (c.2 = 0 ∨ c.1 = 0) ∧ (d.2 = 0 ∨ d.1 = 0)) →
        drinfeldPairing R L (J a b c) d = 0 := by
      have hJs0 : ∀ (c : R) z₁ q r, J (c • z₁) q r = c • J z₁ q r := fun c z₁ q r ↦ by
        simp only [J, map_smul, LinearMap.smul_apply, smul_add]
      have hJs1 : ∀ (c : R) p₀ z₁ r, J p₀ (c • z₁) r = c • J p₀ z₁ r := fun c p₀ z₁ r ↦ by
        rw [hJ_cyc, hJs0, ← hJ_cyc]
      have hJs2 : ∀ (c : R) p₀ q z₁, J p₀ q (c • z₁) = c • J p₀ q z₁ := fun c p₀ q z₁ ↦ by
        rw [hJ_cyc, hJ_cyc q, hJs0, ← hJ_cyc q, ← hJ_cyc p₀]
      obtain ⟨alt4, halt4⟩ : ∃ alt4 : AlternatingMap R (L × Module.Dual R L) R (Fin 4),
          ∀ p, alt4 p = drinfeldPairing R L (J (p 0) (p 1) (p 2)) (p 3) :=
        ⟨{ toFun p := drinfeldPairing R L (J (p 0) (p 1) (p 2)) (p 3)
           map_update_add' := by
             intro dec p i p₁ p₂
             rw [Subsingleton.elim dec (instDecidableEqFin 4)]; clear dec
             fin_cases i
             · simp only [Fin.zero_eta, Function.update_self,
                 Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
                 Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
                 Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), hJ0,
                 LinearMap.BilinForm.add_left]
             · simp only [Fin.mk_one, Function.update_self,
                 Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
                 Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
                 Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), hJ1,
                 LinearMap.BilinForm.add_left]
             · simp only [Fin.reduceFinMk, Function.update_self,
                 Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
                 Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
                 Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), hJ2,
                 LinearMap.BilinForm.add_left]
             · simp only [Fin.reduceFinMk, Function.update_self,
                 Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
                 Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
                 Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
                 LinearMap.BilinForm.add_right]
           map_update_smul' := by
             intro dec p i c q
             rw [Subsingleton.elim dec (instDecidableEqFin 4)]; clear dec
             fin_cases i
             · simp only [Fin.zero_eta, Function.update_self,
                 Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
                 Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
                 Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), hJs0,
                 LinearMap.BilinForm.smul_left, smul_eq_mul, RingHom.id_apply]
             · simp only [Fin.mk_one, Function.update_self,
                 Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
                 Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
                 Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), hJs1,
                 LinearMap.BilinForm.smul_left, smul_eq_mul, RingHom.id_apply]
             · simp only [Fin.reduceFinMk, Function.update_self,
                 Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
                 Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
                 Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), hJs2,
                 LinearMap.BilinForm.smul_left, smul_eq_mul, RingHom.id_apply]
             · simp only [Fin.reduceFinMk, Function.update_self,
                 Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
                 Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
                 Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
                 LinearMap.BilinForm.smul_right, smul_eq_mul, RingHom.id_apply]
           map_eq_zero_of_eq' p i j hij hne := by
             fin_cases i <;> fin_cases j <;>
               dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hne
             · exact False.elim (hne rfl)
             · rw [hij, hJ_self, LinearMap.BilinForm.zero_left]
             · rw [hJ_cyc, hJ_cyc (p 1), ← hij, hJ_self, LinearMap.BilinForm.zero_left]
             · rw [hJ_cyc, hij, hΦ_34_self]
             · rw [← hij, hJ_self, LinearMap.BilinForm.zero_left]
             · exact False.elim (hne rfl)
             · rw [hJ_cyc, hij, hJ_self, LinearMap.BilinForm.zero_left]
             · rw [hJ_cyc, hJ_cyc (p 1), hij, hΦ_34_self]
             · rw [hJ_cyc, hJ_cyc (p 1), hij, hJ_self, LinearMap.BilinForm.zero_left]
             · rw [hJ_cyc, ← hij, hJ_self, LinearMap.BilinForm.zero_left]
             · exact False.elim (hne rfl)
             · rw [hij, hΦ_34_self]
             · rw [hJ_cyc, ← hij, hΦ_34_self]
             · rw [hJ_cyc, hJ_cyc (p 1), ← hij, hΦ_34_self]
             · rw [← hij, hΦ_34_self]
             · exact False.elim (hne rfl) },
         fun _ ↦ rfl⟩
      have hswap : ∀ (v₀ v₁ v₂ v₃ : L × Module.Dual R L) (i j : Fin 4), i ≠ j →
          alt4 ![v₀, v₁, v₂, v₃] = -alt4 (![v₀, v₁, v₂, v₃] ∘ Equiv.swap i j) :=
        fun v₀ v₁ v₂ v₃ i j hij ↦ neg_eq_iff_eq_neg.mp (alt4.map_swap ![v₀, v₁, v₂, v₃] hij).symm
      rintro ⟨ax, aξ⟩ ⟨bx, bξ⟩ ⟨cx, cξ⟩ ⟨dx, dξ⟩ ⟨ha | ha, hb | hb, hc | hc, hd | hd⟩ <;>
        subst ha hb hc hd
      · simp [J]
      · exact h31 ax bx cx dξ
      · refine (halt4 ![(ax, 0), (bx, 0), (0, cξ), (dx, 0)]).symm.trans ?_
        rw [hswap _ _ _ _ 2 3 (by decide), neg_eq_zero]
        exact (halt4 (![(ax, 0), (bx, 0), (0, cξ), (dx, 0)] ∘ Equiv.swap 2 3)).trans
          (h31 ax bx dx cξ)
      · rw [h22 ax bx cξ dξ, hcoc ax bx cξ dξ, sub_self]
      · refine (halt4 ![(ax, 0), (0, bξ), (cx, 0), (dx, 0)]).symm.trans ?_
        rw [hswap _ _ _ _ 1 3 (by decide), neg_eq_zero]
        exact (halt4 (![(ax, 0), (0, bξ), (cx, 0), (dx, 0)] ∘ Equiv.swap 1 3)).trans
          (h31 ax dx cx bξ)
      · refine (halt4 ![(ax, 0), (0, bξ), (cx, 0), (0, dξ)]).symm.trans ?_
        rw [hswap _ _ _ _ 1 2 (by decide), neg_eq_zero]
        refine (halt4 (![(ax, 0), (0, bξ), (cx, 0), (0, dξ)] ∘ Equiv.swap 1 2)).trans ?_
        exact (h22 ax cx bξ dξ).trans (by rw [hcoc ax cx bξ dξ, sub_self])
      · refine (halt4 ![(ax, 0), (0, bξ), (0, cξ), (dx, 0)]).symm.trans ?_
        rw [hswap _ _ _ _ 1 3 (by decide), neg_eq_zero]
        refine (halt4 (![(ax, 0), (0, bξ), (0, cξ), (dx, 0)] ∘ Equiv.swap 1 3)).trans ?_
        exact (h22 ax dx cξ bξ).trans (by rw [hcoc ax dx cξ bξ, sub_self])
      · refine (halt4 ![(ax, 0), (0, bξ), (0, cξ), (0, dξ)]).symm.trans ?_
        rw [hswap _ _ _ _ 0 3 (by decide), neg_eq_zero]
        refine (halt4 (![(ax, 0), (0, bξ), (0, cξ), (0, dξ)] ∘ Equiv.swap 0 3)).trans ?_
        exact (h13 ax dξ bξ cξ).trans (by rw [hjac_dual dξ bξ cξ, LinearMap.zero_apply])
      · refine (halt4 ![(0, aξ), (bx, 0), (cx, 0), (dx, 0)]).symm.trans ?_
        rw [hswap _ _ _ _ 0 3 (by decide), neg_eq_zero]
        exact (halt4 (![(0, aξ), (bx, 0), (cx, 0), (dx, 0)] ∘ Equiv.swap 0 3)).trans
          (h31 dx bx cx aξ)
      · refine (halt4 ![(0, aξ), (bx, 0), (cx, 0), (0, dξ)]).symm.trans ?_
        rw [hswap _ _ _ _ 0 2 (by decide), neg_eq_zero]
        refine (halt4 (![(0, aξ), (bx, 0), (cx, 0), (0, dξ)] ∘ Equiv.swap 0 2)).trans ?_
        exact (h22 cx bx aξ dξ).trans (by rw [hcoc cx bx aξ dξ, sub_self])
      · refine (halt4 ![(0, aξ), (bx, 0), (0, cξ), (dx, 0)]).symm.trans ?_
        rw [hswap _ _ _ _ 0 3 (by decide), neg_eq_zero]
        refine (halt4 (![(0, aξ), (bx, 0), (0, cξ), (dx, 0)] ∘ Equiv.swap 0 3)).trans ?_
        exact (h22 dx bx cξ aξ).trans (by rw [hcoc dx bx cξ aξ, sub_self])
      · refine (halt4 ![(0, aξ), (bx, 0), (0, cξ), (0, dξ)]).symm.trans ?_
        rw [hswap _ _ _ _ 1 3 (by decide), neg_eq_zero]
        refine (halt4 (![(0, aξ), (bx, 0), (0, cξ), (0, dξ)] ∘ Equiv.swap 1 3)).trans ?_
        exact (h13 bx aξ dξ cξ).trans (by rw [hjac_dual aξ dξ cξ, LinearMap.zero_apply])
      · refine (halt4 ![(0, aξ), (0, bξ), (cx, 0), (dx, 0)]).symm.trans ?_
        rw [hswap _ _ _ _ 0 2 (by decide), neg_eq_zero]
        have hstep : alt4 (![(0, aξ), (0, bξ), (cx, 0), (dx, 0)] ∘ Equiv.swap 0 2) =
            alt4 ![(cx, 0), (0, bξ), (0, aξ), (dx, 0)] :=
          congrArg alt4 (funext fun k ↦ by fin_cases k <;> rfl)
        rw [hstep, hswap _ _ _ _ 1 3 (by decide), neg_eq_zero]
        refine (halt4 (![(cx, 0), (0, bξ), (0, aξ), (dx, 0)] ∘ Equiv.swap 1 3)).trans ?_
        exact (h22 cx dx aξ bξ).trans (by rw [hcoc cx dx aξ bξ, sub_self])
      · refine (halt4 ![(0, aξ), (0, bξ), (cx, 0), (0, dξ)]).symm.trans ?_
        rw [hswap _ _ _ _ 2 3 (by decide), neg_eq_zero]
        refine (halt4 (![(0, aξ), (0, bξ), (cx, 0), (0, dξ)] ∘ Equiv.swap 2 3)).trans ?_
        exact (h13 cx aξ bξ dξ).trans (by rw [hjac_dual aξ bξ dξ, LinearMap.zero_apply])
      · rw [h13 dx aξ bξ cξ, hjac_dual aξ bξ cξ, LinearMap.zero_apply]
      · simp [J]
    have hsplit : ∀ z : L × Module.Dual R L, z = (z.1, 0) + (0, z.2) :=
      fun z ↦ Prod.ext (add_zero z.1).symm (zero_add z.2).symm
    have hp (z : L × Module.Dual R L) :
        ((z.1, (0 : Module.Dual R L)).2 = 0 ∨ (z.1, (0 : Module.Dual R L)).1 = 0) ∧
        (((0 : L), z.2).2 = 0 ∨ ((0 : L), z.2).1 = 0) := ⟨Or.inl rfl, Or.inr rfl⟩
    have step3 (a b c : L × Module.Dual R L) (ha : a.2 = 0 ∨ a.1 = 0)
        (hb : b.2 = 0 ∨ b.1 = 0) (hc : c.2 = 0 ∨ c.1 = 0) :
        drinfeldPairing R L (J a b c) t = 0 := by
      rw [hsplit t, map_add, hpure _ _ _ _ ⟨ha, hb, hc, (hp t).1⟩,
        hpure _ _ _ _ ⟨ha, hb, hc, (hp t).2⟩, add_zero]
    have step2 (a b : L × Module.Dual R L) (ha : a.2 = 0 ∨ a.1 = 0) (hb : b.2 = 0 ∨ b.1 = 0) :
        drinfeldPairing R L (J a b w) t = 0 := by
      rw [hsplit w, hJ2, map_add, LinearMap.add_apply, step3 _ _ _ ha hb (hp w).1,
        step3 _ _ _ ha hb (hp w).2, add_zero]
    have step1 (a : L × Module.Dual R L) (ha : a.2 = 0 ∨ a.1 = 0) :
        drinfeldPairing R L (J a v w) t = 0 := by
      rw [hsplit v, hJ1, map_add, LinearMap.add_apply, step2 _ _ ha (hp v).1,
        step2 _ _ ha (hp v).2, add_zero]
    change drinfeldPairing R L (J u v w) t = 0
    rw [hsplit u, hJ0, map_add, LinearMap.add_apply, step1 _ (hp u).1, step1 _ (hp u).2, add_zero]

namespace Bialgebra

/-- The **Drinfeld double** `B.DrinfeldDouble` (`L × Module.Dual R L`) of a reflexive Lie
bialgebra `B`. -/
@[expose] def DrinfeldDouble (_B : Bialgebra R L) : Type _ := L × Module.Dual R L

namespace DrinfeldDouble

/-- Additive commutative group structure on `B.DrinfeldDouble`. -/
instance instAddCommGroup (B : Bialgebra R L) : AddCommGroup B.DrinfeldDouble :=
  inferInstanceAs (AddCommGroup (L × Module.Dual R L))

/-- `R`-module structure on `B.DrinfeldDouble`. -/
instance instModule (B : Bialgebra R L) : Module R B.DrinfeldDouble :=
  inferInstanceAs (Module R (L × Module.Dual R L))

/-- Underlying `R`-linear equivalence `B.DrinfeldDouble ≃ₗ[R] L × Module.Dual R L`. -/
def equiv (B : Bialgebra R L) : B.DrinfeldDouble ≃ₗ[R] L × Module.Dual R L :=
  LinearEquiv.refl R _

omit [Module.IsReflexive R L] in
theorem equiv_def (B : Bialgebra R L) : equiv B = LinearEquiv.refl R _ := by rfl

omit [Module.IsReflexive R L] in
theorem equiv_apply (B : Bialgebra R L) (u : B.DrinfeldDouble) : equiv B u = u := by rfl

omit [Module.IsReflexive R L] in
theorem equiv_symm_apply (B : Bialgebra R L) (u : L × Module.Dual R L) :
    (equiv B).symm u = u := by rfl

/-- Lie bracket on `B.DrinfeldDouble` induced by `drinfeldBracket B.dualBracket`. -/
instance instBracket (B : Bialgebra R L) : Bracket B.DrinfeldDouble B.DrinfeldDouble where
  bracket u v := (equiv B).symm (drinfeldBracket B.dualBracket (equiv B u) (equiv B v))

omit [Module.IsReflexive R L] in
/-- Two elements of `B.DrinfeldDouble` coincide when their images under `equiv B` agree. -/
@[ext] theorem ext {B : Bialgebra R L} {u v : B.DrinfeldDouble}
    (h : equiv B u = equiv B v) : u = v :=
  (equiv B).injective h

/-- Equality in `B.DrinfeldDouble` is equivalent to equality under `equiv B`. -/
add_decl_doc DrinfeldDouble.ext_iff

@[simp, grind =] theorem equiv_lie (B : Bialgebra R L) (u v : B.DrinfeldDouble) :
    equiv B ⁅u, v⁆ = drinfeldBracket B.dualBracket (equiv B u) (equiv B v) := by rfl

@[simp, grind =] theorem lie_equiv_symm (B : Bialgebra R L) (u v : L × Module.Dual R L) :
    ⁅(equiv B).symm u, (equiv B).symm v⁆ = (equiv B).symm (drinfeldBracket B.dualBracket u v) := by
  rfl

/-- Lie ring structure on `B.DrinfeldDouble` via `drinfeldBracket B.dualBracket`. -/
instance instLieRing (B : Bialgebra R L) : LieRing B.DrinfeldDouble where
  add_lie _ _ _ := ext <| by simp only [equiv_lie, map_add, LinearMap.add_apply]
  lie_add _ _ _ := ext <| by simp only [equiv_lie, map_add]
  lie_self _ := ext <| by simp only [equiv_lie, drinfeldBracket_self B.dualBracket_self, map_zero]
  leibniz_lie u v w := ext <| by
    simp only [equiv_lie, map_add]
    have hj := (drinfeldBracket_jacobi_iff B.dualBracket_self).mpr
      ⟨B.dualBracket_jacobi, B.cocycle⟩ (equiv B u) (equiv B v) (equiv B w)
    rw [drinfeldBracket_skew B.dualBracket_self (equiv B w) (equiv B u), map_neg,
      drinfeldBracket_skew B.dualBracket_self (equiv B w)
        (drinfeldBracket B.dualBracket (equiv B u) (equiv B v))] at hj
    rw [← sub_eq_zero, ← hj]
    abel

/-- Lie `R`-algebra structure on `B.DrinfeldDouble`. -/
instance instLieAlgebra (B : Bialgebra R L) : LieAlgebra R B.DrinfeldDouble where
  lie_smul _ _ _ := ext <| by simp only [equiv_lie, map_smul]

end DrinfeldDouble

/-- First isotropic Lie subalgebra `L ⊕ 0` inside `B.DrinfeldDouble`. -/
def inlSubalgebra (B : Bialgebra R L) : LieSubalgebra R B.DrinfeldDouble where
  carrier := {u | (DrinfeldDouble.equiv B u).2 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change (DrinfeldDouble.equiv B (u + v)).2 = 0
    rw [map_add, Prod.snd_add, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change (DrinfeldDouble.equiv B (c • u)).2 = 0
    rw [map_smul, Prod.smul_snd, hu, smul_zero]
  lie_mem' {u v} hu hv := by
    change (DrinfeldDouble.equiv B u).2 = 0 at hu
    change (DrinfeldDouble.equiv B v).2 = 0 at hv
    change (DrinfeldDouble.equiv B ⁅u, v⁆).2 = 0
    simp [DrinfeldDouble.equiv_lie, drinfeldBracket_apply, hu, hv]

@[simp, grind =] theorem mem_inlSubalgebra_iff (B : Bialgebra R L) (u : B.DrinfeldDouble) :
    u ∈ B.inlSubalgebra ↔ (DrinfeldDouble.equiv B u).2 = 0 := by rfl

/-- Second isotropic Lie subalgebra `0 ⊕ L*` inside `B.DrinfeldDouble`. -/
def inrSubalgebra (B : Bialgebra R L) : LieSubalgebra R B.DrinfeldDouble where
  carrier := {u | (DrinfeldDouble.equiv B u).1 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change (DrinfeldDouble.equiv B (u + v)).1 = 0
    rw [map_add, Prod.fst_add, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change (DrinfeldDouble.equiv B (c • u)).1 = 0
    rw [map_smul, Prod.smul_fst, hu, smul_zero]
  lie_mem' {u v} hu hv := by
    change (DrinfeldDouble.equiv B u).1 = 0 at hu
    change (DrinfeldDouble.equiv B v).1 = 0 at hv
    change (DrinfeldDouble.equiv B ⁅u, v⁆).1 = 0
    simp [DrinfeldDouble.equiv_lie, drinfeldBracket_apply, hu, hv]

@[simp, grind =] theorem mem_inrSubalgebra_iff (B : Bialgebra R L) (u : B.DrinfeldDouble) :
    u ∈ B.inrSubalgebra ↔ (DrinfeldDouble.equiv B u).1 = 0 := by rfl

/-- Canonical Lie `R`-algebra isomorphism `L ≃ₗ⁅R⁆ B.inlSubalgebra` sending `x ↦ (x, 0)`. -/
def inlLieEquiv (B : Bialgebra R L) : L ≃ₗ⁅R⁆ B.inlSubalgebra where
  toFun x := ⟨(DrinfeldDouble.equiv B).symm (x, 0), by simp⟩
  map_add' x y := Subtype.ext <| DrinfeldDouble.ext <| by simp
  map_smul' c x := Subtype.ext <| DrinfeldDouble.ext <| by simp
  invFun u := (DrinfeldDouble.equiv B u.1).1
  left_inv x := by simp
  right_inv u := Subtype.ext <| DrinfeldDouble.ext <|
    Prod.ext rfl ((mem_inlSubalgebra_iff B _).mp u.2).symm
  map_lie' {x y} := Subtype.ext <| DrinfeldDouble.ext <| by simp

@[simp, grind =] theorem inlLieEquiv_apply (B : Bialgebra R L) (x : L) :
    (B.inlLieEquiv x : B.DrinfeldDouble) = (DrinfeldDouble.equiv B).symm (x, 0) := by rfl

@[simp, grind =] theorem inlLieEquiv_symm_apply (B : Bialgebra R L) (u : B.inlSubalgebra) :
    B.inlLieEquiv.symm u = (DrinfeldDouble.equiv B u).1 := by rfl

/-- Canonical Lie `R`-algebra isomorphism `B.DualLieAlgebra ≃ₗ⁅R⁆ B.inrSubalgebra` sending
`ξ ↦ (0, ξ)`. -/
def inrLieEquiv (B : Bialgebra R L) : B.DualLieAlgebra ≃ₗ⁅R⁆ B.inrSubalgebra where
  toFun ξ := ⟨(DrinfeldDouble.equiv B).symm (0, DualLieAlgebra.equiv B ξ), by simp⟩
  map_add' ξ η := Subtype.ext <| DrinfeldDouble.ext <| by simp
  map_smul' c ξ := Subtype.ext <| DrinfeldDouble.ext <| by simp
  invFun u := (DualLieAlgebra.equiv B).symm (DrinfeldDouble.equiv B u.1).2
  left_inv ξ := by simp
  right_inv u := Subtype.ext <| DrinfeldDouble.ext <|
    Prod.ext ((mem_inrSubalgebra_iff B _).mp u.2).symm (by simp)
  map_lie' {ξ η} := Subtype.ext <| DrinfeldDouble.ext <| by simp

@[simp, grind =] theorem inrLieEquiv_apply (B : Bialgebra R L) (ξ : B.DualLieAlgebra) :
    (B.inrLieEquiv ξ : B.DrinfeldDouble) =
      (DrinfeldDouble.equiv B).symm (0, DualLieAlgebra.equiv B ξ) := by rfl

@[simp, grind =] theorem inrLieEquiv_symm_apply (B : Bialgebra R L) (u : B.inrSubalgebra) :
    B.inrLieEquiv.symm u = (DualLieAlgebra.equiv B).symm (DrinfeldDouble.equiv B u).2 := by rfl

/-- Canonical `ManinTriple` associated to a reflexive Lie bialgebra `B` on its Drinfeld double. -/
def toManinTriple (B : Bialgebra R L) :
    ManinTriple R B.DrinfeldDouble B.inlSubalgebra B.inrSubalgebra where
  pairing := (drinfeldPairing R L).compl₁₂ (DrinfeldDouble.equiv B).toLinearMap
    (DrinfeldDouble.equiv B).toLinearMap
  isSymm := ⟨fun u v ↦ (drinfeldPairing_isSymm (R := R) (M := L)).eq _ _⟩
  nondegenerate := by
    let P := (drinfeldPairing R L).compl₁₂ (DrinfeldDouble.equiv B).toLinearMap
      (DrinfeldDouble.equiv B).toLinearMap
    have hsymm : P.IsSymm := ⟨fun u v ↦ (drinfeldPairing_isSymm (R := R) (M := L)).eq _ _⟩
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsymm.isRefl).mpr ?_
    intro u hu
    apply DrinfeldDouble.ext
    rw [map_zero]
    apply drinfeldPairing_nondegenerate.1 (DrinfeldDouble.equiv B u)
    intro v
    simpa [P, LinearMap.compl₁₂_apply] using hu ((DrinfeldDouble.equiv B).symm v)
  lieInvariant u v w := by
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, DrinfeldDouble.equiv_lie]
    exact drinfeldPairing_lieInvariant B.dualBracket_self _ _ _
  isotropic_left u hu v hv := by
    rw [mem_inlSubalgebra_iff] at hu hv
    simp [LinearMap.compl₁₂_apply, hu, hv]
  isotropic_right u hu v hv := by
    rw [mem_inrSubalgebra_iff] at hu hv
    simp [LinearMap.compl₁₂_apply, hu, hv]
  isCompl := by
    refine IsCompl.of_eq ?_ ?_
    · ext u
      simp only [Submodule.mem_inf, Submodule.mem_bot, LieSubalgebra.mem_toSubmodule,
        mem_inlSubalgebra_iff, mem_inrSubalgebra_iff]
      refine ⟨fun ⟨hu₂, hu₁⟩ ↦ DrinfeldDouble.ext (Prod.ext hu₁ hu₂), fun h ↦ ?_⟩
      subst h; simp
    · ext u
      simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, LieSubalgebra.mem_toSubmodule,
        mem_inlSubalgebra_iff, mem_inrSubalgebra_iff]
      refine ⟨(DrinfeldDouble.equiv B).symm ((DrinfeldDouble.equiv B u).1, 0), by simp,
        (DrinfeldDouble.equiv B).symm (0, (DrinfeldDouble.equiv B u).2), by simp, ?_⟩
      apply DrinfeldDouble.ext
      simp

theorem toManinTriple_pairing (B : Bialgebra R L) :
    B.toManinTriple.pairing =
      (drinfeldPairing R L).compl₁₂ (DrinfeldDouble.equiv B).toLinearMap
        (DrinfeldDouble.equiv B).toLinearMap := by rfl

@[simp, grind =] theorem toManinTriple_pairing_apply (B : Bialgebra R L)
    (u v : B.DrinfeldDouble) :
    B.toManinTriple.pairing u v =
      (DrinfeldDouble.equiv B u).2 (DrinfeldDouble.equiv B v).1 +
        (DrinfeldDouble.equiv B v).2 (DrinfeldDouble.equiv B u).1 := by rfl

/-- On the Drinfeld double Manin triple `B.toManinTriple`, the pairing-induced duality map
`B.inrSubalgebra →ₗ[R] Module.Dual R B.inlSubalgebra` is bijective. -/
theorem bijective_dualMap_toManinTriple (B : Bialgebra R L) :
    Function.Bijective B.toManinTriple.dualMap := by
  refine ⟨B.toManinTriple.dualMap_injective, fun α ↦ ?_⟩
  let ξ : Module.Dual R L := α.comp B.inlLieEquiv.toLinearEquiv.toLinearMap
  refine ⟨B.inrLieEquiv ((DualLieAlgebra.equiv B).symm ξ), LinearMap.ext fun u ↦ ?_⟩
  have hu : u = B.inlLieEquiv (B.inlLieEquiv.symm u) := (B.inlLieEquiv.apply_symm_apply u).symm
  let x : L := B.inlLieEquiv.symm u
  have h1 : DrinfeldDouble.equiv B (B.inlLieEquiv x).1 = (x, 0) :=
    (DrinfeldDouble.equiv B).apply_symm_apply (x, 0)
  have h2 : DrinfeldDouble.equiv B (B.inrLieEquiv ((DualLieAlgebra.equiv B).symm ξ)).1 =
      (0, ξ) := by
    change DrinfeldDouble.equiv B
      ((DrinfeldDouble.equiv B).symm (0, DualLieAlgebra.equiv B ((DualLieAlgebra.equiv B).symm ξ)))
      = (0, ξ)
    simp
  change (drinfeldPairing R L) (DrinfeldDouble.equiv B u.1)
    (DrinfeldDouble.equiv B (B.inrLieEquiv ((DualLieAlgebra.equiv B).symm ξ)).1) = α u
  conv_lhs => rw [hu]
  rw [h1, h2, drinfeldPairing_apply, LinearMap.zero_apply, zero_add]
  exact congrArg α hu.symm

end Bialgebra

end DrinfeldDoubleConstruction

/-! ### 4. Non-Abelian Two-Dimensional Borel Lie Bialgebra Witness (`AffOne R`) -/

section AffOneWitness

/-- The two-dimensional non-abelian affine/Borel Lie algebra `𝔞𝔣𝔣(1, R) = R × R` with bracket
`[(a₁, a₂), (b₁, b₂)] = (a₁ * b₂ - a₂ * b₁, 0)`. -/
@[expose] def AffOne (R : Type*) : Type _ := R × R

namespace AffOne

section ImplicitRing
variable {R : Type*} [CommRing R]

/-- Additive commutative group structure on `AffOne R`. -/
instance instAddCommGroup : AddCommGroup (AffOne R) :=
  inferInstanceAs (AddCommGroup (R × R))

/-- `R`-module structure on `AffOne R`. -/
instance instModule : Module R (AffOne R) :=
  inferInstanceAs (Module R (R × R))

/-- Underlying `R`-linear equivalence `AffOne R ≃ₗ[R] R × R`. -/
def equiv : AffOne R ≃ₗ[R] R × R := LinearEquiv.refl R (R × R)

end ImplicitRing

theorem equiv_def {R : Type*} [CommRing R] :
    (equiv : AffOne R ≃ₗ[R] R × R) = LinearEquiv.refl R (R × R) := by rfl

theorem equiv_apply {R : Type*} [CommRing R] (p : AffOne R) : equiv p = p := by rfl

theorem equiv_symm_apply {R : Type*} [CommRing R] (p : R × R) : equiv.symm p = p := by rfl

/-- First basis element `e₁ = (1, 0)` of `AffOne R`. -/
def e1 (R : Type*) [CommRing R] : AffOne R := equiv.symm (1, 0)

/-- Second basis element `e₂ = (0, 1)` of `AffOne R`. -/
def e2 (R : Type*) [CommRing R] : AffOne R := equiv.symm (0, 1)

@[simp, grind =] theorem equiv_e1 {R : Type*} [CommRing R] : equiv (e1 R) = (1, 0) := by rfl

@[simp, grind =] theorem equiv_e2 {R : Type*} [CommRing R] : equiv (e2 R) = (0, 1) := by rfl

/-- First dual basis functional `e¹ : AffOne R →ₗ[R] R` sending `(a₁, a₂)` to `a₁`. -/
def e1Dual (R : Type*) [CommRing R] : Module.Dual R (AffOne R) :=
  (LinearMap.fst R R R).comp equiv.toLinearMap

/-- Second dual basis functional `e² : AffOne R →ₗ[R] R` sending `(a₁, a₂)` to `a₂`. -/
def e2Dual (R : Type*) [CommRing R] : Module.Dual R (AffOne R) :=
  (LinearMap.snd R R R).comp equiv.toLinearMap

@[simp, grind =] theorem e1Dual_apply {R : Type*} [CommRing R] (p : AffOne R) :
    e1Dual R p = (equiv p).1 := by rfl

@[simp, grind =] theorem e2Dual_apply {R : Type*} [CommRing R] (p : AffOne R) :
    e2Dual R p = (equiv p).2 := by rfl

@[grind =] theorem e1Dual_e1 {R : Type*} [CommRing R] : e1Dual R (e1 R) = 1 := by simp

@[grind =] theorem e1Dual_e2 {R : Type*} [CommRing R] : e1Dual R (e2 R) = 0 := by simp

@[grind =] theorem e2Dual_e1 {R : Type*} [CommRing R] : e2Dual R (e1 R) = 0 := by simp

@[grind =] theorem e2Dual_e2 {R : Type*} [CommRing R] : e2Dual R (e2 R) = 1 := by simp

/-- Standard `R`-basis `(e₁, e₂) = ((1, 0), (0, 1))` of `AffOne R`. -/
def basis (R : Type*) [CommRing R] : Module.Basis (Fin 2) R (AffOne R) :=
  Module.Basis.ofEquivFun
    { toFun p i := if i = 0 then (equiv p).1 else (equiv p).2
      map_add' p q := funext fun i ↦ by fin_cases i <;> simp
      map_smul' c p := funext fun i ↦ by fin_cases i <;> simp
      invFun f := equiv.symm (f 0, f 1)
      left_inv p := equiv.injective (Prod.ext rfl rfl)
      right_inv f := funext fun i ↦ by fin_cases i <;> rfl }

theorem basis_apply {R : Type*} [CommRing R] (i : Fin 2) :
    basis R i = if i = 0 then e1 R else e2 R := by
  fin_cases i <;> simp [basis, Module.Basis.coe_ofEquivFun, e1, e2]

@[simp, grind =] theorem basis_zero {R : Type*} [CommRing R] : basis R 0 = e1 R := by
  simp [basis_apply]

@[simp, grind =] theorem basis_one {R : Type*} [CommRing R] : basis R 1 = e2 R := by
  simp [basis_apply]

theorem basis_repr {R : Type*} [CommRing R] (p : AffOne R) (i : Fin 2) :
    (basis R).repr p i = if i = 0 then (equiv p).1 else (equiv p).2 := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]

@[simp, grind =] theorem basis_repr_zero {R : Type*} [CommRing R] (p : AffOne R) :
    (basis R).repr p 0 = (equiv p).1 := by
  simp [basis_repr]

@[simp, grind =] theorem basis_repr_one {R : Type*} [CommRing R] (p : AffOne R) :
    (basis R).repr p 1 = (equiv p).2 := by
  simp [basis_repr]

section LieInstances
variable {R : Type*} [CommRing R]

/-- Finite `R`-module instance on `AffOne R`. -/
instance instModuleFinite : Module.Finite R (AffOne R) :=
  Module.Finite.of_basis (basis R)

/-- Free `R`-module instance on `AffOne R`. -/
instance instModuleFree : Module.Free R (AffOne R) :=
  Module.Free.of_basis (basis R)

/-- Reflexive `R`-module instance on `AffOne R = R × R`. -/
instance instIsReflexive : Module.IsReflexive R (AffOne R) where
  bijective_dual_eval' := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun Φ ↦ equiv.symm (Φ (e1Dual R), Φ (e2Dual R)),
        fun p ↦ equiv.injective (Prod.ext rfl rfl), fun Φ ↦ LinearMap.ext fun ξ ↦ ?_⟩
    have hξ : ξ = ξ (e1 R) • e1Dual R + ξ (e2 R) • e2Dual R := by
      ext q
      have hq : q = (equiv q).1 • e1 R + (equiv q).2 • e2 R := by
        apply equiv.injective
        simp
      conv_lhs => rw [hq, map_add, map_smul, map_smul]
      simp [smul_eq_mul, mul_comm]
    have heq : equiv.symm (Φ (e1Dual R), Φ (e2Dual R)) =
        Φ (e1Dual R) • e1 R + Φ (e2Dual R) • e2 R := by
      apply equiv.injective
      simp
    change ξ (equiv.symm (Φ (e1Dual R), Φ (e2Dual R))) = Φ ξ
    rw [heq, map_add, map_smul, map_smul]
    conv_rhs => rw [hξ, map_add, map_smul, map_smul]
    simp [smul_eq_mul, mul_comm]

/-- Non-abelian Lie bracket `[(a₁, a₂), (b₁, b₂)] = (a₁ * b₂ - a₂ * b₁, 0)` on `AffOne R`. -/
instance instBracket : Bracket (AffOne R) (AffOne R) where
  bracket p q := equiv.symm ((equiv p).1 * (equiv q).2 - (equiv p).2 * (equiv q).1, 0)

/-- Two elements of `AffOne R` coincide when their images under `equiv` agree. -/
@[ext] theorem ext {p q : AffOne R} (h : equiv p = equiv q) : p = q :=
  equiv.injective h

/-- Equality in `AffOne R` is equivalent to equality under `equiv`. -/
add_decl_doc AffOne.ext_iff

@[simp, grind =] theorem equiv_lie (p q : AffOne R) :
    equiv ⁅p, q⁆ = ((equiv p).1 * (equiv q).2 - (equiv p).2 * (equiv q).1, 0) := by rfl

/-- Non-abelian Lie ring structure on `AffOne R`. -/
instance instLieRing : LieRing (AffOne R) where
  add_lie _ _ _ := ext <| Prod.ext (by simp [equiv_lie]; ring) (by simp [equiv_lie])
  lie_add _ _ _ := ext <| Prod.ext (by simp [equiv_lie]; ring) (by simp [equiv_lie])
  lie_self _ := ext <| Prod.ext (by simp [equiv_lie]; ring) (by simp [equiv_lie])
  leibniz_lie _ _ _ := ext <| Prod.ext (by simp [equiv_lie]; ring) (by simp [equiv_lie])

/-- Lie `R`-algebra structure on `AffOne R`. -/
instance instLieAlgebra : LieAlgebra R (AffOne R) where
  lie_smul _ _ _ := ext <| Prod.ext (by simp [equiv_lie, smul_eq_mul]; ring) (by simp [equiv_lie])

end LieInstances

/-- Non-abelian bracket relation `⁅e₁, e₂⁆ = e₁` in `AffOne R`. -/
theorem lie_e1_e2 (R : Type*) [CommRing R] : ⁅e1 R, e2 R⁆ = e1 R :=
  ext <| Prod.ext (by simp) (by simp)

/-- Over any nontrivial commutative ring `R`, the bracket `⁅e₁, e₂⁆` in `AffOne R` is nonzero. -/
theorem lie_e1_e2_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ⁅e1 R, e2 R⁆ ≠ 0 := by
  rw [lie_e1_e2]
  intro h
  have h1 : (equiv (e1 R)).1 = (equiv (0 : AffOne R)).1 := congrArg (fun z ↦ (equiv z).1) h
  simp at h1

/-- Non-trivial Lie bialgebra structure on `AffOne R` with dual bracket `[e¹, e²]_* = e¹`. -/
def bialgebra (R : Type*) [CommRing R] : Bialgebra R (AffOne R) where
  dualBracket :=
    { toFun ξ :=
        { toFun η :=
            { toFun p := (ξ (e1 R) * η (e2 R) - ξ (e2 R) * η (e1 R)) * (equiv p).1
              map_add' p q := by simp only [map_add, Prod.fst_add]; ring
              map_smul' c p := by simp [smul_eq_mul]; ring }
          map_add' η₁ η₂ := LinearMap.ext fun p ↦ by simp; ring
          map_smul' c η := LinearMap.ext fun p ↦ by simp [smul_eq_mul]; ring }
      map_add' ξ₁ ξ₂ := LinearMap.ext fun η ↦ LinearMap.ext fun p ↦ by simp; ring
      map_smul' c ξ := LinearMap.ext fun η ↦ LinearMap.ext fun p ↦ by simp [smul_eq_mul]; ring }
  dualBracket_self ξ := LinearMap.ext fun p ↦ by simp; ring
  dualBracket_jacobi ξ η ζ := LinearMap.ext fun p ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, equiv_e1, equiv_e2,
      LinearMap.zero_apply]
    ring
  cocycle x y ξ η := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.Dual.lie_apply, equiv_lie]
    have hx0 : ⁅x, e1 R⁆ = -(equiv x).2 • e1 R :=
      ext <| Prod.ext (by simp [smul_eq_mul]) (by simp)
    have hx1 : ⁅x, e2 R⁆ = (equiv x).1 • e1 R :=
      ext <| Prod.ext (by simp [smul_eq_mul]) (by simp)
    have hy0 : ⁅y, e1 R⁆ = -(equiv y).2 • e1 R :=
      ext <| Prod.ext (by simp [smul_eq_mul]) (by simp)
    have hy1 : ⁅y, e2 R⁆ = (equiv y).1 • e1 R :=
      ext <| Prod.ext (by simp [smul_eq_mul]) (by simp)
    rw [hx0, hx1, hy0, hy1]
    simp only [map_smul, smul_eq_mul]
    ring

@[simp, grind =] theorem dualBracket_apply {R : Type*} [CommRing R]
    (ξ η : Module.Dual R (AffOne R)) (p : AffOne R) :
    (bialgebra R).dualBracket ξ η p =
      (ξ (e1 R) * η (e2 R) - ξ (e2 R) * η (e1 R)) * (equiv p).1 := by rfl

/-- Over any commutative ring `R`, the dual bracket of `AffOne.bialgebra R` satisfies
`[e¹, e²]_* = e¹`. -/
theorem dualBracket_e1Dual_e2Dual (R : Type*) [CommRing R] :
    (bialgebra R).dualBracket (e1Dual R) (e2Dual R) = e1Dual R :=
  LinearMap.ext fun p ↦ by simp

/-- Over any nontrivial commutative ring `R`, `[e¹, e²]_*` in `AffOne.bialgebra R` is nonzero. -/
theorem dualBracket_e1Dual_e2Dual_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (bialgebra R).dualBracket (e1Dual R) (e2Dual R) ≠ 0 := by
  rw [dualBracket_e1Dual_e2Dual]
  intro h
  have h1 := congr($h (e1 R))
  simp at h1

/-- Over any nontrivial commutative ring `R`, the cobracket of `AffOne.bialgebra R` is nonzero. -/
theorem cobracket_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (bialgebra R).cobracket ≠ 0 := by
  intro h0
  have hval := congr(($h0 (e1 R)) ![e1Dual R, e2Dual R])
  rw [Bialgebra.cobracket_apply, dualBracket_e1Dual_e2Dual] at hval
  simp at hval

/-- Canonical four-dimensional Drinfeld double `ManinTriple` of `AffOne.bialgebra R`. -/
def maninTriple (R : Type*) [CommRing R] :
    ManinTriple R (bialgebra R).DrinfeldDouble (bialgebra R).inlSubalgebra
      (bialgebra R).inrSubalgebra :=
  (bialgebra R).toManinTriple

theorem maninTriple_def (R : Type*) [CommRing R] :
    maninTriple R = (bialgebra R).toManinTriple := by rfl

theorem maninTriple_pairing (R : Type*) [CommRing R] :
    (maninTriple R).pairing =
      (drinfeldPairing R (AffOne R)).compl₁₂
        (Bialgebra.DrinfeldDouble.equiv (bialgebra R)).toLinearMap
        (Bialgebra.DrinfeldDouble.equiv (bialgebra R)).toLinearMap := by rfl

@[simp, grind =] theorem maninTriple_pairing_apply {R : Type*} [CommRing R]
    (u v : (bialgebra R).DrinfeldDouble) :
    (maninTriple R).pairing u v =
      (Bialgebra.DrinfeldDouble.equiv (bialgebra R) u).2
          (Bialgebra.DrinfeldDouble.equiv (bialgebra R) v).1 +
        (Bialgebra.DrinfeldDouble.equiv (bialgebra R) v).2
          (Bialgebra.DrinfeldDouble.equiv (bialgebra R) u).1 := by rfl

/-- Symmetry of the canonical Drinfeld double pairing on `AffOne.maninTriple R`. -/
theorem maninTriple_isSymm (R : Type*) [CommRing R] :
    (maninTriple R).pairing.IsSymm :=
  (maninTriple R).isSymm

/-- Nondegeneracy of the canonical Drinfeld double pairing on `AffOne.maninTriple R`. -/
theorem maninTriple_nondegenerate (R : Type*) [CommRing R] :
    (maninTriple R).pairing.Nondegenerate :=
  (maninTriple R).nondegenerate

/-- On `AffOne.maninTriple R`, the pairing-induced duality map is bijective. -/
theorem bijective_dualMap_maninTriple (R : Type*) [CommRing R] :
    Function.Bijective (maninTriple R).dualMap :=
  (bialgebra R).bijective_dualMap_toManinTriple

end AffOne

end AffOneWitness

end LieAlgebra
