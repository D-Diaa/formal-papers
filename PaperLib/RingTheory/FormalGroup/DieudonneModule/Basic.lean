module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Semilinear Dieudonné Modules, Morphisms, Equivalences, and Submodules

Semilinear Dieudonné $(F, V)$-modules over a commutative ring $W$ equipped with a ring endomorphism
$\sigma : W \to W$ at parameter $p \in \mathbb{N}$, twisted semilinearity of Verschiebung over an
automorphism $e : W \simeq_{+\ast} W$, Dieudonné homomorphisms with fixed-ring module and
endomorphism algebra structures, Dieudonné equivalences, direct sums (products), invariant
Dieudonné submodules, and quotient Dieudonné modules.

## Main declarations

- `DieudonneModule`, `DieudonneModule.verschiebungSemilinear`, `DieudonneModule.instProd`.
- `DieudonneHom`, `DieudonneHom.instAddCommGroup`, `DieudonneHom.instModuleFixed`,
  `DieudonneHom.instModuleId`, `DieudonneHom.fixedSubmodule`, `DieudonneHom.idSubmodule`,
  `DieudonneHom.instRing`, `DieudonneHom.instAlgebraFixed`, `DieudonneHom.instAlgebraId`.
- `DieudonneEquiv`, `DieudonneEquiv.ofBijective`.
- `Submodule.IsDieudonneSubmodule`, `Submodule.instDieudonneModule`,
  `Submodule.Quotient.instDieudonneModule`, `Submodule.subtypeDieudonneHom`,
  `Submodule.mkQDieudonneHom`.
-/

@[expose] public section

/-! ### Semilinear Dieudonné modules and twisted linearity -/

/-- A semilinear Dieudonné module at parameter $p \in \mathbb{N}$ over a commutative ring $W$
equipped with $\sigma : W \to W$ is a $W$-module $M$ with a $\sigma$-semilinear Frobenius map
$\mathcal{F} : M \to M$ and an additive Verschiebung map $\mathcal{V} : M \to M$ satisfying
$\mathcal{V}(\sigma(w) \cdot x) = w \cdot \mathcal{V}(x)$ and
$\mathcal{F}(\mathcal{V}(x)) = \mathcal{V}(\mathcal{F}(x)) = p \cdot x$. -/
class DieudonneModule (p : ℕ) {W : Type*} [CommRing W] (σ : W →+* W) (M : Type*)
    [AddCommGroup M] [Module W M] where
  /-- The $\sigma$-semilinear Frobenius operator $\mathcal{F} : M \to M$. -/
  frob : M →ₛₗ[σ] M
  /-- The additive Verschiebung operator $\mathcal{V} : M \to M$. -/
  verschiebung : M →+ M
  /-- Twisted scalar rule $\mathcal{V}(\sigma(w) \cdot x) = w \cdot \mathcal{V}(x)$. -/
  verschiebung_smul (w : W) (x : M) : verschiebung (σ w • x) = w • verschiebung x
  /-- Composite identity $\mathcal{F}(\mathcal{V}(x)) = p \cdot x$. -/
  frob_verschiebung (x : M) : frob (verschiebung x) = (p : W) • x
  /-- Composite identity $\mathcal{V}(\mathcal{F}(x)) = p \cdot x$. -/
  verschiebung_frob (x : M) : verschiebung (frob x) = (p : W) • x

namespace DieudonneModule
section Endomorphism
variable (p : ℕ) {W : Type*} [CommRing W] (σ : W →+* W) {M : Type*}
  [AddCommGroup M] [Module W M] [DieudonneModule p σ M]
/-- Applying $\mathcal{F}$ after $\mathcal{V}$ acts as scalar multiplication by $p$. -/
@[simp, grind =] theorem frob_verschiebung_apply (x : M) :
    frob p (σ := σ) (verschiebung p σ x) = (p : W) • x := frob_verschiebung x

/-- Applying $\mathcal{V}$ after $\mathcal{F}$ acts as scalar multiplication by $p$. -/
@[simp, grind =] theorem verschiebung_frob_apply (x : M) :
    verschiebung p σ (frob p (σ := σ) x) = (p : W) • x := verschiebung_frob x

/-- Verschiebung pulls $\sigma(w)$ out as scalar multiplication by $w$. -/
@[simp, grind =] theorem verschiebung_sigma_smul (w : W) (x : M) :
    verschiebung p σ (σ w • x) = w • verschiebung p σ x := verschiebung_smul w x
end Endomorphism

section Automorphism
variable {W : Type*} [CommRing W] (e : W ≃+* W) {M : Type*} [AddCommGroup M] [Module W M]

/-- Over $e : W \simeq_{+\ast} W$, an additive map $\mathcal{V} : M \to M$ satisfies
$\mathcal{V}(e(w) \cdot x) = w \cdot \mathcal{V}(x)$ for all $w, x$ iff
$\mathcal{V}(w \cdot x) = e^{-1}(w) \cdot \mathcal{V}(x)$ for all $w, x$. -/
theorem verschiebung_smul_iff_symm_smul (V : M →+ M) :
    (∀ (w : W) (x : M), V (e w • x) = w • V x) ↔
      ∀ (w : W) (x : M), V (w • x) = e.symm w • V x :=
  ⟨fun h w x ↦ by simpa using h (e.symm w) x, fun h w x ↦ by simpa using h (e w) x⟩

/-- In a Dieudonné module over $e : W \simeq_{+\ast} W$, Verschiebung satisfies
$\mathcal{V}(w \cdot x) = e^{-1}(w) \cdot \mathcal{V}(x)$. -/
theorem verschiebung_smul_symm (p : ℕ) [DieudonneModule p e.toRingHom M] (w : W) (x : M) :
    verschiebung p e.toRingHom (w • x) = e.symm w • verschiebung p e.toRingHom x :=
  (verschiebung_smul_iff_symm_smul e (verschiebung p e.toRingHom)).mp
    (fun r y ↦ verschiebung_smul r y) w x

variable (M) in
/-- Bundled $e^{-1}$-semilinear Verschiebung map over $e : W \simeq_{+\ast} W$. -/
def verschiebungSemilinear (p : ℕ) [DieudonneModule p e.toRingHom M] :
    M →ₛₗ[e.symm.toRingHom] M :=
  ⟨⟨verschiebung p e.toRingHom, map_add (verschiebung p e.toRingHom)⟩,
    verschiebung_smul_symm e p⟩

/-- Definitional unfolding of `DieudonneModule.verschiebungSemilinear`. -/
theorem verschiebungSemilinear_def (p : ℕ) [DieudonneModule p e.toRingHom M] :
    verschiebungSemilinear e M p =
      ⟨⟨verschiebung p e.toRingHom, map_add _⟩, verschiebung_smul_symm e p⟩ := rfl

/-- Evaluating `verschiebungSemilinear e M p` agrees with `verschiebung p e.toRingHom`. -/
@[simp, grind =] theorem verschiebungSemilinear_apply (p : ℕ) [DieudonneModule p e.toRingHom M]
    (x : M) : verschiebungSemilinear e M p x = verschiebung p e.toRingHom x := rfl
end Automorphism
end DieudonneModule

/-! ### Dieudonné homomorphisms, module structures, and endomorphism algebras -/

/-- A homomorphism of Dieudonné modules over $(W, \sigma)$ at $p$ is a $W$-linear map commuting
with both $\mathcal{F}$ and $\mathcal{V}$. -/
structure DieudonneHom (p : ℕ) {W : Type*} [CommRing W] (σ : W →+* W) (M N : Type*)
    [AddCommGroup M] [Module W M] [DieudonneModule p σ M]
    [AddCommGroup N] [Module W N] [DieudonneModule p σ N] extends M →ₗ[W] N where
  /-- Equivariance with respect to $\mathcal{F}$. -/
  map_frob' (x : M) : toLinearMap (DieudonneModule.frob p (σ := σ) x) =
    DieudonneModule.frob p (σ := σ) (toLinearMap x)
  /-- Equivariance with respect to $\mathcal{V}$. -/
  map_verschiebung' (x : M) : toLinearMap (DieudonneModule.verschiebung p σ x) =
    DieudonneModule.verschiebung p σ (toLinearMap x)

namespace DieudonneHom
section Basic
variable {p : ℕ} {W : Type*} [CommRing W] {σ : W →+* W} {M N P Q : Type*}
  [AddCommGroup M] [Module W M] [DieudonneModule p σ M] [AddCommGroup N] [Module W N]
  [DieudonneModule p σ N] [AddCommGroup P] [Module W P] [DieudonneModule p σ P]
  [AddCommGroup Q] [Module W Q] [DieudonneModule p σ Q]

/-- `FunLike` instance on `DieudonneHom`. -/
instance instFunLike : FunLike (DieudonneHom p σ M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance on `DieudonneHom`. -/
instance instLinearMapClass : LinearMapClass (DieudonneHom p σ M N) W M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two Dieudonné homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : DieudonneHom p σ M N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluating `f.toLinearMap` agrees with evaluating `f`. -/
@[simp, grind =] theorem toLinearMap_apply (f : DieudonneHom p σ M N) (x : M) :
    f.toLinearMap x = f x := rfl

/-- Coercing `f.toLinearMap` to a function agrees with coercing `f`. -/
@[simp] theorem coe_toLinearMap (f : DieudonneHom p σ M N) : ⇑f.toLinearMap = f := rfl

/-- Evaluating `DieudonneHom.mk f hf hv` applies the underlying linear map `f`. -/
@[simp, grind =] theorem mk_apply (f : M →ₗ[W] N)
    (hf : ∀ x, f (DieudonneModule.frob p (σ := σ) x) = DieudonneModule.frob p (σ := σ) (f x))
    (hv : ∀ x, f (DieudonneModule.verschiebung p σ x) = DieudonneModule.verschiebung p σ (f x))
    (x : M) : (DieudonneHom.mk f hf hv) x = f x := rfl

/-- A Dieudonné homomorphism commutes with Frobenius $\mathcal{F}$. -/
@[simp, grind =] theorem map_frob (f : DieudonneHom p σ M N) (x : M) :
    f (DieudonneModule.frob p (σ := σ) x) =
      DieudonneModule.frob p (σ := σ) (f x) := f.map_frob' x

/-- A Dieudonné homomorphism commutes with Verschiebung $\mathcal{V}$. -/
@[simp, grind =] theorem map_verschiebung (f : DieudonneHom p σ M N) (x : M) :
    f (DieudonneModule.verschiebung p σ x) = DieudonneModule.verschiebung p σ (f x) :=
  f.map_verschiebung' x

variable (p σ M) in
/-- Identity Dieudonné homomorphism on $M$. -/
def id : DieudonneHom p σ M M := ⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `DieudonneHom.id`. -/
theorem id_def : id p σ M = ⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- The identity Dieudonné homomorphism acts as the identity function. -/
@[simp, grind =] theorem id_apply (x : M) : id p σ M x = x := rfl

/-- The underlying linear map of `DieudonneHom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id : (id p σ M).toLinearMap = LinearMap.id := rfl

/-- Composition of Dieudonné homomorphisms. -/
def comp (g : DieudonneHom p σ N P) (f : DieudonneHom p σ M N) : DieudonneHom p σ M P :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Composition of Dieudonné homomorphisms acts by function composition. -/
@[simp, grind =] theorem comp_apply (g : DieudonneHom p σ N P)
    (f : DieudonneHom p σ M N) (x : M) :
    g.comp f x = g (f x) := rfl

/-- The underlying linear map of `g.comp f` is `g.toLinearMap.comp f.toLinearMap`. -/
@[simp] theorem toLinearMap_comp (g : DieudonneHom p σ N P) (f : DieudonneHom p σ M N) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Right identity law for composition of Dieudonné homomorphisms. -/
@[simp] theorem comp_id (f : DieudonneHom p σ M N) : f.comp (id p σ M) = f := by ext; rfl

/-- Left identity law for composition of Dieudonné homomorphisms. -/
@[simp] theorem id_comp (f : DieudonneHom p σ M N) : (id p σ N).comp f = f := by ext; rfl

/-- Composition of Dieudonné homomorphisms is associative. -/
theorem comp_assoc (h : DieudonneHom p σ P Q) (g : DieudonneHom p σ N P)
    (f : DieudonneHom p σ M N) : (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Zero Dieudonné homomorphism. -/
instance instZero : Zero (DieudonneHom p σ M N) :=
  ⟨⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- Pointwise addition of Dieudonné homomorphisms. -/
instance instAdd : Add (DieudonneHom p σ M N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap,
    fun _ ↦ by simp [map_add], fun _ ↦ by simp [map_add]⟩⟩

/-- Pointwise negation of Dieudonné homomorphisms. -/
instance instNeg : Neg (DieudonneHom p σ M N) :=
  ⟨fun f ↦ ⟨-f.toLinearMap, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- Pointwise subtraction of Dieudonné homomorphisms. -/
instance instSub : Sub (DieudonneHom p σ M N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap,
    fun _ ↦ by simp [map_sub], fun _ ↦ by simp [map_sub]⟩⟩

/-- Natural-number scalar multiplication on `DieudonneHom p σ M N`. -/
instance instSMulNat : SMul ℕ (DieudonneHom p σ M N) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap,
    fun _ ↦ by simp [map_nsmul], fun _ ↦ by simp [map_nsmul]⟩⟩

/-- Integer scalar multiplication on `DieudonneHom p σ M N`. -/
instance instSMulInt : SMul ℤ (DieudonneHom p σ M N) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap,
    fun _ ↦ by simp [map_zsmul], fun _ ↦ by simp [map_zsmul]⟩⟩

/-- Evaluating the zero Dieudonné homomorphism yields `0`. -/
@[simp, grind =] theorem zero_apply (x : M) : (0 : DieudonneHom p σ M N) x = 0 := rfl

/-- Addition of Dieudonné homomorphisms is evaluated pointwise. -/
@[simp, grind =] theorem add_apply (f g : DieudonneHom p σ M N) (x : M) :
    (f + g) x = f x + g x := rfl

/-- Negation of a Dieudonné homomorphism is evaluated pointwise. -/
@[simp, grind =] theorem neg_apply (f : DieudonneHom p σ M N) (x : M) : (-f) x = -f x := rfl

/-- Subtraction of Dieudonné homomorphisms is evaluated pointwise. -/
@[simp, grind =] theorem sub_apply (f g : DieudonneHom p σ M N) (x : M) :
    (f - g) x = f x - g x := rfl

/-- Additive abelian group structure on `DieudonneHom p σ M N`. -/
instance instAddCommGroup : AddCommGroup (DieudonneHom p σ M N) :=
  Function.Injective.addCommGroup toLinearMap (fun _ _ h ↦ ext fun x ↦ congr($h x))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Scalar multiplication by $W^{\sigma = \mathrm{id}}$ on `DieudonneHom p σ M N`. -/
instance instSMulFixed : SMul (σ.eqLocus (RingHom.id W)) (DieudonneHom p σ M N) where
  smul c f :=
    have hc : σ (c : W) = (c : W) := c.2
    ⟨(c : W) • f.toLinearMap,
      fun x ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, map_frob, map_smulₛₗ, hc],
      fun x ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, map_verschiebung]
        rw [← DieudonneModule.verschiebung_sigma_smul p σ (c : W) (f x), hc]⟩

/-- Scalar multiplication by $W^{\sigma = \mathrm{id}}$ on Dieudonné homomorphisms is pointwise. -/
@[simp, grind =] theorem smulFixed_apply (c : σ.eqLocus (RingHom.id W))
    (f : DieudonneHom p σ M N) (x : M) : (c • f) x = (c : W) • f x := rfl

/-- Module structure over $W^{\sigma = \mathrm{id}}$ on `DieudonneHom p σ M N`. -/
instance instModuleFixed : Module (σ.eqLocus (RingHom.id W)) (DieudonneHom p σ M N) :=
  Function.Injective.module (σ.eqLocus (RingHom.id W))
    ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ext fun x ↦ congr($h x)) (fun _ _ ↦ rfl)

variable (p σ M N) in
/-- The $W^{\sigma = \mathrm{id}}$-submodule of $\mathrm{Hom}_W(M, N)$ of Dieudonné morphisms. -/
def fixedSubmodule : Submodule (σ.eqLocus (RingHom.id W)) (M →ₗ[W] N) :=
  LinearMap.range
    ({ toFun := toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      DieudonneHom p σ M N →ₗ[σ.eqLocus (RingHom.id W)] M →ₗ[W] N)

/-- A $W$-linear map lies in `fixedSubmodule p σ M N` iff it commutes with $\mathcal{F}$ and
$\mathcal{V}$. -/
@[grind =] theorem mem_fixedSubmodule_iff {f : M →ₗ[W] N} :
    f ∈ fixedSubmodule p σ M N ↔
      (∀ x, f (DieudonneModule.frob p (σ := σ) x) = DieudonneModule.frob p (σ := σ) (f x)) ∧
        ∀ x, f (DieudonneModule.verschiebung p σ x) = DieudonneModule.verschiebung p σ (f x) :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨g.map_frob', g.map_verschiebung'⟩,
    fun h ↦ ⟨⟨f, h.1, h.2⟩, rfl⟩⟩
end Basic

section IdModule
variable {p : ℕ} {W : Type*} [CommRing W] {M N : Type*}
  [AddCommGroup M] [Module W M] [DieudonneModule p (RingHom.id W) M]
  [AddCommGroup N] [Module W N] [DieudonneModule p (RingHom.id W) N]

/-- Scalar multiplication by $W$ on `DieudonneHom p (RingHom.id W) M N`. -/
instance instSMulId : SMul W (DieudonneHom p (RingHom.id W) M N) where
  smul w f :=
    ⟨w • f.toLinearMap, fun x ↦ by simp [LinearMap.smul_apply, toLinearMap_apply, map_frob],
      fun x ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, map_verschiebung]
        rw [← DieudonneModule.verschiebung_sigma_smul p (RingHom.id W) w (f x),
          RingHom.id_apply]⟩

/-- Scalar multiplication by $W$ on Dieudonné homomorphisms at $\sigma = \mathrm{id}$ is
pointwise. -/
@[simp, grind =] theorem smulId_apply (w : W) (f : DieudonneHom p (RingHom.id W) M N) (x : M) :
    (w • f) x = w • f x := rfl

/-- Full $W$-module structure on `DieudonneHom p (RingHom.id W) M N`. -/
instance instModuleId : Module W (DieudonneHom p (RingHom.id W) M N) :=
  Function.Injective.module W
    ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ext fun x ↦ congr($h x)) (fun _ _ ↦ rfl)

variable (p W M N) in
/-- The $W$-submodule of $\mathrm{Hom}_W(M, N)$ of Dieudonné morphisms at
$\sigma = \mathrm{id}$. -/
def idSubmodule : Submodule W (M →ₗ[W] N) :=
  LinearMap.range
    ({ toFun := toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      DieudonneHom p (RingHom.id W) M N →ₗ[W] M →ₗ[W] N)

/-- A $W$-linear map lies in `idSubmodule p W M N` iff it commutes with $\mathcal{F}$ and
$\mathcal{V}$ at $\sigma = \mathrm{id}$. -/
@[grind =] theorem mem_idSubmodule_iff {f : M →ₗ[W] N} :
    f ∈ idSubmodule p W M N ↔
      (∀ x, f (DieudonneModule.frob p (σ := RingHom.id W) x) =
        DieudonneModule.frob p (σ := RingHom.id W) (f x)) ∧
      ∀ x, f (DieudonneModule.verschiebung p (RingHom.id W) x) =
        DieudonneModule.verschiebung p (RingHom.id W) (f x) :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨g.map_frob', g.map_verschiebung'⟩,
    fun h ↦ ⟨⟨f, h.1, h.2⟩, rfl⟩⟩
end IdModule

section EndomorphismAlgebra
variable {p : ℕ} {W : Type*} [CommRing W] {σ : W →+* W}
  {M : Type*} [AddCommGroup M] [Module W M] [DieudonneModule p σ M]

/-- Multiplicative identity on endomorphisms `DieudonneHom p σ M M`. -/
instance instOne : One (DieudonneHom p σ M M) := ⟨id p σ M⟩

/-- Composition multiplication on endomorphisms `DieudonneHom p σ M M`. -/
instance instMul : Mul (DieudonneHom p σ M M) := ⟨comp⟩

/-- Iterated composition power on endomorphisms `DieudonneHom p σ M M`. -/
def npowRec : ℕ → DieudonneHom p σ M M → DieudonneHom p σ M M
  | 0, _ => 1
  | n + 1, f => npowRec n f * f

/-- Power instance on `DieudonneHom p σ M M`. -/
instance instPow : Pow (DieudonneHom p σ M M) ℕ := ⟨fun f n ↦ npowRec n f⟩

/-- Natural-number cast into `DieudonneHom p σ M M`. -/
instance instNatCast : NatCast (DieudonneHom p σ M M) :=
  ⟨fun n ↦ n • (1 : DieudonneHom p σ M M)⟩

/-- Integer cast into `DieudonneHom p σ M M`. -/
instance instIntCast : IntCast (DieudonneHom p σ M M) :=
  ⟨fun n ↦ n • (1 : DieudonneHom p σ M M)⟩

/-- Definitional unfolding of `1 : DieudonneHom p σ M M`. -/
theorem one_def : (1 : DieudonneHom p σ M M) = id p σ M := rfl

/-- Definitional unfolding of multiplication on `DieudonneHom p σ M M`. -/
theorem mul_def (f g : DieudonneHom p σ M M) : f * g = f.comp g := rfl

/-- The multiplicative identity `1 : DieudonneHom p σ M M` acts as the identity function. -/
@[simp, grind =] theorem one_apply (x : M) : (1 : DieudonneHom p σ M M) x = x := rfl

/-- Multiplication in `DieudonneHom p σ M M` acts by function composition. -/
@[simp, grind =] theorem mul_apply (f g : DieudonneHom p σ M M) (x : M) :
    (f * g) x = f (g x) := rfl

/-- Ring structure on the endomorphism Dieudonné homomorphisms `DieudonneHom p σ M M`. -/
instance instRing : Ring (DieudonneHom p σ M M) :=
  Function.Injective.ring toLinearMap (fun _ _ h ↦ ext fun x ↦ congr($h x)) rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (f ^ n).toLinearMap * f.toLinearMap = f.toLinearMap ^ (n + 1); rw [pow_succ, ih])
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Algebra structure over $W^{\sigma = \mathrm{id}}$ on `DieudonneHom p σ M M`. -/
instance instAlgebraFixed : Algebra (σ.eqLocus (RingHom.id W)) (DieudonneHom p σ M M) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)

/-- The algebra map from $W^{\sigma = \mathrm{id}}$ into `DieudonneHom p σ M M` acts by scalar
multiplication. -/
@[simp, grind =] theorem algebraMapFixed_apply (c : σ.eqLocus (RingHom.id W)) (x : M) :
    algebraMap (σ.eqLocus (RingHom.id W)) (DieudonneHom p σ M M) c x = (c : W) • x := by
  rw [Algebra.algebraMap_eq_smul_one, smulFixed_apply, one_apply]
end EndomorphismAlgebra

section IdAlgebra
variable {p : ℕ} {W : Type*} [CommRing W]
  {M : Type*} [AddCommGroup M] [Module W M] [DieudonneModule p (RingHom.id W) M]

/-- Full $W$-algebra structure on `DieudonneHom p (RingHom.id W) M M`. -/
instance instAlgebraId : Algebra W (DieudonneHom p (RingHom.id W) M M) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)

/-- The algebra map from $W$ into `DieudonneHom p (RingHom.id W) M M` acts by scalar
multiplication. -/
@[simp, grind =] theorem algebraMapId_apply (w : W) (x : M) :
    algebraMap W (DieudonneHom p (RingHom.id W) M M) w x = w • x := by
  rw [Algebra.algebraMap_eq_smul_one, smulId_apply, one_apply]
end IdAlgebra
end DieudonneHom

/-! ### Dieudonné equivalences -/

/-- A Dieudonné equivalence between Dieudonné modules $M$ and $N$ over $(W, \sigma)$ at $p$ is a
$W$-linear equivalence commuting with both $\mathcal{F}$ and $\mathcal{V}$. -/
structure DieudonneEquiv (p : ℕ) {W : Type*} [CommRing W] (σ : W →+* W) (M N : Type*)
    [AddCommGroup M] [Module W M] [DieudonneModule p σ M]
    [AddCommGroup N] [Module W N] [DieudonneModule p σ N] extends M ≃ₗ[W] N where
  /-- Equivariance with respect to $\mathcal{F}$. -/
  map_frob' (x : M) : toLinearEquiv (DieudonneModule.frob p (σ := σ) x) =
    DieudonneModule.frob p (σ := σ) (toLinearEquiv x)
  /-- Equivariance with respect to $\mathcal{V}$. -/
  map_verschiebung' (x : M) : toLinearEquiv (DieudonneModule.verschiebung p σ x) =
    DieudonneModule.verschiebung p σ (toLinearEquiv x)

namespace DieudonneEquiv
variable {p : ℕ} {W : Type*} [CommRing W] {σ : W →+* W} {M N P Q : Type*}
  [AddCommGroup M] [Module W M] [DieudonneModule p σ M] [AddCommGroup N] [Module W N]
  [DieudonneModule p σ N] [AddCommGroup P] [Module W P] [DieudonneModule p σ P]
  [AddCommGroup Q] [Module W Q] [DieudonneModule p σ Q]

/-- `EquivLike` instance on `DieudonneEquiv`. -/
instance instEquivLike : EquivLike (DieudonneEquiv p σ M N) M N where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance on `DieudonneEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (DieudonneEquiv p σ M N) W M N where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Two Dieudonné equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : DieudonneEquiv p σ M N} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Evaluating `e.toLinearEquiv` agrees with evaluating `e`. -/
@[simp, grind =] theorem toLinearEquiv_apply (e : DieudonneEquiv p σ M N) (x : M) :
    e.toLinearEquiv x = e x := rfl

/-- Coercing `e.toLinearEquiv` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toLinearEquiv (e : DieudonneEquiv p σ M N) : ⇑e.toLinearEquiv = e := rfl

/-- A Dieudonné equivalence commutes with Frobenius $\mathcal{F}$. -/
@[simp, grind =] theorem map_frob (e : DieudonneEquiv p σ M N) (x : M) :
    e (DieudonneModule.frob p (σ := σ) x) =
      DieudonneModule.frob p (σ := σ) (e x) := e.map_frob' x

/-- A Dieudonné equivalence commutes with Verschiebung $\mathcal{V}$. -/
@[simp, grind =] theorem map_verschiebung (e : DieudonneEquiv p σ M N) (x : M) :
    e (DieudonneModule.verschiebung p σ x) = DieudonneModule.verschiebung p σ (e x) :=
  e.map_verschiebung' x

/-- Underlying Dieudonné homomorphism of a Dieudonné equivalence. -/
def toDieudonneHom (e : DieudonneEquiv p σ M N) : DieudonneHom p σ M N :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_frob', e.map_verschiebung'⟩

/-- Definitional unfolding of `DieudonneEquiv.toDieudonneHom`. -/
theorem toDieudonneHom_def (e : DieudonneEquiv p σ M N) :
    e.toDieudonneHom = ⟨e.toLinearEquiv.toLinearMap, e.map_frob', e.map_verschiebung'⟩ := rfl

/-- Evaluating `e.toDieudonneHom` agrees with evaluating `e`. -/
@[simp, grind =] theorem toDieudonneHom_apply (e : DieudonneEquiv p σ M N) (x : M) :
    e.toDieudonneHom x = e x := rfl

/-- Construct a Dieudonné equivalence from a bijective Dieudonné homomorphism. -/
noncomputable def ofBijective (f : DieudonneHom p σ M N) (hf : Function.Bijective f) :
    DieudonneEquiv p σ M N :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_frob', f.map_verschiebung'⟩

/-- Evaluating `ofBijective f hf` agrees with evaluating `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : DieudonneHom p σ M N)
    (hf : Function.Bijective f) (x : M) : ofBijective f hf x = f x := rfl

variable (p σ M) in
/-- Reflexive Dieudonné equivalence on $M$. -/
def refl : DieudonneEquiv p σ M M := ⟨LinearEquiv.refl W M, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `DieudonneEquiv.refl`. -/
theorem refl_def : refl p σ M = ⟨LinearEquiv.refl W M, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- The reflexive Dieudonné equivalence acts as the identity function. -/
@[simp, grind =] theorem refl_apply (x : M) : refl p σ M x = x := rfl

/-- The underlying linear equivalence of `DieudonneEquiv.refl` is `LinearEquiv.refl`. -/
@[simp] theorem toLinearEquiv_refl : (refl p σ M).toLinearEquiv = LinearEquiv.refl W M := rfl

/-- The underlying Dieudonné homomorphism of `DieudonneEquiv.refl` is `DieudonneHom.id`. -/
@[simp] theorem toDieudonneHom_refl : (refl p σ M).toDieudonneHom = DieudonneHom.id p σ M := rfl

/-- Inverse of a Dieudonné equivalence. -/
def symm (e : DieudonneEquiv p σ M N) : DieudonneEquiv p σ N M :=
  ⟨e.toLinearEquiv.symm,
    fun _ ↦ e.toLinearEquiv.injective <| by
      rw [e.toLinearEquiv.apply_symm_apply, e.map_frob', e.toLinearEquiv.apply_symm_apply],
    fun _ ↦ e.toLinearEquiv.injective <| by
      rw [e.toLinearEquiv.apply_symm_apply, e.map_verschiebung',
        e.toLinearEquiv.apply_symm_apply]⟩

/-- The underlying linear equivalence of `e.symm` is `e.toLinearEquiv.symm`. -/
@[simp] theorem toLinearEquiv_symm (e : DieudonneEquiv p σ M N) :
    (DieudonneEquiv.symm e).toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Left inverse cancellation for `DieudonneEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : DieudonneEquiv p σ M N) (x : M) :
    DieudonneEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation for `DieudonneEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : DieudonneEquiv p σ M N) (y : N) :
    e (DieudonneEquiv.symm e y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Double inversion of a Dieudonné equivalence recovers the original equivalence. -/
@[simp] theorem symm_symm (e : DieudonneEquiv p σ M N) :
    DieudonneEquiv.symm (DieudonneEquiv.symm e) = e := by ext; rfl

/-- The inverse of `DieudonneEquiv.refl` is itself. -/
@[simp] theorem symm_refl : DieudonneEquiv.symm (refl p σ M) = refl p σ M := by ext; rfl

/-- Transitive composition of Dieudonné equivalences. -/
def trans (e₁ : DieudonneEquiv p σ M N) (e₂ : DieudonneEquiv p σ N P) :
    DieudonneEquiv p σ M P :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Evaluating `e₁.trans e₂` applies `e₁` followed by `e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : DieudonneEquiv p σ M N)
    (e₂ : DieudonneEquiv p σ N P) (x : M) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- The underlying linear equivalence of `e₁.trans e₂` is the composite of linear equivalences. -/
@[simp] theorem toLinearEquiv_trans (e₁ : DieudonneEquiv p σ M N)
    (e₂ : DieudonneEquiv p σ N P) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl

/-- The underlying Dieudonné homomorphism of `e₁.trans e₂` is the composite homomorphism. -/
@[simp] theorem toDieudonneHom_trans (e₁ : DieudonneEquiv p σ M N)
    (e₂ : DieudonneEquiv p σ N P) :
    (e₁.trans e₂).toDieudonneHom = e₂.toDieudonneHom.comp e₁.toDieudonneHom := by ext; rfl

/-- Right identity law for composition of Dieudonné equivalences. -/
@[simp] theorem trans_refl (e : DieudonneEquiv p σ M N) : e.trans (refl p σ N) = e := by ext; rfl

/-- Left identity law for composition of Dieudonné equivalences. -/
@[simp] theorem refl_trans (e : DieudonneEquiv p σ M N) : (refl p σ M).trans e = e := by ext; rfl

/-- Transitivity of Dieudonné equivalences is associative. -/
theorem trans_assoc (e₁ : DieudonneEquiv p σ M N) (e₂ : DieudonneEquiv p σ N P)
    (e₃ : DieudonneEquiv p σ P Q) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext; rfl

/-- Composing a Dieudonné equivalence with its inverse yields `DieudonneEquiv.refl`. -/
@[simp] theorem self_trans_symm (e : DieudonneEquiv p σ M N) :
    e.trans (DieudonneEquiv.symm e) = refl p σ M := by ext; simp

/-- Composing the inverse of a Dieudonné equivalence with itself yields `DieudonneEquiv.refl`. -/
@[simp] theorem symm_trans_self (e : DieudonneEquiv p σ M N) :
    (DieudonneEquiv.symm e).trans e = refl p σ N := by ext; simp
end DieudonneEquiv

/-! ### Direct sums (products), invariant submodules, and quotients -/

namespace DieudonneModule
section Prod
variable {p : ℕ} {W : Type*} [CommRing W] {σ : W →+* W} {M N : Type*}
  [AddCommGroup M] [Module W M] [DieudonneModule p σ M]
  [AddCommGroup N] [Module W N] [DieudonneModule p σ N]

/-- Componentwise Dieudonné module structure on the direct sum $M \times N$. -/
instance instProd : DieudonneModule p σ (M × N) where
  frob :=
    ⟨⟨fun x ↦ (frob p (σ := σ) x.1, frob p (σ := σ) x.2),
      fun x y ↦ Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)⟩,
      fun w x ↦ Prod.ext (map_smulₛₗ _ w x.1) (map_smulₛₗ _ w x.2)⟩
  verschiebung :=
    ⟨⟨fun x ↦ (verschiebung p σ x.1, verschiebung p σ x.2),
      Prod.ext (map_zero _) (map_zero _)⟩,
      fun x y ↦ Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)⟩
  verschiebung_smul w x := Prod.ext (verschiebung_smul w x.1) (verschiebung_smul w x.2)
  frob_verschiebung x := Prod.ext (frob_verschiebung x.1) (frob_verschiebung x.2)
  verschiebung_frob x := Prod.ext (verschiebung_frob x.1) (verschiebung_frob x.2)

/-- Frobenius acts componentwise on a product $M \times N$ of Dieudonné modules. -/
@[simp, grind =] theorem prod_frob_apply (x : M × N) :
    frob p (σ := σ) x = (frob p (σ := σ) x.1, frob p (σ := σ) x.2) := rfl

/-- Verschiebung acts componentwise on a product $M \times N$ of Dieudonné modules. -/
@[simp, grind =] theorem prod_verschiebung_apply (x : M × N) :
    verschiebung p σ x = (verschiebung p σ x.1, verschiebung p σ x.2) := rfl
end Prod
end DieudonneModule

namespace DieudonneHom
variable (p : ℕ) {W : Type*} [CommRing W] (σ : W →+* W) (M N : Type*)
  [AddCommGroup M] [Module W M] [DieudonneModule p σ M]
  [AddCommGroup N] [Module W N] [DieudonneModule p σ N]

/-- First projection $M \times N \to M$ as a Dieudonné homomorphism. -/
def fst : DieudonneHom p σ (M × N) M := ⟨LinearMap.fst W M N, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Second projection $M \times N \to N$ as a Dieudonné homomorphism. -/
def snd : DieudonneHom p σ (M × N) N := ⟨LinearMap.snd W M N, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- First inclusion $M \to M \times N$ as a Dieudonné homomorphism. -/
def inl : DieudonneHom p σ M (M × N) :=
  ⟨LinearMap.inl W M N, fun _ ↦ Prod.ext rfl (map_zero _).symm,
    fun _ ↦ Prod.ext rfl (map_zero _).symm⟩

/-- Second inclusion $N \to M \times N$ as a Dieudonné homomorphism. -/
def inr : DieudonneHom p σ N (M × N) :=
  ⟨LinearMap.inr W M N, fun _ ↦ Prod.ext (map_zero _).symm rfl,
    fun _ ↦ Prod.ext (map_zero _).symm rfl⟩

/-- Evaluating `DieudonneHom.fst` projects onto the first coordinate. -/
@[simp, grind =] theorem fst_apply (x : M × N) : fst p σ M N x = x.1 := rfl

/-- Evaluating `DieudonneHom.snd` projects onto the second coordinate. -/
@[simp, grind =] theorem snd_apply (x : M × N) : snd p σ M N x = x.2 := rfl

/-- Evaluating `DieudonneHom.inl` embeds into the first summand of $M \times N$. -/
@[simp, grind =] theorem inl_apply (x : M) : inl p σ M N x = (x, 0) := rfl

/-- Evaluating `DieudonneHom.inr` embeds into the second summand of $M \times N$. -/
@[simp, grind =] theorem inr_apply (y : N) : inr p σ M N y = (0, y) := rfl
end DieudonneHom

namespace Submodule
section Invariant
variable (p : ℕ) {W : Type*} [CommRing W] (σ : W →+* W)
  {M : Type*} [AddCommGroup M] [Module W M] [DieudonneModule p σ M]

/-- A $W$-submodule $U \subseteq M$ is a Dieudonné submodule if $\mathcal{F}(U) \subseteq U$ and
$\mathcal{V}(U) \subseteq U$. -/
class IsDieudonneSubmodule (U : Submodule W M) : Prop where
  /-- Closure under $\mathcal{F}$. -/
  frob_mem ⦃x : M⦄ : x ∈ U → DieudonneModule.frob p (σ := σ) x ∈ U
  /-- Closure under $\mathcal{V}$. -/
  verschiebung_mem ⦃x : M⦄ : x ∈ U → DieudonneModule.verschiebung p σ x ∈ U

variable {p σ} in
/-- Propositional unfolding of `Submodule.IsDieudonneSubmodule`. -/
theorem isDieudonneSubmodule_def (U : Submodule W M) :
    U.IsDieudonneSubmodule p σ =
      ((∀ ⦃x : M⦄, x ∈ U → DieudonneModule.frob p (σ := σ) x ∈ U) ∧
        ∀ ⦃x : M⦄, x ∈ U → DieudonneModule.verschiebung p σ x ∈ U) :=
  propext ⟨fun h ↦ ⟨h.frob_mem, h.verschiebung_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {p σ} in
/-- A submodule $U \subseteq M$ is a Dieudonné submodule iff it is closed under $\mathcal{F}$ and
$\mathcal{V}$. -/
@[grind =] theorem isDieudonneSubmodule_iff {U : Submodule W M} :
    U.IsDieudonneSubmodule p σ ↔
      (∀ ⦃x : M⦄, x ∈ U → DieudonneModule.frob p (σ := σ) x ∈ U) ∧
        ∀ ⦃x : M⦄, x ∈ U → DieudonneModule.verschiebung p σ x ∈ U :=
  ⟨fun h ↦ ⟨h.frob_mem, h.verschiebung_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The zero submodule $\bot$ is a Dieudonné submodule. -/
instance instIsDieudonneSubmoduleBot : IsDieudonneSubmodule p σ (⊥ : Submodule W M) where
  frob_mem _ hx := by rw [mem_bot] at hx ⊢; rw [hx, map_zero]
  verschiebung_mem _ hx := by rw [mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The full submodule $\top$ is a Dieudonné submodule. -/
instance instIsDieudonneSubmoduleTop : IsDieudonneSubmodule p σ (⊤ : Submodule W M) :=
  ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

variable {p σ} in
/-- The supremum $U \sqcup V$ of two Dieudonné submodules is a Dieudonné submodule. -/
theorem IsDieudonneSubmodule.sup {U V : Submodule W M} (hU : IsDieudonneSubmodule p σ U)
    (hV : IsDieudonneSubmodule p σ V) : IsDieudonneSubmodule p σ (U ⊔ V) where
  frob_mem _ hx := by
    rcases mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]; exact add_mem (mem_sup_left (hU.frob_mem hu)) (mem_sup_right (hV.frob_mem hv))
  verschiebung_mem _ hx := by
    rcases mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]; exact add_mem (mem_sup_left (hU.verschiebung_mem hu))
      (mem_sup_right (hV.verschiebung_mem hv))

/-- Instance form of closure of `IsDieudonneSubmodule` under binary supremum. -/
instance instIsDieudonneSubmoduleSup (U V : Submodule W M) [hU : IsDieudonneSubmodule p σ U]
    [hV : IsDieudonneSubmodule p σ V] : IsDieudonneSubmodule p σ (U ⊔ V) := hU.sup hV

variable {p σ} in
/-- The infimum $U \sqcap V$ of two Dieudonné submodules is a Dieudonné submodule. -/
theorem IsDieudonneSubmodule.inf {U V : Submodule W M} (hU : IsDieudonneSubmodule p σ U)
    (hV : IsDieudonneSubmodule p σ V) : IsDieudonneSubmodule p σ (U ⊓ V) :=
  ⟨fun _ hx ↦ ⟨hU.frob_mem hx.1, hV.frob_mem hx.2⟩,
    fun _ hx ↦ ⟨hU.verschiebung_mem hx.1, hV.verschiebung_mem hx.2⟩⟩

/-- Instance form of closure of `IsDieudonneSubmodule` under binary infimum. -/
instance instIsDieudonneSubmoduleInf (U V : Submodule W M) [hU : IsDieudonneSubmodule p σ U]
    [hV : IsDieudonneSubmodule p σ V] : IsDieudonneSubmodule p σ (U ⊓ V) := hU.inf hV

variable {p σ} in
/-- The kernel of any Dieudonné homomorphism is a Dieudonné submodule. -/
theorem isDieudonneSubmodule_ker {N : Type*} [AddCommGroup N] [Module W N]
    [DieudonneModule p σ N] (f : DieudonneHom p σ M N) :
    IsDieudonneSubmodule p σ (LinearMap.ker f.toLinearMap) where
  frob_mem _ hx := by
    simp only [LinearMap.mem_ker, DieudonneHom.toLinearMap_apply] at hx ⊢
    rw [f.map_frob, hx, map_zero]
  verschiebung_mem _ hx := by
    simp only [LinearMap.mem_ker, DieudonneHom.toLinearMap_apply] at hx ⊢
    rw [f.map_verschiebung, hx, map_zero]

variable {p σ} in
/-- The range of any Dieudonné homomorphism is a Dieudonné submodule. -/
theorem isDieudonneSubmodule_range {N : Type*} [AddCommGroup N] [Module W N]
    [DieudonneModule p σ N] (f : DieudonneHom p σ M N) :
    IsDieudonneSubmodule p σ (LinearMap.range f.toLinearMap) where
  frob_mem _ := by
    rintro ⟨x, rfl⟩; exact ⟨DieudonneModule.frob p (σ := σ) x, f.map_frob x⟩
  verschiebung_mem _ := by
    rintro ⟨x, rfl⟩; exact ⟨DieudonneModule.verschiebung p σ x, f.map_verschiebung x⟩

/-- Canonical Dieudonné module structure on an invariant submodule $U \subseteq M$. -/
instance instDieudonneModule (U : Submodule W M) [hU : IsDieudonneSubmodule p σ U] :
    DieudonneModule p σ U where
  frob :=
    ⟨⟨fun x ↦ ⟨DieudonneModule.frob p (σ := σ) x.1, hU.frob_mem x.2⟩,
      fun x y ↦ Subtype.ext (map_add _ x.1 y.1)⟩,
      fun w x ↦ Subtype.ext (map_smulₛₗ _ w x.1)⟩
  verschiebung :=
    ⟨⟨fun x ↦ ⟨DieudonneModule.verschiebung p σ x.1, hU.verschiebung_mem x.2⟩,
      Subtype.ext (map_zero _)⟩, fun x y ↦ Subtype.ext (map_add _ x.1 y.1)⟩
  verschiebung_smul w x := Subtype.ext (DieudonneModule.verschiebung_smul w x.1)
  frob_verschiebung x := Subtype.ext (DieudonneModule.frob_verschiebung x.1)
  verschiebung_frob x := Subtype.ext (DieudonneModule.verschiebung_frob x.1)

/-- Frobenius on a Dieudonné submodule $U$ is the restriction of Frobenius on $M$. -/
@[simp, grind =] theorem coe_frob_submodule (U : Submodule W M) [IsDieudonneSubmodule p σ U]
    (x : U) : ((DieudonneModule.frob p (σ := σ) x : U) : M) =
      DieudonneModule.frob p (σ := σ) (x : M) := rfl

/-- Verschiebung on a Dieudonné submodule $U$ is the restriction of Verschiebung on $M$. -/
@[simp, grind =] theorem coe_verschiebung_submodule (U : Submodule W M)
    [IsDieudonneSubmodule p σ U] (x : U) :
    ((DieudonneModule.verschiebung p σ x : U) : M) =
      DieudonneModule.verschiebung p σ (x : M) := rfl

/-- Inclusion $U \hookrightarrow M$ of an invariant submodule as a Dieudonné homomorphism. -/
def subtypeDieudonneHom (U : Submodule W M) [IsDieudonneSubmodule p σ U] :
    DieudonneHom p σ U M := ⟨U.subtype, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `Submodule.subtypeDieudonneHom`. -/
theorem subtypeDieudonneHom_def (U : Submodule W M) [IsDieudonneSubmodule p σ U] :
    U.subtypeDieudonneHom p σ = ⟨U.subtype, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `U.subtypeDieudonneHom p σ` coerces from $U$ to $M$. -/
@[simp, grind =] theorem subtypeDieudonneHom_apply (U : Submodule W M)
    [IsDieudonneSubmodule p σ U] (x : U) : U.subtypeDieudonneHom p σ x = (x : M) := rfl
namespace Quotient
/-- Canonical Dieudonné module structure on $M / U$ for an invariant submodule $U \subseteq M$. -/
instance instDieudonneModule (U : Submodule W M) [hU : IsDieudonneSubmodule p σ U] :
    DieudonneModule p σ (M ⧸ U) where
  frob :=
    let u := QuotientAddGroup.map U.toAddSubgroup U.toAddSubgroup
      (DieudonneModule.frob p (σ := σ) (M := M)).toAddMonoidHom hU.frob_mem
    ⟨⟨u, map_add u⟩, fun w q ↦ _root_.Quotient.inductionOn' q fun x ↦
      congrArg _root_.Quotient.mk'' (map_smulₛₗ (DieudonneModule.frob p (σ := σ)) w x)⟩
  verschiebung :=
    QuotientAddGroup.map U.toAddSubgroup U.toAddSubgroup
      (DieudonneModule.verschiebung p σ (M := M)) hU.verschiebung_mem
  verschiebung_smul w q :=
    _root_.Quotient.inductionOn' q fun x ↦
      congrArg _root_.Quotient.mk'' (DieudonneModule.verschiebung_smul w x)
  frob_verschiebung q :=
    _root_.Quotient.inductionOn' q fun x ↦
      congrArg _root_.Quotient.mk'' (DieudonneModule.frob_verschiebung x)
  verschiebung_frob q :=
    _root_.Quotient.inductionOn' q fun x ↦
      congrArg _root_.Quotient.mk'' (DieudonneModule.verschiebung_frob x)
end Quotient
/-- Frobenius on the quotient $M / U$ acts on cosets by lifting to $M$. -/
@[simp, grind =] theorem quotient_frob_mk (U : Submodule W M) [IsDieudonneSubmodule p σ U]
    (x : M) : DieudonneModule.frob p (σ := σ) (Submodule.Quotient.mk x : M ⧸ U) =
      Submodule.Quotient.mk (DieudonneModule.frob p (σ := σ) x) := rfl

/-- Verschiebung on the quotient $M / U$ acts on cosets by lifting to $M$. -/
@[simp, grind =] theorem quotient_verschiebung_mk (U : Submodule W M) [IsDieudonneSubmodule p σ U]
    (x : M) : DieudonneModule.verschiebung p σ (Submodule.Quotient.mk x : M ⧸ U) =
      Submodule.Quotient.mk (DieudonneModule.verschiebung p σ x) := rfl

/-- Canonical quotient projection $M \twoheadrightarrow M / U$ as a Dieudonné homomorphism. -/
def mkQDieudonneHom (U : Submodule W M) [IsDieudonneSubmodule p σ U] :
    DieudonneHom p σ M (M ⧸ U) := ⟨U.mkQ, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `Submodule.mkQDieudonneHom`. -/
theorem mkQDieudonneHom_def (U : Submodule W M) [IsDieudonneSubmodule p σ U] :
    U.mkQDieudonneHom p σ = ⟨U.mkQ, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `U.mkQDieudonneHom p σ` sends $x \in M$ to its coset in $M / U$. -/
@[simp, grind =] theorem mkQDieudonneHom_apply (U : Submodule W M) [IsDieudonneSubmodule p σ U]
    (x : M) : U.mkQDieudonneHom p σ x = Submodule.Quotient.mk x := rfl
end Invariant
end Submodule
